import DependentCore.FC.Typing

/-!
# GHC Core: the repaired operational semantics

The call-by-name semantics of `OpSem.ott`, repaired so that subject reduction
holds.  The rules as written in the specification are in
`DependentCore.FC.Spec`.

## Lifting

Rule `S_CasePush` pushes a coercion `γ : T τ̄ ~R T τ̄'` into the arguments of a
data constructor, using the *lifting* of the field types: the coercion
`t $ [ā ↦ nth ρₐ a γ]` relating `t[τ̄/ā]` to `t[τ̄'/ā]`.  `lift` lifts a type at
a given role, guided by the roles of the type constructors (a variable of role
`ρ'` used at role `ρ` is downgraded).  Lifting is defined only for types built
from variables, applications, type constructor applications and literals,
whose arguments at phantom positions do not mention the lifted variables
(`LiftOk`); well-formed signatures require the field types and existential
kinds of data constructors to be of this form.  In particular, polymorphic
fields are excluded: a coercion built by `ForAllCo` relates `∀ α:κ₁. t₁` to
`∀ α:κ₂. t₂[α ↦ α ▷ sym η]`, never to a type whose body is cast-free in `α`, so
with the specification's syntactic type equality no coercion relates the
instances of a polymorphic field type.

## Differences from the specification

1. **Push rules.**  The push rules are stated for every value of function type
   (including partial applications of data constructors, not only
   λ-abstractions), with the cast moved outside the application, and they fire
   only when the form of the function (a term, type or coercion abstraction)
   matches the argument.  Since coercion arguments are passed only to coercion
   abstractions `∀ c:φ. t` (see `DependentCore.FC.Typing`), `S_CPush` is
   replaced by a rule for these (`Step.copush`), which instantiates the cast
   with a proof-irrelevance coercion.
2. **Case.**  `S_MatchDefault` requires the scrutinee to be a value that no
   other alternative matches (in the specification it may fire on any
   scrutinee, so a call-by-name `case` never forces it), and the first
   matching alternative is taken.  Literals may be matched through a cast.
3. **`S_CasePush`.**  The new type arguments are those of the scrutinee type
   recorded in the `case` (the specification uses `coercionKind γ`, which needs
   a typing context for coercion variables).  The existential type arguments are
   cast by the lifting of their kinds (the specification leaves them unchanged,
   which is ill-kinded when their kinds mention the universals), and coercion
   arguments are composed with the lifting of the equated types rather than
   cast (a cast of a coercion is not a coercion).
4. **Ticks.**  A tick is dropped, `e{tick} ⟶ e` (with only the congruence rule
   of the specification, a tick around a value is stuck).
5. **Join points.**  The specification omits rules for join points (reading
   `join` as `let` and `jump` as application).  Reading them so does not
   preserve types: a right-hand side may jump to an enclosing join point, and
   its λ-abstraction is then ill-typed (the body of a λ has no labels in
   scope).  Here the body of a join point is reduced in place; a `jump` to the
   join point instantiates its right-hand side with the arguments
   (`Step.jump`, `Step.joinRecJump`), and the join point is dropped once its
   body is a value or a jump to an enclosing join point (`Step.joinDrop`,
   `Step.joinRecDrop`).  The arguments of a jump and a dropped body cannot use
   the labels being removed; the reducts replace them by the λ-abstractions of
   the right-hand sides, which keeps the rules free of side conditions on
   free variables.
-/

namespace DependentCore.FC

/-! ## Lifting -/

/-- The coercion at role `ρ` obtained from a coercion at role `ρ₀ ≤ ρ`
(`downgradeRole`, for `N ≤ R`). -/
def downgrade : Role → Role → Tm → Tm
  | .nom, .rep, γ => .sub γ
  | _, _, γ => γ

mutual

/-- Lifting: `lift S O ψ σ₁ σ₂ ρ t` relates `t.subst σ₁` to `t.subst σ₂` at role
`ρ`, where the lifted variable `i` has role `O[i]` and `ψ[i]` relates `σ₁ i`
to `σ₂ i` at that role.  Defined for types built from variables, applications,
type constructor applications and literals; the arguments of a type
constructor at phantom positions are related by reflexivity, so must not
mention the lifted variables. -/
def lift (S : Sig) (O : List Role) (ψ : List Tm) (σ₁ σ₂ : Nat → Tm) : Role → Tm → Tm
  | R, .var i =>
    match O[i]?, ψ[i]? with
    | some R₀, some γ => downgrade R₀ R γ
    | _, _ => .grefl R (σ₁ i)
  | R, .appTy t₁ t₂ => .appCo (lift S O ψ σ₁ σ₂ R t₁) (lift S O ψ σ₁ σ₂ .nom t₂)
  | R, .tyConApp T ts => .tyConAppCo R T (liftArgs S O ψ σ₁ σ₂ R T 0 ts)
  | R, t => .grefl R (t.subst σ₁)

/-- Lifting of the arguments of `T` at role `ρ`, from the `i`th. -/
def liftArgs (S : Sig) (O : List Role) (ψ : List Tm) (σ₁ σ₂ : Nat → Tm) (R : Role) (T : TyCon)
    (i : Nat) : Tms → Tms
  | .nil => .nil
  | .cons t ts =>
    .cons (match S.roleAt R T i with
           | .ph => .grefl .ph (t.subst σ₁)
           | R' => lift S O ψ σ₁ σ₂ R' t)
      (liftArgs S O ψ σ₁ σ₂ R T (i + 1) ts)

end

/-! ## Data constructor applications -/

/-- The sort of the `c`th binder of a data constructor. -/
def DataConInfo.binderAt (d : DataConInfo) (c : Nat) : Option VarSort :=
  if c < d.univs.length + d.exs.length then some .ty
  else
    match d.fields[c - (d.univs.length + d.exs.length)]? with
    | some (.tm _ _) => some .id
    | some (.co _) => some .co
    | none => none

/-- The roles of the universals of a data constructor for `T`, most recent first
(the de Bruijn order of a context binding them). -/
def univRoles (S : Sig) (d : DataConInfo) : List Role :=
  ((List.range d.univs.length).map fun a => S.roleAt .rep (.alg d.tycon) a).reverse

/-- The coercions `nth ρₐ a γ` between the universal type arguments related by
`γ : T τ̄ ~R T τ̄'`, most recent first. -/
def univCos (S : Sig) (d : DataConInfo) (γ : Tm) : List Tm :=
  ((List.range d.univs.length).map fun a => Tm.nth (S.roleAt .rep (.alg d.tycon) a) a γ).reverse

/-- The new existential type arguments of `S_CasePush`, for the first `j`
existentials: the coercions relating the old and new arguments (most recent
first), and the new arguments.  The new argument is the old one cast by the
lifting of its kind. -/
def pushExs (S : Sig) (d : DataConInfo) (γ : Tm) (ts ts' ss : List Tm) : Nat → List Tm × List Tm
  | 0 => ([], [])
  | j + 1 =>
    let p := pushExs S d γ ts ts' ss j
    let η := lift S (List.replicate j .nom ++ univRoles S d) (p.1 ++ univCos S d γ)
      (substOfList (ts ++ ss.take j)) (substOfList (ts' ++ p.2)) .nom (d.exs.getD j (.var 0))
    let s := ss.getD j (.var 0)
    (.greflCo .nom s η :: p.1, p.2 ++ [.castTy s η])

/-- The new field arguments of `S_CasePush`: a term argument is cast by the
lifting of its type, and a coercion argument is composed with the liftings of
the types it relates. -/
def pushField (S : Sig) (O : List Role) (ψ : List Tm) (σ₁ σ₂ : Nat → Tm) : Field → Tm → Tm
  | .co φ, .coercion g =>
    match φ.coParts? with
    | some (a, _, R, _, b) =>
      .coercion (.trans (.trans (.sym (lift S O ψ σ₁ σ₂ R a)) g) (lift S O ψ σ₁ σ₂ R b))
    | none => .coercion g
  | .tm _ t, e => .cast e (lift S O ψ σ₁ σ₂ .rep t)
  | .co _, e => e

/-- The arguments of a data constructor after pushing the coercion
`γ : T τ̄ ~R T τ̄'` into them (rule `S_CasePush`): the universal type arguments
become `τ̄'`, the existential type arguments are cast by the lifting of their
kinds, and the fields are coerced by the lifting of their types. -/
def casePushArgs (S : Sig) (d : DataConInfo) (args : List Tm) (γ : Tm) (ts' : List Tm) :
    List Tm :=
  let n := d.univs.length
  let m := d.exs.length
  let ts := (args.take n).map Tm.argOf
  let ss := ((args.drop n).take m).map Tm.argOf
  let es := args.drop (n + m)
  let p := pushExs S d γ ts ts' ss m
  let O := List.replicate m .nom ++ univRoles S d
  let ψ := p.1 ++ univCos S d γ
  let σ₁ := substOfList (ts ++ ss)
  let σ₂ := substOfList (ts' ++ p.2)
  ts'.map .type ++ p.2.map .type ++ (d.fields.zip es).map fun (f, e) => pushField S O ψ σ₁ σ₂ f e

/-! ## Values -/

/-- Values: abstractions, literals, coercions, data constructors applied to
arguments, and casts of these (other than coercions). -/
inductive Value : Tm → Prop where
  | lam (s : VarSort) (κ e : Tm) : Value (.lam s κ e)
  | lit (l : Lit) : Value (.lit l)
  | coercion (γ : Tm) : Value (.coercion γ)
  | con (K : Name) (args : Tms) : Value (Tms.apps (.con K) args)
  | castLam (s : VarSort) (κ e γ : Tm) : Value (.cast (.lam s κ e) γ)
  | castLit (l : Lit) (γ : Tm) : Value (.cast (.lit l) γ)
  | castCon (K : Name) (args : Tms) (γ : Tm) : Value (.cast (Tms.apps (.con K) args) γ)

/-- A function value taking an argument of sort `s` (a term, a type or a
coercion): an abstraction, or a data constructor applied to fewer arguments
than it takes. -/
def FunValue (S : Sig) (s : VarSort) (v : Tm) : Prop :=
  (∃ κ e, v = .lam s κ e) ∨
  ∃ K args d, v = Tms.apps (.con K) args ∧ S.datacon K = some d ∧
    d.binderAt args.length = some s

/-- No data or literal alternative matches the value `e`, either directly or
after pushing a cast. -/
def NoMatch (e : Tm) (alts : Alts) : Prop :=
  (∀ K args, e = Tms.apps (.con K) args → alts.findData? K = none) ∧
  (∀ K args γ, e = .cast (Tms.apps (.con K) args) γ → alts.findData? K = none) ∧
  (∀ l, (e = .lit l ∨ ∃ γ, e = .cast (.lit l) γ) → alts.findLit? l = none)

/-- The recursive bindings unfolded once: each variable of the group is
replaced by `let rec` of the group in its right-hand side. -/
def Binds.unfold (bs : Binds) : List Tm := bs.rhss.map fun u => .letRec bs u

/-- The recursive join bindings unfolded once: each label is replaced by the
abstraction of its right-hand side over its parameters, with the group bound
again inside (the right-hand side lives under the parameters and then the
labels, so the group is weakened by the parameters).  Used only to fill labels
that can no longer be jumped to. -/
def JBinds.unfold (bs : JBinds) : List Tm :=
  bs.toList.map fun (I, σ, u) => lamsOf I σ (.joinRec (bs.ren (· + I) bs.length) u)

/-- The values substituted for the parameters of a join point by a jump with
arguments `es`, after replacing the `|xs|` labels bound around the jump by
`xs`. -/
def jumpArgs (xs : List Tm) (es : Tms) : List Tm :=
  (es.subst (substOfList xs)).toList.map Tm.argOf

/-! ## Reduction -/

/-- One step of reduction, `e ⟶ e'` (judgment `step`). -/
inductive Step (S : Sig) : Tm → Tm → Prop where
  | app {e₁ e₁' e₂ : Tm} : Step S e₁ e₁' → Step S (.app e₁ e₂) (.app e₁' e₂)
  | beta {s : VarSort} {κ e a : Tm} : Step S (.app (.lam s κ e) a) (e.subst1 (a.argFor s))
  | push {v γ e₂ : Tm} :
      FunValue S .id v → e₂.IsTermArg →
      Step S (.app (.cast v γ) e₂)
        (.cast (.app v (.cast e₂ (.sym (.nth .rep 2 γ)))) (.nth .rep 3 γ))
  | copush {v γ γ' : Tm} :
      FunValue S .co v →
      Step S (.app (.cast v γ) (.coercion γ'))
        (.cast (.app v (.coercion (.trans (.trans (.nth .nom 2 (.nth .nom 0 γ)) γ')
            (.sym (.nth .nom 3 (.nth .nom 0 γ))))))
          (.inst γ (.univCo .proofIrrel .nom
            (.coTy (.trans (.trans (.nth .nom 2 (.nth .nom 0 γ)) γ') (.sym (.nth .nom 3 (.nth .nom 0 γ)))))
            (.coTy γ') (.nth .nom 0 γ))))
  | tpush {v γ t : Tm} :
      FunValue S .ty v →
      Step S (.app (.cast v γ) (.type t))
        (.cast (.app v (.type (.castTy t (.sym (.nth .nom 0 γ)))))
          (.inst γ (.sym (.greflCo .nom t (.sym (.nth .nom 0 γ))))))
  | trans {e γ₁ γ₂ : Tm} : Step S (.cast (.cast e γ₁) γ₂) (.cast e (.trans γ₁ γ₂))
  | cast {e e' γ : Tm} :
      Step S e e' → (∀ e₀ γ₀, e ≠ .cast e₀ γ₀) → Step S (.cast e γ) (.cast e' γ)
  | tick {e : Tm} {tk : Tick} : Step S (.tick e tk) e
  | case {e e' s t : Tm} {alts : Alts} :
      Step S e e' → Step S (.case e s t alts) (.case e' s t alts)
  | matchData {e s t u : Tm} {alts : Alts} {K : Name} {args : Tms} {d : DataConInfo} {n : Nat} :
      e = Tms.apps (.con K) args → S.datacon K = some d →
      args.length = d.univs.length + d.arity → alts.findData? K = some (n, u) →
      Step S (.case e s t alts)
        (u.subst (substOfList (e :: (args.toList.drop d.univs.length).imap fun j a =>
          a.argFor ((d.binderAt (d.univs.length + j)).getD .id))))
  | matchLit {e s t u : Tm} {alts : Alts} {l : Lit} :
      (e = .lit l ∨ ∃ γ, e = .cast (.lit l) γ) → alts.findLit? l = some u →
      Step S (.case e s t alts) (u.subst1 e)
  | matchDefault {e s t u : Tm} {alts : Alts} :
      Value e → NoMatch e alts → alts.findDefault? = some u →
      Step S (.case e s t alts) (u.subst1 e)
  | casePush {s t γ : Tm} {alts : Alts} {K : Name} {args ts' : Tms} {d : DataConInfo} :
      S.datacon K = some d → args.length = d.univs.length + d.arity →
      (alts.findData? K).isSome → s = .tyConApp (.alg d.tycon) ts' →
      Step S (.case (.cast (Tms.apps (.con K) args) γ) s t alts)
        (.case (Tms.apps (.con K) (Tms.ofList (casePushArgs S d args.toList γ ts'.toList))) s t alts)
  | letNonRec {s : VarSort} {κ u e : Tm} :
      Step S (.letNonRec s κ u e) (e.subst1 (u.argFor s))
  | letRec {bs : Binds} {e : Tm} : Step S (.letRec bs e) (e.subst (substOfList bs.unfold))
  | join {I : Nat} {σ u e e' : Tm} :
      Step S e e' → Step S (.joinNonRec I σ u e) (.joinNonRec I σ u e')
  | jump {I : Nat} {σ u : Tm} {es : Tms} :
      es.length = I →
      Step S (.joinNonRec I σ u (.jump 0 es)) (u.subst (substOfList (jumpArgs [lamsOf I σ u] es)))
  | joinDrop {I : Nat} {σ u e : Tm} :
      (Value e ∨ ∃ l es, e = .jump (l + 1) es) →
      Step S (.joinNonRec I σ u e) (e.subst1 (lamsOf I σ u))
  | joinRecBody {bs : JBinds} {e e' : Tm} :
      Step S e e' → Step S (.joinRec bs e) (.joinRec bs e')
  | joinRecJump {bs : JBinds} {l I : Nat} {σ u : Tm} {es : Tms} :
      bs.toList.reverse[l]? = some (I, σ, u) → es.length = I →
      Step S (.joinRec bs (.jump l es))
        (.joinRec bs (u.subst (upSubN bs.length (substOfList (jumpArgs bs.unfold es)))))
  | joinRecDrop {bs : JBinds} {e : Tm} :
      (Value e ∨ ∃ l es, e = .jump l es ∧ bs.length ≤ l) →
      Step S (.joinRec bs e) (e.subst (substOfList bs.unfold))

/-- The reflexive-transitive closure of `Step`. -/
inductive Steps (S : Sig) : Tm → Tm → Prop where
  | refl (e : Tm) : Steps S e e
  | step {e e' e'' : Tm} : Step S e e' → Steps S e' e'' → Steps S e e''

end DependentCore.FC
