import DependentCore.FC.SubstLemmas

/-!
# GHC Core: auxiliary definitions

The functions on signatures used by the rules (`tyConKind`, `tyConRoles`,
`dataConRepType`, ...), typing contexts, and the meta-level operations used by
the typing rules and the operational semantics (`split`, telescope
instantiation, role checking).
-/

namespace DependentCore.FC

/-! ## Data constructors -/

namespace DataConInfo

/-- The result `T ā` of a data constructor, under its universals and
existentials. -/
def result (d : DataConInfo) : Tm :=
  .tyConApp (.alg d.tycon) (Tms.ofList (Tm.boundVars d.univs.length d.exs.length))

/-- The number of variables bound by an alternative for the constructor: its
existentials and fields. -/
def arity (d : DataConInfo) : Nat := d.exs.length + d.fields.length

end DataConInfo

/-- The levity of the type `t̄ → T ā` of the fields of a data constructor, where
`l` is the levity of `T ā`: function types are lifted. -/
def fieldsLev : List Field → Tm → Tm
  | [], l => l
  | .tm _ _ :: _, _ => Tm.lifted
  | .co _ :: fs, l => fieldsLev fs l

/-- The type `t̄ → T ā` of the fields of a data constructor, where `c` binders for
coercion fields have already been crossed.  Term fields are arrows and
coercion fields are `∀ c:φ.` binders; the field types, the levity `l` of the
result and the result `r` live under the universals and existentials (field
types do not mention other fields). -/
def fieldsTy : List Field → Nat → Tm → Tm → Tm
  | [], c, _, r => r.shift c
  | .tm lf t :: fs, c, l, r =>
    Tm.arrow (lf.shift c) ((fieldsLev fs l).shift c) (t.shift c) (fieldsTy fs c l r)
  | .co φ :: fs, c, l, r => .forAllTy .co (φ.shift c) (fieldsTy fs (c + 1) l r)

/-! ## Functions on signatures -/

namespace Sig

/-- `tyConRoles T`. -/
def tyConRoles (S : Sig) : TyCon → List Role
  | .fn => [.nom, .nom, .rep, .rep]
  | .eq => [.nom, .nom, .nom, .nom]
  | .eqRep => [.nom, .nom, .rep, .rep]
  | .type => [.nom]
  | .coKind => []
  | .alg N => (S.tycon N).elim [] TyConInfo.roles
  | .promoted K =>
    match S.datacon K with
    | some d => List.replicate (d.univs.length + d.exs.length + d.fields.length) .nom
    | none => []

/-- `(tyConRolesX ρ T)[i]`: the role of the `i`th argument of `T` used at role
`ρ`.  `tyConRolesX` extends `tyConRoles T` by `N`s, for oversaturated
applications. -/
def roleAt (S : Sig) : Role → TyCon → Nat → Role
  | .nom, _, _ => .nom
  | .ph, _, _ => .ph
  | .rep, T, i => (S.tyConRoles T).getD i .nom

/-- `take(n, tyConRolesX ρ T)`. -/
def tyConRolesX (S : Sig) (R : Role) (T : TyCon) (n : Nat) : List Role :=
  (List.range n).map (S.roleAt R T)

/-- `dataConRepType K`, with function types written using `Tm.arrow`. -/
def dataConRepType (S : Sig) (K : Name) : Tm :=
  match S.datacon K with
  | some d =>
    Tm.forAllTys d.univs <| Tm.forAllTys d.exs <|
      fieldsTy d.fields 0 (d.resLev.shift d.exs.length) d.result
  | none => .var 0

/-- `tyConKind T`, with function kinds written using `Tm.arrow`. -/
def tyConKind (S : Sig) : TyCon → Tm
  | .fn =>
    -- `∀ (l₁ : Levity) (l₂ : Levity). TYPE l₁ → TYPE l₂ → *`
    .forAllTy .ty Tm.levity <| .forAllTy .ty Tm.levity <|
      Tm.arrow Tm.lifted Tm.lifted (Tm.typeOf (.var 1))
        (Tm.arrow Tm.lifted Tm.lifted (Tm.typeOf (.var 0)) Tm.star)
  | .eq | .eqRep =>
    -- `∀ (k₁ : *) (k₂ : *). k₁ → k₂ → CoKind`
    .forAllTy .ty Tm.star <| .forAllTy .ty Tm.star <|
      Tm.arrow Tm.lifted Tm.lifted (.var 1) (Tm.arrow Tm.lifted Tm.lifted (.var 0) Tm.coKind)
  | .type => Tm.arrow Tm.lifted Tm.lifted Tm.levity Tm.star
  | .coKind => Tm.star
  | .alg N => (S.tycon N).elim (.var 0) TyConInfo.kind
  | .promoted K => S.dataConRepType K

/-- `tyConArity T`. -/
def tyConArity (S : Sig) : TyCon → Nat
  | .fn => 4
  | .eq | .eqRep => 4
  | .type => 1
  | .coKind => 0
  | .alg N => (S.tycon N).elim 0 TyConInfo.arity
  | .promoted K => (S.datacon K).elim 0 fun d => d.univs.length + d.exs.length + d.fields.length

/-- `isUnLiftedTyCon T`. -/
def isUnLiftedTyCon (S : Sig) : TyCon → Prop
  | .fn | .type | .coKind => False
  | .eq | .eqRep => True
  | .alg N => (S.tycon N).elim False fun i => i.unlifted = true
  | .promoted _ => False

/-- The flavour of a type constructor, if it is named. -/
def flavour (S : Sig) : TyCon → Option TyConFlavour
  | .alg N => (S.tycon N).map TyConInfo.flavour
  | _ => none

/-- `isNewTyCon T`. -/
def isNewTyCon (S : Sig) (T : TyCon) : Prop := S.flavour T = some .newtype

/-- `tyConDataCons T`. -/
def tyConDataCons (S : Sig) : TyCon → List Name
  | .alg N => (S.tycon N).elim [] TyConInfo.dataCons
  | _ => []

/-- The type constructor is declared (the built-in ones always are). -/
def ValidTyCon (S : Sig) : TyCon → Prop
  | .alg N => (S.tycon N).isSome
  | .promoted K => (S.datacon K).isSome
  | _ => True

end Sig

/-! ## Typing contexts

A context lists the bound variables, the most recent first.  Each entry lives
in the context formed by the entries after it.  The specification's label
context `Δ` is represented by the availability flags of label entries: a label
may be jumped to only if it is available.  Coercion variables also carry an
availability flag: an unavailable coercion variable may be used only inside
types (and other irrelevant coercions), not as evidence. -/

/-- Context entries. -/
inductive Entry where
  /-- a type variable `α:κ` -/
  | ty (κ : Tm)
  /-- an `Id` `x:t` (a term variable) -/
  | id (t : Tm)
  /-- a coercion variable `c:φ`, with its availability -/
  | co (φ : Tm) (av : Bool)
  /-- a join-point label `p/I_σ`, with its availability -/
  | label (I : Nat) (σ : Tm) (av : Bool)
  deriving Inhabited

namespace Entry

def ren (ρ : Nat → Nat) : Entry → Entry
  | ty κ => ty (κ.ren ρ)
  | id t => id (t.ren ρ)
  | co φ av => co (φ.ren ρ) av
  | label I σ av => label I (σ.ren ρ) av

def subst (σ : Nat → Tm) : Entry → Entry
  | ty κ => ty (κ.subst σ)
  | id t => id (t.subst σ)
  | co φ av => co (φ.subst σ) av
  | label I s av => label I (s.subst σ) av

def shift (n : Nat) (e : Entry) : Entry := e.ren (· + n)

/-- Make a label unavailable. -/
def reset : Entry → Entry
  | label I σ _ => label I σ false
  | e => e

end Entry

/-- Typing contexts `Γ; Δ`, the most recent entry first. -/
abbrev Ctx := List Entry

/-- The entry for variable `i`, shifted to live in the whole context. -/
def Ctx.varEntry : Ctx → Nat → Option Entry
  | [], _ => none
  | e :: _, 0 => some (e.shift 1)
  | _ :: Γ, i + 1 => (Ctx.varEntry Γ i).map (Entry.shift 1)

/-- The context with every label unavailable (`Γ; ∅`). -/
def Ctx.reset (Γ : Ctx) : Ctx := Γ.map Entry.reset

/-- Extend a context by entries given outermost first, each living under the
preceding ones. -/
def Ctx.extend (Γ : Ctx) (es : List Entry) : Ctx := es.reverse ++ Γ

/-! ## Coercion types -/

/-- The components `(t₁, κ₁, ρ, κ₂, t₂)` of a coercion type
`t₁ ^κ₁~ρ#^κ₂ t₂` (only `N` and `R` roles). -/
def Tm.coParts? : Tm → Option (Tm × Tm × Role × Tm × Tm)
  | .tyConApp .eq (.cons κ₁ (.cons κ₂ (.cons t₁ (.cons t₂ .nil)))) => some (t₁, κ₁, .nom, κ₂, t₂)
  | .tyConApp .eqRep (.cons κ₁ (.cons κ₂ (.cons t₁ (.cons t₂ .nil)))) => some (t₁, κ₁, .rep, κ₂, t₂)
  | _ => none

/-- The coercion type `t₁ ^κ₁~ρ#^κ₂ t₂` for `ρ ∈ {N, R}`. -/
def Tm.coType (t₁ κ₁ : Tm) (R : Role) (κ₂ t₂ : Tm) : Tm :=
  match R with
  | .rep => eqRepTy κ₁ κ₂ t₁ t₂
  | _ => eqTy κ₁ κ₂ t₁ t₂

/-- An expression that is neither a type nor a coercion (`¬ e is_a_type`,
`¬ e is_a_coercion`). -/
def Tm.IsTermArg (e : Tm) : Prop := (∀ t, e ≠ .type t) ∧ (∀ γ, e ≠ .coercion γ)

/-- The term to substitute for a variable bound to an argument: the payload of
a `Type` or `Coercion` expression, and the expression itself otherwise. -/
def Tm.argOf : Tm → Tm
  | .type t => t
  | .coercion γ => γ
  | e => e

/-- The term to substitute for a variable of sort `s` bound to the argument
`a`: the payload of a `Type` (for a type variable) or a `Coercion` (for a
coercion variable), and the expression itself for a term variable. -/
def Tm.argFor : VarSort → Tm → Tm
  | .id, a => a
  | _, a => a.argOf

/-- The levity of a kind `TYPE l`. -/
def Tm.levityOf? : Tm → Option Tm
  | .tyConApp .type (.cons l .nil) => some l
  | _ => none

/-! ## Join points -/

/-- The context entry for a binder of sort `s` with annotation `κ`. -/
def Entry.ofBinder : VarSort → Tm → Entry
  | .ty, κ => .ty κ
  | .id, t => .id t
  | .co, φ => .co φ true

/-- `split_I σ`: the first `I` binders of the type `σ`, outermost first and
each living under the preceding ones, together with the result type living
under all of them.  The arrows are `Tm.arrow`s; a non-dependent arrow binds
an `Id` that the rest of the type does not mention. -/
def split : Nat → Tm → Option (List Entry × Tm)
  | 0, t => some ([], t)
  | n + 1, .forAllTy s κ t => (split n t).map fun (Δ, r) => (Entry.ofBinder s κ :: Δ, r)
  | n + 1, .tyConApp .fn (.cons _ (.cons _ (.cons a (.cons b .nil)))) =>
    (split n (b.shift 1)).map fun (Δ, r) => (.id a :: Δ, r)
  | _ + 1, _ => none

/-- `λ n̄. u`, binding the first `I` binders of the label type `σ`. -/
def lamsOf : Nat → Tm → Tm → Tm
  | 0, _, u => u
  | n + 1, .forAllTy s κ t, u => .lam s κ (lamsOf n t u)
  | n + 1, .tyConApp .fn (.cons _ (.cons _ (.cons a (.cons b .nil)))), u =>
    .lam .id a (lamsOf n (b.shift 1) u)
  | _ + 1, _, u => u

/-! ## Alternatives -/

/-- The context entries bound by an alternative for a data constructor whose
universals are instantiated with `ss`: its existentials, then its fields. -/
def DataConInfo.altEntries (d : DataConInfo) (ss : List Tm) : List Entry :=
  (d.exs.imap fun j κ => Entry.ty (κ.subst (upSubN j (substOfList ss)))) ++
  (d.fields.imap fun c f =>
    match f with
    | .tm _ t => Entry.id ((t.subst (upSubN d.exs.length (substOfList ss))).shift c)
    | .co φ => Entry.co ((φ.subst (upSubN d.exs.length (substOfList ss))).shift c) true)

/-- The first alternative for the data constructor `K`. -/
def Alts.findData? (K : Name) : Alts → Option (Nat × Tm)
  | .nil => none
  | .cons (.dataAlt K' n e) as => if K' = K then some (n, e) else as.findData? K
  | .cons _ as => as.findData? K

/-- The first alternative for the literal `l`. -/
def Alts.findLit? (l : Lit) : Alts → Option Tm
  | .nil => none
  | .cons (.litAlt l' e) as => if l' = l then some e else as.findLit? l
  | .cons _ as => as.findLit? l

/-- The first default alternative. -/
def Alts.findDefault? : Alts → Option Tm
  | .nil => none
  | .cons (.dflt e) _ => some e
  | .cons _ as => as.findDefault?

/-- The alternatives cover every value of the scrutinee type `s`: there is a
default alternative, or `s` is an algebraic data type with no literals, and
there is an alternative for each of its constructors.  (The specification
states this invariant but does not check it.) -/
def Exhaustive (S : Sig) (s : Tm) (alts : Alts) : Prop :=
  alts.findDefault?.isSome ∨
  ∃ N ss info, s = .tyConApp (.alg N) ss ∧ S.tycon N = some info ∧ info.flavour = .data ∧
    (∀ l, ∀ ts, S.litType l ≠ .tyConApp (.alg N) ts) ∧
    ∀ K ∈ info.dataCons, (alts.findData? K).isSome

/-! ## Role checking -/

/-- `O ⊢ t : ρ` (judgment `check_ty_roles`): the variables of `t` are used at
roles compatible with the role context `O` (index `i` has role `O[i]`) when `t`
is used at role `ρ`. -/
inductive RoleOk (S : Sig) : List Role → Tm → Role → Prop where
  | var {O : List Role} {i : Nat} {R R' : Role} :
      O[i]? = some R' → R' ≤ R → RoleOk S O (.var i) R
  | tyConAppRep {O : List Role} {T : TyCon} {ts : Tms} :
      (∀ i t, ts.get? i = some t → S.roleAt .rep T i ≠ .ph → RoleOk S O t (S.roleAt .rep T i)) →
      RoleOk S O (.tyConApp T ts) .rep
  | tyConAppNom {O : List Role} {T : TyCon} {ts : Tms} :
      (∀ i t, ts.get? i = some t → RoleOk S O t .nom) →
      RoleOk S O (.tyConApp T ts) .nom
  | appTy {O : List Role} {t₁ t₂ : Tm} {R : Role} :
      RoleOk S O t₁ R → RoleOk S O t₂ .nom → RoleOk S O (.appTy t₁ t₂) R
  | funTy {O : List Role} {t₁ t₂ : Tm} {R : Role} :
      RoleOk S O t₁ R → RoleOk S O t₂ R → RoleOk S O (.funTy t₁ t₂) R
  | forAllTy {O : List Role} {s : VarSort} {κ t : Tm} {R : Role} :
      RoleOk S (.nom :: O) t R → RoleOk S O (.forAllTy s κ t) R
  | lit {O : List Role} {l : Lit} {R : Role} : RoleOk S O (.lit l) R
  | castTy {O : List Role} {t γ : Tm} {R : Role} :
      RoleOk S O t R → RoleOk S O (.castTy t γ) R
  | coTy {O : List Role} {γ : Tm} : RoleOk S O (.coTy γ) .ph

/-- `O ⊢ t : ρ`, for types that can be lifted (`DependentCore.FC.lift`): built from
variables, applications, type constructor applications and literals, used at
roles compatible with `O`, and with closed arguments at phantom positions. -/
inductive LiftOk (S : Sig) : List Role → Tm → Role → Prop where
  | var {O : List Role} {i : Nat} {R R' : Role} :
      O[i]? = some R' → R' ≤ R → R' ≠ .ph → LiftOk S O (.var i) R
  | appTy {O : List Role} {t₁ t₂ : Tm} {R : Role} :
      LiftOk S O t₁ R → LiftOk S O t₂ .nom → LiftOk S O (.appTy t₁ t₂) R
  | tyConApp {O : List Role} {T : TyCon} {ts : Tms} {R : Role} :
      R ≠ .ph →
      (∀ i t, ts.get? i = some t → S.roleAt R T i = .ph → ∀ σ : Nat → Tm, t.subst σ = t) →
      (∀ i t, ts.get? i = some t → S.roleAt R T i ≠ .ph → LiftOk S O t (S.roleAt R T i)) →
      LiftOk S O (.tyConApp T ts) R
  | lit {O : List Role} {l : Lit} {R : Role} : LiftOk S O (.lit l) R

/-! ## Rigid spines -/

/-- Applications whose head is a type constructor application, with no casts
in the spine.  The projections `left` and `right` of the repaired rules apply
only to applications with a rigid spine. -/
inductive RigidSpine : Tm → Prop where
  | tyConApp (T : TyCon) (ts : Tms) : RigidSpine (.tyConApp T ts)
  | appTy {f : Tm} (t : Tm) : RigidSpine f → RigidSpine (.appTy f t)

end DependentCore.FC
