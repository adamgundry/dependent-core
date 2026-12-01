import DependentCore.FC.Meta.Closed

/-!
# GHC Core: well-formed signatures

The conditions on signatures assumed by the metatheory.  The specification
checks some of these (`|-axiom C ok`, `validRoles T`) and leaves the others to
the implementation of type and data constructors.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

/-! ## Closedness of compound terms -/

namespace Tm.ClosedUnder

theorem forAllTy {n : Nat} {s : VarSort} {κ t : Tm} (h₁ : κ.ClosedUnder n)
    (h₂ : t.ClosedUnder (n + 1)) : (Tm.forAllTy s κ t).ClosedUnder n := fun σ => by
  simp only [Tm.subst]; rw [h₁ σ]; exact congrArg _ (h₂ σ)

theorem arrow {n : Nat} {l₁ l₂ t₁ t₂ : Tm} (h₁ : l₁.ClosedUnder n) (h₂ : l₂.ClosedUnder n)
    (h₃ : t₁.ClosedUnder n) (h₄ : t₂.ClosedUnder n) : (Tm.arrow l₁ l₂ t₁ t₂).ClosedUnder n :=
  fun σ => by simp only [Tm.arrow_subst, h₁ σ, h₂ σ, h₃ σ, h₄ σ]

theorem shift {n c : Nat} {t : Tm} (h : t.ClosedUnder n) : (t.shift c).ClosedUnder (n + c) :=
  fun σ => by rw [Tm.shift_subst_shift, h σ]

theorem var {n i : Nat} (h : i < n) : (Tm.var i).ClosedUnder n := fun σ => upSubN_lt σ h

theorem lifted (n : Nat) : Tm.lifted.ClosedUnder n := fun _ => rfl

theorem tyConApp_ofList {n : Nat} {T : TyCon} {ts : List Tm} (h : ∀ t ∈ ts, t.ClosedUnder n) :
    (Tm.tyConApp T (Tms.ofList ts)).ClosedUnder n := fun σ => by
  simp only [Tm.subst]
  congr 1
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [Tms.ofList, Tms.subst]
    rw [h t (by simp) σ, ih fun t ht => h t (by simp [ht])]

theorem forAllTys {n : Nat} {body : Tm} : ∀ {κs : List Tm},
    (∀ a (κ : Tm), κs[a]? = some κ → κ.ClosedUnder (n + a)) → body.ClosedUnder (n + κs.length) →
    (Tm.forAllTys κs body).ClosedUnder n
  | [], _, hb => by simpa [Tm.forAllTys] using hb
  | κ :: κs, hκ, hb => by
    simp only [Tm.forAllTys]
    refine forAllTy (by simpa using hκ 0 κ rfl) (forAllTys (fun a κ' h => ?_) ?_)
    · have := hκ (a + 1) κ' (by simpa using h)
      rwa [show n + 1 + a = n + (a + 1) by omega]
    · simpa [Nat.add_assoc, Nat.add_comm 1] using hb

end Tm.ClosedUnder

/-! ## Signature data -/

/-- The free variables of a field are among the universals and existentials. -/
def Field.ClosedUnder (n : Nat) : Field → Prop
  | .tm l t => l.ClosedUnder n ∧ t.ClosedUnder n
  | .co φ => φ.ClosedUnder n

/-- The types of a data constructor mention only the binders in their scope. -/
structure DataConInfo.Closed (d : DataConInfo) : Prop where
  univs : ∀ a (κ : Tm), d.univs[a]? = some κ → κ.ClosedUnder a
  exs : ∀ j (κ : Tm), d.exs[j]? = some κ → κ.ClosedUnder (d.univs.length + j)
  fields : ∀ f ∈ d.fields, f.ClosedUnder (d.univs.length + d.exs.length)
  resLev : d.resLev.ClosedUnder d.univs.length

/-- The types of an axiom branch mention only its binders. -/
structure AxBranch.Closed (b : AxBranch) : Prop where
  binders : ∀ j R (κ : Tm), b.binders[j]? = some (R, κ) → κ.ClosedUnder j
  lhs : ∀ t ∈ b.lhs, t.ClosedUnder b.binders.length
  rhs : b.rhs.ClosedUnder b.binders.length

/-- The context binding the first `j` existentials of a data constructor, after
its universals. -/
def DataConInfo.exCtx (d : DataConInfo) (j : Nat) : Ctx :=
  ((d.univs ++ d.exs.take j).map Entry.ty).reverse

/-- The roles of the universals and the first `j` existentials of a data
constructor, most recent first. -/
def DataConInfo.roles (S : Sig) (d : DataConInfo) (j : Nat) : List Role :=
  List.replicate j .nom ++ univRoles S d

/-- A well-formed field: its type is well-kinded under the universals and
existentials, and can be lifted (at role `R` for a term field, and at role `N`
for the types related by a coercion field). -/
def FieldWf (S : Sig) (d : DataConInfo) : Field → Prop
  | .tm l t => TyK S (d.exCtx d.exs.length) t (Tm.typeOf l) ∧
      LiftOk S (DataConInfo.roles S d d.exs.length) t .rep
  | .co φ => ∃ κa κb a b, φ = Tm.eqTy κa κb a b ∧ TyK S (d.exCtx d.exs.length) φ Tm.star ∧
      LiftOk S (DataConInfo.roles S d d.exs.length) a .nom ∧
      LiftOk S (DataConInfo.roles S d d.exs.length) b .nom

/-- A well-formed data constructor: its universals are the parameters of its
type constructor, and its existential kinds and fields are well-kinded and can
be lifted. -/
structure DataConInfo.Ok (S : Sig) (d : DataConInfo) : Prop where
  univs : ∀ a κ, d.univs[a]? = some κ →
    TyK S ((d.univs.take a).map Entry.ty).reverse κ Tm.star
  result : TyK S (d.exCtx 0)
    (.tyConApp (.alg d.tycon) (Tms.ofList (Tm.boundVars d.univs.length 0))) (Tm.typeOf d.resLev)
  exs : ∀ j κ, d.exs[j]? = some κ → TyK S (d.exCtx j) κ Tm.star
  exs_lift : ∀ j κ, d.exs[j]? = some κ → LiftOk S (DataConInfo.roles S d j) κ .nom
  fields : ∀ f ∈ d.fields, FieldWf S d f

/-- The roles at the positions of the `∀`-bound arguments of a type constructor
of kind `K` are nominal, and so are those past the binders of `K` (where the
kind may become a `∀` once instantiated): `f i` is the role at position `i`,
and `n` bounds the number of binders inspected. -/
def DepRolesNom (f : Nat → Role) : Nat → Nat → Tm → Prop
  | 0, _, _ => True
  | n + 1, i, .forAllTy .ty _ K => f i = .nom ∧ DepRolesNom f n (i + 1) K
  | n + 1, i, .tyConApp .fn (.cons _ (.cons _ (.cons _ (.cons K .nil)))) => DepRolesNom f n (i + 1) K
  | _ + 1, i, _ => ∀ j, i ≤ j → f j = .nom

/-- Well-formed signatures.  The fields are the conditions used by the
metatheory: closedness and kinding of the declared types, and properties of the
abstract functions of the specification. -/
structure WfSig (S : Sig) : Prop where
  tycon_closed : ∀ N i, S.tycon N = some i → i.kind.Closed
  datacon_closed : ∀ K d, S.datacon K = some d → DataConInfo.Closed d
  axiom_closed : ∀ C ax, S.coAxiom C = some ax → ∀ b ∈ ax.branches, AxBranch.Closed b
  litType_closed : ∀ l, (S.litType l).Closed
  litKind_closed : ∀ l, (S.litKind l).Closed
  /-- `apart` is preserved by substitution into the target types. -/
  apart_subst : ∀ ss ts (σ : Nat → Tm), S.apart ss ts → S.apart (ss.map (·.subst σ)) ts
  /-- `coaxrProves` commutes with substitution. -/
  coaxrProves_subst : ∀ M ts prs t₁ t₂ (σ : Nat → Tm), S.coaxrProves M ts prs = some (t₁, t₂) →
    S.coaxrProves M (ts.map (·.subst σ)) (prs.map fun p => (p.1.subst σ, p.2.subst σ)) =
      some (t₁.subst σ, t₂.subst σ)
  /-- `Levity` is a type, with constructors `Lifted` and `Unlifted`. -/
  levity_kind : TyK S [] Tm.levity Tm.star
  lifted_kind : TyK S [] Tm.lifted Tm.levity
  unlifted_kind : TyK S [] Tm.unlifted Tm.levity
  tycon_kind : ∀ N i, S.tycon N = some i → TyK S [] i.kind Tm.star
  datacon_kind : ∀ K, (S.datacon K).isSome → ∃ l, TyK S [] (S.dataConRepType K) (Tm.typeOf l)
  litType_kind : ∀ l, ∃ lv, TyK S [] (S.litType l) (Tm.typeOf lv)
  litKind_kind : ∀ l, TyK S [] (S.litKind l) Tm.star
  datacon_ok : ∀ K d, S.datacon K = some d → DataConInfo.Ok S d
  /-- Each data constructor is listed among the constructors of its type
  constructor, which is a data type. -/
  datacon_tycon : ∀ K d, S.datacon K = some d →
    ∃ info, S.tycon d.tycon = some info ∧ K ∈ info.dataCons
  /-- Literals have algebraic types (such as `Int#`), never function types. -/
  litType_alg : ∀ l, ∃ N ts, S.litType l = .tyConApp (.alg N) ts
  /-- The arguments of a type constructor that its kind depends on, and those
  past the binders of its kind, have the nominal role (true of the built-in
  type constructors). -/
  tycon_roles : ∀ T, S.ValidTyCon T → ∀ n, DepRolesNom (S.roleAt .rep T) n 0 (S.tyConKind T)

/-! ## Closedness of the derived signature data -/

theorem fieldsLev_closed {n : Nat} {l : Tm} (hl : l.ClosedUnder n) :
    ∀ fs : List Field, (fieldsLev fs l).ClosedUnder n
  | [] => hl
  | .tm _ _ :: _ => Tm.ClosedUnder.lifted n
  | .co _ :: fs => fieldsLev_closed hl fs

theorem fieldsTy_closed {N : Nat} {l r : Tm} (hl : l.ClosedUnder N) (hr : r.ClosedUnder N) :
    ∀ (fs : List Field) (c : Nat), (∀ f ∈ fs, f.ClosedUnder N) →
      (fieldsTy fs c l r).ClosedUnder (N + c)
  | [], c, _ => hr.shift
  | .tm lf t :: fs, c, hf => by
    have ⟨h₁, h₂⟩ : lf.ClosedUnder N ∧ t.ClosedUnder N := hf (.tm lf t) (by simp)
    exact Tm.ClosedUnder.arrow h₁.shift (fieldsLev_closed hl fs).shift h₂.shift
      (fieldsTy_closed hl hr fs c fun f hf' => hf f (by simp [hf']))
  | .co φ :: fs, c, hf => by
    have h₁ : φ.ClosedUnder N := hf (.co φ) (by simp)
    exact Tm.ClosedUnder.forAllTy h₁.shift
      (fieldsTy_closed hl hr fs (c + 1) fun f hf' => hf f (by simp [hf']))

theorem Tm.boundVars_closed (n k : Nat) : ∀ t ∈ Tm.boundVars n k, t.ClosedUnder (n + k) := by
  intro t ht
  simp only [Tm.boundVars, List.mem_map, List.mem_reverse, List.mem_range] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  exact Tm.ClosedUnder.var (by omega)

theorem DataConInfo.Closed.result {d : DataConInfo} :
    d.result.ClosedUnder (d.univs.length + d.exs.length) :=
  Tm.ClosedUnder.tyConApp_ofList (Tm.boundVars_closed _ _)

theorem DataConInfo.Closed.repType {d : DataConInfo} (hd : d.Closed) :
    (Tm.forAllTys d.univs <| Tm.forAllTys d.exs <|
      fieldsTy d.fields 0 (d.resLev.shift d.exs.length) d.result).Closed := by
  refine Tm.ClosedUnder.forAllTys (n := 0) (fun a κ h => by simpa using hd.univs a κ h) ?_
  refine Tm.ClosedUnder.forAllTys (fun j κ h => by simpa using hd.exs j κ h) ?_
  simpa using fieldsTy_closed (N := d.univs.length + d.exs.length)
    (by simpa using hd.resLev.shift (c := d.exs.length)) DataConInfo.Closed.result
    d.fields 0 hd.fields

theorem WfSig.dataConRepType_closed {S : Sig} (hS : WfSig S) {K : Name} (h : (S.datacon K).isSome) :
    (S.dataConRepType K).Closed := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h
  simp only [Sig.dataConRepType, hd]
  exact (hS.datacon_closed K d hd).repType

theorem WfSig.tyConKind_closed {S : Sig} (hS : WfSig S) {T : TyCon} (h : S.ValidTyCon T) :
    (S.tyConKind T).Closed := by
  cases T with
  | fn | eq | eqRep | type | coKind => intro σ; rfl
  | alg N =>
    simp only [Sig.ValidTyCon] at h
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h
    simp only [Sig.tyConKind, hi, Option.elim]
    exact hS.tycon_closed N i hi
  | promoted K => exact hS.dataConRepType_closed h

end DependentCore.FC
