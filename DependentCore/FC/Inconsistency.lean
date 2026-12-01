import DependentCore.FC.Spec
import DependentCore.FC.Meta.Consistency

/-!
# GHC Core: the specification is inconsistent

Without axioms and without unsafe coercions, the rules of the specification
derive a closed nominal coercion between `Int` and `Bool` (`inconsistent`).
Take a type constructor `Any :: ∀ (k : *). k` (as in GHC).  `Co_TyConAppCo` at
the phantom role relates `Any Int : Int` to `Any Bool : Bool` given only a
phantom coercion between `Int` and `Bool` (whose kinds agree), and `Co_KindCo`
extracts a nominal coercion between their kinds:

    kind (Any_P (PhantomProv⟨Int, Bool⟩_P^⟨*⟩)) : Int ~N Bool

The repaired rules (`DependentCore.FC.Typing`) do not allow `TyConAppCo` at the
phantom role (`repaired_rejects`), and are consistent for valid signatures
without axioms (`DependentCore.FC.consistent`).
-/

namespace DependentCore.FC.Spec

open DependentCore.FC

def intName : Name := "Int"
def boolName : Name := "Bool"
def anyName : Name := "Any"

/-- `Int`, `Bool : *`, `Any : ∀ (k : *). k`, and `Levity` with its constructors;
no axioms, no axiom rules, no unsafe coercions. -/
def incSig : Sig where
  tycon N :=
    if N = intName ∨ N = boolName then
      some { kind := Tm.star, roles := [], arity := 0, dataCons := [], flavour := .data,
             unlifted := false }
    else if N = anyName then
      some { kind := .forAllTy .ty Tm.star (.var 0), roles := [.nom], arity := 1, dataCons := [],
             flavour := .data, unlifted := false }
    else if N = levityName then
      some { kind := Tm.star, roles := [], arity := 0, dataCons := [liftedName, unliftedName],
             flavour := .data, unlifted := false }
    else none
  datacon K :=
    if K = liftedName ∨ K = unliftedName then
      some { tycon := levityName, univs := [], exs := [], fields := [], resLev := Tm.lifted }
    else none
  coAxiom _ := none
  axRule _ := none
  litType _ := .tyConApp (.alg intName) .nil
  litKind _ := Tm.star
  coaxrProves _ _ _ := none
  apart _ _ := False
  unify _ _ := none
  compatibleUnBoxedTys _ _ := False
  unsafeCoerceOk := False

def intTy : Tm := .tyConApp (.alg intName) .nil
def boolTy : Tm := .tyConApp (.alg boolName) .nil

theorem lifted_kind : TyK incSig [] Tm.lifted Tm.levity :=
  .tyConApp (.inl (by simp [Sig.isUnLiftedTyCon])) .nil (by
    show AppK [] (incSig.dataConRepType liftedName) Tm.levity
    rw [show incSig.dataConRepType liftedName = Tm.levity from rfl]
    exact .empty)

theorem star_kind : TyK incSig [] Tm.star Tm.star :=
  .tyConApp (.inl (by simp [Sig.isUnLiftedTyCon])) (.cons lifted_kind .nil) (.funTy .empty)

theorem int_kind : TyK incSig [] intTy Tm.star :=
  .tyConApp (.inl (by simp [Sig.isUnLiftedTyCon, incSig, intName])) .nil (by
    rw [show tyConKind incSig (.alg intName) = Tm.star from rfl]; exact .empty)

theorem bool_kind : TyK incSig [] boolTy Tm.star :=
  .tyConApp (.inl (by simp [Sig.isUnLiftedTyCon, incSig, boolName, intName])) .nil (by
    rw [show tyConKind incSig (.alg boolName) = Tm.star from rfl]; exact .empty)

theorem any_kind (t : Tm) : AppK [(t, Tm.star)] (tyConKind incSig (.alg anyName)) t := by
  rw [show tyConKind incSig (.alg anyName) = .forAllTy .ty Tm.star (.var 0) from rfl]
  exact .forAllTy .empty

/-- A phantom coercion between `Int` and `Bool`. -/
def phantomIntBool : Tm := .univCo .phantom .ph intTy boolTy (.refl Tm.star)

/-- The coercion `kind (Any_P phantomIntBool) : Int ~N Bool`. -/
def badCo : Tm := .kind (.tyConAppCo .ph (.alg anyName) (.cons phantomIntBool .nil))

/-- The rules of the specification derive a closed nominal coercion between
`Int` and `Bool`, in a signature without axioms or unsafe coercions. -/
theorem inconsistent : CoTy incSig [] badCo intTy Tm.star .nom Tm.star boolTy := by
  have hph : CoTy incSig [] phantomIntBool intTy Tm.star .ph Tm.star boolTy :=
    .univCoPhantom (.refl star_kind) int_kind bool_kind
  exact .kindCo (.tyConAppCo (by intro h; cases h) (.cons hph .nil) (any_kind _) (any_kind _))

/-- `Int` and `Bool` have different heads. -/
theorem intTy_boolTy_heads : intTy.rhead? ≠ boolTy.rhead? := by
  simp [intTy, boolTy, Tm.rhead?, intName, boolName]

/-- The signature has no axioms, axiom rules or unsafe coercions. -/
theorem incSig_noAxioms : NoAxioms incSig := ⟨fun _ => rfl, fun _ => rfl, id⟩

/-- The repaired rules reject `TyConAppCo` at the phantom role. -/
theorem repaired_rejects {S : Sig} {Γ : Ctx} {m : Mode} {T : TyCon} {γs : Tms}
    {t₁ κ₁ κ₂ t₂ : Tm} {R : Role} : ¬ DependentCore.FC.CoTy S Γ m (.tyConAppCo .ph T γs) t₁ κ₁ R κ₂ t₂ := by
  intro h
  cases h with
  | tyConAppCo hR => exact hR rfl

end DependentCore.FC.Spec
