import DependentCore.FC.Spec

/-!
# GHC Core: subject reduction fails for the specification

Rule `S_Push` of `OpSem.ott` projects the argument and result coercions of a
cast between function types with `nth Rep 2` and `nth Rep 3`.  Function types
are `FunTy`s, which `Co_NthCoTyCon` does not decompose (it requires
applications of type constructors), so the reduct of a well-typed `S_Push`
redex is ill-typed (`not_subject_reduction`).  In every signature, with
`a : *` and `y : a`:

    ((λx:a. x) ▷ sub ⟨a → a⟩) y   ⟶   (λx:a. x ▷ nth Rep 3 (sub ⟨a → a⟩)) (y ▷ sym (nth Rep 2 (sub ⟨a → a⟩)))

The repaired rules write function types as applications of `(->)`
(`DependentCore.FC.Typing`), for which the projections are well-typed.
-/

namespace DependentCore.FC.Spec

open DependentCore.FC

/-- The context `a : *, y : a` (most recent first). -/
def ceCtx : Ctx := [.id (.var 0), .ty Tm.star]

/-- `a → a`, in `ceCtx`. -/
def ceFun : Tm := .funTy (.var 1) (.var 1)

/-- The coercion `sub ⟨a → a⟩`. -/
def ceCo : Tm := .sub (.refl ceFun)

/-- The redex `((λx:a. x) ▷ sub ⟨a → a⟩) y`. -/
def ceRedex : Tm := .app (.cast (.lam .id (.var 1) (.var 0)) ceCo) (.var 0)

/-- The reduct of `ceRedex` by `S_Push`. -/
def ceReduct : Tm :=
  .app (.lam .id (.var 1) (.cast (.var 0) ((Tm.nth .rep 3 ceCo).shift 1)))
    (.cast (.var 0) (.sym (.nth .rep 2 ceCo)))

theorem star_not_coercionType : ¬ IsCoercionType Tm.star := by
  rintro ⟨a, b, c, d, h | h⟩ <;> cases h

theorem var_not_coercionType (i : Nat) : ¬ IsCoercionType (.var i) := by
  rintro ⟨a, b, c, d, h | h⟩ <;> cases h

theorem Tm.star_shift (n : Nat) : Tm.star.shift n = Tm.star := rfl

theorem ce_a_kind (S : Sig) : TyK S ceCtx (.var 1) Tm.star := .tyVarTy rfl

theorem ce_fun_kind (S : Sig) : TyK S ceCtx ceFun Tm.star :=
  .funTy (ce_a_kind S) (ce_a_kind S) (.kind (.inl rfl) (s := Tm.lifted) rfl)

/-- The redex is well-typed, at type `a`. -/
theorem ceRedex_typed (S : Sig) : HasType S ceCtx ceRedex (.var 1) := by
  have hlam : HasType S ceCtx (.lam .id (.var 1) (.var 0)) ceFun :=
    .lamId star_not_coercionType (ce_a_kind S) (.var rfl (var_not_coercionType _))
  have hco : CoTy S ceCtx ceCo ceFun Tm.star .rep Tm.star ceFun := .subCo (.refl (ce_fun_kind S))
  exact .appExpr (fun ⟨_, h⟩ => by cases h) (.cast hlam hco (.inl rfl))
    (.var rfl (var_not_coercionType _))

/-- The redex reduces to `ceReduct` by `S_Push`. -/
theorem ceRedex_step (S : Sig) : Step S ceRedex ceReduct :=
  .push (fun ⟨_, h⟩ => by cases h) (fun _ h => by cases h)

/-- `nth Rep 2 (sub ⟨a → a⟩)` has no type: the projected coercion relates
function types, not type constructor applications. -/
theorem nth_ceCo_untyped (S : Sig) {Γ : Ctx} {t₁ k₁ k₂ t₂ : Tm} {R : Role} :
    ¬ CoTy S Γ (.nth .rep 2 ceCo) t₁ k₁ R k₂ t₂ := by
  intro h
  cases h with
  | nthCoTyCon hg =>
    cases hg with
    | subCo hg => cases hg

/-- The reduct has no type, in any context. -/
theorem ceReduct_untyped (S : Sig) (Γ : Ctx) (t : Tm) : ¬ HasType S Γ ceReduct t := by
  intro h
  cases h with
  | appExpr _ _ h₂ =>
    cases h₂ with
    | cast _ hg _ =>
      cases hg with
      | symCo hg => exact nth_ceCo_untyped S hg

/-- Subject reduction fails for the rules of the specification, in every
signature. -/
theorem not_subject_reduction (S : Sig) :
    ∃ Γ e e' t, HasType S Γ e t ∧ Step S e e' ∧ ∀ t', ¬ HasType S Γ e' t' :=
  ⟨ceCtx, ceRedex, ceReduct, _, ceRedex_typed S, ceRedex_step S, ceReduct_untyped S ceCtx⟩

end DependentCore.FC.Spec
