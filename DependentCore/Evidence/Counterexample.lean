import DependentCore.Evidence.Examples
import DependentCore.Evidence.Thesis

/-!
# Subject reduction fails for the rules as stated in the thesis

These are the rules of `DependentCore.Evidence.Thesis`.  A type-level case
expression whose branch binds a runtime (`dyn`) field, and
uses it inside a telescoped coercion (where runtime pairs are checked at phase
`dyn`), is well-typed at phase `∀`.  But reduction substitutes the scrutinee's
argument for the field, and that argument was only checked at phase
`dyn ⊘ ∀ = ∀`, so the reduct is ill-typed.

In the context `∀ a : Nat`:

    case Suc a of { Suc (dyn x : Nat) → Zero ▷ resp ((x, x)) (dyn y : Nat) Nat }  :∀ Nat
      ⟶  Zero ▷ resp ((a, a)) (dyn y : Nat) Nat

and the reduct is not typable since `a` is not accessible at phase `dyn`.
-/

namespace DependentCore.Evidence.Counterexample


open NatExample (Nat' zero suc S S₀ S₁)

theorem S₀_ok : Thesis.WfSig S₀ :=
  .tycon .empty (by simp [Sig.Fresh]) trivial (.empty .empty)

theorem nat_kind {S' : Sig} {Γ : Tele} (h : .tycon "Nat" .nil ["Zero", "Suc"] ∈ S') (hΓ : Thesis.WfCtx S' Γ) :
    Thesis.HasType S' Γ .all Nat' .star :=
  .tycon hΓ h

theorem S₁_ok : Thesis.WfSig S₁ :=
  .con S₀_ok (by simp [Sig.Fresh, SigEnt.decl, S₀]) (by simp) trivial
    (nat_kind (by simp [S₀]) (.empty S₀_ok))

theorem S_ok : Thesis.WfSig S :=
  .con S₁_ok (by simp [Sig.Fresh, SigEnt.decl, S₁, S₀]) (by simp) trivial
    (nat_kind (by simp [S₁, S₀])
      (.ty (nat_kind (by simp [S₁, S₀]) (.empty S₁_ok)) (by simp) (by simp)))

theorem nil_ok : Thesis.WfCtx S .nil := .empty S_ok

/-- The context `∀ a : Nat`. -/
def Γ : Tele := .snoc .nil .all Nat'

/-- `Zero ▷ resp ((v, v)) (dyn y : Nat) Nat` where `v` is variable `0`. -/
def body : Tm := .cast zero (.resp (.snocNon .nil (.var 0) (.var 0)) (.snoc .nil .dyn Nat') Nat')

/-- `case Suc a of { Suc (dyn x : Nat) → body }` -/
def t : Tm := .case .case (.app suc .dyn (.var 0)) (.cons (.mk "Suc" (.snoc .nil .dyn Nat') body) .nil)

theorem Γ_ok : Thesis.WfCtx S Γ := .ty (nat_kind (by simp [S, S₁, S₀]) nil_ok) (by simp) (by simp)

theorem t_ty : Thesis.HasType S Γ .all t Nat' := by
  have hNat : ∀ {Γ'}, Thesis.WfCtx S Γ' → Thesis.HasType S Γ' .all Nat' .star :=
    nat_kind (by simp [S, S₁, S₀])
  have hΓx : Thesis.WfCtx S (.snoc Γ .dyn Nat') := .ty (hNat Γ_ok) (by simp) (by simp)
  have hZero : Thesis.HasType S (.snoc Γ .dyn Nat') .all zero Nat' :=
    .con (p := .pi) (D := "Nat") (params := .nil) (fields := .nil) hΓx (by simp [S, S₁]) .pi_all
  have hSuc : Thesis.HasType S Γ .all suc (.quant .dyn Nat' Nat') :=
    .con (p := .pi) (D := "Nat") (params := .nil) (fields := .snoc .nil .dyn Nat') Γ_ok
      (by simp [S]) .pi_all
  have hγ : Thesis.HasType S (.snoc Γ .dyn Nat') .prf
      (.resp (.snocNon .nil (.var 0) (.var 0)) (.snoc .nil .dyn Nat') Nat')
      (Tm.eqTy .star .star Nat' Nat') :=
    .resp (.dyn (.nil hΓx) (.var hΓx .here (.refl _)) (.var hΓx .here (.refl _)))
      (hNat (.ty (hNat hΓx) (by simp) (by simp)))
  refine .case (.app hSuc (.var Γ_ok .here (.refl _))) (by simp) (by simp) ?_
  intro a ha
  simp only [Alts.toList, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  exact .alt (p := .pi) (params := .nil) (fields := .snoc .nil .dyn Nat') (υs := .nil)
    (by simp [S]) rfl (.cast hZero hγ (by simp)) (hNat Γ_ok) .pi_all

theorem t_step : Thesis.Step S t body :=
  .case (K := "Suc") (Δ := .snoc .nil .dyn Nat') (b := body) (tys := []) (args := [(.dyn, .var 0)])
    (.head _) rfl

theorem resp_inv {S : Sig} {Γ : Tele} {q : Phase} {ω : Telco} {Δ : Tele} {τ φ : Tm}
    (h : Thesis.HasType S Γ q (.resp ω Δ τ) φ) : Thesis.TelcoTy S Γ ω Δ := by
  generalize ht : Tm.resp ω Δ τ = t at h
  cases h <;> cases ht
  assumption

/-- The reduct has no type at all, at any phase. -/
theorem body_untyped (q : Phase) (κ : Tm) : ¬ Thesis.HasType S Γ q body κ := by
  intro h
  cases h with
  | cast _ hγ _ =>
    cases resp_inv hγ with
    | dyn _ he _ =>
      cases he with
      | var _ hl hp =>
        cases hl
        cases hp
  | cast_prf _ hγ _ =>
    cases resp_inv hγ with
    | dyn _ he _ =>
      cases he with
      | var _ hl hp =>
        cases hl
        cases hp

/-- Subject reduction, as stated in the thesis, does not hold. -/
theorem not_subject_reduction :
    ¬ ∀ (S : Sig) (Γ : Tele) (q : Phase) (t t' κ : Tm),
        Thesis.WfSig S → Thesis.HasType S Γ q t κ → Thesis.Step S t t' → Thesis.HasType S Γ q t' κ :=
  fun sr => body_untyped .all Nat' (sr S Γ .all t body Nat' S_ok t_ty t_step)

end DependentCore.Evidence.Counterexample
