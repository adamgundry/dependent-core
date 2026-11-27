import DependentCore.Evidence.Subst

/-!
# Renaming and substitution lemmas

The usual σ-calculus equations for parallel renaming and substitution on the
mutually defined syntax (most of the case analysis is generated mechanically).
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.Evidence

/-! ### Lifting -/

theorem upRen_comp (ρ ρ' : Nat → Nat) : upRen ρ' ∘ upRen ρ = upRen (ρ' ∘ ρ) := by
  funext i; cases i <;> rfl

theorem upRenN_comp (n : Nat) (ρ ρ' : Nat → Nat) :
    upRenN n ρ' ∘ upRenN n ρ = upRenN n (ρ' ∘ ρ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upRenN]; rw [upRen_comp, ih]

theorem upSub_upRen (ρ : Nat → Nat) (σ : Nat → Tm) : upSub σ ∘ upRen ρ = upSub (σ ∘ ρ) := by
  funext i; cases i <;> rfl

theorem upSubN_upRenN (n : Nat) (ρ : Nat → Nat) (σ : Nat → Tm) :
    upSubN n σ ∘ upRenN n ρ = upSubN n (σ ∘ ρ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upRenN, upSubN]; rw [upSub_upRen, ih]

theorem upSub_var : upSub Tm.var = Tm.var := by
  funext i; cases i <;> rfl

theorem upSubN_var (n : Nat) : upSubN n Tm.var = Tm.var := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upSubN, ih, upSub_var]

theorem upSub_varRen (ρ : Nat → Nat) : upSub (Tm.var ∘ ρ) = Tm.var ∘ upRen ρ := by
  funext i; cases i <;> rfl

theorem upSubN_varRen (n : Nat) (ρ : Nat → Nat) : upSubN n (Tm.var ∘ ρ) = Tm.var ∘ upRenN n ρ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upSubN, upRenN, ih, upSub_varRen]

@[simp] theorem Tele.length_ren (ρ : Nat → Nat) : ∀ Δ : Tele, (Δ.ren ρ).length = Δ.length
  | .nil => rfl
  | .snoc Δ _ _ => by simp only [Tele.ren, Tele.length, Tele.length_ren ρ Δ]

@[simp] theorem Tele.length_subst (σ : Nat → Tm) : ∀ Δ : Tele, (Δ.subst σ).length = Δ.length
  | .nil => rfl
  | .snoc Δ _ _ => by simp only [Tele.subst, Tele.length, Tele.length_subst σ Δ]


/-! ### Renaming after renaming -/

mutual
theorem Tm.ren_ren : ∀ (x : Tm) (ρ ρ' : Nat → Nat), (x.ren ρ).ren ρ' = x.ren (ρ' ∘ ρ)
  | .var _, _, _ => rfl
  | .app x0 _ x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x2]
  | .quant _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x1, Tm.ren_ren x2]
  | .rigid _, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp]
  | .fn _ x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Vec.ren_ren x1]
  | .cast x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1]
  | .lam _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x1, Tm.ren_ren x2]
  | .case _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x1, Alts.ren_ren x2]
  | .ax _, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp]
  | .resp x0 x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Telco.ren_ren x0, Tele.ren_ren x1, Tm.ren_ren x2]
  | .left x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x0]
  | .right x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x0]
  | .congApp _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x1, Tm.ren_ren x2]
  | .congAppPrf x0 x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1, Tm.ren_ren x2]
  | .congQuant _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x1, Tm.ren_ren x2]
  | .congCase _ x1 x2 x3 x4, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x1, Alts.ren_ren x2, Alts.ren_ren x3, Vec.ren_ren x4]
  | .inst x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1]
  | .instPrf x0 x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1, Tm.ren_ren x2]
  | .coh x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1]
  | .kind x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x0]
  | .step x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tm.ren_ren x0]
theorem Vec.ren_ren : ∀ (x : Vec) (ρ ρ' : Nat → Nat), (x.ren ρ).ren ρ' = x.ren (ρ' ∘ ρ)
  | .nil, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp]
  | .snoc x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Vec.ren_ren x0, Tm.ren_ren x1]
theorem Tele.ren_ren : ∀ (x : Tele) (ρ ρ' : Nat → Nat), (x.ren ρ).ren ρ' = x.ren (ρ' ∘ ρ)
  | .nil, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp]
  | .snoc x0 _ x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tele.ren_ren x0, Tm.ren_ren x2]
theorem Telco.ren_ren : ∀ (x : Telco) (ρ ρ' : Nat → Nat), (x.ren ρ).ren ρ' = x.ren (ρ' ∘ ρ)
  | .nil, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp]
  | .snocTy x0 x1 x2 x3, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Telco.ren_ren x0, Tm.ren_ren x1, Tm.ren_ren x2, Tm.ren_ren x3]
  | .snocNon x0 x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Telco.ren_ren x0, Tm.ren_ren x1, Tm.ren_ren x2]
  | .snocDyn x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Telco.ren_ren x0]
theorem Alt.ren_ren : ∀ (x : Alt) (ρ ρ' : Nat → Nat), (x.ren ρ).ren ρ' = x.ren (ρ' ∘ ρ)
  | .mk _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Tele.ren_ren x1, Tm.ren_ren x2]
theorem Alts.ren_ren : ∀ (x : Alts) (ρ ρ' : Nat → Nat), (x.ren ρ).ren ρ' = x.ren (ρ' ∘ ρ)
  | .nil, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp]
  | .cons x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tele.length_ren, upRen_comp, upRenN_comp, Alt.ren_ren x0, Alts.ren_ren x1]
end


/-! ### Substitution after renaming -/

mutual
theorem Tm.subst_ren : ∀ (x : Tm) (ρ : Nat → Nat) (σ : Nat → Tm), (x.ren ρ).subst σ = x.subst (σ ∘ ρ)
  | .var _, _, _ => rfl
  | .app x0 _ x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x2]
  | .quant _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1, Tm.subst_ren x2]
  | .rigid _, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN]
  | .fn _ x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Vec.subst_ren x1]
  | .cast x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1]
  | .lam _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1, Tm.subst_ren x2]
  | .case _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1, Alts.subst_ren x2]
  | .ax _, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN]
  | .resp x0 x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Telco.subst_ren x0, Tele.subst_ren x1, Tm.subst_ren x2]
  | .left x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0]
  | .right x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0]
  | .congApp _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1, Tm.subst_ren x2]
  | .congAppPrf x0 x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1, Tm.subst_ren x2]
  | .congQuant _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1, Tm.subst_ren x2]
  | .congCase _ x1 x2 x3 x4, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1, Alts.subst_ren x2, Alts.subst_ren x3, Vec.subst_ren x4]
  | .inst x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1]
  | .instPrf x0 x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1, Tm.subst_ren x2]
  | .coh x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1]
  | .kind x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0]
  | .step x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0]
theorem Vec.subst_ren : ∀ (x : Vec) (ρ : Nat → Nat) (σ : Nat → Tm), (x.ren ρ).subst σ = x.subst (σ ∘ ρ)
  | .nil, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN]
  | .snoc x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Vec.subst_ren x0, Tm.subst_ren x1]
theorem Tele.subst_ren : ∀ (x : Tele) (ρ : Nat → Nat) (σ : Nat → Tm), (x.ren ρ).subst σ = x.subst (σ ∘ ρ)
  | .nil, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN]
  | .snoc x0 _ x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tele.subst_ren x0, Tm.subst_ren x2]
theorem Telco.subst_ren : ∀ (x : Telco) (ρ : Nat → Nat) (σ : Nat → Tm), (x.ren ρ).subst σ = x.subst (σ ∘ ρ)
  | .nil, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN]
  | .snocTy x0 x1 x2 x3, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Telco.subst_ren x0, Tm.subst_ren x1, Tm.subst_ren x2, Tm.subst_ren x3]
  | .snocNon x0 x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Telco.subst_ren x0, Tm.subst_ren x1, Tm.subst_ren x2]
  | .snocDyn x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Telco.subst_ren x0]
theorem Alt.subst_ren : ∀ (x : Alt) (ρ : Nat → Nat) (σ : Nat → Tm), (x.ren ρ).subst σ = x.subst (σ ∘ ρ)
  | .mk _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Tele.subst_ren x1, Tm.subst_ren x2]
theorem Alts.subst_ren : ∀ (x : Alts) (ρ : Nat → Nat) (σ : Nat → Tm), (x.ren ρ).subst σ = x.subst (σ ∘ ρ)
  | .nil, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN]
  | .cons x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_upRen, upSubN_upRenN, Alt.subst_ren x0, Alts.subst_ren x1]
end


theorem upRen_upSub (σ : Nat → Tm) (ρ : Nat → Nat) :
    Tm.ren (upRen ρ) ∘ upSub σ = upSub (Tm.ren ρ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    show ((σ i).shift 1).ren (upRen ρ) = ((σ i).ren ρ).shift 1
    simp only [Tm.shift, Tm.ren_ren]
    rfl

theorem upRenN_upSubN (n : Nat) (σ : Nat → Tm) (ρ : Nat → Nat) :
    Tm.ren (upRenN n ρ) ∘ upSubN n σ = upSubN n (Tm.ren ρ ∘ σ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upRenN, upSubN]; rw [upRen_upSub, ih]


/-! ### Renaming after substitution -/

mutual
theorem Tm.ren_subst : ∀ (x : Tm) (σ : Nat → Tm) (ρ : Nat → Nat), (x.subst σ).ren ρ = x.subst (Tm.ren ρ ∘ σ)
  | .var _, _, _ => rfl
  | .app x0 _ x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x2]
  | .quant _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1, Tm.ren_subst x2]
  | .rigid _, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN]
  | .fn _ x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Vec.ren_subst x1]
  | .cast x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1]
  | .lam _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1, Tm.ren_subst x2]
  | .case _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1, Alts.ren_subst x2]
  | .ax _, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN]
  | .resp x0 x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Telco.ren_subst x0, Tele.ren_subst x1, Tm.ren_subst x2]
  | .left x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0]
  | .right x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0]
  | .congApp _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1, Tm.ren_subst x2]
  | .congAppPrf x0 x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1, Tm.ren_subst x2]
  | .congQuant _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1, Tm.ren_subst x2]
  | .congCase _ x1 x2 x3 x4, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1, Alts.ren_subst x2, Alts.ren_subst x3, Vec.ren_subst x4]
  | .inst x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1]
  | .instPrf x0 x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1, Tm.ren_subst x2]
  | .coh x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1]
  | .kind x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0]
  | .step x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0]
theorem Vec.ren_subst : ∀ (x : Vec) (σ : Nat → Tm) (ρ : Nat → Nat), (x.subst σ).ren ρ = x.subst (Tm.ren ρ ∘ σ)
  | .nil, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN]
  | .snoc x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Vec.ren_subst x0, Tm.ren_subst x1]
theorem Tele.ren_subst : ∀ (x : Tele) (σ : Nat → Tm) (ρ : Nat → Nat), (x.subst σ).ren ρ = x.subst (Tm.ren ρ ∘ σ)
  | .nil, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN]
  | .snoc x0 _ x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tele.ren_subst x0, Tm.ren_subst x2]
theorem Telco.ren_subst : ∀ (x : Telco) (σ : Nat → Tm) (ρ : Nat → Nat), (x.subst σ).ren ρ = x.subst (Tm.ren ρ ∘ σ)
  | .nil, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN]
  | .snocTy x0 x1 x2 x3, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Telco.ren_subst x0, Tm.ren_subst x1, Tm.ren_subst x2, Tm.ren_subst x3]
  | .snocNon x0 x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Telco.ren_subst x0, Tm.ren_subst x1, Tm.ren_subst x2]
  | .snocDyn x0, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Telco.ren_subst x0]
theorem Alt.ren_subst : ∀ (x : Alt) (σ : Nat → Tm) (ρ : Nat → Nat), (x.subst σ).ren ρ = x.subst (Tm.ren ρ ∘ σ)
  | .mk _ x1 x2, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Tele.ren_subst x1, Tm.ren_subst x2]
theorem Alts.ren_subst : ∀ (x : Alts) (σ : Nat → Tm) (ρ : Nat → Nat), (x.subst σ).ren ρ = x.subst (Tm.ren ρ ∘ σ)
  | .nil, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN]
  | .cons x0 x1, _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upRen_upSub, upRenN_upSubN, Alt.ren_subst x0, Alts.ren_subst x1]
end


theorem upSub_upSub (σ τ : Nat → Tm) :
    Tm.subst (upSub τ) ∘ upSub σ = upSub (Tm.subst τ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    show ((σ i).shift 1).subst (upSub τ) = ((σ i).subst τ).shift 1
    simp only [Tm.shift, Tm.subst_ren, Tm.ren_subst]
    rfl

theorem upSubN_upSubN (n : Nat) (σ τ : Nat → Tm) :
    Tm.subst (upSubN n τ) ∘ upSubN n σ = upSubN n (Tm.subst τ ∘ σ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upSubN]; rw [upSub_upSub, ih]


/-! ### Substitution after substitution -/

mutual
theorem Tm.subst_subst : ∀ (x : Tm) (σ τ : Nat → Tm), (x.subst σ).subst τ = x.subst (Tm.subst τ ∘ σ)
  | .var _, _, _ => rfl
  | .app x0 _ x2, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x2]
  | .quant _ x1 x2, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1, Tm.subst_subst x2]
  | .rigid _, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN]
  | .fn _ x1, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Vec.subst_subst x1]
  | .cast x0 x1, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1]
  | .lam _ x1 x2, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1, Tm.subst_subst x2]
  | .case _ x1 x2, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1, Alts.subst_subst x2]
  | .ax _, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN]
  | .resp x0 x1 x2, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Telco.subst_subst x0, Tele.subst_subst x1, Tm.subst_subst x2]
  | .left x0, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0]
  | .right x0, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0]
  | .congApp _ x1 x2, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1, Tm.subst_subst x2]
  | .congAppPrf x0 x1 x2, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1, Tm.subst_subst x2]
  | .congQuant _ x1 x2, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1, Tm.subst_subst x2]
  | .congCase _ x1 x2 x3 x4, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1, Alts.subst_subst x2, Alts.subst_subst x3, Vec.subst_subst x4]
  | .inst x0 x1, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1]
  | .instPrf x0 x1 x2, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1, Tm.subst_subst x2]
  | .coh x0 x1, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1]
  | .kind x0, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0]
  | .step x0, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0]
theorem Vec.subst_subst : ∀ (x : Vec) (σ τ : Nat → Tm), (x.subst σ).subst τ = x.subst (Tm.subst τ ∘ σ)
  | .nil, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN]
  | .snoc x0 x1, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Vec.subst_subst x0, Tm.subst_subst x1]
theorem Tele.subst_subst : ∀ (x : Tele) (σ τ : Nat → Tm), (x.subst σ).subst τ = x.subst (Tm.subst τ ∘ σ)
  | .nil, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN]
  | .snoc x0 _ x2, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tele.subst_subst x0, Tm.subst_subst x2]
theorem Telco.subst_subst : ∀ (x : Telco) (σ τ : Nat → Tm), (x.subst σ).subst τ = x.subst (Tm.subst τ ∘ σ)
  | .nil, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN]
  | .snocTy x0 x1 x2 x3, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Telco.subst_subst x0, Tm.subst_subst x1, Tm.subst_subst x2, Tm.subst_subst x3]
  | .snocNon x0 x1 x2, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Telco.subst_subst x0, Tm.subst_subst x1, Tm.subst_subst x2]
  | .snocDyn x0, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Telco.subst_subst x0]
theorem Alt.subst_subst : ∀ (x : Alt) (σ τ : Nat → Tm), (x.subst σ).subst τ = x.subst (Tm.subst τ ∘ σ)
  | .mk _ x1 x2, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Tele.subst_subst x1, Tm.subst_subst x2]
theorem Alts.subst_subst : ∀ (x : Alts) (σ τ : Nat → Tm), (x.subst σ).subst τ = x.subst (Tm.subst τ ∘ σ)
  | .nil, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN]
  | .cons x0 x1, _, _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_subst, upSub_upSub, upSubN_upSubN, Alt.subst_subst x0, Alts.subst_subst x1]
end


/-! ### Identity substitution -/

mutual
theorem Tm.subst_var : ∀ (x : Tm) , x.subst Tm.var = x
  | .var _ => rfl
  | .app x0 _ x2 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x2]
  | .quant _ x1 x2 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x1, Tm.subst_var x2]
  | .rigid _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var]
  | .fn _ x1 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Vec.subst_var x1]
  | .cast x0 x1 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1]
  | .lam _ x1 x2 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x1, Tm.subst_var x2]
  | .case _ x1 x2 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x1, Alts.subst_var x2]
  | .ax _ => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var]
  | .resp x0 x1 x2 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Telco.subst_var x0, Tele.subst_var x1, Tm.subst_var x2]
  | .left x0 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x0]
  | .right x0 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x0]
  | .congApp _ x1 x2 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x1, Tm.subst_var x2]
  | .congAppPrf x0 x1 x2 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1, Tm.subst_var x2]
  | .congQuant _ x1 x2 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x1, Tm.subst_var x2]
  | .congCase _ x1 x2 x3 x4 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x1, Alts.subst_var x2, Alts.subst_var x3, Vec.subst_var x4]
  | .inst x0 x1 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1]
  | .instPrf x0 x1 x2 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1, Tm.subst_var x2]
  | .coh x0 x1 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1]
  | .kind x0 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x0]
  | .step x0 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tm.subst_var x0]
theorem Vec.subst_var : ∀ (x : Vec) , x.subst Tm.var = x
  | .nil => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var]
  | .snoc x0 x1 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Vec.subst_var x0, Tm.subst_var x1]
theorem Tele.subst_var : ∀ (x : Tele) , x.subst Tm.var = x
  | .nil => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var]
  | .snoc x0 _ x2 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tele.subst_var x0, Tm.subst_var x2]
theorem Telco.subst_var : ∀ (x : Telco) , x.subst Tm.var = x
  | .nil => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var]
  | .snocTy x0 x1 x2 x3 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Telco.subst_var x0, Tm.subst_var x1, Tm.subst_var x2, Tm.subst_var x3]
  | .snocNon x0 x1 x2 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Telco.subst_var x0, Tm.subst_var x1, Tm.subst_var x2]
  | .snocDyn x0 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Telco.subst_var x0]
theorem Alt.subst_var : ∀ (x : Alt) , x.subst Tm.var = x
  | .mk _ x1 x2 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Tele.subst_var x1, Tm.subst_var x2]
theorem Alts.subst_var : ∀ (x : Alts) , x.subst Tm.var = x
  | .nil => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var]
  | .cons x0 x1 => by simp only [Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, upSub_var, upSubN_var, Alt.subst_var x0, Alts.subst_var x1]
end


/-! ### Renaming is substitution -/

mutual
theorem Tm.ren_eq_subst : ∀ (x : Tm) (ρ : Nat → Nat), x.ren ρ = x.subst (Tm.var ∘ ρ)
  | .var _, _ => rfl
  | .app x0 _ x2, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x2]
  | .quant _ x1 x2, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2]
  | .rigid _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen]
  | .fn _ x1, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Vec.ren_eq_subst x1]
  | .cast x0 x1, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1]
  | .lam _ x1 x2, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2]
  | .case _ x1 x2, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1, Alts.ren_eq_subst x2]
  | .ax _, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen]
  | .resp x0 x1 x2, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Telco.ren_eq_subst x0, Tele.ren_eq_subst x1, Tm.ren_eq_subst x2]
  | .left x0, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0]
  | .right x0, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0]
  | .congApp _ x1 x2, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2]
  | .congAppPrf x0 x1 x2, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2]
  | .congQuant _ x1 x2, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2]
  | .congCase _ x1 x2 x3 x4, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1, Alts.ren_eq_subst x2, Alts.ren_eq_subst x3, Vec.ren_eq_subst x4]
  | .inst x0 x1, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1]
  | .instPrf x0 x1 x2, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2]
  | .coh x0 x1, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1]
  | .kind x0, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0]
  | .step x0, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0]
theorem Vec.ren_eq_subst : ∀ (x : Vec) (ρ : Nat → Nat), x.ren ρ = x.subst (Tm.var ∘ ρ)
  | .nil, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen]
  | .snoc x0 x1, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Vec.ren_eq_subst x0, Tm.ren_eq_subst x1]
theorem Tele.ren_eq_subst : ∀ (x : Tele) (ρ : Nat → Nat), x.ren ρ = x.subst (Tm.var ∘ ρ)
  | .nil, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen]
  | .snoc x0 _ x2, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tele.ren_eq_subst x0, Tm.ren_eq_subst x2]
theorem Telco.ren_eq_subst : ∀ (x : Telco) (ρ : Nat → Nat), x.ren ρ = x.subst (Tm.var ∘ ρ)
  | .nil, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen]
  | .snocTy x0 x1 x2 x3, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Telco.ren_eq_subst x0, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2, Tm.ren_eq_subst x3]
  | .snocNon x0 x1 x2, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Telco.ren_eq_subst x0, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2]
  | .snocDyn x0, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Telco.ren_eq_subst x0]
theorem Alt.ren_eq_subst : ∀ (x : Alt) (ρ : Nat → Nat), x.ren ρ = x.subst (Tm.var ∘ ρ)
  | .mk _ x1 x2, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Tele.ren_eq_subst x1, Tm.ren_eq_subst x2]
theorem Alts.ren_eq_subst : ∀ (x : Alts) (ρ : Nat → Nat), x.ren ρ = x.subst (Tm.var ∘ ρ)
  | .nil, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen]
  | .cons x0 x1, _ => by simp only [Tm.ren, Vec.ren, Tele.ren, Telco.ren, Alt.ren, Alts.ren, Tm.subst, Vec.subst, Tele.subst, Telco.subst, Alt.subst, Alts.subst, Tele.length_ren, upSub_varRen, upSubN_varRen, Alt.ren_eq_subst x0, Alts.ren_eq_subst x1]
end


theorem Tm.ren_id (t : Tm) : t.ren id = t := by
  rw [Tm.ren_eq_subst]; exact Tm.subst_var t

end DependentCore.Evidence
