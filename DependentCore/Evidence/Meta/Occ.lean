import DependentCore.Evidence.Meta.Wf

/-!
# Free variables

`Occ i t` says that the variable `i` occurs free in `t`.  Substitution only
depends on the variables that occur.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.Evidence

theorem upSub_congr {P : Nat → Prop} {σ σ' : Nat → Tm} (h : ∀ i, P (i + 1) → σ i = σ' i) :
    ∀ i, P i → upSub σ i = upSub σ' i
  | 0, _ => rfl
  | i + 1, hi => by simp only [upSub, h i hi]

theorem upSubN_congr {P : Nat → Prop} {σ σ' : Nat → Tm} (n : Nat) (h : ∀ i, P (i + n) → σ i = σ' i) :
    ∀ i, P i → upSubN n σ i = upSubN n σ' i := by
  intro i hi
  by_cases hin : i < n
  · rw [upSubN_lt σ hin, upSubN_lt σ' hin]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + n := ⟨i - n, by omega⟩
    rw [upSubN_add, upSubN_add, h j hi]

mutual
/-- Variable `i` occurs free. -/
def Tm.Occ (i : Nat) : Tm → Prop
  | .var j => j = i
  | .app x0 _ x2 => Tm.Occ i x0 ∨ Tm.Occ i x2
  | .quant _ x1 x2 => Tm.Occ i x1 ∨ Tm.Occ (i + 1) x2
  | .rigid _ => False
  | .fn _ x1 => Vec.Occ i x1
  | .cast x0 x1 => Tm.Occ i x0 ∨ Tm.Occ i x1
  | .lam _ x1 x2 => Tm.Occ i x1 ∨ Tm.Occ (i + 1) x2
  | .case _ x1 x2 => Tm.Occ i x1 ∨ Alts.Occ i x2
  | .ax _ => False
  | .resp x0 x1 x2 => Telco.Occ i x0 ∨ Tele.Occ i x1 ∨ Tm.Occ (i + x1.length) x2
  | .left x0 => Tm.Occ i x0
  | .right x0 => Tm.Occ i x0
  | .congApp _ x1 x2 => Tm.Occ i x1 ∨ Tm.Occ i x2
  | .congAppPrf x0 x1 x2 => Tm.Occ i x0 ∨ Tm.Occ i x1 ∨ Tm.Occ i x2
  | .congQuant _ x1 x2 => Tm.Occ i x1 ∨ Tm.Occ i x2
  | .congCase _ x1 x2 x3 x4 => Tm.Occ i x1 ∨ Alts.Occ i x2 ∨ Alts.Occ i x3 ∨ Vec.Occ i x4
  | .inst x0 x1 => Tm.Occ i x0 ∨ Tm.Occ i x1
  | .instPrf x0 x1 x2 => Tm.Occ i x0 ∨ Tm.Occ i x1 ∨ Tm.Occ i x2
  | .coh x0 x1 => Tm.Occ i x0 ∨ Tm.Occ i x1
  | .kind x0 => Tm.Occ i x0
  | .step x0 => Tm.Occ i x0
/-- Variable `i` occurs free. -/
def Vec.Occ (i : Nat) : Vec → Prop
  | .nil => False
  | .snoc x0 x1 => Vec.Occ i x0 ∨ Tm.Occ i x1
/-- Variable `i` occurs free. -/
def Tele.Occ (i : Nat) : Tele → Prop
  | .nil => False
  | .snoc x0 _ x2 => Tele.Occ i x0 ∨ Tm.Occ (i + x0.length) x2
/-- Variable `i` occurs free. -/
def Telco.Occ (i : Nat) : Telco → Prop
  | .nil => False
  | .snocTy x0 x1 x2 x3 => Telco.Occ i x0 ∨ Tm.Occ i x1 ∨ Tm.Occ i x2 ∨ Tm.Occ i x3
  | .snocNon x0 x1 x2 => Telco.Occ i x0 ∨ Tm.Occ i x1 ∨ Tm.Occ i x2
  | .snocDyn x0 => Telco.Occ i x0
/-- Variable `i` occurs free. -/
def Alt.Occ (i : Nat) : Alt → Prop
  | .mk _ x1 x2 => Tele.Occ i x1 ∨ Tm.Occ (i + x1.length) x2
/-- Variable `i` occurs free. -/
def Alts.Occ (i : Nat) : Alts → Prop
  | .nil => False
  | .cons x0 x1 => Alt.Occ i x0 ∨ Alts.Occ i x1
end

mutual
theorem Tm.subst_congr : ∀ (x : Tm) (σ σ' : Nat → Tm), (∀ i, x.Occ i → σ i = σ' i) → x.subst σ = x.subst σ'
  | .var j, _, _, h => h j rfl
  | .app x0 _ x2, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x0 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x2 σ σ' (fun i hi => h i (Or.inr (hi)))]
  | .quant _ x1 x2, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x1 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x2 (upSub σ) (upSub σ') (upSub_congr (fun i hi => h i (Or.inr (hi))))]
  | .rigid _, _, _, _ => rfl
  | .fn _ x1, σ, σ', h => by
    simp only [Tm.subst]
    rw [Vec.subst_congr x1 σ σ' (fun i hi => h i (hi))]
  | .cast x0 x1, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x0 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x1 σ σ' (fun i hi => h i (Or.inr (hi)))]
  | .lam _ x1 x2, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x1 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x2 (upSub σ) (upSub σ') (upSub_congr (fun i hi => h i (Or.inr (hi))))]
  | .case _ x1 x2, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x1 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Alts.subst_congr x2 σ σ' (fun i hi => h i (Or.inr (hi)))]
  | .ax _, _, _, _ => rfl
  | .resp x0 x1 x2, σ, σ', h => by
    simp only [Tm.subst]
    rw [Telco.subst_congr x0 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tele.subst_congr x1 σ σ' (fun i hi => h i (Or.inr (Or.inl hi)))]
    rw [Tm.subst_congr x2 (upSubN x1.length σ) (upSubN x1.length σ') (upSubN_congr _ (fun i hi => h i (Or.inr (Or.inr (hi)))))]
  | .left x0, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x0 σ σ' (fun i hi => h i (hi))]
  | .right x0, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x0 σ σ' (fun i hi => h i (hi))]
  | .congApp _ x1 x2, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x1 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x2 σ σ' (fun i hi => h i (Or.inr (hi)))]
  | .congAppPrf x0 x1 x2, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x0 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x1 σ σ' (fun i hi => h i (Or.inr (Or.inl hi)))]
    rw [Tm.subst_congr x2 σ σ' (fun i hi => h i (Or.inr (Or.inr (hi))))]
  | .congQuant _ x1 x2, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x1 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x2 σ σ' (fun i hi => h i (Or.inr (hi)))]
  | .congCase _ x1 x2 x3 x4, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x1 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Alts.subst_congr x2 σ σ' (fun i hi => h i (Or.inr (Or.inl hi)))]
    rw [Alts.subst_congr x3 σ σ' (fun i hi => h i (Or.inr (Or.inr (Or.inl hi))))]
    rw [Vec.subst_congr x4 σ σ' (fun i hi => h i (Or.inr (Or.inr (Or.inr (hi)))))]
  | .inst x0 x1, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x0 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x1 σ σ' (fun i hi => h i (Or.inr (hi)))]
  | .instPrf x0 x1 x2, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x0 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x1 σ σ' (fun i hi => h i (Or.inr (Or.inl hi)))]
    rw [Tm.subst_congr x2 σ σ' (fun i hi => h i (Or.inr (Or.inr (hi))))]
  | .coh x0 x1, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x0 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x1 σ σ' (fun i hi => h i (Or.inr (hi)))]
  | .kind x0, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x0 σ σ' (fun i hi => h i (hi))]
  | .step x0, σ, σ', h => by
    simp only [Tm.subst]
    rw [Tm.subst_congr x0 σ σ' (fun i hi => h i (hi))]
theorem Vec.subst_congr : ∀ (x : Vec) (σ σ' : Nat → Tm), (∀ i, x.Occ i → σ i = σ' i) → x.subst σ = x.subst σ'
  | .nil, _, _, _ => rfl
  | .snoc x0 x1, σ, σ', h => by
    simp only [Vec.subst]
    rw [Vec.subst_congr x0 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x1 σ σ' (fun i hi => h i (Or.inr (hi)))]
theorem Tele.subst_congr : ∀ (x : Tele) (σ σ' : Nat → Tm), (∀ i, x.Occ i → σ i = σ' i) → x.subst σ = x.subst σ'
  | .nil, _, _, _ => rfl
  | .snoc x0 _ x2, σ, σ', h => by
    simp only [Tele.subst]
    rw [Tele.subst_congr x0 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x2 (upSubN x0.length σ) (upSubN x0.length σ') (upSubN_congr _ (fun i hi => h i (Or.inr (hi))))]
theorem Telco.subst_congr : ∀ (x : Telco) (σ σ' : Nat → Tm), (∀ i, x.Occ i → σ i = σ' i) → x.subst σ = x.subst σ'
  | .nil, _, _, _ => rfl
  | .snocTy x0 x1 x2 x3, σ, σ', h => by
    simp only [Telco.subst]
    rw [Telco.subst_congr x0 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x1 σ σ' (fun i hi => h i (Or.inr (Or.inl hi)))]
    rw [Tm.subst_congr x2 σ σ' (fun i hi => h i (Or.inr (Or.inr (Or.inl hi))))]
    rw [Tm.subst_congr x3 σ σ' (fun i hi => h i (Or.inr (Or.inr (Or.inr (hi)))))]
  | .snocNon x0 x1 x2, σ, σ', h => by
    simp only [Telco.subst]
    rw [Telco.subst_congr x0 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x1 σ σ' (fun i hi => h i (Or.inr (Or.inl hi)))]
    rw [Tm.subst_congr x2 σ σ' (fun i hi => h i (Or.inr (Or.inr (hi))))]
  | .snocDyn x0, σ, σ', h => by
    simp only [Telco.subst]
    rw [Telco.subst_congr x0 σ σ' (fun i hi => h i (hi))]
theorem Alt.subst_congr : ∀ (x : Alt) (σ σ' : Nat → Tm), (∀ i, x.Occ i → σ i = σ' i) → x.subst σ = x.subst σ'
  | .mk _ x1 x2, σ, σ', h => by
    simp only [Alt.subst]
    rw [Tele.subst_congr x1 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Tm.subst_congr x2 (upSubN x1.length σ) (upSubN x1.length σ') (upSubN_congr _ (fun i hi => h i (Or.inr (hi))))]
theorem Alts.subst_congr : ∀ (x : Alts) (σ σ' : Nat → Tm), (∀ i, x.Occ i → σ i = σ' i) → x.subst σ = x.subst σ'
  | .nil, _, _, _ => rfl
  | .cons x0 x1, σ, σ', h => by
    simp only [Alts.subst]
    rw [Alt.subst_congr x0 σ σ' (fun i hi => h i (Or.inl hi))]
    rw [Alts.subst_congr x1 σ σ' (fun i hi => h i (Or.inr (hi)))]
end

/-- Substitution under `k` binders does not affect a term whose free variables
are all below `k`. -/
theorem Tm.subst_closed {t : Tm} {k : Nat} (h : ∀ i, t.Occ i → i < k) (σ : Nat → Tm) :
    t.subst (upSubN k σ) = t := by
  rw [Tm.subst_congr t _ Tm.var (fun i hi => upSubN_lt σ (h i hi)), Tm.subst_var]

theorem Tele.subst_closed {Δ : Tele} {k : Nat} (h : ∀ i, Δ.Occ i → i < k) (σ : Nat → Tm) :
    Δ.subst (upSubN k σ) = Δ := by
  rw [Tele.subst_congr Δ _ Tm.var (fun i hi => upSubN_lt σ (h i hi)), Tele.subst_var]

end DependentCore.Evidence
