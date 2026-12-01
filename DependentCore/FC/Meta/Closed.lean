import DependentCore.FC.Meta.Basic

/-!
# GHC Core: closed terms

`t.ClosedUnder n`: the free variables of `t` are below `n`, stated as invariance
under substitutions that fix the first `n` variables.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

/-- The free variables of `t` are below `n`. -/
def Tm.ClosedUnder (n : Nat) (t : Tm) : Prop := ∀ σ : Nat → Tm, t.subst (upSubN n σ) = t

/-- `t` is closed. -/
abbrev Tm.Closed (t : Tm) : Prop := t.ClosedUnder 0

namespace Tm.ClosedUnder

theorem subst_upSubN {n : Nat} {t : Tm} (h : t.ClosedUnder n) (σ : Nat → Tm) :
    t.subst (upSubN n σ) = t := h σ

theorem subst_closed {t : Tm} (h : t.Closed) (σ : Nat → Tm) : t.subst σ = t := h σ

theorem ren_upRenN {n : Nat} {t : Tm} (h : t.ClosedUnder n) (ρ : Nat → Nat) :
    t.ren (upRenN n ρ) = t := by
  rw [Tm.ren_eq_subst, ← upSubN_varRen]; exact h _

theorem ren_closed {t : Tm} (h : t.Closed) (ρ : Nat → Nat) : t.ren ρ = t :=
  ren_upRenN (n := 0) h ρ

theorem shift_closed {t : Tm} (h : t.Closed) (k : Nat) : t.shift k = t := ren_closed h _

theorem mono {n m : Nat} {t : Tm} (h : t.ClosedUnder n) (hnm : n ≤ m) : t.ClosedUnder m := by
  intro σ
  rw [show m = n + (m - n) by omega, ← upSubN_upSubN_add]
  exact h _

/-- A term closed under `n` depends only on the first `n` variables of a
substitution. -/
theorem subst_congr {n : Nat} {t : Tm} (h : t.ClosedUnder n) {σ₁ σ₂ : Nat → Tm}
    (he : ∀ i, i < n → σ₁ i = σ₂ i) : t.subst σ₁ = t.subst σ₂ := by
  have key : ∀ σ : Nat → Tm, t.subst σ =
      t.subst (fun i => if i < n then σ i else .lit 0) := by
    intro σ
    conv => lhs; rw [← h (fun _ => .lit 0)]
    rw [Tm.subst_subst]
    congr 1; funext i
    simp only [Function.comp]
    rcases Nat.lt_or_ge i n with hi | hi
    · rw [upSubN_lt _ hi, if_pos hi]; rfl
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + n := ⟨i - n, by omega⟩
      rw [upSubN_add, if_neg (by omega)]; rfl
  rw [key σ₁, key σ₂]
  congr 1; funext i
  split
  · exact he i (by assumption)
  · rfl

end Tm.ClosedUnder

/-! ## Substitutions given by lists -/

theorem substOfList_lt {ss : List Tm} {i : Nat} (h : i < ss.length) :
    substOfList ss i = ss[ss.length - 1 - i] := by
  simp [substOfList, h]

theorem substOfList_ge {ss : List Tm} {i : Nat} (h : ss.length ≤ i) :
    substOfList ss i = .var (i - ss.length) := by
  simp [substOfList, Nat.not_lt.2 h]

/-- Substituting after instantiating a term whose free variables are among the
instantiated ones. -/
theorem Tm.ClosedUnder.substOfList_subst {t : Tm} {ss : List Tm} (h : t.ClosedUnder ss.length)
    (σ : Nat → Tm) :
    (t.subst (substOfList ss)).subst σ = t.subst (substOfList (ss.map (·.subst σ))) := by
  rw [Tm.subst_subst]
  apply h.subst_congr
  intro i hi
  have hi' : i < (ss.map (·.subst σ)).length := by simpa using hi
  simp only [Function.comp, substOfList_lt hi, substOfList_lt hi', List.getElem_map,
    List.length_map]

end DependentCore.FC
