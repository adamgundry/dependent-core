import DependentCore.FC.Meta.SubstExp

/-!
# GHC Core: weakening and other corollaries of the substitution lemma

Weakening, changing the availability of labels, and the single substitutions
used by reduction.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

theorem Tm.subst_shiftSub (t : Tm) (n : Nat) : t.subst (fun i => .var (i + n)) = t.shift n := by
  rw [Tm.shift, Tm.ren_eq_subst]; rfl

theorem Tms.subst_var' (ts : Tms) : ts.subst Tm.var = ts := Tms.subst_var ts

/-- The shift is a well-typed substitution. -/
theorem SubstOk.shift {S : Sig} (Θ Γ : Ctx) : SubstOk S (Θ ++ Γ) (fun i => .var (i + Θ.length)) Γ := by
  intro i e he Θ'
  have : (Tm.var (i + Θ.length)).shift Θ'.length = .var (i + (Θ' ++ Θ).length) := by
    simp only [Tm.shift, Tm.ren, List.length_append]; congr 1; omega
  rw [this]
  have he' : (Θ' ++ Θ ++ Γ).varEntry (i + (Θ' ++ Θ).length) =
      some ((e.subst fun i => .var (i + Θ.length)).shift Θ'.length) := by
    rw [Ctx.varEntry_append_ge, he]
    simp only [Option.map_some, List.length_append]
    congr 1
    cases e <;> simp [Entry.subst, Entry.shift_def, Tm.subst_shiftSub, Tm.shift_shift, Nat.add_comm]
  rw [← List.append_assoc]
  exact EntryOk.var he'

section

variable {S : Sig}

theorem TyK.weaken (hS : WfSig S) {Γ : Ctx} {t κ : Tm} (h : TyK S Γ t κ) (Θ : Ctx) :
    TyK S (Θ ++ Γ) (t.shift Θ.length) (κ.shift Θ.length) := by
  have := h.substGen hS (SubstOk.shift (S := S) Θ Γ).toTy [] rfl
  simpa [Ctx.substN, upSubN, Tm.subst_shiftSub] using this

theorem CoTy.weaken (hS : WfSig S) {Γ : Ctx} {m : Mode} {γ t₁ κ₁ κ₂ t₂ : Tm} {R : Role}
    (h : CoTy S Γ m γ t₁ κ₁ R κ₂ t₂) (Θ : Ctx) :
    CoTy S (Θ ++ Γ) m (γ.shift Θ.length) (t₁.shift Θ.length) (κ₁.shift Θ.length) R
      (κ₂.shift Θ.length) (t₂.shift Θ.length) := by
  have := h.substGen hS (SubstOk.shift (S := S) Θ Γ).toTy [] rfl
  simpa [Ctx.substN, upSubN, Tm.subst_shiftSub] using this

theorem HasType.weaken (hS : WfSig S) {Γ : Ctx} {e t : Tm} (h : HasType S Γ e t) (Θ : Ctx) :
    HasType S (Θ ++ Γ) (e.shift Θ.length) (t.shift Θ.length) := by
  have := h.substGen hS [] rfl (SubstOk.shift (S := S) Θ Γ)
  simpa [Ctx.substN, upSubN, Tm.subst_shiftSub] using this

theorem TyK.weaken1 (hS : WfSig S) {Γ : Ctx} {t κ : Tm} (h : TyK S Γ t κ) (e : Entry) :
    TyK S (e :: Γ) (t.shift 1) (κ.shift 1) := h.weaken hS [e]

theorem CoTy.weaken1 (hS : WfSig S) {Γ : Ctx} {m : Mode} {γ t₁ κ₁ κ₂ t₂ : Tm} {R : Role}
    (h : CoTy S Γ m γ t₁ κ₁ R κ₂ t₂) (e : Entry) :
    CoTy S (e :: Γ) m (γ.shift 1) (t₁.shift 1) (κ₁.shift 1) R (κ₂.shift 1) (t₂.shift 1) :=
  h.weaken hS [e]

theorem HasType.weaken1 (hS : WfSig S) {Γ : Ctx} {e t : Tm} (h : HasType S Γ e t) (x : Entry) :
    HasType S (x :: Γ) (e.shift 1) (t.shift 1) := h.weaken hS [x]

/-- An expression typable with no labels available is typable with any. -/
theorem HasType.relabel (hS : WfSig S) {Γ Γ' : Ctx} {e t : Tm} (h : HasType S (Ctx.reset Γ) e t)
    (hΓ : Ctx.reset Γ' = Ctx.reset Γ) : HasType S Γ' e t := by
  have hσ : SubstOk S Γ' Tm.var (Ctx.reset Γ) := by
    intro i e he Θ
    have hsub : e.subst Tm.var = e := by cases e <;> simp [Entry.subst, Tm.subst_var]
    rw [hsub]
    rw [Ctx.varEntry_reset] at he
    obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.1 he
    have hv : ∀ e₁, Γ'.varEntry i = some e₁ → e₀.reset = e₁ →
        EntryOk S (Θ ++ Γ') ((Tm.var i).shift Θ.length) (e₀.reset.shift Θ.length) := by
      intro e₁ h₁ h₂
      have : (Θ ++ Γ').varEntry (i + Θ.length) = some (e₀.reset.shift Θ.length) := by
        rw [Ctx.varEntry_append_ge, h₁, h₂]; rfl
      exact EntryOk.var this
    cases e₀ with
    | label I s av => intro hav; simp [Entry.reset, Entry.shift_def] at hav
    | ty κ => exact hv _ ((Ctx.sameTy_of_reset hΓ.symm).1 i κ he₀) rfl
    | co φ av => exact hv _ ((Ctx.sameTy_of_reset hΓ.symm).2 i φ av he₀) rfl
    | id t => exact hv _ (Ctx.varEntry_id_of_reset hΓ.symm he₀) rfl
  have := h.substGen hS [] rfl hσ
  simpa [Ctx.substN, upSubN, Tm.subst_var] using this

theorem HasType.unreset (hS : WfSig S) {Γ : Ctx} {e t : Tm} (h : HasType S (Ctx.reset Γ) e t) :
    HasType S Γ e t := h.relabel hS rfl

end

end DependentCore.FC
