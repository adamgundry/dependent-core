import DependentCore.FC.Meta.Sanity

/-!
# GHC Core: inversion lemmas for expressions

Inversion of the expression judgment, typing of application spines, and the
typing of the derived forms used by reduction (`lamsOf`).
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

/-! ## Application spines -/

theorem SpineTy.inv_nil {Γ : Ctx} {σ t : Tm} {es : Tms} (h : SpineTy S Γ σ es t)
    (he : es = .nil) : σ = t := by
  cases h with
  | nil => rfl
  | ty => cases he
  | co => cases he
  | tm => cases he

theorem SpineTy.cons1 {Γ : Ctx} {σ σ' t e : Tm} {es : Tms}
    (h₁ : SpineTy S Γ σ (.cons e .nil) σ') (h₂ : SpineTy S Γ σ' es t) :
    SpineTy S Γ σ (.cons e es) t := by
  cases h₁ with
  | ty hk hs => rw [← hs.inv_nil rfl] at h₂; exact .ty hk h₂
  | co hφ hγ hs => rw [← hs.inv_nil rfl] at h₂; exact .co hφ hγ h₂
  | tm he hs => rw [← hs.inv_nil rfl] at h₂; exact .tm he h₂

theorem SpineTy.sameTy (hS : WfSig S) {Γ Γ' : Ctx} {σ t : Tm} {es : Tms} :
    SpineTy S Γ σ es t → Ctx.reset Γ = Ctx.reset Γ' → SpineTy S Γ' σ es t
  | .nil, _ => .nil
  | .ty hk hs, hΓ => .ty (hk.sameTy hS (Ctx.sameTy_of_reset hΓ)) (hs.sameTy hS hΓ)
  | .co hφ hγ hs, hΓ => .co hφ (hγ.sameTy hS (Ctx.sameTy_of_reset hΓ)) (hs.sameTy hS hΓ)
  | .tm he hs, hΓ => .tm (by rw [← hΓ]; exact he) (hs.sameTy hS hΓ)

/-- Inversion of an application. -/
theorem HasType.inv_app {Γ : Ctx} {f e t : Tm} (h : HasType S Γ (.app f e) t) :
    ∃ σ, HasType S (Ctx.reset Γ) f σ ∧ SpineTy S Γ σ (.cons e .nil) t := by
  cases h with
  | appTy hf hs => exact ⟨_, hf, .ty hs .nil⟩
  | appCo hf hφ hγ => exact ⟨_, hf, .co hφ hγ .nil⟩
  | app hf he => exact ⟨_, hf, .tm he .nil⟩

/-- The typing of `f ē`: the function has some type `σ` and the arguments match
`σ`.  The function is typed with no labels available if there are arguments. -/
theorem HasType.inv_apps (hS : WfSig S) {Γ : Ctx} : ∀ {es : Tms} {f t : Tm},
    HasType S Γ (es.apps f) t → ∃ σ, (es = .nil → HasType S Γ f σ) ∧
      (es ≠ .nil → HasType S (Ctx.reset Γ) f σ) ∧ SpineTy S Γ σ es t
  | .nil, _, _, h => ⟨_, fun _ => h, fun h => absurd rfl h, .nil⟩
  | .cons e es, f, t, h => by
    obtain ⟨σ', h₁, h₂, hs⟩ := HasType.inv_apps hS (es := es) h
    by_cases hes : es = .nil
    · subst hes
      have e := hs.inv_nil rfl
      subst e
      obtain ⟨σ, hf, hs₁⟩ := (h₁ rfl).inv_app
      refine ⟨σ, ?_, ?_, hs₁⟩
      · intro h; cases h
      · intro _; exact hf
    · obtain ⟨σ, hf, hs₁⟩ := (h₂ hes).inv_app
      refine ⟨σ, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro _; simpa using hf
      · exact (hs₁.sameTy hS (by simp)).cons1 hs

end DependentCore.FC
