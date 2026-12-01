import DependentCore.FC.Meta.Unique

/-!
# GHC Core: the lifting lemma

If `t : κ` in a context of type variables `Δ` whose variables are related by
coercions `ψ` between their images under `σ₁` and `σ₂`, then the lifting
`lift S O ψ σ₁ σ₂ ρ t` relates `t.subst σ₁` to `t.subst σ₂` at role `ρ`.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

theorem roleAt_rep_le {R₀ : Role} (h : R₀ ≤ .rep) (h' : R₀ ≠ .ph) : R₀ = .nom ∨ R₀ = .rep := by
  cases R₀ <;> simp_all

theorem List.range_succ_map' {α : Type} (f : Nat → α) (n : Nat) :
    (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun j => f (j + 1)) := by
  simp [List.range_succ_eq_map, List.map_map, Function.comp_def]

theorem liftArgs_length (S : Sig) (O : List Role) (ψ : List Tm) (σ₁ σ₂ : Nat → Tm) (R : Role)
    (T : TyCon) : ∀ (i : Nat) (ts : Tms), (liftArgs S O ψ σ₁ σ₂ R T i ts).length = ts.length
  | _, .nil => rfl
  | i, .cons _ ts => by simp [liftArgs, Tms.length, liftArgs_length S O ψ σ₁ σ₂ R T (i + 1) ts]

theorem TyK.subst_top (hS : WfSig S) {Γ Δ : Ctx} {σ : Nat → Tm} (hσ : SubstOkTy S Γ σ Δ) {t κ : Tm}
    (h : TyK S Δ t κ) : TyK S Γ (t.subst σ) (κ.subst σ) := by
  simpa [Ctx.substN, upSubN] using h.substGen hS hσ [] rfl

section

variable {Γ Δ : Ctx} {O : List Role} {ψ : List Tm} {σ₁ σ₂ : Nat → Tm}

mutual

theorem lift_typing (hS : WfSig S) (hσ₁ : SubstOkTy S Γ σ₁ Δ) (hσ₂ : SubstOkTy S Γ σ₂ Δ)
    (hψ : ∀ i K R₀, Δ.varEntry i = some (.ty K) → O[i]? = some R₀ → R₀ ≠ .ph →
      ∃ γ, ψ[i]? = some γ ∧ CoTy S Γ .rel γ (σ₁ i) (K.subst σ₁) R₀ (K.subst σ₂) (σ₂ i)) :
    ∀ {t κ : Tm} {R : Role}, TyK S Δ t κ → LiftOk S O t R → R ≠ .ph →
      CoTy S Γ .rel (lift S O ψ σ₁ σ₂ R t) (t.subst σ₁) (κ.subst σ₁) R (κ.subst σ₂) (t.subst σ₂)
  | _, _, R, .var (i := i) (κ := K) h, .var (R' := R₀) hO hle hph, hR => by
    obtain ⟨γ, hγ, hty⟩ := hψ i K R₀ h hO hph
    simp only [lift, hO, hγ, Tm.subst]
    cases R₀ with
    | ph => exact absurd rfl hph
    | nom =>
      cases R with
      | nom => exact hty
      | rep => exact .sub hty
      | ph => exact absurd rfl hR
    | rep =>
      cases R with
      | rep => exact hty
      | nom => exact absurd hle (by decide)
      | ph => exact absurd rfl hR
  | _, _, R, .appTy h₁ h₂ h₃, .appTy l₁ l₂, hR => by
    have ih₁ := lift_typing hS hσ₁ hσ₂ hψ h₁ l₁ hR
    have ih₂ := lift_typing hS hσ₁ hσ₂ hψ h₂ l₂ (by decide)
    exact .appCo ih₁ ih₂ (h₃.subst _) (h₃.subst _)
  | _, _, R, .tyConApp (T := T) (ts := ts) hT hsat hts hk, .tyConApp _ hph hargs, hR => by
    have ih := liftArgs_typing hS hσ₁ hσ₂ hψ (R := R) (T := _) hts 0 (by simpa using hph)
      (by simpa using hargs)
    have hk₁ := hk.subst σ₁
    have hk₂ := hk.subst σ₂
    rw [(hS.tyConKind_closed hT).subst_closed] at hk₁ hk₂
    refine .tyConAppCo hR hT ?_ ?_ hk₁ hk₂
    · rw [liftArgs_length]; simpa [Tms.length_subst] using hsat
    · have e : (List.range ts.length).map (fun j => S.roleAt R T (0 + j)) =
          S.tyConRolesX R T (liftArgs S O ψ σ₁ σ₂ R T 0 ts).length := by
        simp [Sig.tyConRolesX, liftArgs_length]
      rw [← e]; exact ih
  | _, _, R, .lit, .lit, _ => by
    simp only [lift, Tm.subst, (hS.litKind_closed _).subst_closed]
    exact .grefl .lit

theorem liftArgs_typing (hS : WfSig S) (hσ₁ : SubstOkTy S Γ σ₁ Δ) (hσ₂ : SubstOkTy S Γ σ₂ Δ)
    (hψ : ∀ i K R₀, Δ.varEntry i = some (.ty K) → O[i]? = some R₀ → R₀ ≠ .ph →
      ∃ γ, ψ[i]? = some γ ∧ CoTy S Γ .rel γ (σ₁ i) (K.subst σ₁) R₀ (K.subst σ₂) (σ₂ i))
    {R : Role} {T : TyCon} :
    ∀ {ts : Tms} {κs : List Tm}, TysK S Δ ts κs → ∀ (i : Nat),
      (∀ j t, ts.get? j = some t → S.roleAt R T (i + j) = .ph → ∀ σ : Nat → Tm, t.subst σ = t) →
      (∀ j t, ts.get? j = some t → S.roleAt R T (i + j) ≠ .ph →
        LiftOk S O t (S.roleAt R T (i + j))) →
      CosTy S Γ .rel (liftArgs S O ψ σ₁ σ₂ R T i ts) (ts.subst σ₁) (κs.map (·.subst σ₁))
        ((List.range ts.length).map fun j => S.roleAt R T (i + j)) (κs.map (·.subst σ₂))
        (ts.subst σ₂)
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (t := t) (κ := κ) h hs, i, hph, hargs => by
    have ih := liftArgs_typing hS hσ₁ hσ₂ hψ hs (i + 1)
      (fun j t' ht' => by
        have := hph (j + 1) t' (by simpa [Tms.get?] using ht')
        rwa [show i + (j + 1) = i + 1 + j by omega] at this)
      (fun j t' ht' => by
        have := hargs (j + 1) t' (by simpa [Tms.get?] using ht')
        rwa [show i + (j + 1) = i + 1 + j by omega] at this)
    have hfirst : CoTy S Γ .rel
        (match S.roleAt R T i with
         | .ph => .grefl .ph (t.subst σ₁)
         | R' => lift S O ψ σ₁ σ₂ R' t)
        (t.subst σ₁) (κ.subst σ₁) (S.roleAt R T i) (κ.subst σ₂) (t.subst σ₂) := by
      have hl := fun (hne : S.roleAt R T i ≠ .ph) => hargs 0 t rfl (by simpa using hne)
      cases hr : S.roleAt R T i with
      | ph =>
        have hc := hph 0 t rfl (by simpa using hr)
        have k₁ := h.subst_top hS hσ₁
        have k₂ := h.subst_top hS hσ₂
        rw [hc] at k₁ k₂ ⊢
        rw [k₁.unique k₂, hc]
        exact .grefl k₂
      | nom =>
        have := hl (by rw [hr]; decide)
        simp only [Nat.add_zero, hr] at this
        exact lift_typing hS hσ₁ hσ₂ hψ h this (by decide)
      | rep =>
        have := hl (by rw [hr]; decide)
        simp only [Nat.add_zero, hr] at this
        exact lift_typing hS hσ₁ hσ₂ hψ h this (by decide)
    simp only [liftArgs, Tms.subst, Tms.length, List.range_succ_map', Nat.add_zero, List.map_cons]
    refine .cons hfirst ?_
    simpa [Nat.add_assoc, Nat.add_comm 1] using ih

end

end

end DependentCore.FC
