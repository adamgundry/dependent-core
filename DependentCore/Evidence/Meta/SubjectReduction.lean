import DependentCore.Evidence.Meta.Reducts

/-!
# Subject reduction

Theorem "Subject reduction": if `Γ ⊢ ρ :^ψ τ` and `ρ ⟶ᵏᵖᵘˢʰ ρ'` then
`Γ ⊢ ρ' :^ψ τ`, for the repaired rules of `DependentCore.Evidence.Typing`.
-/

namespace DependentCore.Evidence

theorem DCastAlts.ne_nil {γ s' : Tm} {as as' : Alts} (h : DCastAlts γ s' as as') (hne : as ≠ .nil) :
    as' ≠ .nil := by
  cases h with
  | nil => exact absurd rfl hne
  | cons => simp

theorem DCastAlts.mem {γ s' : Tm} : ∀ {as as' : Alts}, DCastAlts γ s' as as' →
    ∀ {a' : Alt}, a' ∈ as'.toList → ∃ a ∈ as.toList, DCastAlt γ s' a a'
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons ha hs, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, ha⟩
    · obtain ⟨a, hm, had⟩ := DCastAlts.mem hs h
      exact ⟨a, List.mem_cons_of_mem _ hm, had⟩

theorem DCastAlts.find? {γ s' : Tm} {K : Name} : ∀ {as as' : Alts}, DCastAlts γ s' as as' →
    (∃ Δ b, as.find? K = some (Δ, b)) → ∃ Δ b, as'.find? K = some (Δ, b)
  | _, _, .nil, h => h
  | _, _, .cons ha hs, ⟨Δ, b, h⟩ => by
    cases ha with
    | mk =>
      simp only [Alts.find?] at h ⊢
      split at h
      · rename_i hK; exact ⟨_, _, by rw [if_pos hK]⟩
      · rename_i hK; simp only [hK, if_false]; exact DCastAlts.find? hs ⟨Δ, b, h⟩

theorem Phase.isTy_rel_ne_prf (p q : Phase) (hp : p.IsTy) : p.rel q ≠ .prf :=
  Phase.rel_ne_prf p q (by cases p <;> simp_all [Phase.IsTy])

theorem Phase.dyn_rel_ne_prf (q : Phase) : Phase.dyn.rel q ≠ .prf := by cases q <;> simp [Phase.rel]

mutual

theorem Step.preserve {S : Sig} {Γ : Tele} {t t' : Tm} :
    Step S Γ t t' → ∀ {q : Phase} {κ : Tm}, HasType S Γ q t κ → HasType S Γ q t' κ
  | .cx_cast h, _, _, ht => by
    cases ht with
    | cast h₁ h₂ hq => exact .cast (Step.preserve h h₁) h₂ hq
    | cast_prf h₁ h₂ hφ => exact .cast_prf (Step.preserve h h₁) h₂ hφ
  | .cx_app h, _, _, ht => by
    obtain ⟨A, B, h₁, h₂, rfl⟩ := ht.app_inv
    exact .app (Step.preserve h h₁) h₂
  | .cx_case h, _, _, ht => by
    cases ht with
    | case h₀ hq hne hD hex hs => exact .case (KStep.preserve h h₀) hq hne hD hex hs
  | .cx_dcase h hd, q, _, ht => by
    cases ht with
    | dcase h₀ hq hne hD hex hs =>
      have h₀' := KStep.preserve h h₀
      refine .dcase h₀' hq (hd.ne_nil hne) hD (fun K hK => hd.find? (hex K hK)) fun a' ha' => ?_
      obtain ⟨a, ha, had⟩ := hd.mem ha'
      exact (hs a ha).dcast h (h₀.phaseIn (Phase.pi_rel_in_all q))
        (h₀'.phaseIn (Phase.pi_rel_in_all q)) had
  | .case hf hl, _, _, ht => by
    cases ht with
    | case h₀ _ _ _ _ hs => exact case_reduct_ty h₀ (hs _ (Alts.find?_mem _ _ hf)) hl
  | .dcase hf hl, _, _, ht => by
    cases ht with
    | dcase h₀ _ _ _ _ hs => exact dcase_reduct_ty h₀ (hs _ (Alts.find?_mem _ _ hf)) hl
  | .defn hm _, _, _, ht => by
    cases ht with
    | fn hm' hv hp =>
      have hS := hv.wfCtx.wfSig
      obtain ⟨hfn, hbody⟩ := hS.entry hm
      obtain ⟨rfl, rfl, rfl⟩ := hS.fn_unique hfn hm'
      exact ((hbody.weaken_nil hv.wfCtx).phaseIn hp).instantiate hv
  | .beta, _, _, ht => by
    obtain ⟨A, B, h₁, h₂, rfl⟩ := ht.app_inv
    obtain ⟨τ, -, hb, e⟩ := h₁.lam_inv
    simp only [Tm.quant.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact hb.instantiate1 h₂
  | .tpush (p := p) hp _ hγ, q, _, ht => by
    obtain ⟨A, B, hf, hτ, rfl⟩ := ht.app_inv
    have hS := hγ.wfSig
    obtain ⟨-, -, -, -, hq₁, hq₂⟩ := hγ.sanity.eqTy_inv
    obtain ⟨-, -, hκ₁, -⟩ := hq₁.quant_inv
    obtain ⟨-, -, hκ₂, -⟩ := hq₂.quant_inv
    have hstar : HasType S Γ .all .star .star := .star hγ.wfCtx
    have hγ0 := HasType.sym' (HasType.dom hγ) hstar hstar hκ₁ hκ₂
    cases hf with
    | cast hv' hγ' hq =>
      obtain ⟨-, -, rfl, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
      simp only [Tm.quant.injEq] at e₂
      obtain ⟨-, rfl, rfl⟩ := e₂
      have hτA := hτ.phaseIn (Phase.isTy_rel_in_all p q hp)
      have happ := HasType.app hv' (HasType.cast hτ hγ0 (Phase.isTy_rel_ne_prf p q hp))
      exact .cast happ (.inst_ty hp hγ (.coh (HasType.refl' hτA) hγ0)) hq
    | cast_prf hv' hγ' hφ =>
      obtain ⟨-, -, rfl, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
      simp only [Tm.quant.injEq] at e₂
      obtain ⟨-, rfl, rfl⟩ := e₂
      have hτA := hτ.phaseIn (Phase.isTy_rel_in_all p .prf hp)
      have happ := HasType.app hv' (HasType.cast hτ hγ0 (Phase.isTy_rel_ne_prf p .prf hp))
      exact .cast_prf happ (.inst_ty hp hγ (.coh (HasType.refl' hτA) hγ0))
        (hφ.quant_inv.subst _)
  | .cpush _ hγ, q, _, ht => by
    obtain ⟨A, B, hf, hη, rfl⟩ := ht.app_inv
    have hS := hγ.wfSig
    obtain ⟨-, -, -, -, hq₁, hq₂⟩ := hγ.sanity.eqTy_inv
    obtain ⟨-, -, hφ₁, hτ₁⟩ := hq₁.quant_inv
    obtain ⟨-, -, hφ₂, -⟩ := hq₂.quant_inv
    have hpφ₁ := (WfCtx.snoc_inv hτ₁.wfCtx).2 rfl
    have hstar : HasType S Γ .all .star .star := .star hγ.wfCtx
    have hγ0 := HasType.sym' (HasType.dom hγ) hstar hstar hφ₁ hφ₂
    have hη' : HasType S Γ .prf _ _ := hη
    cases hf with
    | cast hv' hγ' hq =>
      obtain ⟨-, -, rfl, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
      simp only [Tm.quant.injEq] at e₂
      obtain ⟨-, rfl, rfl⟩ := e₂
      have hη₁ := HasType.cast_prf hη' hγ0 hpφ₁
      exact .cast (HasType.app hv' hη₁) (.inst_prf hγ hη₁ hη') hq
    | cast_prf hv' hγ' hφ =>
      obtain ⟨-, -, rfl, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
      simp only [Tm.quant.injEq] at e₂
      obtain ⟨-, rfl, rfl⟩ := e₂
      have hη₁ := HasType.cast_prf hη' hγ0 hpφ₁
      exact .cast_prf (HasType.app hv' hη₁) (.inst_prf hγ hη₁ hη') (hφ.quant_inv.subst _)
  | .push (γ := γ) (κ₁ := κ₁) (κ₂ := κ₂) (τ₁ := τ₁) (τ₂ := τ₂) _ hγ, q, _, ht => by
    obtain ⟨A, B, hf, ht₀, rfl⟩ := ht.app_inv
    have hS := hγ.wfSig
    obtain ⟨-, -, -, -, hq₁, hq₂⟩ := hγ.sanity.eqTy_inv
    obtain ⟨-, -, hκ₁, hτ₁⟩ := hq₁.quant_inv
    obtain ⟨-, -, hκ₂, hτ₂⟩ := hq₂.quant_inv
    have hstar : HasType S Γ .all .star .star := .star hγ.wfCtx
    have hγ0 := HasType.sym' (HasType.dom hγ) hstar hstar hκ₁ hκ₂
    -- runtime variables do not occur in the codomains
    have n₁ := hτ₁.not_occ_dyn0
    have n₂ := hτ₂.not_occ_dyn0
    have hcod : HasType S Γ .prf (.right γ) (Tm.eqTy .star .star (τ₁.subst1 .star) (τ₂.subst1 .star)) := by
      apply HasType.cod
      rw [Tm.arr, Tm.arr, ← Tm.eq_shift_of_not_occ0 n₁, ← Tm.eq_shift_of_not_occ0 n₂]
      exact hγ
    cases hf with
    | cast hv' hγ' hq =>
      obtain ⟨-, -, rfl, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
      simp only [Tm.quant.injEq] at e₂
      obtain ⟨-, rfl, rfl⟩ := e₂
      have happ := HasType.app hv' (HasType.cast ht₀ hγ0 (Phase.dyn_rel_ne_prf q))
      rw [Tm.subst1_irrel n₁ _ .star] at happ
      rw [Tm.subst1_irrel n₂ _ .star]
      exact .cast happ hcod hq
    | cast_prf hv' hγ' hφ =>
      obtain ⟨-, -, rfl, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
      simp only [Tm.quant.injEq] at e₂
      obtain ⟨-, rfl, rfl⟩ := e₂
      have happ := HasType.app hv' (HasType.cast ht₀ hγ0 (Phase.dyn_rel_ne_prf .prf))
      rw [Tm.subst1_irrel n₁ _ .star] at happ
      have hφ' := hφ.quant_inv.subst (Vec.snoc .nil .star).toSubst
      rw [Tm.subst1_irrel n₂ _ .star]
      exact .cast_prf happ hcod hφ'
  | .coe _ h₁ h₂, _, _, ht => by
    have hS := h₁.wfSig
    cases ht with
    | cast hin hγ' hq =>
      cases hin with
      | cast hv' hγ₀ _ =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Tm.eqTy_inj (HasType.unique hS h₁ hγ₀)
        obtain ⟨-, rfl, -, rfl⟩ := Tm.eqTy_inj (HasType.unique hS h₂ hγ')
        obtain ⟨-, -, -, -, hK, hK'⟩ := hγ₀.sanity.eqTy_inv
        obtain ⟨-, -, -, -, -, hR⟩ := hγ'.sanity.eqTy_inv
        exact .cast hv' (HasType.trans' h₁ h₂ (.star hv'.wfCtx) (.star hv'.wfCtx)
          (.star hv'.wfCtx) hK hK' hR) hq
      | cast_prf => exact absurd rfl hq
    | cast_prf hin hγ' hφ =>
      cases hin with
      | cast _ _ hq => exact absurd rfl hq
      | cast_prf hv' hγ₀ _ =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Tm.eqTy_inj (HasType.unique hS h₁ hγ₀)
        obtain ⟨-, rfl, -, rfl⟩ := Tm.eqTy_inj (HasType.unique hS h₂ hγ')
        obtain ⟨-, -, -, -, hK, hK'⟩ := hγ₀.sanity.eqTy_inv
        obtain ⟨-, -, -, -, -, hR⟩ := hγ'.sanity.eqTy_inv
        exact .cast_prf hv' (HasType.trans' h₁ h₂ (.star hv'.wfCtx) (.star hv'.wfCtx)
          (.star hv'.wfCtx) hK hK' hR) hφ

theorem KStep.preserve {S : Sig} {Γ : Tele} {t t' : Tm} :
    KStep S Γ t t' → ∀ {q : Phase} {κ : Tm}, HasType S Γ q t κ → HasType S Γ q t' κ
  | .kpush hγ hm hτ hυ ha, _, _, ht => by
    have hS := hγ.wfSig
    cases ht with
    | cast hscr hγ' _ =>
      obtain ⟨-, -, rfl, rfl⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
      exact kpush_ty hscr hγ hm hτ hυ ha
    | cast_prf hscr _ _ =>
      -- data constructors are not proofs
      obtain ⟨F, hF⟩ := HasType.apps_head _ _ rfl hscr
      obtain ⟨p, D, params, fields, hm', -, hp⟩ := hF.con_inv
      obtain ⟨hne, -⟩ := hS.entry hm'
      cases hp
      exact absurd rfl hne
  | .on h, _, _, ht => Step.preserve h ht

end

/-- **Subject reduction.**  Reduction preserves types. -/
theorem subject_reduction {S : Sig} {Γ : Tele} {q : Phase} {t t' κ : Tm}
    (h : HasType S Γ q t κ) (hs : Step S Γ t t') : HasType S Γ q t' κ :=
  hs.preserve h

/-- Subject reduction for the reduction of case scrutinees. -/
theorem subject_reduction_kpush {S : Sig} {Γ : Tele} {q : Phase} {t t' κ : Tm}
    (h : HasType S Γ q t κ) (hs : KStep S Γ t t') : HasType S Γ q t' κ :=
  hs.preserve h

/-- Subject reduction for many steps. -/
theorem subject_reduction_steps {S : Sig} {Γ : Tele} {q : Phase} {t t' κ : Tm}
    (h : HasType S Γ q t κ) (hs : Steps S Γ t t') : HasType S Γ q t' κ := by
  induction hs with
  | refl => exact h
  | trans st _ ih => exact ih (st.preserve h)

end DependentCore.Evidence
