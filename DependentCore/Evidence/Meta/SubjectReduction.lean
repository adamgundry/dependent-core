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

theorem Phase.isTy_rel_not_isPrf : ∀ (p q : Phase), p.IsTy → ¬ (p.rel q).IsPrf := by decide

theorem Phase.dyn_rel_not_isPrf : ∀ q : Phase, ¬ (Phase.dyn.rel q).IsPrf := by decide

theorem Phase.isPrf_rel_in : ∀ p q : Phase, p.IsPrf → q.IsPrf → PhaseIn q (p.rel q) := by
  decide

theorem Phase.prf_coe_rel_in : ∀ (p q : Phase), ¬ p.IsPrf → q.IsPrf → PhaseIn q (p.rel q).coe := by
  decide

mutual

theorem Step.preserve {S : Sig} {Γ : Tele} {t t' : Tm} :
    Step S Γ t t' → ∀ {q : Phase} {κ : Tm}, HasType S Γ q t κ → HasType S Γ q t' κ
  | .cx_cast h, _, _, ht => by
    cases ht with
    | cast h₁ h₂ hq => exact .cast (Step.preserve h h₁) h₂ hq
    | cast_prf hq h₁ h₂ hφ => exact .cast_prf hq (Step.preserve h h₁) h₂ hφ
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
      exact (hs a ha).dcast hq h h₀ (h₀'.phaseIn (Phase.pi_rel_in_all q)) had
  | .case hf hl, _, _, ht => by
    cases ht with
    | case h₀ _ _ _ _ hs => exact case_reduct_ty h₀ (hs _ (Alts.find?_mem _ _ hf)) hl
  | .dcase hf hl, _, _, ht => by
    cases ht with
    | dcase h₀ hq _ _ _ hs => exact dcase_reduct_ty hq h₀ (hs _ (Alts.find?_mem _ _ hf)) hl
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
    have hτA := hτ.phaseIn (Phase.isTy_rel_in_all p q hp)
    have hp' : ¬ p.IsPrf := by cases p <;> simp_all [Phase.IsTy, Phase.IsPrf]
    cases hf with
    | cast hv' hγ' hq =>
      obtain ⟨-, -, rfl, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
      simp only [Tm.quant.injEq] at e₂
      obtain ⟨-, rfl, rfl⟩ := e₂
      have hqc := Phase.coe_isPrf q
      have hγ0 := HasType.sym' (HasType.dom hqc hγ') hstar hstar hκ₁ hκ₂ hqc
      have happ := HasType.app hv' (HasType.cast hτ (hγ0.phaseIn (Phase.coe_rel_in p q hp' hq))
        (Phase.isTy_rel_not_isPrf p q hp))
      exact .cast happ (.inst_ty hqc hp hγ' (.coh hqc (HasType.refl' hτA hqc) hγ0)) hq
    | cast_prf hq hv' hγ' hφ =>
      obtain ⟨-, -, rfl, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
      simp only [Tm.quant.injEq] at e₂
      obtain ⟨-, rfl, rfl⟩ := e₂
      have hγ0 := HasType.sym' (HasType.dom hq hγ') hstar hstar hκ₁ hκ₂ hq
      have happ := HasType.app hv' (HasType.cast hτ (hγ0.phaseIn (Phase.prf_coe_rel_in p q hp' hq))
        (Phase.isTy_rel_not_isPrf p q hp))
      exact .cast_prf hq happ (.inst_ty hq hp hγ' (.coh hq (HasType.refl' hτA hq) hγ0))
        (hφ.quant_inv.subst _)
  | .cpush (p := p) hp _ hγ, q, _, ht => by
    obtain ⟨A, B, hf, hη, rfl⟩ := ht.app_inv
    have hS := hγ.wfSig
    obtain ⟨-, -, -, -, hq₁, hq₂⟩ := hγ.sanity.eqTy_inv
    obtain ⟨-, -, hφ₁, hτ₁⟩ := hq₁.quant_inv
    obtain ⟨-, -, hφ₂, -⟩ := hq₂.quant_inv
    have hpφ₁ := (WfCtx.snoc_inv hτ₁.wfCtx).2 hp
    have hstar : HasType S Γ .all .star .star := .star hγ.wfCtx
    have hirr := (Phase.rel_isPrf_of_isPrf p q hp).phaseIn_irr
    cases hf with
    | cast hv' hγ' hq =>
      obtain ⟨-, -, rfl, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
      simp only [Tm.quant.injEq] at e₂
      obtain ⟨-, rfl, rfl⟩ := e₂
      have hqc := Phase.coe_isPrf q
      have hγ0 := HasType.sym' (HasType.dom hqc hγ') hstar hstar hφ₁ hφ₂ hqc
      have hη₁ := HasType.cast_prf (Phase.rel_isPrf_of_isPrf p q hp) hη
        (hγ0.phaseIn (Phase.coe_rel_in_prf p q hp hq)) hpφ₁
      exact .cast (HasType.app hv' hη₁)
        (.inst_prf hqc hp hγ' (hη₁.phaseIn hirr) (hη.phaseIn hirr)) hq
    | cast_prf hq hv' hγ' hφ =>
      obtain ⟨-, -, rfl, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
      simp only [Tm.quant.injEq] at e₂
      obtain ⟨-, rfl, rfl⟩ := e₂
      have hγ0 := HasType.sym' (HasType.dom hq hγ') hstar hstar hφ₁ hφ₂ hq
      have hη₁ := HasType.cast_prf (Phase.rel_isPrf_of_isPrf p q hp) hη
        (hγ0.phaseIn (Phase.isPrf_rel_in p q hp hq)) hpφ₁
      exact .cast_prf hq (HasType.app hv' hη₁)
        (.inst_prf hq hp hγ' (hη₁.phaseIn hirr) (hη.phaseIn hirr)) (hφ.quant_inv.subst _)
  | .push (γ := γ) (κ₁ := κ₁) (κ₂ := κ₂) (τ₁ := τ₁) (τ₂ := τ₂) _ hγ, q, _, ht => by
    obtain ⟨A, B, hf, ht₀, rfl⟩ := ht.app_inv
    have hS := hγ.wfSig
    obtain ⟨-, -, -, -, hq₁, hq₂⟩ := hγ.sanity.eqTy_inv
    obtain ⟨-, -, hκ₁, hτ₁⟩ := hq₁.quant_inv
    obtain ⟨-, -, hκ₂, hτ₂⟩ := hq₂.quant_inv
    have hstar : HasType S Γ .all .star .star := .star hγ.wfCtx
    -- runtime variables do not occur in the codomains
    have n₁ := hτ₁.not_occ_dyn0
    have n₂ := hτ₂.not_occ_dyn0
    have hcod : ∀ {q' a b}, q'.IsPrf →
        HasType S Γ q' γ (Tm.eqTy a b (.quant .dyn κ₁ τ₁) (.quant .dyn κ₂ τ₂)) →
        HasType S Γ q' (.right γ) (Tm.eqTy .star .star (τ₁.subst1 .star) (τ₂.subst1 .star)) := by
      intro q' a b hq' h
      apply HasType.cod hq'
      rw [Tm.arr, Tm.arr, ← Tm.eq_shift_of_not_occ0 n₁, ← Tm.eq_shift_of_not_occ0 n₂]
      exact h
    have hd : ¬ Phase.dyn.IsPrf := by decide
    cases hf with
    | cast hv' hγ' hq =>
      obtain ⟨-, -, rfl, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
      simp only [Tm.quant.injEq] at e₂
      obtain ⟨-, rfl, rfl⟩ := e₂
      have hqc := Phase.coe_isPrf q
      have hγ0 := HasType.sym' (HasType.dom hqc hγ') hstar hstar hκ₁ hκ₂ hqc
      have happ := HasType.app hv' (HasType.cast ht₀ (hγ0.phaseIn (Phase.coe_rel_in .dyn q hd hq))
        (Phase.dyn_rel_not_isPrf q))
      rw [Tm.subst1_irrel n₁ _ .star] at happ
      rw [Tm.subst1_irrel n₂ _ .star]
      exact .cast happ (hcod hqc hγ') hq
    | cast_prf hq hv' hγ' hφ =>
      obtain ⟨-, -, rfl, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
      simp only [Tm.quant.injEq] at e₂
      obtain ⟨-, rfl, rfl⟩ := e₂
      have hγ0 := HasType.sym' (HasType.dom hq hγ') hstar hstar hκ₁ hκ₂ hq
      have happ := HasType.app hv' (HasType.cast ht₀ (hγ0.phaseIn (Phase.prf_coe_rel_in .dyn q hd hq))
        (Phase.dyn_rel_not_isPrf q))
      rw [Tm.subst1_irrel n₁ _ .star] at happ
      have hφ' := hφ.quant_inv.subst (Vec.snoc .nil .star).toSubst
      rw [Tm.subst1_irrel n₂ _ .star]
      exact .cast_prf hq happ (hcod hq hγ') hφ'
  | .coe _ h₁ h₂, q, _, ht => by
    have hS := h₁.wfSig
    cases ht with
    | cast hin hγ' hq =>
      cases hin with
      | cast hv' hγ₀ _ =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Tm.eqTy_inj (HasType.unique hS h₁ hγ₀)
        obtain ⟨-, rfl, -, rfl⟩ := Tm.eqTy_inj (HasType.unique hS h₂ hγ')
        obtain ⟨-, -, -, -, hK, hK'⟩ := hγ₀.sanity.eqTy_inv
        obtain ⟨-, -, -, -, -, hR⟩ := hγ'.sanity.eqTy_inv
        exact .cast hv' (HasType.trans' hγ₀ hγ' (.star hv'.wfCtx) (.star hv'.wfCtx)
          (.star hv'.wfCtx) hK hK' hR (Phase.coe_isPrf q)) hq
      | cast_prf hq' => exact absurd hq' hq
    | cast_prf hq hin hγ' hφ =>
      cases hin with
      | cast _ _ hq' => exact absurd hq hq'
      | cast_prf _ hv' hγ₀ _ =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Tm.eqTy_inj (HasType.unique hS h₁ hγ₀)
        obtain ⟨-, rfl, -, rfl⟩ := Tm.eqTy_inj (HasType.unique hS h₂ hγ')
        obtain ⟨-, -, -, -, hK, hK'⟩ := hγ₀.sanity.eqTy_inv
        obtain ⟨-, -, -, -, -, hR⟩ := hγ'.sanity.eqTy_inv
        exact .cast_prf hq hv' (HasType.trans' hγ₀ hγ' (.star hv'.wfCtx) (.star hv'.wfCtx)
          (.star hv'.wfCtx) hK hK' hR hq) hφ

theorem KStep.preserve {S : Sig} {Γ : Tele} {t t' : Tm} :
    KStep S Γ t t' → ∀ {q : Phase} {κ : Tm}, HasType S Γ q t κ → HasType S Γ q t' κ
  | .kpush hγ hm hτ hυ ha, _, _, ht => by
    have hS := hγ.wfSig
    cases ht with
    | cast hscr hγ' hq =>
      obtain ⟨-, -, rfl, rfl⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
      exact kpush_ty hscr hq hγ' hm hτ hυ ha
    | cast_prf hq hscr _ _ =>
      -- data constructors are not proofs
      obtain ⟨F, hF⟩ := HasType.apps_head _ _ rfl hscr
      obtain ⟨p, D, params, fields, hm', -, hp⟩ := hF.con_inv
      obtain ⟨hne, -⟩ := hS.entry hm'
      exact absurd (hq.of_phaseIn' hp) hne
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
