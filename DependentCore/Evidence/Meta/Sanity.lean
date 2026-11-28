import DependentCore.Evidence.Meta.Derived

/-!
# Sanity conditions

The type of a well-typed expression is a well-kinded type:
if `Γ ⊢ ρ :^ψ κ` then `Γ ⊢ κ :^∀ *` (Lemma "Sanity conditions").
-/

namespace DependentCore.Evidence

/-! ## Instantiation for static judgments -/

/-- A generalisation of `HasType.instantiate`: the judgment may be at a phase
`r` other than the phase `q` at which the vector was checked, provided every
use of a variable at a phase reachable from `r` is justified. -/
theorem HasType.instantiateAt {S : Sig} {Γ Δ : Tele} {q r : Phase} {δ : Vec} {t κ : Tm}
    (h : HasType S (Γ.append Δ) r t κ) (hv : VecTy S Γ δ (Δ.rel q))
    (hrq : ∀ p q', Phase.Reach r q' → PhaseIn p q' → PhaseIn (p.rel q) q') :
    HasType S Γ r (t.subst δ.toSubst) (κ.subst δ.toSubst) := by
  have hlen : δ.length = Δ.length := by rw [hv.length, Tele.length_rel]
  have hΓ := hv.wfCtx
  have hσ : SubstOK S r Γ δ.toSubst (Γ.append Δ) := by
    intro i p T hl Θ hw q' hr hp
    apply HasType.weaken _ hw
    by_cases hi : i < Δ.length
    · exact (hv.lookup hl hi).phaseIn (hrq _ _ hr hp)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + Δ.length := ⟨i - Δ.length, by omega⟩
      obtain ⟨T₀, hl₀, rfl⟩ := Lookup.append_inv Δ hl (by omega)
      rw [← hlen, Vec.toSubst_add, Tm.shift_subst_toSubst]
      simp only [Nat.add_sub_cancel] at hl₀
      exact .var hΓ hl₀ hp
  simpa using HasType.substGen hσ hΓ h .nil rfl (Phase.Reach.refl r)

theorem Phase.rel_reach_all : ∀ (q p q' : Phase), Phase.Reach .all q' → PhaseIn p q' →
    PhaseIn (p.rel q) q' := by decide

theorem HasType.instantiateStatic {S : Sig} {Γ Δ : Tele} {q : Phase} {δ : Vec} {t κ : Tm}
    (h : HasType S (Γ.append Δ) .all t κ) (hv : VecTy S Γ δ (Δ.rel q)) :
    HasType S Γ .all (t.subst δ.toSubst) (κ.subst δ.toSubst) :=
  h.instantiateAt hv (Phase.rel_reach_all q)

theorem HasType.instantiate1Static {S : Sig} {Γ : Tele} {p q : Phase} {κ' t κ s : Tm}
    (h : HasType S (.snoc Γ p κ') .all t κ) (hs : HasType S Γ (p.rel q) s κ') :
    HasType S Γ .all (t.subst1 s) (κ.subst1 s) :=
  HasType.instantiateStatic (Δ := .snoc .nil p κ') h
    (.snoc (.nil hs.wfCtx) (by simpa [Vec.toSubst, Tm.subst_var] using hs))

/-- Runtime variables can be removed from static judgments. -/
theorem HasType.strengthen_dyn {S : Sig} {Γ : Tele} {κ' t κ : Tm}
    (h : HasType S (.snoc Γ .dyn κ') .all t κ) :
    HasType S Γ .all (t.subst1 .star) (κ.subst1 .star) := by
  have hΓ := h.wfCtx.snoc_inv.1.wfCtx
  have hσ : SubstOK S .all Γ (Vec.snoc .nil Tm.star).toSubst (.snoc Γ .dyn κ') := by
    intro i p T hl Θ hw q' hr hp
    cases hl with
    | here => cases hp; simp [Phase.Reach] at hr
    | there hl' =>
      rename_i j T₀
      show HasType S _ q' ((Tm.var j).shift Θ.length) (((T₀.shift 1).subst _).shift Θ.length)
      rw [Tm.shift1_subst_single]
      exact (HasType.var hΓ hl' hp).weaken hw
  simpa using HasType.substGen hσ hΓ h .nil rfl (Phase.Reach.refl _)

/-! ## Telescoped coercions as substitutions -/

theorem TelcoTy.lookup {S : Sig} {Γ : Tele} {q₀ : Phase} (left : Bool) : ∀ {ω : Telco} {Δ : Tele},
    TelcoTy S Γ q₀ ω Δ → ∀ {i : Nat} {p : Phase} {T : Tm}, Lookup (Γ.append Δ) i p T → i < Δ.length →
    ∀ q', Phase.Reach .all q' → PhaseIn p q' →
    HasType S Γ q' ((if left then ω.lefts else ω.rights).toSubst i)
      (T.subst (if left then ω.lefts else ω.rights).toSubst)
  | _, _, .nil _, _, _, _, _, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | _, _, .ty (p := p₀) hω hp₀ hγ hτ hυ, i, p, T, hl, hi, q', hr, hp => by
    simp only [Tele.append_snoc] at hl
    cases hl with
    | here =>
      rw [Tm.shift_subst]
      have : q' = .all := by
        cases p₀ <;> simp [Phase.IsTy] at hp₀ <;> cases hp <;> simp_all [Phase.Reach]
      subst this
      cases left
      · simpa [Telco.rights, Vec.toSubst] using hυ
      · simpa [Telco.lefts, Vec.toSubst] using hτ
    | there hl' =>
      have ih := TelcoTy.lookup left hω hl' (by simp at hi; omega) q' hr hp
      rw [Tm.shift_subst]
      cases left
      · simpa [Telco.rights, Vec.toSubst] using ih
      · simpa [Telco.lefts, Vec.toSubst] using ih
  | _, _, .prf (p := p₀) hω hp₀ h₁ h₂, i, p, T, hl, hi, q', hr, hp => by
    simp only [Tele.append_snoc] at hl
    cases hl with
    | here =>
      rw [Tm.shift_subst]
      have : q' = .irr := by
        cases p₀ <;> simp [Phase.IsPrf] at hp₀ <;> cases hp <;> simp_all [Phase.Reach]
      subst this
      cases left
      · simpa [Telco.rights, Vec.toSubst] using h₂
      · simpa [Telco.lefts, Vec.toSubst] using h₁
    | there hl' =>
      have ih := TelcoTy.lookup left hω hl' (by simp at hi; omega) q' hr hp
      rw [Tm.shift_subst]
      cases left
      · simpa [Telco.rights, Vec.toSubst] using ih
      · simpa [Telco.lefts, Vec.toSubst] using ih
  | _, _, .dyn hω, i, p, T, hl, hi, q', hr, hp => by
    simp only [Tele.append_snoc] at hl
    cases hl with
    | here => cases hp; simp [Phase.Reach] at hr
    | there hl' =>
      have ih := TelcoTy.lookup left hω hl' (by simp at hi; omega) q' hr hp
      rw [Tm.shift_subst]
      cases left
      · simpa [Telco.rights, Vec.toSubst] using ih
      · simpa [Telco.lefts, Vec.toSubst] using ih

/-- Substituting either side of a telescoped coercion into a static judgment. -/
theorem HasType.telco {S : Sig} {Γ Δ : Tele} {q : Phase} {ω : Telco} {t κ : Tm} (left : Bool)
    (h : HasType S (Γ.append Δ) .all t κ) (hω : TelcoTy S Γ q ω Δ) :
    HasType S Γ .all (t.subst (if left then ω.lefts else ω.rights).toSubst)
      (κ.subst (if left then ω.lefts else ω.rights).toSubst) := by
  have hΓ := hω.wfCtx
  have hlen : (if left then ω.lefts else ω.rights).length = Δ.length := by
    cases left <;> simp [hω.lefts_length, hω.rights_length]
  have hσ : SubstOK S .all Γ (if left then ω.lefts else ω.rights).toSubst (Γ.append Δ) := by
    intro i p T hl Θ hw q' hr hp
    apply HasType.weaken _ hw
    by_cases hi : i < Δ.length
    · exact hω.lookup left hl hi q' hr hp
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + Δ.length := ⟨i - Δ.length, by omega⟩
      obtain ⟨T₀, hl₀, rfl⟩ := Lookup.append_inv Δ hl (by omega)
      rw [← hlen, Vec.toSubst_add, Tm.shift_subst_toSubst]
      simp only [Nat.add_sub_cancel] at hl₀
      exact .var hΓ hl₀ hp
  simpa using HasType.substGen hσ hΓ h .nil rfl (Phase.Reach.refl _)

/-! ## Kinds of context entries and signature entries -/

theorem WfCtx.lookup_kind {S : Sig} : ∀ {Γ : Tele} {i : Nat} {p : Phase} {κ : Tm},
    WfCtx S Γ → Lookup Γ i p κ → HasType S Γ .all κ .star
  | .snoc Γ p' κ', _, _, _, hΓ, .here => by
    simpa using (WfCtx.snoc_inv hΓ).1.weaken1 hΓ
  | .snoc Γ p' κ', _, _, _, hΓ, .there hl => by
    simpa using (WfCtx.lookup_kind (WfCtx.snoc_inv hΓ).1.wfCtx hl).weaken1 hΓ

theorem HasType.discharge_kind {S : Sig} {Γ : Tele} : ∀ {Δ : Tele} {τ : Tm},
    HasType S (Γ.append Δ) .all τ .star → HasType S Γ .all (Δ.discharge τ) .star
  | .nil, _, h => h
  | .snoc Δ p κ, τ, h => by
    have hw := h.wfCtx
    simp only [Tele.append_snoc] at hw
    exact HasType.discharge_kind (Δ := Δ) (.quant (WfCtx.snoc_inv hw).1 h)

theorem HasType.eqKind_kind {S : Sig} {Γ : Tele} (hΓ : WfCtx S Γ) :
    HasType S Γ .all Tm.eqKind .star := by
  have h₁ : WfCtx S (.snoc Γ .all .star) := .ty (.star hΓ) (by decide)
  have h₂ : WfCtx S (.snoc (.snoc Γ .all .star) .all .star) := .ty (.star h₁) (by decide)
  have hv₁ : HasType S (.snoc (.snoc Γ .all .star) .all .star) .all (.var 1) .star :=
    .var h₂ (.there .here) (.refl _)
  have h₃ : WfCtx S (.snoc (.snoc (.snoc Γ .all .star) .all .star) .dyn (.var 1)) :=
    .ty hv₁ (by decide)
  have hv₁' : HasType S (.snoc (.snoc (.snoc Γ .all .star) .all .star) .dyn (.var 1)) .all
      (.var 1) .star := .var h₃ (.there .here) (.refl _)
  have h₄ : WfCtx S (.snoc (.snoc (.snoc (.snoc Γ .all .star) .all .star) .dyn (.var 1)) .dyn
      (.var 1)) := .ty hv₁' (by decide)
  exact .quant (.star hΓ) (.quant (.star h₁) (.quant hv₁ (.quant hv₁' (.star h₄))))

theorem AltTy.tau_kind {S : Sig} {Γ : Tele} {q : Phase} {a : Alt} {υ τ : Tm} :
    AltTy S Γ q a υ τ → HasType S Γ .all τ .star
  | .alt _ _ _ hτ _ => hτ

theorem DAltTy.tau_kind {S : Sig} {Γ : Tele} {q : Phase} {a : Alt} {s υ τ : Tm} :
    DAltTy S Γ q a s υ τ → HasType S Γ .all τ .star
  | .dalt _ _ _ hτ _ => hτ

/-! ## The sanity lemma -/

theorem HasType.sanity {S : Sig} {Γ : Tele} {q : Phase} {t κ : Tm} :
    HasType S Γ q t κ → HasType S Γ .all κ .star
  | .var hΓ hl _ => hΓ.lookup_kind hl
  | .tycon hΓ hm => by
    obtain ⟨-, hctx⟩ := hΓ.wfSig.entry hm
    have := HasType.discharge_kind (Γ := .nil) (Δ := _) (τ := .star) (by simpa using HasType.star hctx)
    simpa using this.weaken_nil hΓ
  | .con hΓ hm _ => by
    obtain ⟨-, -, -, hty⟩ := hΓ.wfSig.entry hm
    have := HasType.discharge_kind (Γ := .nil) (by simpa using hty)
    simpa using this.weaken_nil hΓ
  | .fn hm hv _ => by
    obtain ⟨-, hty⟩ := hv.wfCtx.wfSig.entry hm
    have := (hty.weaken_nil hv.wfCtx).instantiateStatic hv
    simpa using this
  | .app h₁ h₂ => by
    obtain ⟨-, -, -, hκ₂⟩ := h₁.sanity.quant_inv
    simpa using hκ₂.instantiate1Static h₂
  | .quant h _ => .star h.wfCtx
  | .cast _ h₂ _ => (h₂.sanity.eqTy_inv).2.2.2.2.2
  | .star hΓ => .star hΓ
  | .eq hΓ => HasType.eqKind_kind hΓ
  | .lam _ h => .quant h.wfCtx.snoc_inv.1 h.sanity
  | .case _ _ hne _ _ hs => by
    obtain ⟨a, ha⟩ := Alts.exists_mem hne
    exact (hs a ha).tau_kind
  | .dcase _ _ hne _ _ hs => by
    obtain ⟨a, ha⟩ := Alts.exists_mem hne
    exact (hs a ha).tau_kind
  | .resp _ hω hτ => by
    have hκ := hτ.sanity
    exact HasType.eqTy (by simpa using hκ.telco true hω) (by simpa using hκ.telco false hω)
      (by simpa using hτ.telco true hω) (by simpa using hτ.telco false hω)
  | .left _ _ hτ hυ _ _ => HasType.eqTy hτ.sanity hυ.sanity hτ hυ
  | .right _ _ hτ hυ _ _ => HasType.eqTy hτ.sanity hυ.sanity hτ hυ
  | .dom _ h => by
    obtain ⟨-, -, -, -, h₁, h₂⟩ := h.sanity.eqTy_inv
    obtain ⟨-, -, hκ₁, -⟩ := h₁.quant_inv
    obtain ⟨-, -, hκ₂, -⟩ := h₂.quant_inv
    exact HasType.eqTy (.star h.wfCtx) (.star h.wfCtx) hκ₁ hκ₂
  | .cod _ h => by
    obtain ⟨-, -, -, -, h₁, h₂⟩ := h.sanity.eqTy_inv
    obtain ⟨-, -, -, hτ₁⟩ := h₁.quant_inv
    obtain ⟨-, -, -, hτ₂⟩ := h₂.quant_inv
    have e₁ := hτ₁.strengthen_dyn
    have e₂ := hτ₂.strengthen_dyn
    simp only [Tm.shift1_subst1] at e₁ e₂
    exact HasType.eqTy (.star h.wfCtx) (.star h.wfCtx) (by simpa using e₁) (by simpa using e₂)
  | .ax _ hΓ hm => by
    obtain ⟨-, hty⟩ := hΓ.wfSig.entry hm
    simpa using hty.weaken_nil hΓ
  | .app_ty (p := p) (υ₁ := υ₁) (υ₂ := υ₂) (κ₁ := κ₁) (κ₂ := κ₂) _ hp h₁ h₂ => by
    obtain ⟨-, -, hk₁, hk₂, hτ₁, hτ₂⟩ := h₁.sanity.eqTy_inv
    obtain ⟨-, -, -, -, hυ₁, hυ₂⟩ := h₂.sanity.eqTy_inv
    obtain ⟨-, -, -, hκ₁'⟩ := hk₁.quant_inv
    obtain ⟨-, -, -, hκ₂'⟩ := hk₂.quant_inv
    have hrel : ∀ p : Phase, p.IsTy → p.rel .all = .all := by
      intro p hp; cases p <;> simp_all [Phase.IsTy, Phase.rel]
    have hυ₁' : HasType S Γ (p.rel .all) υ₁ κ₁ := by rw [hrel _ hp]; exact hυ₁
    have hυ₂' : HasType S Γ (p.rel .all) υ₂ κ₂ := by rw [hrel _ hp]; exact hυ₂
    exact HasType.eqTy (by simpa using hκ₁'.instantiate1Static hυ₁')
      (by simpa using hκ₂'.instantiate1Static hυ₂') (.app hτ₁ hυ₁') (.app hτ₂ hυ₂')
  | .app_prf _ h₁ h₂ h₃ => by
    obtain ⟨-, -, hk₁, hk₂, hτ₁, hτ₂⟩ := h₁.sanity.eqTy_inv
    obtain ⟨-, -, -, hκ₁'⟩ := hk₁.quant_inv
    obtain ⟨-, -, -, hκ₂'⟩ := hk₂.quant_inv
    have h₂' : HasType S _ (Phase.prf.rel .all) _ _ := h₂
    have h₃' : HasType S _ (Phase.prf.rel .all) _ _ := h₃
    exact HasType.eqTy (by simpa using hκ₁'.instantiate1Static h₂')
      (by simpa using hκ₂'.instantiate1Static h₃') (.app hτ₁ h₂') (.app hτ₂ h₃')
  | .quant_ty _ _ h₁ h₂ hη _ => by
    obtain ⟨-, -, -, -, hκ₁, hκ₂⟩ := hη.sanity.eqTy_inv
    exact HasType.eqTy (.star hη.wfCtx) (.star hη.wfCtx) (.quant hκ₁ h₁) (.quant hκ₂ h₂)
  | .quant_prf _ h₁ h₂ hη _ => by
    obtain ⟨-, -, -, -, hκ₁, hκ₂⟩ := hη.sanity.eqTy_inv
    exact HasType.eqTy (.star hη.wfCtx) (.star hη.wfCtx) (.quant hκ₁ h₁) (.quant hκ₂ h₂)
  | .dcase_cong _ _ _ h₁ h₂ => HasType.eqTy h₁.sanity h₂.sanity h₁ h₂
  | .cast_prf _ _ h₂ _ => (h₂.sanity.eqTy_inv).2.2.2.2.2
  | .inst_ty (p := p) (υ₁ := υ₁) (υ₂ := υ₂) (κ₁ := κ₁) (κ₂ := κ₂) _ hp h₁ h₂ => by
    obtain ⟨-, -, -, -, hq₁, hq₂⟩ := h₁.sanity.eqTy_inv
    obtain ⟨-, -, -, -, hυ₁, hυ₂⟩ := h₂.sanity.eqTy_inv
    obtain ⟨-, -, -, hτ₁⟩ := hq₁.quant_inv
    obtain ⟨-, -, -, hτ₂⟩ := hq₂.quant_inv
    have hrel : ∀ p : Phase, p.IsTy → p.rel .all = .all := by
      intro p hp; cases p <;> simp_all [Phase.IsTy, Phase.rel]
    have hυ₁' : HasType S Γ (p.rel .all) υ₁ κ₁ := by rw [hrel _ hp]; exact hυ₁
    have hυ₂' : HasType S Γ (p.rel .all) υ₂ κ₂ := by rw [hrel _ hp]; exact hυ₂
    exact HasType.eqTy (.star h₁.wfCtx) (.star h₁.wfCtx)
      (by simpa using hτ₁.instantiate1Static hυ₁') (by simpa using hτ₂.instantiate1Static hυ₂')
  | .inst_prf (p := p) _ hp h₁ h₂ h₃ => by
    obtain ⟨-, -, -, -, hq₁, hq₂⟩ := h₁.sanity.eqTy_inv
    obtain ⟨-, -, -, hτ₁⟩ := hq₁.quant_inv
    obtain ⟨-, -, -, hτ₂⟩ := hq₂.quant_inv
    have e : p.rel .all = .irr := by cases p <;> simp_all [Phase.IsPrf, Phase.rel]
    have h₂' := h₂; rw [← e] at h₂'
    have h₃' := h₃; rw [← e] at h₃'
    exact HasType.eqTy (.star h₁.wfCtx) (.star h₁.wfCtx)
      (by simpa using hτ₁.instantiate1Static h₂') (by simpa using hτ₂.instantiate1Static h₃')
  | .coh hq h₁ h₂ => by
    obtain ⟨-, -, hκ₁, hκ₂, hτ₁, hτ₂⟩ := h₁.sanity.eqTy_inv
    obtain ⟨-, -, -, -, -, hυ⟩ := h₂.sanity.eqTy_inv
    exact HasType.eqTy hυ hκ₂ (.cast hτ₁ (h₂.phaseIn hq.phaseIn_irr) (by decide)) hτ₂
  | .step _ h₁ h₂ _ _ => HasType.eqTy h₁.sanity h₁.sanity h₁ h₂
  | .kind _ h => by
    obtain ⟨-, -, hκ₁, hκ₂, -, -⟩ := h.sanity.eqTy_inv
    exact HasType.eqTy (.star h.wfCtx) (.star h.wfCtx) hκ₁ hκ₂

end DependentCore.Evidence
