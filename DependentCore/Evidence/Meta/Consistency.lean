import DependentCore.Evidence.Meta.Model

/-!
# Consistency

Theorem "Consistency" for the repaired rules: in a valid signature without
axioms (or, more generally, whose axioms hold in the model), a closed coercion
between value types relates types with the same head (`consistent`).  With
progress, this gives type safety (`type_safety_of_no_axioms`).

The proof interprets propositions as statements about joinability of erased
types (`DependentCore.Evidence.Meta.Model`) and shows that the model is sound:
a relevant proof (at phase `prf`) of a proposition `φ` makes `φ` valid under
every interpretation of the context that validates its relevant assumptions
(`HasType.sound`).  The cases of interest are:

* the assumptions bound by `quant_prf` are irrelevant, so its body need not be
  interpreted under them (this is where the rules of the thesis fail);
* `quant_ty` and case congruence instantiate the two variables bound for each
  type binding with the same variable, which validates the coercion between
  them (for case congruence, the kinds of the fields are joinable because the
  scrutinees' types are);
* `step` is sound because reduction of types is simulated by parallel
  reduction of their erasures (`DependentCore.Evidence.Meta.Simulation`), and
  pushing a relevant coercion into a data constructor relates joinable type
  arguments;
* `left`, `right` and `kind` need the kinds of related types to be joinable,
  which holds for rigid spines (`spine_kind_join`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DependentCore.Evidence

theorem PhaseIn.eq_prf {p : Phase} (h : PhaseIn p .prf) : p = .prf := by cases h; rfl

theorem EProp.quant_body {p : Phase} {κ φ : Tm} (h : EProp (.quant p κ φ)) : EProp φ := by
  cases h with | quant _ _ _ h _ => exact h

/-- The erased type of a relevant proof is a proposition. -/
theorem HasType.type_eprop {S : Sig} {Γ : Tele} {q : Phase} {γ φ : Tm} (h : HasType S Γ q γ φ)
    (hq : q.IsPrf) : EProp (φ.erase S) :=
  HasType.eprop φ h.sanity (h.isProp hq)

theorem Erased.quant_inv {p : Phase} {κ τ : Tm} (h : Erased (.quant p κ τ)) : Erased κ ∧ Erased τ := by
  cases h with | quant _ h₁ h₂ => exact ⟨h₁, h₂⟩

/-- Case congruence, given the interpretations of the equations between the
scrutinees and between the branches. -/
theorem case_cong_sound {S : Sig} (hS : WfSig S) {Γ : Tele} {θ : Nat → Tm}
    (eθ : ∀ i, Erased (θ i)) {d : CaseKind} {γ k₁ k₂ s s' κ κ' : Tm} {ηs : List Tm}
    {as as' : Alts} {q : Phase} (hγ : HasType S Γ q γ (Tm.eqTy k₁ k₂ s s'))
    (hk : Join S ((k₁.erase S).subst θ) ((k₂.erase S).subst θ))
    (hs : Join S ((s.erase S).subst θ) ((s'.erase S).subst θ))
    (hok : CongAltsOK S Γ θ ηs as.toList as'.toList)
    (h₁ : HasType S Γ .all (.case d s as) κ) (h₂ : HasType S Γ .all (.case d s' as') κ') :
    Join S ((κ.erase S).subst θ) ((κ'.erase S).subst θ) ∧
    Join S (((Tm.case d s as).erase S).subst θ) (((Tm.case d s' as').erase S).subst θ) := by
  obtain ⟨-, -, -, -, hsk₁, hsk₂⟩ := hγ.sanity.eqTy_inv
  -- the alternatives correspond
  have key : ∀ {τc τc' : Tm}, HasType S Γ .all τc .star → HasType S Γ .all τc' .star → as ≠ .nil →
      (∀ K Δ b Δ' b', Alt.mk K Δ b ∈ as.toList → Alt.mk K Δ' b' ∈ as'.toList → KindsJoin S θ Δ Δ' ∧
        HasType S (Γ.append Δ) .all b (τc.shift Δ.length) ∧
        HasType S (Γ.append Δ') .all b' (τc'.shift Δ'.length)) →
      Join S ((τc.erase S).subst θ) ((τc'.erase S).subst θ) ∧
      Join S (((Tm.case d s as).erase S).subst θ) (((Tm.case d s' as').erase S).subst θ) := by
    intro τc τc' hτc hτc' hne hpair
    obtain ⟨hA, hT⟩ := congAltsOK_altsJ hS eθ hτc hτc' hok hpair
    refine ⟨hT (by cases as <;> simp_all [Alts.toList]), ?_⟩
    obtain ⟨w, h₃, h₄⟩ := (hA as as' rfl rfl).prs eθ
    obtain ⟨u, h₅, h₆⟩ := hs
    simp only [Tm.erase, Tm.subst]
    exact ⟨.case d u w, PRs.case d h₅ h₃ ((Tm.erased_erase S _).subst eθ)
      ((Alts.erased_erase S _).subst eθ), PRs.case d h₆ h₄ ((Tm.erased_erase S _).subst eθ)
      ((Alts.erased_erase S _).subst eθ)⟩
  cases d with
  | case =>
    cases h₁ with
    | @case _ _ _ _ τc _ D υs _ _ h₀ _ hne _ _ hs₁ =>
    cases h₂ with
    | @case _ _ _ _ τc' _ D' υs' _ _ h₀' _ _ _ _ hs₂ =>
    rw [HasType.unique hS hsk₁ h₀, HasType.unique hS hsk₂ h₀'] at hk
    obtain ⟨rfl, hυ⟩ := dtApp_join_inv hk
    have ha₁ := fun a ha => hs₁ a ha
    obtain ⟨a₀, ha₀⟩ := Alts.exists_mem hne
    have hτc := (hs₁ a₀ ha₀).tau_kind
    obtain ⟨a₀', ha₀'⟩ : ∃ a, a ∈ as'.toList := by
      cases as' with
      | nil => cases as <;> simp_all [Alts.toList] <;> cases hok
      | cons a _ => exact ⟨a, List.mem_cons_self⟩
    have hτc' := (hs₂ a₀' ha₀').tau_kind
    refine key hτc hτc' hne fun K Δ b Δ' b' m₁ m₂ => ?_
    obtain ⟨p, D₁, params, fields, υv, hm, -, rfl, e₁, hb, -, -⟩ := (hs₁ _ m₁).inv
    obtain ⟨p', D₂, params', fields', υv', hm', -, rfl, e₂, hb', -, -⟩ := (hs₂ _ m₂).inv
    obtain ⟨-, -, -, rfl⟩ := hS.con_unique hm hm'
    obtain ⟨-, rfl⟩ := dtApp_inj e₁
    obtain ⟨-, rfl⟩ := dtApp_inj e₂
    simp only [Vec.ofList_toList] at hυ
    refine ⟨KindsJoin.subst eθ (Vec.erased_erase S _ _) hυ (ErasedVec.toSubst_erase eθ _)
      (ErasedVec.toSubst_erase eθ _) fields, ?_, ?_⟩
    · simpa using hb
    · simpa using hb'
  | dcase =>
    cases h₁ with
    | @dcase _ _ _ _ τc _ D υs _ _ h₀ _ hne _ _ hs₁ =>
    cases h₂ with
    | @dcase _ _ _ _ τc' _ D' υs' _ _ h₀' _ _ _ _ hs₂ =>
    rw [HasType.unique hS hsk₁ h₀, HasType.unique hS hsk₂ h₀'] at hk
    obtain ⟨rfl, hυ⟩ := dtApp_join_inv hk
    obtain ⟨a₀, ha₀⟩ := Alts.exists_mem hne
    have hτc := (hs₁ a₀ ha₀).tau_kind
    obtain ⟨a₀', ha₀'⟩ : ∃ a, a ∈ as'.toList := by
      cases as' with
      | nil => cases as <;> simp_all [Alts.toList] <;> cases hok
      | cons a _ => exact ⟨a, List.mem_cons_self⟩
    have hτc' := (hs₂ a₀' ha₀').tau_kind
    refine key hτc hτc' hne fun K Δ b Δ' b' m₁ m₂ => ?_
    obtain ⟨p, D₁, params, fields, υv, hm, -, rfl, e₁, hb, -, -⟩ := (hs₁ _ m₁).inv
    obtain ⟨p', D₂, params', fields', υv', hm', -, rfl, e₂, hb', -, -⟩ := (hs₂ _ m₂).inv
    obtain ⟨-, -, -, rfl⟩ := hS.con_unique hm hm'
    obtain ⟨-, rfl⟩ := dtApp_inj e₁
    obtain ⟨-, rfl⟩ := dtApp_inj e₂
    simp only [Vec.ofList_toList] at hυ
    refine ⟨⟨KindsJoin.rel_pi (KindsJoin.subst eθ (Vec.erased_erase S _ _) hυ
      (ErasedVec.toSubst_erase eθ _) (ErasedVec.toSubst_erase eθ _) fields),
      fun h => absurd Phase.isPrf_prf h⟩, ?_, ?_⟩
    · simpa [daltTele_length] using hb
    · simpa [daltTele_length] using hb'

section

variable {S : Sig} (hS : WfSig S) (hax : AxOK S)

include hS hax in
mutual

theorem HasType.sound {Γ : Tele} {q : Phase} {t κ : Tm} :
    HasType S Γ q t κ → q = .prf → ∀ {θ : Nat → Tm}, EnvOK S Γ θ → Val S (κ.erase S) θ
  | .tycon .., h, _, _ => nomatch h
  | .quant .., h, _, _ => nomatch h
  | .star _, h, _, _ => nomatch h
  | .eq _, h, _, _ => nomatch h
  | .var _ hl hp, hq₀, _, hθ => by
    subst hq₀
    obtain rfl := hp.eq_prf
    exact hθ.valid _ _ hl
  | .con hΓ hm hp, hq₀, _, _ => by subst hq₀; exact absurd (by rw [hp.eq_prf]; exact Phase.isPrf_prf) (hS.entry hm).1
  | .fn hm _ hp, hq₀, _, _ => by subst hq₀; exact absurd (by rw [hp.eq_prf]; exact Phase.isPrf_prf) (hS.entry hm).1
  | .app (p := p) (κ₁ := κ₁) (κ₂ := κ₂) (s := s) h₁ h₂, hq₀, θ, hθ => by
    have ih := HasType.sound h₁ hq₀ hθ
    have ih₂ := fun (e : p.rel q = .prf) => HasType.sound h₂ e hθ
    have eq := h₁.type_eprop (by rw [hq₀]; exact Phase.isPrf_prf)
    obtain ⟨-, -, -, hκ₂⟩ := h₁.sanity.quant_inv
    simp only [Tm.erase] at ih eq
    rw [Tm.erase_subst1, Val.subst eq.quant_body, compSubst_scons_var]
    cases p with
    | prf =>
      have h := ih id (by rw [renSubst_id]; exact ih₂ (by rw [hq₀]; rfl))
      rw [renSubst_id] at h
      exact (Val.congr eq.quant_body fun i hi => by
        cases i with
        | zero => exact absurd hi (not_occ_prf0 Phase.isPrf_prf hκ₂)
        | succ i => rfl).1 h
    | irr =>
      have h := ih id
      rw [renSubst_id] at h
      exact (Val.congr eq.quant_body fun i hi => by
        cases i with
        | zero => exact absurd hi (not_occ_prf0 Phase.isPrf_irr hκ₂)
        | succ i => rfl).1 h
    | all | pi | dyn =>
      all_goals
        have h := ih id _ ((Tm.erased_erase S s).subst hθ.erased)
        rwa [renSubst_id] at h
  | .cast _ _ hq, hq₀, _, _ => by subst hq₀; exact absurd Phase.isPrf_prf hq
  | .lam (p := p) (κ := κ) _ hb, hq₀, θ, hθ => by
    have ihb := fun {θ' : Nat → Tm} (h : EnvOK S (.snoc Γ p κ) θ') => HasType.sound hb hq₀ h
    have hw := hb.wfCtx
    have hΓ := (WfCtx.snoc_inv hw).1.wfCtx
    simp only [Tm.erase]
    cases p with
    | prf =>
      intro ρ hκ
      exact ihb (EnvOK.cons hw (hθ.ren hΓ ρ) (.rigid _) fun _ => hκ)
    | irr =>
      intro ρ
      exact ihb (EnvOK.cons hw (hθ.ren hΓ ρ) (.rigid _) fun e => nomatch e)
    | all | pi | dyn =>
      all_goals
        intro ρ x hx
        exact ihb (EnvOK.cons hw (hθ.ren hΓ ρ) hx fun e => nomatch e)
  | .case _ hq .., hq₀, _, _ => by subst hq₀; exact absurd Phase.isPrf_prf hq
  | .dcase _ hq .., hq₀, _, _ => by subst hq₀; exact absurd Phase.isPrf_prf hq
  | .resp (Δ := Δ) (ω := ω) (τ := τ) _ hω hτ, hq₀, θ, hθ => by
    have hj := TelcoTy.sound hω hq₀ hθ
    rw [Tm.erase_eqTy, Val.eqTy]
    exact ⟨resp_join hθ.erased hω hτ.sanity hj, resp_join hθ.erased hω hτ hj⟩
  | .left _ hγ hτ hυ rτ rυ, hq₀, θ, hθ => by
    have ih := HasType.sound hγ hq₀ hθ
    rw [Tm.erase_eqTy, Val.eqTy, Tm.erase_app, Tm.erase_app] at ih
    obtain ⟨hj, -, -⟩ := Join.spine_fun (rτ.erase S) (rυ.erase S) (Tm.erased_erase S _)
      (Tm.erased_erase S _) ih.2 hθ.erased
    rw [Tm.erase_eqTy, Val.eqTy]
    exact ⟨spine_kind_join hS hθ.erased rτ rυ hτ hυ hj, hj⟩
  | .right (p := p) (τ := τ) (τ' := τ') (υ := υ) (υ' := υ') _ hγ hτ hυ rτ rυ, hq₀, θ, hθ => by
    have ih := HasType.sound hγ hq₀ hθ
    obtain ⟨-, -, -, -, happ, happ'⟩ := hγ.sanity.eqTy_inv
    obtain ⟨A, B, hf, ha, -⟩ := happ.app_inv
    obtain ⟨A', B', hg, hb, -⟩ := happ'.app_inv
    rw [Tm.erase_eqTy, Val.eqTy, Tm.erase_app, Tm.erase_app] at ih
    obtain ⟨hjf, rfl, hja⟩ := Join.spine_fun (rτ.erase S) (rυ.erase S) (Tm.erased_erase S _)
      (Tm.erased_erase S _) ih.2 hθ.erased
    by_cases hp : p.IsPrf
    · have e : p.rel .all = .irr := by cases p <;> simp_all [Phase.IsPrf, Phase.rel]
      rw [e] at ha
      exact (hτ.not_all_prf ha Phase.isPrf_irr).elim
    simp only [hp, if_false] at hja
    have hk := spine_kind_join hS hθ.erased rτ rυ hf hg hjf
    simp only [Tm.erase, Tm.subst] at hk
    obtain ⟨-, hA, -⟩ := Join.quant_inv hk
    rw [HasType.unique hS hτ ha, HasType.unique hS hυ hb, Tm.erase_eqTy, Val.eqTy]
    exact ⟨hA, hja⟩
  | .dom _ hγ, hq₀, θ, hθ => by
    have ih := HasType.sound hγ hq₀ hθ
    rw [Tm.erase_eqTy, Val.eqTy] at ih
    simp only [Tm.erase, Tm.subst] at ih
    obtain ⟨-, hκ, -⟩ := Join.quant_inv ih.2
    rw [Tm.erase_eqTy, Val.eqTy]
    exact ⟨Join.refl _, hκ⟩
  | .cod (τ₁ := τ₁) (τ₂ := τ₂) _ hγ, hq₀, θ, hθ => by
    have ih := HasType.sound hγ hq₀ hθ
    rw [Tm.erase_eqTy, Val.eqTy] at ih
    simp only [Tm.arr, Tm.erase, Tm.subst] at ih
    obtain ⟨-, -, hτ⟩ := Join.quant_inv ih.2
    rw [Tm.erase_shift, Tm.erase_shift, Tm.shift1_subst_upSub, Tm.shift1_subst_upSub] at hτ
    have eθ := hθ.erased
    have := hτ.subst1 (((Tm.erased_erase S _).subst eθ).ren _) (((Tm.erased_erase S _).subst eθ).ren _)
      (σ := scons .hole Tm.var) (scons_erased (.rigid _) Erased.var_subst)
    rw [shift1_scons, shift1_scons, Tm.subst_var, Tm.subst_var] at this
    rw [Tm.erase_eqTy, Val.eqTy]
    exact ⟨Join.refl _, this⟩
  | .ax _ _ hm, hq₀, θ, hθ => by subst hq₀; exact hax _ _ hm θ hθ.erased
  | .app_ty (p := p) hq hp hγ hη, hq₀, θ, hθ => by
    have ihγ := HasType.sound hγ hq₀ hθ
    have ihη := HasType.sound hη hq₀ hθ
    rw [Tm.erase_eqTy, Val.eqTy] at ihγ ihη
    simp only [Tm.erase, Tm.subst] at ihγ
    obtain ⟨-, -, hκ'⟩ := Join.quant_inv ihγ.1
    have hnp : ¬ p.IsPrf := fun h => Phase.not_isTy_of_isPrf h hp
    rw [Tm.erase_eqTy, Val.eqTy, Tm.erase_subst1, Tm.erase_subst1, subst_scons_subst,
      subst_scons_subst, Tm.erase_app, Tm.erase_app]
    simp only [hnp, if_false, Tm.subst]
    have eθ := hθ.erased
    refine ⟨Join.inst hκ' ihη.2 (Tm.erased_erase S _) (Tm.erased_erase S _) eθ
      ((Tm.erased_erase S _).subst eθ) ((Tm.erased_erase S _).subst eθ), ?_⟩
    exact Join.app p ihγ.2 ihη.2 ((Tm.erased_erase S _).subst eθ) ((Tm.erased_erase S _).subst eθ)
      ((Tm.erased_erase S _).subst eθ) ((Tm.erased_erase S _).subst eθ)
  | .app_prf hq hγ hη₁ hη₂, hq₀, θ, hθ => by
    have ihγ := HasType.sound hγ hq₀ hθ
    obtain ⟨-, -, hk₁, hk₂, -, -⟩ := hγ.sanity.eqTy_inv
    obtain ⟨-, -, -, hκ₁⟩ := hk₁.quant_inv
    obtain ⟨-, -, -, hκ₂⟩ := hk₂.quant_inv
    rw [Tm.erase_eqTy, Val.eqTy] at ihγ
    simp only [Tm.erase, Tm.subst] at ihγ
    obtain ⟨-, -, hκ⟩ := Join.quant_inv ihγ.1
    rw [Tm.erase_eqTy, Val.eqTy, Tm.erase_subst1, Tm.erase_subst1, subst_scons_subst,
      subst_scons_subst, Tm.erase_app, Tm.erase_app]
    simp only [Phase.isPrf_prf, if_true, Tm.subst]
    have eθ := hθ.erased
    refine ⟨Join.inst_irrel hκ (not_occ_prf0 Phase.isPrf_prf hκ₁)
      (not_occ_prf0 Phase.isPrf_prf hκ₂) (Tm.erased_erase S _) (Tm.erased_erase S _) eθ, ?_⟩
    exact Join.app _ ihγ.2 (Join.refl _) ((Tm.erased_erase S _).subst eθ)
      ((Tm.erased_erase S _).subst eθ) (.rigid _) (.rigid _)
  | .quant_ty (p := p) (κ₁ := κ₁) (κ₂ := κ₂) (τ₁ := τ₁) (τ₂ := τ₂) hq hp hτ₁ hτ₂ hη hγ, hq₀, θ, hθ => by
    have eθ := hθ.erased
    have ihη := HasType.sound hη hq₀ hθ
    rw [Tm.erase_eqTy, Val.eqTy] at ihη
    have ihγ := HasType.sound hγ hq₀ hθ
    simp only [congQuantTele, Tele.discharge, Tm.erase, Tm.erase_eqTy, Tm.erase_shift,
      Tm.erase_ren] at ihγ
    have hnp : p ≠ .prf ∧ p ≠ .irr := by cases p <;> simp_all [Phase.IsTy]
    -- instantiate both bound variables with a fresh variable
    have key : Join S ((τ₁.erase S).subst (upSub θ)) ((τ₂.erase S).subst (upSub θ)) := by
      have h₁ : ∀ (ρ : Nat → Nat) (x : Tm), Erased x → ∀ (ρ' : Nat → Nat) (x' : Tm), Erased x' →
          Val S (Tm.quant .prf (Tm.eqTy ((κ₁.erase S).shift 2) ((κ₂.erase S).shift 2)
            (.var 1) (.var 0)) (Tm.eqTy .star .star ((τ₁.erase S).ren quantRen₁)
              ((τ₂.erase S).ren quantRen₂)))
            (scons x' (renSubst ρ' (scons x (renSubst ρ θ)))) := by
        cases p with
        | prf => exact absurd rfl hnp.1
        | irr => exact absurd rfl hnp.2
        | all | pi | dyn =>
          all_goals
            intro ρ x hx
            have h := ihγ
            simp only [Val] at h
            have h := h ρ x hx
            simp only [Val] at h
            exact h
      have h₂ := h₁ Nat.succ (.var 0) (.var 0) id (.var 0) (.var 0)
      simp only [Val] at h₂
      have h₃ := h₂ id
      rw [renSubst_id, renSubst_id, Val.eqTy, Val.eqTy] at h₃
      have hk : Join S (((κ₁.erase S).shift 2).subst (scons (.var 0) (scons (.var 0) (renSubst Nat.succ θ))))
          (((κ₂.erase S).shift 2).subst (scons (.var 0) (scons (.var 0) (renSubst Nat.succ θ)))) := by
        rw [shift2_scons, shift2_scons, ← Tm.subst_ren_comm, ← Tm.subst_ren_comm]
        exact ihη.2.ren _
      have h₄ := (h₃ ⟨hk, Join.refl _⟩).2
      rw [subst_quantRen₁, subst_quantRen₂, ← upSub_eq_scons] at h₄
      exact h₄
    rw [Tm.erase_eqTy, Val.eqTy]
    simp only [Tm.erase, Tm.subst]
    exact ⟨Join.refl _, Join.quant p ihη.2 key ((Tm.erased_erase S _).subst eθ)
      ((Tm.erased_erase S _).subst eθ) ((Tm.erased_erase S _).subst (Erased.up eθ))
      ((Tm.erased_erase S _).subst (Erased.up eθ))⟩
  | .quant_prf (φ₁ := φ₁) (φ₂ := φ₂) (τ₁ := τ₁) (τ₂ := τ₂) hq hτ₁ hτ₂ hη hγ, hq₀, θ, hθ => by
    have eθ := hθ.erased
    have ihη := HasType.sound hη hq₀ hθ
    rw [Tm.erase_eqTy, Val.eqTy] at ihη
    have ihγ := HasType.sound hγ hq₀ hθ
    simp only [Tele.discharge, Tm.erase, Tm.erase_eqTy, Tm.erase_ren, Val] at ihγ
    have h := ihγ Nat.succ id
    rw [renSubst_id, Val.eqTy] at h
    have h' := h.2
    rw [subst_quantPrfRen₁, subst_quantPrfRen₂] at h'
    have n₁ := not_occ_prf0 Phase.isPrf_prf hτ₁
    have n₂ := not_occ_prf0 Phase.isPrf_prf hτ₂
    have key : Join S ((τ₁.erase S).subst (upSub θ)) ((τ₂.erase S).subst (upSub θ)) := by
      rw [upSub_eq_scons]
      have e₁ : (τ₁.erase S).subst (scons (.var 0) (renSubst Nat.succ θ)) =
          (τ₁.erase S).subst (scons .hole (renSubst Nat.succ θ)) :=
        Tm.subst_congr _ _ _ fun i hi => by cases i with | zero => exact absurd hi n₁ | succ => rfl
      have e₂ : (τ₂.erase S).subst (scons (.var 0) (renSubst Nat.succ θ)) =
          (τ₂.erase S).subst (scons .hole (renSubst Nat.succ θ)) :=
        Tm.subst_congr _ _ _ fun i hi => by cases i with | zero => exact absurd hi n₂ | succ => rfl
      rw [e₁, e₂]; exact h'
    rw [Tm.erase_eqTy, Val.eqTy]
    simp only [Tm.erase, Tm.subst]
    exact ⟨Join.refl _, Join.quant .prf ihη.2 key ((Tm.erased_erase S _).subst eθ)
      ((Tm.erased_erase S _).subst eθ) ((Tm.erased_erase S _).subst (Erased.up eθ))
      ((Tm.erased_erase S _).subst (Erased.up eθ))⟩
  | .dcase_cong _ hγ hc h₁ h₂, hq₀, θ, hθ => by
    have ihγ := HasType.sound hγ hq₀ hθ
    rw [Tm.erase_eqTy, Val.eqTy] at ihγ
    have hok := CongAlts.sound hc hq₀ hθ
    obtain ⟨hK, hC⟩ := case_cong_sound hS hθ.erased hγ ihγ.1 ihγ.2 hok h₁ h₂
    rw [Tm.erase_eqTy, Val.eqTy]
    exact ⟨hK, hC⟩
  | .cast_prf (φ := φ) (φ' := φ') _ hγ hη hφ', hq₀, θ, hθ => by
    have ihγ := HasType.sound hγ hq₀ hθ
    have ihη := HasType.sound hη hq₀ hθ
    rw [Tm.erase_eqTy, Val.eqTy] at ihη
    obtain ⟨-, -, -, -, hφk, hφ'k⟩ := hη.sanity.eqTy_inv
    exact (Val.join (HasType.eprop φ hφk (hγ.isProp (by rw [hq₀]; exact Phase.isPrf_prf)))
      (HasType.eprop φ' hφ'k hφ') (Tm.erased_erase S _) (Tm.erased_erase S _) hθ.erased hθ.erased
      ihη.2).1 ihγ
  | .inst_ty (p := p) hq hp hγ hη, hq₀, θ, hθ => by
    have ihγ := HasType.sound hγ hq₀ hθ
    have ihη := HasType.sound hη hq₀ hθ
    rw [Tm.erase_eqTy, Val.eqTy] at ihγ ihη
    simp only [Tm.erase, Tm.subst] at ihγ
    obtain ⟨-, -, hτ⟩ := Join.quant_inv ihγ.2
    have eθ := hθ.erased
    rw [Tm.erase_eqTy, Val.eqTy, Tm.erase_subst1, Tm.erase_subst1, subst_scons_subst,
      subst_scons_subst]
    exact ⟨Join.refl _, Join.inst hτ ihη.2 (Tm.erased_erase S _) (Tm.erased_erase S _) eθ
      ((Tm.erased_erase S _).subst eθ) ((Tm.erased_erase S _).subst eθ)⟩
  | .inst_prf (p := p) hq hp hγ hη₁ hη₂, hq₀, θ, hθ => by
    have ihγ := HasType.sound hγ hq₀ hθ
    obtain ⟨-, -, -, -, h₁, h₂⟩ := hγ.sanity.eqTy_inv
    obtain ⟨-, -, -, hτ₁⟩ := h₁.quant_inv
    obtain ⟨-, -, -, hτ₂⟩ := h₂.quant_inv
    rw [Tm.erase_eqTy, Val.eqTy] at ihγ
    simp only [Tm.erase, Tm.subst] at ihγ
    obtain ⟨-, -, hτ⟩ := Join.quant_inv ihγ.2
    rw [Tm.erase_eqTy, Val.eqTy, Tm.erase_subst1, Tm.erase_subst1, subst_scons_subst,
      subst_scons_subst]
    exact ⟨Join.refl _, Join.inst_irrel hτ (not_occ_prf0 hp hτ₁) (not_occ_prf0 hp hτ₂)
      (Tm.erased_erase S _) (Tm.erased_erase S _) hθ.erased⟩
  | .coh _ hγ hη, hq₀, θ, hθ => by
    have ihγ := HasType.sound hγ hq₀ hθ
    have ihη := HasType.sound hη hq₀ hθ
    rw [Tm.erase_eqTy, Val.eqTy] at ihγ ihη
    rw [Tm.erase_eqTy, Val.eqTy]
    exact ⟨ihη.2.symm.trans ihγ.1 ((Tm.erased_erase S _).subst hθ.erased), ihγ.2⟩
  | .step (τ := τ) (τ' := τ') _ hτ hτ' hk hc, hq₀, θ, hθ => by
    have ihc := fun t γ (e : τ = .cast t γ) => HasType.sound (hc t γ e) hq₀ hθ
    rw [Tm.erase_eqTy, Val.eqTy]
    refine ⟨Join.refl _, ?_⟩
    cases hk with
    | on h =>
      have := Step.join_erase hS h hτ
      exact this.subst1 (Tm.erased_erase S _) (Tm.erased_erase S _) hθ.erased
    | @kpush _ _ p K D params fields γ τs υs args hγ hm hτs hυs ha =>
      have hu := HasType.unique hS (hc _ _ rfl) hγ
      have ih := ihc _ _ rfl
      rw [hu, Tm.erase_eqTy, Val.eqTy] at ih
      have hD := ih.2
      simp only [dtApp, Tm.erase_apps, Tm.apps_subst] at hD
      obtain ⟨-, hl⟩ := hD.spine_inv (Tm.headArgs_apps_rigid _ _) (Tm.headArgs_apps_rigid _ _)
      rw [kpushResult_erase S ha]
      simp only [Tm.erase, Tm.erase_apps, Tm.apps_subst, List.map_append]
      have eθ := hθ.erased
      refine Join.apps (hl.append (ArgsJoin.refl _)) ?_ ?_ (Join.refl _) (.rigid _) (.rigid _)
      · intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact erased_eraseArgs S eθ _ a ha
        · exact erased_eraseArgs S eθ _ a ha
      · intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact erased_eraseArgs S eθ _ a ha
        · exact erased_eraseArgs S eθ _ a ha
  | .kind _ hγ, hq₀, θ, hθ => by
    have ih := HasType.sound hγ hq₀ hθ
    rw [Tm.erase_eqTy, Val.eqTy] at ih
    rw [Tm.erase_eqTy, Val.eqTy]
    exact ⟨Join.refl _, ih.1⟩

theorem CongAlts.sound {Γ : Tele} {q : Phase} {ηs : List Tm} {l l' : List Alt} :
    CongAlts S Γ q ηs l l' → q = .prf → ∀ {θ : Nat → Tm}, EnvOK S Γ θ → CongAltsOK S Γ θ ηs l l'
  | .nil, _, _, _ => .nil
  | .cons hm hb hb' hη hc, hq₀, _, hθ => by
    exact .cons hm hb hb' (HasType.sound hη hq₀ hθ) (CongAlts.sound hc hq₀ hθ)

theorem TelcoTy.sound {Γ : Tele} {q : Phase} {ω : Telco} {Δ : Tele} :
    TelcoTy S Γ q ω Δ → q = .prf → ∀ {θ : Nat → Tm}, EnvOK S Γ θ →
    ∀ i, Join S (((ω.leftsE.toSubst i).erase S).subst θ) (((ω.rightsE.toSubst i).erase S).subst θ)
  | .nil _, _, _, _, _ => Join.refl _
  | .ty _ _ hγ _ _, hq₀, _, hθ, 0 => by
    have ih := HasType.sound hγ hq₀ hθ
    rw [Tm.erase_eqTy, Val.eqTy] at ih
    exact ih.2
  | .ty hω _ _ _ _, hq₀, _, hθ, i + 1 => by exact TelcoTy.sound hω hq₀ hθ i
  | .prf _ _ _ _, _, _, _, 0 => Join.refl _
  | .prf hω _ _ _, hq₀, _, hθ, i + 1 => by exact TelcoTy.sound hω hq₀ hθ i
  | .dyn _, _, _, _, 0 => Join.refl _
  | .dyn hω, hq₀, _, hθ, i + 1 => by exact TelcoTy.sound hω hq₀ hθ i

end

end

end DependentCore.Evidence

namespace DependentCore.Evidence

/-! ## Consistency -/

theorem EnvOK.nil (S : Sig) : EnvOK S .nil Tm.var :=
  ⟨fun i => .var i, fun _ _ hl => nomatch hl⟩

theorem AxOK.of_no_axioms {S : Sig} (h : ∀ C φ, SigEnt.ax C φ ∉ S) : AxOK S :=
  fun C φ hm => absurd hm (h C φ)

theorem IsValTy.erase_view (S : Sig) {K : Tm} (h : IsValTy K) :
    (∃ p κ τ, K = .quant p κ τ ∧ K.erase S = .quant p (κ.erase S) (τ.erase S)) ∨
    (∃ hd l l', K = Tm.apps (.rigid hd) l ∧ (K.erase S).headArgs = (.rigid hd, l')) := by
  cases h with
  | quant p κ τ => exact .inl ⟨p, κ, τ, rfl, rfl⟩
  | rigid hd l =>
    exact .inr ⟨hd, l, _, rfl, by rw [Tm.erase_apps]; exact Tm.headArgs_apps_rigid _ _⟩

/-- **Consistency.**  In a valid signature whose axioms hold in the model, closed
relevant coercions between value types relate types with the same head. -/
theorem consistent {S : Sig} (hS : WfSig S) (hax : AxOK S) : Consistent S := by
  intro γ K Q h hK hQ
  have hv := HasType.sound hS hax h rfl (EnvOK.nil S)
  rw [Tm.erase_eqTy, Val.eqTy] at hv
  simp only [Tm.subst_var] at hv
  have hj := hv.2
  rcases hK.erase_view S with ⟨p, κ, τ, rfl, eK⟩ | ⟨hd, l, lK, rfl, eK⟩ <;>
    rcases hQ.erase_view S with ⟨p', κ', τ', rfl, eQ⟩ | ⟨hd', l', lQ, rfl, eQ⟩
  · rw [eK, eQ] at hj
    obtain ⟨rfl, -, -⟩ := Join.quant_inv hj
    exact .inl ⟨p, κ, τ, κ', τ', rfl, rfl⟩
  · rw [eK] at hj
    exact (Join.spine_quant eQ hj.symm).elim
  · rw [eQ] at hj
    exact (Join.spine_quant eK hj).elim
  · obtain ⟨rfl, -⟩ := hj.spine_inv eK eQ
    exact .inr ⟨hd, l, l', rfl, rfl⟩

/-- Consistency for signatures without axioms. -/
theorem consistent_of_no_axioms {S : Sig} (hS : WfSig S) (h : ∀ C φ, SigEnt.ax C φ ∉ S) :
    Consistent S :=
  consistent hS (AxOK.of_no_axioms h)

/-- **Type safety**, unconditionally for complete signatures without axioms. -/
theorem type_safety_of_no_axioms {S : Sig} (hS : WfSig S) (hno : ∀ C φ, SigEnt.ax C φ ∉ S)
    (hcomp : Complete S) {e e' τ : Tm} (h : HasType S .nil .dyn e τ) (hs : Steps S .nil e e') :
    Progresses S e' :=
  type_safety (consistent_of_no_axioms hS hno) hcomp h hs

end DependentCore.Evidence
