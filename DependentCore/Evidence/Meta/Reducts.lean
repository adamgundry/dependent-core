import DependentCore.Evidence.Meta.Inversion

/-!
# Typing of reducts

The individual cases of subject reduction that need substantial reasoning:
reduction of `case` and `dcase` expressions, coercion of dependent branches
when the scrutinee takes a step, the push rule for scrutinees, and the push
rule for runtime functions (whose result uses the `cod` rule, which relies on
runtime variables not occurring in types).
-/

namespace DependentCore.Evidence

/-! ## Miscellaneous -/

theorem Tele.rel_rel (r q : Phase) (hq : q ≠ .prf) :
    ∀ Δ : Tele, (Δ.rel r).rel q = Δ.rel (r.rel q)
  | .nil => rfl
  | .snoc Δ p _ => by simp [Tele.rel, Tele.rel_rel r q hq Δ, Phase.rel_assoc p r q hq]

theorem zip_map_fst_snd : ∀ l : List (Phase × Tm), (l.map Prod.fst).zip (l.map Prod.snd) = l
  | [] => rfl
  | a :: l => by simp [zip_map_fst_snd l]

theorem Phase.pi_rel_in_all : ∀ q : Phase, PhaseIn (Phase.pi.rel q) .all := by decide

theorem Phase.prf_rel_isPrf : ∀ q : Phase, (Phase.prf.rel q).IsPrf := by decide

theorem Phase.dcast_phaseIn : ∀ q q' : Phase, ¬ q.IsPrf → Phase.Reach q q' → PhaseIn .prf q' →
    PhaseIn (Phase.pi.rel q).coe q' := by decide

theorem Phase.IsPrf.ne_prf_of_not {q : Phase} (hq : ¬ q.IsPrf) : q ≠ .prf := by
  rintro rfl; exact hq trivial

/-- The coercion of a cast is a proof, at least an irrelevant one. -/
theorem HasType.cast_coe {S : Sig} {Γ : Tele} {q : Phase} {t γ κ : Tm}
    (h : HasType S Γ q (.cast t γ) κ) : ∃ φ, HasType S Γ .irr γ φ := by
  cases h with
  | cast _ hγ _ => exact ⟨_, hγ.phaseIn (Phase.coe_isPrf _).phaseIn_irr⟩
  | cast_prf hq _ hη _ => exact ⟨_, hη.phaseIn hq.phaseIn_irr⟩

/-- The relevance premise of `step τ` at the phase of the casts in `τ`. -/
theorem HasType.step_premise {S : Sig} {Γ : Tele} {q : Phase} {τ κ : Tm}
    (h : HasType S Γ q τ κ) (hq : ¬ q.IsPrf) :
    ∃ φ, ∀ t γ, τ = .cast t γ → HasType S Γ q.coe γ φ := by
  cases τ with
  | cast t γ =>
    cases h with
    | cast _ hγ _ => exact ⟨_, fun _ _ e => by cases e; exact hγ⟩
    | cast_prf hq' => exact absurd hq' hq
  | _ => exact ⟨.star, fun _ _ e => nomatch e⟩

theorem Tm.eq_shift_of_not_occ0 {τ : Tm} (h : ¬ τ.Occ 0) (a : Tm) : τ = (τ.subst1 a).shift 1 := by
  conv => lhs; rw [← Tm.subst_var τ]
  rw [Tm.shift, Tm.subst1, Tm.ren_subst]
  apply Tm.subst_congr
  intro i hi
  cases i with
  | zero => exact absurd hi h
  | succ i => rfl

theorem Tm.subst1_irrel {τ : Tm} (h : ¬ τ.Occ 0) (a b : Tm) : τ.subst1 a = τ.subst1 b :=
  Tm.subst_congr τ _ _ fun i hi => by
    cases i with
    | zero => exact absurd hi h
    | succ i => rfl

theorem HasType.not_occ_dyn0 {S : Sig} {Γ : Tele} {κ τ T : Tm}
    (h : HasType S (.snoc Γ .dyn κ) .all τ T) : ¬ τ.Occ 0 :=
  fun hi => h.occ_static (by decide) .here hi rfl

/-! ## Spines of constructors with their parameters split off -/

theorem con_spine_split {S : Sig} {Γ : Tele} {q : Phase} {K : Name} {tys args : List (Phase × Tm)}
    {R : Tm} {p : Phase} {D : Name} {params fields : Tele} {υs : List Tm}
    (h : HasType S Γ q (Tm.apps (.rigid (.con K)) (tys ++ args)) R)
    (hm : .con p K D params fields ∈ S) (hR : R = dtApp D υs) (ha : args.length = fields.length) :
    tys = υs.map (.all, ·) ∧ args.map Prod.fst = fields.phases ∧
    VecTy S Γ (Vec.ofList (args.map Prod.snd)) ((fields.subst (Vec.ofList υs).toSubst).rel q) ∧
    PhaseIn p q := by
  have hS := h.wfSig
  obtain ⟨p', D', params', fields', hm', hp, hph, hv, eR⟩ :=
    h.con_spine (by rw [hR]; exact dtApp_ne_quant _ _)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hS.con_unique hm hm'
  obtain ⟨-, hall, -, -⟩ := hS.entry hm
  have hlt : tys.length = params.length := by
    have := congrArg List.length hph
    simp [Tele.phases_append, ha] at this; omega
  rw [List.map_append, Tele.phases_append] at hph
  obtain ⟨hph₁, hph₂⟩ := List.append_inj hph (by simp [hlt])
  rw [List.map_append, Vec.ofList_append, Tele.rel_append] at hv
  obtain ⟨hv₁, hv₂⟩ := VecTy.split hv (by simp [ha])
  -- the parameters are the arguments of the type constructor
  rw [List.map_append, Vec.ofList_append, Tm.apps_subst] at eR
  have hvars := Tele.vars_toSubst params (Vec.ofList (tys.map Prod.snd))
    (Vec.ofList (args.map Prod.snd)) (by simp [hlt])
  rw [Vec.length_ofList, List.length_map, ha] at hvars
  rw [hvars, Tele.phases_allAt hall, Vec.toList_ofList] at eR
  have hlt' : params.length = (tys.map Prod.snd).length := by simp [hlt]
  rw [hlt', zip_replicate] at eR
  have eR' : R = dtApp D (tys.map Prod.snd) := by rw [eR]; rfl
  obtain ⟨-, eυ⟩ := dtApp_inj (hR.symm.trans eR')
  have htys : tys = υs.map (.all, ·) := by
    rw [eυ, List.map_map]
    rw [Tele.phases_allAt hall] at hph₁
    conv => lhs; rw [← zip_map_fst_snd tys]
    rw [hph₁, hlt', zip_replicate, List.map_map]
  refine ⟨htys, hph₂, ?_, hp⟩
  rw [Tele.rel_subst, ← eυ] at hv₂
  exact hv₂

/-! ## Case reduction -/

theorem case_reduct_ty {S : Sig} {Γ : Tele} {q : Phase} {K : Name} {Δ : Tele} {b υ τ : Tm}
    {tys args : List (Phase × Tm)}
    (hscr : HasType S Γ q (Tm.apps (.rigid (.con K)) (tys ++ args)) υ)
    (halt : AltTy S Γ q (.mk K Δ b) υ τ) (hl : args.length = Δ.length) :
    HasType S Γ q (b.subst (Vec.ofList (args.map Prod.snd)).toSubst) τ := by
  obtain ⟨p, D, params, fields, υs, hm, hlυ, rfl, rfl, hb, hτ, hp⟩ := halt.inv
  rw [Tele.length_subst] at hl
  obtain ⟨-, -, hv, -⟩ := con_spine_split hscr hm rfl hl
  rw [Vec.ofList_toList] at hv
  have := hb.instantiate hv
  rwa [show fields.length = (Vec.ofList (args.map Prod.snd)).length by simp [hl],
    Tm.shift_subst_toSubst] at this

theorem dcase_reduct_ty {S : Sig} {Γ : Tele} {q : Phase} {K : Name} {Δ : Tele} {b υ τ : Tm}
    {tys args : List (Phase × Tm)} (hq : ¬ q.IsPrf)
    (hscr : HasType S Γ (Phase.pi.rel q) (Tm.apps (.rigid (.con K)) (tys ++ args)) υ)
    (halt : DAltTy S Γ q (.mk K Δ b) (Tm.apps (.rigid (.con K)) (tys ++ args)) υ τ)
    (hl : args.length + 1 = Δ.length) :
    HasType S Γ q (b.subst (Vec.snoc (Vec.ofList (args.map Prod.snd))
      (Tm.refl (Tm.apps (.rigid (.con K)) (tys ++ args)))).toSubst) τ := by
  obtain ⟨p, D, params, fields, υs, hm, hlυ, rfl, rfl, hb, hτ, hp⟩ := halt.inv
  rw [daltTele_length] at hl
  have hl' : args.length = fields.length := by omega
  obtain ⟨htys, hph, hv, -⟩ := con_spine_split hscr hm rfl hl'
  rw [Vec.ofList_toList] at hv
  -- the proof that the scrutinee is equal to itself
  have hrefl : HasType S Γ (Phase.prf.rel q) (Tm.refl (Tm.apps (.rigid (.con K)) (tys ++ args)))
      (Tm.eqTy (dtApp D υs.toList) (dtApp D υs.toList) (Tm.apps (.rigid (.con K)) (tys ++ args))
        (Tm.apps (.rigid (.con K)) (tys ++ args))) :=
    HasType.refl' (hscr.phaseIn (Phase.pi_rel_in_all q)) (Phase.prf_rel_isPrf q)
  have hδ : (Vec.ofList (args.map Prod.snd)).length = fields.length := by simp [hl']
  have hc : (Tm.eqTy ((dtApp D υs.toList).shift fields.length) ((dtApp D υs.toList).shift fields.length)
      ((Tm.apps (.rigid (.con K)) (tys ++ args)).shift fields.length)
      (Tm.apps (.rigid (.con K)) (υs.toList.map (fun u => (.all, u.shift fields.length)) ++
        fields.vars 0))).subst (Vec.ofList (args.map Prod.snd)).toSubst =
      Tm.eqTy (dtApp D υs.toList) (dtApp D υs.toList) (Tm.apps (.rigid (.con K)) (tys ++ args))
        (Tm.apps (.rigid (.con K)) (tys ++ args)) := by
    simp only [Tm.eqTy_subst]
    rw [← hδ, Tm.shift_subst_toSubst, Tm.shift_subst_toSubst, Tm.apps_subst, List.map_append,
      List.map_map]
    have hvars := Tele.vars_toSubst fields (Vec.ofList (args.map Prod.snd)) .nil hδ
    simp only [Vec.length, Vec.appendV] at hvars
    rw [hvars, Vec.toList_ofList, ← hph, zip_map_fst_snd]
    simp only [htys, Tm.subst]
    congr 3
    apply List.map_congr_left
    intro u _
    simp only [Function.comp]
    first
    | rw [Tm.shift_subst_toSubst]
    | rw [← hδ, Tm.shift_subst_toSubst]
  have hv' : VecTy S Γ (Vec.snoc (Vec.ofList (args.map Prod.snd))
      (Tm.refl (Tm.apps (.rigid (.con K)) (tys ++ args))))
      ((daltTele K D fields υs (Tm.apps (.rigid (.con K)) (tys ++ args))).rel q) := by
    simp only [daltTele, Tele.rel, Phase.rel]
    rw [Tele.rel_rel _ _ (by rintro rfl; exact hq trivial)]
    refine .snoc hv ?_
    rw [hc]; exact hrefl
  have := hb.instantiate hv'
  rwa [show fields.length + 1 = (Vec.snoc (Vec.ofList (args.map Prod.snd))
    (Tm.refl (Tm.apps (.rigid (.con K)) (tys ++ args)))).length by simp [hl'],
    Tm.shift_subst_toSubst] at this

/-! ## Coercion of dependent branches -/

@[simp] theorem Tm.eqTy_shift (a b c d : Tm) (k : Nat) :
    (Tm.eqTy a b c d).shift k = Tm.eqTy (a.shift k) (b.shift k) (c.shift k) (d.shift k) := rfl

theorem Tm.shift_succ_subst_dcast (t : Tm) (k n : Nat) (κ₁ κ₂ s s' r γ : Tm) :
    (t.shift (k + 1)).subst (dcastSubst n κ₁ κ₂ s s' r γ) = t.shift (k + 1) := by
  rw [Tm.shift_subst, Tm.shift_eq_subst]; rfl

/-- The equation `ε ~ K ῡ {Δ}` bound by a dependent case branch. -/
def daltEq (K D : Name) (fields : Tele) (υs : Vec) (s : Tm) : Tm :=
  Tm.eqTy ((dtApp D υs.toList).shift fields.length) ((dtApp D υs.toList).shift fields.length)
    (s.shift fields.length)
    (Tm.apps (.rigid (.con K)) (υs.toList.map (fun u => (.all, u.shift fields.length)) ++
      fields.vars 0))

/-- The constructor applied to the variables of the branch telescope. -/
def daltRhs (K : Name) (fields : Tele) (υs : Vec) : Tm :=
  Tm.apps (.rigid (.con K)) (υs.toList.map (fun u => (.all, u.shift fields.length)) ++ fields.vars 0)

theorem daltTele_eq (K D : Name) (fields : Tele) (υs : Vec) (s : Tm) :
    daltTele K D fields υs s = .snoc ((fields.subst υs.toSubst).rel .pi) .prf (daltEq K D fields υs s) :=
  rfl

theorem DAltTy.dcast {S : Sig} {Γ : Tele} {q : Phase} {a a' : Alt} {s s' υ τ : Tm}
    (hq : ¬ q.IsPrf) (h : DAltTy S Γ q a s υ τ) (hk : KStep S Γ s s')
    (hsq : HasType S Γ (Phase.pi.rel q) s υ)
    (hs' : HasType S Γ .all s' υ) (hd : DCastAlt (.step s) s' a a') :
    DAltTy S Γ q a' s' υ τ := by
  cases hd with
  | @mk K Δ κ₁ κ₂ s₀ r b =>
    obtain ⟨p, D, params, fields, υs, hm, hlυ, eΔ, rfl, hb, hτ, hp⟩ := h.inv
    rw [daltTele_eq] at eΔ
    simp only [daltEq, Tele.snoc.injEq, true_and] at eΔ
    obtain ⟨rfl, ec⟩ := eΔ
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Tm.eqTy_inj ec
    have hn : ((fields.subst υs.toSubst).rel .pi).length = fields.length := by simp
    rw [hn]
    have e₁ : Alt.mk K (.snoc ((fields.subst υs.toSubst).rel .pi) .prf
        (Tm.eqTy ((dtApp D υs.toList).shift fields.length) ((dtApp D υs.toList).shift fields.length)
          (s'.shift fields.length) (daltRhs K fields υs))) =
        Alt.mk K (daltTele K D fields υs s') := rfl
    rw [show Tm.apps (.rigid (.con K)) (υs.toList.map (fun u => (.all, u.shift fields.length)) ++
      fields.vars 0) = daltRhs K fields υs from rfl, e₁]
    refine .dalt hm hlυ ?_ hτ hp
    -- the contexts before and after coercion
    have hΓ₀ : WfCtx S (.snoc (Γ.append ((fields.subst υs.toSubst).rel .pi)) .prf
        (daltEq K D fields υs s)) := hb.wfCtx
    obtain ⟨hc, -⟩ := WfCtx.snoc_inv hΓ₀
    obtain ⟨-, -, hυn, -, hsn', hkυ'⟩ := hc.eqTy_inv
    have hw₁ := hc.wfCtx
    have hs'n := hs'.weaken hw₁
    rw [hn] at hs'n
    have hΔ₀ : WfCtx S (Γ.append (daltTele K D fields υs s')) :=
      .prf (HasType.eqTy hυn hυn hs'n hkυ') (.eq _ _ _ _)
    -- `step s ; c'` has the type of `c`, at the phase of the casts in `s`
    have hs := hsq.phaseIn (Phase.pi_rel_in_all q)
    have hqc := Phase.coe_isPrf (Phase.pi.rel q)
    obtain ⟨φ, hφ⟩ := hsq.step_premise (Phase.rel_not_isPrf _ _ (by decide))
    have hstep : HasType S Γ (Phase.pi.rel q).coe (.step s)
        (Tm.eqTy (dtApp D υs.toList) (dtApp D υs.toList) s s') :=
      .step hqc hs hs' hk hφ
    have hstep' := hstep.weaken hΔ₀
    simp only [daltTele_length] at hstep'
    have hvar := HasType.var (q := (Phase.pi.rel q).coe) hΔ₀ .here
      (by cases q <;> simp_all [Phase.IsPrf, Phase.rel, Phase.coe] <;> constructor)
    have sh : ∀ t : Tm, (t.shift fields.length).shift 1 = t.shift (fields.length + 1) :=
      fun t => Tm.shift_shift t _ _
    have htrans := HasType.trans' (S := S) (Γ := Γ.append (daltTele K D fields υs s'))
      (κ₁ := ((dtApp D υs.toList).shift fields.length).shift 1)
      (κ₂ := ((dtApp D υs.toList).shift fields.length).shift 1)
      (κ₃ := ((dtApp D υs.toList).shift fields.length).shift 1)
      (τ₁ := (s.shift fields.length).shift 1) (τ₂ := s'.shift (fields.length + 1))
      (τ₃ := (daltRhs K fields υs).shift 1)
      (by rw [sh, sh]; exact hstep')
      (by simpa only [daltEq, Tm.eqTy_shift, sh] using hvar)
      (hυn.weaken1 hΔ₀) (hυn.weaken1 hΔ₀) (hυn.weaken1 hΔ₀)
      (hsn'.weaken1 hΔ₀) (by rw [← sh]; exact hs'n.weaken1 hΔ₀) (hkυ'.weaken1 hΔ₀) hqc
    have hσ : SubstOK S q (Γ.append (daltTele K D fields υs s'))
        (dcastSubst fields.length ((dtApp D υs.toList).shift fields.length)
          ((dtApp D υs.toList).shift fields.length) (s.shift fields.length) s'
          (daltRhs K fields υs) (.step s)) (Γ.append (daltTele K D fields υs s)) := by
      intro i p' T hl Θ hw q' hr hp'
      rw [daltTele_eq, Tele.append_snoc] at hl
      cases hl with
      | here =>
        rw [Tm.shift_succ_subst_dcast (k := 0)]
        exact (htrans.weaken hw).phaseIn (Phase.dcast_phaseIn q q' hq hr hp')
      | there hl' =>
        rename_i j T₀
        rw [Tm.shift_succ_subst_dcast (k := 0)]
        exact (HasType.var hΔ₀ (.there hl') hp').weaken hw
    have := HasType.substGen hσ hΔ₀ hb .nil rfl (Phase.Reach.refl q)
    simp only [Tele.subst, Tele.append_nil, Tele.length_nil, upSubN] at this
    rwa [Tm.shift_succ_subst_dcast] at this

/-! ## The push rule for scrutinees -/

theorem HasType.tycon_inv {S : Sig} {Γ : Tele} {q : Phase} {D : Name} {T : Tm}
    (h : HasType S Γ q (.rigid (.tycon D)) T) :
    q = .all ∧ ∃ params Ks, .tycon D params Ks ∈ S ∧ T = tyconKind params := by
  cases h with
  | tycon _ hm => exact ⟨rfl, _, _, hm, rfl⟩

theorem HasType.tycon_spine {S : Sig} {Γ : Tele} {q : Phase} {D : Name} {l : List (Phase × Tm)}
    (h : HasType S Γ q (Tm.apps (.rigid (.tycon D)) l) .star) :
    ∃ params Ks, .tycon D params Ks ∈ S ∧ l.map Prod.fst = params.phases ∧
      VecTy S Γ (Vec.ofList (l.map Prod.snd)) (params.rel q) := by
  have hS := h.wfSig
  obtain ⟨F, hF⟩ := HasType.apps_head _ l rfl h
  obtain ⟨rfl, params, Ks, hm, rfl⟩ := hF.tycon_inv
  obtain ⟨Θ₁, Θ₂, e, hph, hv, eR⟩ := HasType.apps_inv hS NotQuant.star _ l rfl hF h
  rcases Θ₂ with _ | ⟨Θ₂₀, p₂, κ₂⟩
  · simp only [Tele.append_nil] at e
    subst e
    exact ⟨_, _, hm, hph, hv⟩
  · obtain ⟨p', κ', Θ₃, e₃⟩ := Tele.cons_view (Θ := .snoc Θ₂₀ p₂ κ₂) (by simp)
    rw [e₃, Tele.discharge_append] at eR
    exact absurd eR (by simp [Tele.discharge, Tm.subst])

theorem dtApp_params_ty {S : Sig} {Γ : Tele} {D : Name} {params : Tele} {τs : List Tm}
    {Ks : List Name} (h : HasType S Γ .all (dtApp D τs) .star) (hD : .tycon D params Ks ∈ S)
    (hall : params.AllAt .all) : VecTy S Γ (Vec.ofList τs) params := by
  obtain ⟨params', Ks', hD', -, hv⟩ := h.tycon_spine
  obtain ⟨rfl, -⟩ := h.wfSig.tycon_unique hD hD'
  rw [Tele.rel_allAt_all hall] at hv
  simpa [dtApp, List.map_map, Function.comp_def] using hv

theorem kpush_ty {S : Sig} {Γ : Tele} {q p : Phase} {K D : Name} {params fields : Tele}
    {γ : Tm} {τs υs : List Tm} {args : List (Phase × Tm)}
    (hscr : HasType S Γ q (Tm.apps (.rigid (.con K)) (τs.map (.all, ·) ++ args)) (dtApp D τs))
    (hq : ¬ q.IsPrf)
    (hγ : HasType S Γ q.coe γ (Tm.eqTy .star .star (dtApp D τs) (dtApp D υs)))
    (hm : .con p K D params fields ∈ S) (hτ : τs.length = params.length)
    (hυ : υs.length = params.length) (ha : args.length = fields.length) :
    HasType S Γ q (kpushResult K params fields γ τs υs args) (dtApp D υs) := by
  have hS := hscr.wfSig
  have hΓ := hscr.wfCtx
  obtain ⟨-, hall, ⟨_, hD, -⟩, hty⟩ := hS.entry hm
  obtain ⟨-, hph, hvδ, hpq⟩ := con_spine_split hscr hm rfl ha
  obtain ⟨-, -, -, -, hdτ, hdυ⟩ := hγ.sanity.eqTy_inv
  have hτv := dtApp_params_ty hdτ hD hall
  have hυv := dtApp_params_ty hdυ hD hall
  have hτpre := fun m hm => dtApp_prefix_ty (τs := τs) hΓ hD hall hτv m (by omega)
  have hυpre := fun m hm => dtApp_prefix_ty (τs := υs) hΓ hD hall hυv m (by omega)
  obtain ⟨hω₀, hL, hR⟩ := kpushTelcoV_ty (n := τs.length) (Phase.coe_isPrf q) hγ hτpre
    (fun m hm => hυpre m (by omega)) rfl (by omega) params (Vec.ofList τs) (Vec.ofList υs) hall
    hτv hυv ⟨[], by simp⟩ ⟨[], by simp⟩
  have hlω : (kpushTelcoV τs.length γ (Vec.ofList τs) (Vec.ofList υs)).length = params.length := by
    rw [kpushTelcoV_length _ _ _ _ (by simp; omega)]; simp [hτ]
  obtain ⟨-, hvnew, -, -⟩ := tcext_ty (q := q) hq hω₀ (by rw [hL]; exact Agree.refl _ _)
    (by rw [hR]; exact Agree.refl _ _) hlω (by simp [hτ]) (by simp [hυ]) fields
    (Vec.ofList (args.map Prod.snd)) hty.wfCtx hvδ
  have hlr := (tcext_length (kpushTelcoV τs.length γ (Vec.ofList τs) (Vec.ofList υs)) params
    (Vec.ofList (args.map Prod.snd)) fields (by simp [ha])).2
  -- the new arguments
  have hv : VecTy S Γ ((Vec.ofList υs).appendV (Vec.ofList (tcext (kpushTelcoV τs.length γ
      (Vec.ofList τs) (Vec.ofList υs)) params (Vec.ofList (args.map Prod.snd)) fields).2))
      ((params.append fields).rel q) := by
    rw [Tele.rel_append]
    refine VecTy.append (by rw [Tele.rel_allAt_all hall]; exact hυv) ?_
    rw [Tele.rel_subst]; exact hvnew
  have hhead : HasType S Γ q (.rigid (.con K)) ((params.append fields).discharge
      (Tm.apps (.rigid (.tycon D)) (params.vars fields.length))) := .con hΓ hm hpq
  have := HasType.apps_vec hv hhead
  -- the result
  rw [Tm.apps_subst] at this
  have hvars := Tele.vars_toSubst params (Vec.ofList υs) (Vec.ofList (tcext (kpushTelcoV τs.length γ
      (Vec.ofList τs) (Vec.ofList υs)) params (Vec.ofList (args.map Prod.snd)) fields).2)
    (by simp [hυ])
  rw [Vec.length_ofList, hlr] at hvars
  rw [hvars, Tele.phases_allAt hall, Vec.toList_ofList,
    show params.length = υs.length by omega, zip_replicate] at this
  rw [Vec.toList_appendV, Vec.toList_ofList, Vec.toList_ofList, Tele.phases_append,
    Tele.phases_allAt hall, ← hph, List.zip_append (by simp; omega),
    show params.length = υs.length by omega, zip_replicate] at this
  exact this

end DependentCore.Evidence
