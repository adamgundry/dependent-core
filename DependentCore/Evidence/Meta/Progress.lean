import DependentCore.Evidence.Meta.SubjectReduction

/-!
# Progress

Theorem "Progress": a closed well-typed expression (at a non-proof phase) is a
value, a coerced value, or can take a step.

The thesis derives progress from the consistency of closed coercions (Theorem
"Consistency").  Here consistency is a hypothesis (`Consistent`), as is the
requirement that every declared function has a definition (`Complete`; the
thesis's notion of a "good" signature includes both).  Consistency holds for
valid signatures without axioms (`DependentCore.Evidence.Meta.Consistency`,
which also proves type safety without the hypothesis); it fails for the rules of
the thesis (`DependentCore.Evidence.Inconsistency`).

Progress is stated for the runtime phases `Π` and `dyn`, as in the thesis
(which states it for `dyn`).  Types (phase `∀`) can get stuck, as the casts
they contain are irrelevant proofs, which need not be consistent.
-/

namespace DependentCore.Evidence

/-! ## Statement -/

/-- Value types `ξ`: quantifiers and applied rigid constructors. -/
inductive IsValTy : Tm → Prop where
  | quant (p : Phase) (κ τ : Tm) : IsValTy (.quant p κ τ)
  | rigid (h : Head) (args : List (Phase × Tm)) : IsValTy (Tm.apps (.rigid h) args)

/-- Two value types have the same head: quantifiers at the same phase, or the
same rigid constructor. -/
def SameHead (K Q : Tm) : Prop :=
  (∃ p κ τ κ' τ', K = .quant p κ τ ∧ Q = .quant p κ' τ') ∨
  (∃ h l l', K = Tm.apps (.rigid h) l ∧ Q = Tm.apps (.rigid h) l')

/-- Consistency of closed coercions (Theorem "Consistency"): a closed coercion
between value types relates types with the same head. -/
def Consistent (S : Sig) : Prop :=
  ∀ γ K Q, HasType S .nil .prf γ (Tm.eqTy .star .star K Q) → IsValTy K → IsValTy Q →
    SameHead K Q

/-- Every declared function has a definition. -/
def Complete (S : Sig) : Prop :=
  ∀ p F Δ κ, SigEnt.fn p F Δ κ ∈ S → ∃ t, SigEnt.fndef p F Δ κ t ∈ S

/-- `t` is a value, a coerced value, or can take a step. -/
def Progresses (S : Sig) (t : Tm) : Prop :=
  IsVal t ∨ (∃ v γ, t = .cast v γ ∧ IsVal v) ∨ ∃ t', Step S .nil t t'

/-! ## Canonical forms -/

theorem Tm.apps_rigid_ne_quant (h : Head) (l : List (Phase × Tm)) (p : Phase) (κ τ : Tm) :
    Tm.apps (.rigid h) l ≠ .quant p κ τ := by
  intro e
  have := congrArg (fun t => t.headArgs.1) e
  simp [Tm.headArgs_apps, Tm.headArgs] at this

theorem Tm.apps_rigid_inj_head {h h' : Head} {l l' : List (Phase × Tm)}
    (e : Tm.apps (.rigid h) l = Tm.apps (.rigid h') l') : h = h' :=
  (Tm.apps_rigid_inj e).1

/-- The types of rigid constructors: a telescope discharged over an applied
rigid constructor, which is a type constructor only for data constructors. -/
theorem HasType.rigid_type {S : Sig} {Γ : Tele} {q : Phase} {h : Head} {F : Tm}
    (hF : HasType S Γ q (.rigid h) F) :
    ∃ (Θ : Tele) (h' : Head) (l : List (Phase × Tm)),
      F = Θ.discharge (Tm.apps (.rigid h') l) ∧ (∀ D, h' = .tycon D → ∃ K, h = .con K) := by
  generalize e : Tm.rigid h = t at hF
  cases hF with
  | tycon =>
    cases e
    exact ⟨_, .star, [], rfl, fun _ e => nomatch e⟩
  | con =>
    cases e
    exact ⟨_, _, _, rfl, fun _ _ => ⟨_, rfl⟩⟩
  | star =>
    cases e
    exact ⟨.nil, .star, [], rfl, fun _ e => nomatch e⟩
  | eq =>
    cases e
    exact ⟨.snoc (.snoc (.snoc (.snoc .nil .all .star) .all .star) .dyn (.var 1)) .dyn (.var 1),
      .star, [], rfl, fun _ e => nomatch e⟩
  | _ => cases e

/-- The type of an applied rigid constructor is either a quantifier or an
applied rigid constructor. -/
theorem HasType.rigid_spine_type {S : Sig} {Γ : Tele} {q : Phase} {h : Head}
    {l : List (Phase × Tm)} {T : Tm} (ht : HasType S Γ q (Tm.apps (.rigid h) l) T) :
    (∃ p κ τ, T = .quant p κ τ) ∨
      (∃ h' l', T = Tm.apps (.rigid h') l' ∧ (∀ D, h' = .tycon D → ∃ K, h = .con K)) := by
  obtain ⟨F, hF⟩ := HasType.apps_head _ l rfl ht
  obtain ⟨Θ, h', l₀, rfl, hh'⟩ := hF.rigid_type
  obtain ⟨Θ₁, Θ₂, -, -, -, eR⟩ :=
    HasType.apps_inv ht.wfSig (NotQuant.apps_rigid _ _) _ l rfl hF ht
  rcases Θ₂ with _ | ⟨Θ₂₀, p₂, κ₂⟩
  · right
    rw [eR]
    simp only [Tele.discharge, Tm.apps_subst, Tm.subst]
    exact ⟨h', _, rfl, hh'⟩
  · left
    obtain ⟨p', κ', Θ₃, e₃⟩ := Tele.cons_view (Θ := .snoc Θ₂₀ p₂ κ₂) (by simp)
    rw [eR, e₃, Tele.discharge_append]
    exact ⟨_, _, _, rfl⟩

/-- Canonical forms: the type of a value is a value type. -/
theorem IsVal.type {S : Sig} {Γ : Tele} {q : Phase} {v T : Tm} (hv : IsVal v)
    (ht : HasType S Γ q v T) : IsValTy T := by
  cases hv with
  | con h args =>
    rcases ht.rigid_spine_type with ⟨p, κ, τ, rfl⟩ | ⟨h', l', rfl, -⟩
    · exact .quant _ _ _
    · exact .rigid _ _
  | quant =>
    obtain ⟨-, rfl, -, -⟩ := ht.quant_inv
    exact .rigid .star []
  | lam =>
    obtain ⟨τ, -, -, rfl⟩ := ht.lam_inv
    exact .quant _ _ _

/-- Canonical forms: a value whose type is an applied type constructor is an
applied data constructor. -/
theorem IsVal.of_tycon {S : Sig} {Γ : Tele} {q : Phase} {v : Tm} {D : Name}
    {l : List (Phase × Tm)} (hv : IsVal v) (ht : HasType S Γ q v (Tm.apps (.rigid (.tycon D)) l)) :
    ∃ K args, v = Tm.apps (.rigid (.con K)) args := by
  cases hv with
  | con h args =>
    rcases ht.rigid_spine_type with ⟨p, κ, τ, e⟩ | ⟨h', l', e, hh'⟩
    · exact absurd e (Tm.apps_rigid_ne_quant _ _ _ _ _)
    · obtain ⟨K, rfl⟩ := hh' D (Tm.apps_rigid_inj_head e).symm
      exact ⟨K, args, rfl⟩
  | quant =>
    obtain ⟨-, e, -, -⟩ := ht.quant_inv
    have := congrArg (fun t => t.headArgs.1) e
    simp [Tm.headArgs_apps, Tm.headArgs] at this
  | lam =>
    obtain ⟨τ, -, -, e⟩ := ht.lam_inv
    exact absurd e (Tm.apps_rigid_ne_quant _ _ _ _ _)

/-- A fully applied data constructor, with its parameters and fields split. -/
theorem con_spine_dt {S : Sig} {Γ : Tele} {q : Phase} {K D : Name} {l l' : List (Phase × Tm)}
    {R : Tm} (h : HasType S Γ q (Tm.apps (.rigid (.con K)) l) R)
    (hR : R = Tm.apps (.rigid (.tycon D)) l') :
    ∃ p params fields tys args, .con p K D params fields ∈ S ∧ l = tys ++ args ∧
      tys.length = params.length ∧ args.length = fields.length ∧
      R = dtApp D (tys.map Prod.snd) := by
  have hS := h.wfSig
  obtain ⟨p, D', params, fields, hm, -, hph, -, eR⟩ :=
    h.con_spine (by rw [hR]; exact Tm.apps_rigid_ne_quant _ _)
  obtain ⟨-, hall, -, -⟩ := hS.entry hm
  have hl : l.length = params.length + fields.length := by
    have := congrArg List.length hph
    simpa [Tele.phases_append] using this
  obtain ⟨tys, args, rfl, h₁, h₂⟩ : ∃ tys args, l = tys ++ args ∧ tys.length = params.length ∧
      args.length = fields.length :=
    ⟨l.take params.length, l.drop params.length, (List.take_append_drop _ _).symm,
      by simp; omega, by simp; omega⟩
  -- the datatype of the constructor is that of its type
  have hDD : D = D' := by
    have e := hR.symm.trans eR
    rw [Tm.apps_subst] at e
    have := congrArg (fun t => t.headArgs.1) e
    simpa [Tm.headArgs_apps, Tm.headArgs, Tm.subst] using this
  subst hDD
  refine ⟨p, params, fields, tys, args, hm, rfl, h₁, h₂, ?_⟩
  rw [eR, List.map_append, Vec.ofList_append, Tm.apps_subst]
  have hvars := Tele.vars_toSubst params (Vec.ofList (tys.map Prod.snd))
    (Vec.ofList (args.map Prod.snd)) (by simp [h₁])
  rw [Vec.length_ofList, List.length_map, h₂] at hvars
  rw [hvars, Tele.phases_allAt hall, Vec.toList_ofList]
  have : params.length = (tys.map Prod.snd).length := by simp [h₁]
  rw [this, zip_replicate]
  rfl

/-! ## Scrutinees -/

/-- The runtime phases `Π` and `dyn`, at which expressions are evaluated. -/
def Phase.IsRun (q : Phase) : Prop := q = .pi ∨ q = .dyn

theorem Phase.IsRun.coe {q : Phase} (hq : q.IsRun) : q.coe = .prf := by
  rcases hq with rfl | rfl <;> rfl

theorem Phase.IsRun.not_isPrf {q : Phase} (hq : q.IsRun) : ¬ q.IsPrf := by
  rcases hq with rfl | rfl <;> decide

theorem Phase.IsRun.pi_rel {q : Phase} (hq : q.IsRun) : (Phase.pi.rel q).IsRun := by
  rcases hq with rfl | rfl <;> exact .inl rfl

/-- A closed scrutinee of a datatype is an applied data constructor or can take a
step (possibly pushing a coercion into the arguments of a data constructor). -/
theorem scrutinee_progress {S : Sig} (hcons : Consistent S) {q : Phase} {t : Tm} {D : Name}
    {υs : List Tm} (hq : q.IsRun) (ht : HasType S .nil q t (dtApp D υs)) (hp : Progresses S t) :
    (∃ p K params fields tys args, t = Tm.apps (.rigid (.con K)) (tys ++ args) ∧
      .con p K D params fields ∈ S ∧ tys.length = params.length ∧ args.length = fields.length) ∨
    ∃ t', KStep S .nil t t' := by
  have hS := ht.wfSig
  rcases hp with hv | ⟨v, γ, rfl, hv⟩ | ⟨t', hst⟩
  · obtain ⟨K, l, rfl⟩ := hv.of_tycon (l := υs.map (.all, ·)) ht
    obtain ⟨p, params, fields, tys, args, hm, rfl, h₁, h₂, -⟩ := con_spine_dt ht rfl
    exact .inl ⟨p, K, params, fields, tys, args, rfl, hm, h₁, h₂⟩
  · cases ht with
    | cast hv' hγ _ =>
      rw [hq.coe] at hγ
      rcases hcons _ _ _ hγ (hv.type hv') (.rigid _ _) with
        ⟨p, κ, τ, κ', τ', -, e⟩ | ⟨h, l, l', rfl, e⟩
      · exact absurd e (dtApp_ne_quant _ _ _ _ _)
      · obtain rfl : h = .tycon D := (Tm.apps_rigid_inj_head e).symm
        obtain ⟨K, args₀, rfl⟩ := hv.of_tycon hv'
        obtain ⟨p, params, fields, tys, args, hm, rfl, h₁, h₂, eK⟩ := con_spine_dt hv' rfl
        rw [eK] at hv' hγ
        obtain ⟨htys, -, -, -⟩ := con_spine_split hv' hm rfl h₂
        obtain ⟨-, hall, ⟨_, hD, -⟩, -⟩ := hS.entry hm
        obtain ⟨-, -, -, -, -, hdυ⟩ := hγ.sanity.eqTy_inv
        have hυ := (dtApp_params_ty hdυ hD hall).length
        rw [Vec.length_ofList] at hυ
        rw [htys]
        exact .inr ⟨_, .kpush (hγ.phaseIn .prf_irr) hm (by simp; omega) hυ h₂⟩
    | cast_prf hq' => exact absurd hq' hq.not_isPrf
  · exact .inr ⟨t', .on hst⟩

/-- Coercion of the branches of a dependent case expression always exists. -/
theorem DAltTy.dcast_exists {S : Sig} {Γ : Tele} {q : Phase} {s υ τ γ s' : Tm} :
    ∀ {as : Alts}, (∀ a ∈ as.toList, DAltTy S Γ q a s υ τ) → ∃ as', DCastAlts γ s' as as'
  | .nil, _ => ⟨.nil, .nil⟩
  | .cons (.mk K Δ b) as, h => by
    obtain ⟨as', has'⟩ := DAltTy.dcast_exists (as := as) fun a ha => h a (List.mem_cons_of_mem _ ha)
    obtain ⟨p, D, params, fields, υs, -, -, rfl, -, -, -, -⟩ := (h _ List.mem_cons_self).inv
    exact ⟨_, .cons .mk has'⟩

/-! ## Progress -/

theorem progress {S : Sig} (hcons : Consistent S) (hcomp : Complete S) {q : Phase} {t κ : Tm} :
    HasType S .nil q t κ → q.IsRun → Progresses S t
  | .var _ hl _, _ => nomatch hl
  | .tycon _ _, _ => .inl (.con _ [])
  | .con _ _ _, _ => .inl (.con _ [])
  | .fn hm hv _, _ => by
    obtain ⟨b, hb⟩ := hcomp _ _ _ _ hm
    exact .inr (.inr ⟨_, .defn hb (by rw [hv.length, Tele.length_rel])⟩)
  | .app (p := p) (s := s) h₁ h₂, hq => by
    rcases progress hcons hcomp h₁ hq with hv | ⟨v, γ, rfl, hv⟩ | ⟨f', hf⟩
    · cases hv with
      | con h l => exact .inl (by rw [← Tm.apps_concat]; exact .con _ _)
      | quant => obtain ⟨-, e, -, -⟩ := h₁.quant_inv; exact nomatch e
      | lam =>
        obtain ⟨τ, -, -, e⟩ := h₁.lam_inv
        simp only [Tm.quant.injEq] at e
        obtain ⟨rfl, -, -⟩ := e
        exact .inr (.inr ⟨_, .beta⟩)
    · cases h₁ with
      | cast hv' hγ _ =>
        rw [hq.coe] at hγ
        have hγi := hγ.phaseIn .prf_irr
        rcases hcons _ _ _ hγ (hv.type hv') (.quant _ _ _) with
          ⟨p', κ, τ, κ', τ', rfl, e⟩ | ⟨h, l, l', -, e⟩
        · simp only [Tm.quant.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          refine .inr (.inr ?_)
          cases p with
          | all => exact ⟨_, .tpush trivial hv hγi⟩
          | pi => exact ⟨_, .tpush trivial hv hγi⟩
          | prf => exact ⟨_, .cpush trivial hv hγi⟩
          | dyn => exact ⟨_, .push hv hγi⟩
          | irr => exact ⟨_, .cpush trivial hv hγi⟩
        · exact absurd e.symm (Tm.apps_rigid_ne_quant _ _ _ _ _)
      | cast_prf hq' => exact absurd hq' hq.not_isPrf
    · exact .inr (.inr ⟨_, .cx_app hf⟩)
  | .quant _ _, _ => .inl (.quant _ _ _)
  | .cast h₁ h₂ _, hq => by
    rcases progress hcons hcomp h₁ hq with hv | ⟨v, γ', rfl, hv⟩ | ⟨t', ht'⟩
    · exact .inr (.inl ⟨_, _, rfl, hv⟩)
    · cases h₁ with
      | cast _ hγ' _ =>
        exact .inr (.inr ⟨_, .coe hv (hγ'.phaseIn (Phase.coe_isPrf q).phaseIn_irr)
          (h₂.phaseIn (Phase.coe_isPrf q).phaseIn_irr)⟩)
      | cast_prf hq' => exact absurd hq' hq.not_isPrf
    · exact .inr (.inr ⟨_, .cx_cast ht'⟩)
  | .star _, _ => .inl (.con _ [])
  | .eq _, _ => .inl (.con _ [])
  | .lam _ _, _ => .inl (.lam _ _ _)
  | .case h₀ hq hne hD hex hs, hq' => by
    have hS := h₀.wfSig
    rcases scrutinee_progress hcons hq' h₀ (progress hcons hcomp h₀ hq') with
      ⟨p, K, params, fields, tys, args, rfl, hm, h₁, h₂⟩ | ⟨t', ht'⟩
    · obtain ⟨-, -, ⟨Ks', hD', hK⟩, -⟩ := hS.entry hm
      obtain ⟨-, rfl⟩ := hS.tycon_unique hD hD'
      obtain ⟨Δ, b, hf⟩ := hex K hK
      obtain ⟨p', D', params', fields', υs', hm', -, rfl, -, -, -, -⟩ :=
        (hs _ (Alts.find?_mem _ _ hf)).inv
      obtain ⟨-, -, -, rfl⟩ := hS.con_unique hm hm'
      exact .inr (.inr ⟨_, .case hf (by simp [h₂])⟩)
    · exact .inr (.inr ⟨_, .cx_case ht'⟩)
  | .dcase (q := q) h₀ hq hne hD hex hs, hq' => by
    have hS := h₀.wfSig
    have hq₀ := hq'.pi_rel
    rcases scrutinee_progress hcons hq₀ h₀ (progress hcons hcomp h₀ hq₀) with
      ⟨p, K, params, fields, tys, args, rfl, hm, h₁, h₂⟩ | ⟨s', hs'⟩
    · obtain ⟨-, -, ⟨Ks', hD', hK⟩, -⟩ := hS.entry hm
      obtain ⟨-, rfl⟩ := hS.tycon_unique hD hD'
      obtain ⟨Δ, b, hf⟩ := hex K hK
      obtain ⟨p', D', params', fields', υs', hm', -, rfl, -, -, -, -⟩ :=
        (hs _ (Alts.find?_mem _ _ hf)).inv
      obtain ⟨-, -, -, rfl⟩ := hS.con_unique hm hm'
      exact .inr (.inr ⟨_, .dcase hf (by simp [daltTele_length, h₂])⟩)
    · obtain ⟨as', has'⟩ := DAltTy.dcast_exists (γ := .step _) (s' := s') hs
      exact .inr (.inr ⟨_, .cx_dcase hs' has'⟩)
  | .resp hq _ _, hq' => absurd hq hq'.not_isPrf
  | .left hq _ _ _ _ _, hq' => absurd hq hq'.not_isPrf
  | .right hq _ _ _ _ _, hq' => absurd hq hq'.not_isPrf
  | .dom hq _, hq' => absurd hq hq'.not_isPrf
  | .cod hq _, hq' => absurd hq hq'.not_isPrf
  | .ax hq _ _, hq' => absurd hq hq'.not_isPrf
  | .app_ty hq _ _ _, hq' => absurd hq hq'.not_isPrf
  | .app_prf hq _ _ _, hq' => absurd hq hq'.not_isPrf
  | .quant_ty hq _ _ _ _ _, hq' => absurd hq hq'.not_isPrf
  | .quant_prf hq _ _ _ _, hq' => absurd hq hq'.not_isPrf
  | .dcase_cong hq _ _ _ _, hq' => absurd hq hq'.not_isPrf
  | .cast_prf hq _ _ _, hq' => absurd hq hq'.not_isPrf
  | .inst_ty hq _ _ _, hq' => absurd hq hq'.not_isPrf
  | .inst_prf hq _ _ _ _, hq' => absurd hq hq'.not_isPrf
  | .coh hq _ _, hq' => absurd hq hq'.not_isPrf
  | .step hq _ _ _ _, hq' => absurd hq hq'.not_isPrf
  | .kind hq _, hq' => absurd hq hq'.not_isPrf

/-- **Type safety.**  A closed well-typed runtime expression never gets stuck. -/
theorem type_safety {S : Sig} (hcons : Consistent S) (hcomp : Complete S) {e e' τ : Tm}
    (h : HasType S .nil .dyn e τ) (hs : Steps S .nil e e') : Progresses S e' :=
  progress hcons hcomp (subject_reduction_steps h hs) (.inr rfl)

end DependentCore.Evidence
