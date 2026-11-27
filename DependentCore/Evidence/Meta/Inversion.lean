import DependentCore.Evidence.Meta.KPush

/-!
# Further inversion lemmas

Inversion for case branches, constructor heads and fully applied constructors,
used in the proof of subject reduction.
-/

namespace DependentCore.Evidence

theorem Alts.find?_mem (K : Name) : ∀ (as : Alts) {Δ : Tele} {b : Tm},
    as.find? K = some (Δ, b) → Alt.mk K Δ b ∈ as.toList
  | .nil, _, _, h => nomatch h
  | .cons (.mk K' Δ' b') as, Δ, b, h => by
    simp only [Alts.find?] at h
    split at h
    · cases h; rename_i hK; subst hK; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (Alts.find?_mem K as h)

theorem AltTy.inv {S : Sig} {Γ : Tele} {q : Phase} {K : Name} {Δ : Tele} {b υ τ : Tm}
    (h : AltTy S Γ q (.mk K Δ b) υ τ) :
    ∃ (p : Phase) (D : Name) (params fields : Tele) (υs : Vec),
      .con p K D params fields ∈ S ∧ υs.length = params.length ∧
      Δ = fields.subst υs.toSubst ∧ υ = dtApp D υs.toList ∧
      HasType S (Γ.append Δ) q b (τ.shift fields.length) ∧ HasType S Γ .all τ .star ∧ PhaseIn p q := by
  generalize e : Alt.mk K Δ b = a at h
  cases h with
  | alt hm hl hb hτ hp =>
    simp only [Alt.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨_, _, _, _, _, hm, hl, rfl, rfl, hb, hτ, hp⟩

theorem DAltTy.inv {S : Sig} {Γ : Tele} {q : Phase} {K : Name} {Δ : Tele} {b s υ τ : Tm}
    (h : DAltTy S Γ q (.mk K Δ b) s υ τ) :
    ∃ (p : Phase) (D : Name) (params fields : Tele) (υs : Vec),
      .con p K D params fields ∈ S ∧ υs.length = params.length ∧
      Δ = daltTele K D fields υs s ∧ υ = dtApp D υs.toList ∧
      HasType S (Γ.append Δ) q b (τ.shift (fields.length + 1)) ∧ HasType S Γ .all τ .star ∧
      PhaseIn p (Phase.pi.rel q) := by
  generalize e : Alt.mk K Δ b = a at h
  cases h with
  | dalt hm hl hb hτ hp =>
    simp only [Alt.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨_, _, _, _, _, hm, hl, rfl, rfl, hb, hτ, hp⟩

theorem HasType.con_inv {S : Sig} {Γ : Tele} {q : Phase} {K : Name} {T : Tm}
    (h : HasType S Γ q (.rigid (.con K)) T) :
    ∃ p D params fields, .con p K D params fields ∈ S ∧ T = conType D params fields ∧ PhaseIn p q := by
  cases h with
  | con _ hm hp => exact ⟨_, _, _, _, hm, rfl, hp⟩

theorem HasType.lam_inv {S : Sig} {Γ : Tele} {q p : Phase} {κ e T : Tm}
    (h : HasType S Γ q (.lam p κ e) T) :
    ∃ τ, q.IsNonTy ∧ HasType S (.snoc Γ p κ) q e τ ∧ T = .quant p κ τ := by
  cases h with
  | lam hq h => exact ⟨_, hq, h, rfl⟩

theorem HasType.apps_head {S : Sig} {Γ : Tele} {q : Phase} {f : Tm} :
    ∀ (n : Nat) (l : List (Phase × Tm)), l.length = n → ∀ {R : Tm},
    HasType S Γ q (Tm.apps f l) R → ∃ F, HasType S Γ q f F := by
  intro n
  induction n with
  | zero =>
    intro l hl R h
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hl
    exact ⟨R, h⟩
  | succ n ih =>
    intro l hl R h
    rcases List.eq_nil_or_concat l with rfl | ⟨l', ⟨p, a⟩, rfl⟩
    · exact (Nat.succ_ne_zero _ hl.symm).elim
    simp only [List.concat_eq_append, Tm.apps_concat] at h
    obtain ⟨A, B, h₁, -, -⟩ := h.app_inv
    exact ih l' (Nat.succ.inj ((List.length_concat ..).symm.trans hl)) h₁

theorem Vec.appendV_assoc (a b : Vec) : ∀ c : Vec, (a.appendV b).appendV c = a.appendV (b.appendV c)
  | .nil => rfl
  | .snoc c t => by simp [Vec.appendV, Vec.appendV_assoc a b c]

/-- The variables of a telescope instantiated by a vector. -/
theorem Tele.vars_toSubst : ∀ (Θ : Tele) (δ₁ δ₂ : Vec), δ₁.length = Θ.length →
    (Θ.vars δ₂.length).map (fun a => (a.1, a.2.subst (δ₁.appendV δ₂).toSubst)) =
      Θ.phases.zip δ₁.toList
  | .nil, .nil, _, _ => rfl
  | .snoc Θ p _, .snoc δ₁ t, δ₂, hl => by
    have hl' : δ₁.length = Θ.length := Nat.succ.inj hl
    have ih := Tele.vars_toSubst Θ δ₁ ((Vec.snoc .nil t).appendV δ₂) hl'
    have e₁ : ((Vec.snoc .nil t).appendV δ₂).length = δ₂.length + 1 := by
      rw [Vec.length_appendV]; exact Nat.add_comm _ _
    have e₂ : δ₁.appendV ((Vec.snoc .nil t).appendV δ₂) = (Vec.snoc δ₁ t).appendV δ₂ := by
      rw [← Vec.appendV_assoc]; rfl
    rw [e₁, e₂] at ih
    simp only [Tele.vars, List.map_append, List.map_cons, List.map_nil, Tele.phases, Vec.toList,
      ih]
    rw [List.zip_append (by rw [Tele.length_phases, Vec.toList_length, hl'])]
    simp only [Tm.subst_var_eq, List.zip_cons_cons, List.zip_nil_left]
    have : ((Vec.snoc δ₁ t).appendV δ₂).toSubst (0 + δ₂.length) = t :=
      Vec.appendV_toSubst_add _ _ _
    simp only [Nat.zero_add] at this
    rw [this]
  | .nil, .snoc _ _, _, hl => (Nat.succ_ne_zero _ hl).elim
  | .snoc _ _ _, .nil, _, hl => (Nat.succ_ne_zero _ hl.symm).elim

/-- A fully applied data constructor. -/
theorem HasType.con_spine {S : Sig} {Γ : Tele} {q : Phase} {K : Name} {l : List (Phase × Tm)} {R : Tm}
    (h : HasType S Γ q (Tm.apps (.rigid (.con K)) l) R) (hR : ∀ p κ τ, R ≠ .quant p κ τ) :
    ∃ p D params fields, .con p K D params fields ∈ S ∧ PhaseIn p q ∧
      l.map Prod.fst = (params.append fields).phases ∧
      VecTy S Γ (Vec.ofList (l.map Prod.snd)) ((params.append fields).rel q) ∧
      R = (Tm.apps (.rigid (.tycon D)) (params.vars fields.length)).subst
        (Vec.ofList (l.map Prod.snd)).toSubst := by
  have hS := h.wfSig
  obtain ⟨F, hF⟩ := HasType.apps_head _ l rfl h
  obtain ⟨p, D, params, fields, hm, rfl, hp⟩ := hF.con_inv
  obtain ⟨Θ₁, Θ₂, e, hph, hv, eR⟩ :=
    HasType.apps_inv hS (NotQuant.apps_rigid _ _) _ l rfl hF h
  rcases Θ₂ with _ | ⟨Θ₂₀, p₂, κ₂⟩
  · simp only [Tele.append_nil] at e
    subst e
    exact ⟨p, D, params, fields, hm, hp, hph, hv, eR⟩
  · obtain ⟨p', κ', Θ₃, e₃⟩ := Tele.cons_view (Θ := .snoc Θ₂₀ p₂ κ₂) (by simp)
    rw [e₃, Tele.discharge_append] at eR
    exact absurd eR (hR _ _ _)

theorem dtApp_ne_quant (D : Name) (τs : List Tm) : ∀ p κ τ, dtApp D τs ≠ .quant p κ τ := by
  intro p κ τ e
  have := congrArg (fun t => t.headArgs.1) e
  simp [dtApp, Tm.headArgs_apps, Tm.headArgs] at this

theorem IsProp.quant_inv {p : Phase} {κ φ : Tm} (h : IsProp (.quant p κ φ)) : IsProp φ := by
  cases h with
  | quant _ _ _ h => exact h

end DependentCore.Evidence
