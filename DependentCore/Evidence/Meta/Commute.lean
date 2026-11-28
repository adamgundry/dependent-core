import DependentCore.Evidence.Meta.Sig

/-!
# Substitution commutes with the derived constructions

Equations pushing a substitution through the meta-level operations used in the
typing rules and reduction rules.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.Evidence

/-! ## Instantiation of telescopes -/

theorem toSubst_comp (δ : Vec) (σ : Nat → Tm) :
    Tm.subst (δ.subst σ).toSubst ∘ upSubN δ.length σ = Tm.subst σ ∘ δ.toSubst := by
  funext i
  simp only [Function.comp]
  by_cases h : i < δ.length
  · rw [upSubN_lt σ h]; exact Vec.subst_toSubst_lt σ δ i h
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + δ.length := ⟨i - δ.length, by omega⟩
    rw [upSubN_add, Vec.toSubst_add]
    have := Tm.shift_subst_toSubst (σ j) (δ.subst σ)
    rw [Vec.length_subst] at this
    exact this

/-- `σ ([δ/Δ] t) = [σ δ/Δ] (σ⁺ t)` -/
theorem Tm.toSubst_subst (t : Tm) (δ : Vec) (σ : Nat → Tm) :
    (t.subst δ.toSubst).subst σ = (t.subst (upSubN δ.length σ)).subst (δ.subst σ).toSubst := by
  simp only [Tm.subst_subst, toSubst_comp]

theorem Tele.toSubst_subst (Θ : Tele) (δ : Vec) (σ : Nat → Tm) :
    (Θ.subst δ.toSubst).subst σ = (Θ.subst (upSubN δ.length σ)).subst (δ.subst σ).toSubst := by
  simp only [Tele.subst_subst, toSubst_comp]

theorem Tm.subst1_subst (κ s : Tm) (σ : Nat → Tm) :
    (κ.subst1 s).subst σ = (κ.subst (upSub σ)).subst1 (s.subst σ) :=
  Tm.toSubst_subst κ (.snoc .nil s) σ

/-! ## Simple constructions -/

@[simp] theorem Tm.eqTy_subst (κ₁ κ₂ τ₁ τ₂ : Tm) (σ : Nat → Tm) :
    (Tm.eqTy κ₁ κ₂ τ₁ τ₂).subst σ = Tm.eqTy (κ₁.subst σ) (κ₂.subst σ) (τ₁.subst σ) (τ₂.subst σ) :=
  rfl

@[simp] theorem Tm.star_subst (σ : Nat → Tm) : Tm.star.subst σ = .star := rfl

@[simp] theorem Tm.refl_subst (τ : Tm) (σ : Nat → Tm) : (Tm.refl τ).subst σ = Tm.refl (τ.subst σ) :=
  rfl

theorem Tm.shift2_subst (t : Tm) (σ : Nat → Tm) :
    (t.shift 2).subst (upSub (upSub σ)) = (t.subst σ).shift 2 :=
  Tm.shift_subst_upSubN t 2 σ

@[simp] theorem Tm.sym_subst (κ₁ κ₂ τ₁ τ₂ γ : Tm) (σ : Nat → Tm) :
    (Tm.sym κ₁ κ₂ τ₁ τ₂ γ).subst σ =
      Tm.sym (κ₁.subst σ) (κ₂.subst σ) (τ₁.subst σ) (τ₂.subst σ) (γ.subst σ) := by
  simp only [Tm.sym, Tm.subst, Telco.subst, Tele.subst, Tm.symTele, Tm.refl, Tm.eqTy,
    Tele.length]
  show _ = Tm.cast _ (Tm.resp _ _ (Tm.eqTy _ ((κ₁.subst σ).shift 2) _ ((τ₁.subst σ).shift 2)))
  rw [← Tm.shift2_subst, ← Tm.shift2_subst]; rfl

@[simp] theorem Tm.trans_subst (κ₁ τ₁ κ₂ τ₂ κ₃ τ₃ γ₁ γ₂ : Tm) (σ : Nat → Tm) :
    (Tm.trans κ₁ τ₁ κ₂ τ₂ κ₃ τ₃ γ₁ γ₂).subst σ =
      Tm.trans (κ₁.subst σ) (τ₁.subst σ) (κ₂.subst σ) (τ₂.subst σ) (κ₃.subst σ) (τ₃.subst σ)
        (γ₁.subst σ) (γ₂.subst σ) := by
  simp only [Tm.trans, Tm.subst, Telco.subst, Tele.subst, Tm.symTele, Tm.eqTy, Tele.length]
  show _ = Tm.cast _ (Tm.resp _ _ (Tm.eqTy ((κ₁.subst σ).shift 2) _ ((τ₁.subst σ).shift 2) _))
  rw [← Tm.shift2_subst, ← Tm.shift2_subst]; rfl

theorem Tm.lefts_subst (σ : Nat → Tm) : ∀ (k : Nat) (γ : Tm),
    (Tm.lefts k γ).subst σ = Tm.lefts k (γ.subst σ)
  | 0, _ => rfl
  | k + 1, γ => by simp only [Tm.lefts, Tm.subst, Tm.lefts_subst σ k γ]

@[simp] theorem Tm.nth_subst (n j : Nat) (γ : Tm) (σ : Nat → Tm) :
    (Tm.nth n j γ).subst σ = Tm.nth n j (γ.subst σ) := by
  simp only [Tm.nth, Tm.subst, Tm.lefts_subst]

theorem Tm.arr_subst (κ τ : Tm) (σ : Nat → Tm) :
    (Tm.arr κ τ).subst σ = Tm.arr (κ.subst σ) (τ.subst σ) := by
  simp only [Tm.arr, Tm.subst]; rw [Tm.shift1_subst_upSub]

theorem dtApp_subst (D : Name) (τs : List Tm) (σ : Nat → Tm) :
    (dtApp D τs).subst σ = dtApp D (τs.map (Tm.subst σ)) := by
  simp only [dtApp, Tm.apps_subst, List.map_map]; rfl

theorem IsProp.subst {φ : Tm} (h : IsProp φ) (σ : Nat → Tm) : IsProp (φ.subst σ) := by
  induction h generalizing σ with
  | eq => exact .eq _ _ _ _
  | quant p κ φ _ ih => exact .quant _ _ _ (ih _)

theorem IsVal.subst {v : Tm} (h : IsVal v) (σ : Nat → Tm) : IsVal (v.subst σ) := by
  cases h with
  | con h args => rw [Tm.apps_subst]; exact .con _ _
  | quant => exact .quant _ _ _
  | lam => exact .lam _ _ _

theorem RigidSpine.subst {t : Tm} (h : RigidSpine t) (σ : Nat → Tm) : RigidSpine (t.subst σ) := by
  induction h with
  | rigid => exact .rigid _
  | app p s _ ih => exact .app p _ ih

theorem RigidSpine.ren {t : Tm} (h : RigidSpine t) (ρ : Nat → Nat) : RigidSpine (t.ren ρ) := by
  induction h with
  | rigid => exact .rigid _
  | app p s _ ih => exact .app p _ ih

/-! ## Vectors, telescoped coercions and branches -/

theorem Vec.toList_subst (σ : Nat → Tm) : ∀ δ : Vec, (δ.subst σ).toList = δ.toList.map (Tm.subst σ)
  | .nil => rfl
  | .snoc δ t => by simp [Vec.subst, Vec.toList, Vec.toList_subst σ δ]

theorem Vec.ofList_subst (σ : Nat → Tm) (l : List Tm) :
    (Vec.ofList l).subst σ = Vec.ofList (l.map (Tm.subst σ)) := by
  rw [← Vec.ofList_toList ((Vec.ofList l).subst σ), Vec.toList_subst, Vec.toList_ofList]

@[simp] theorem Telco.lefts_subst (σ : Nat → Tm) : ∀ ω : Telco, (ω.subst σ).lefts = ω.lefts.subst σ
  | .nil => rfl
  | .snocTy ω _ _ _ => by simp [Telco.subst, Telco.lefts, Vec.subst, Telco.lefts_subst σ ω]
  | .snocNon ω _ _ => by simp [Telco.subst, Telco.lefts, Vec.subst, Telco.lefts_subst σ ω]
  | .snocDyn ω => by simp [Telco.subst, Telco.lefts, Vec.subst, Telco.lefts_subst σ ω]

@[simp] theorem Telco.rights_subst (σ : Nat → Tm) : ∀ ω : Telco, (ω.subst σ).rights = ω.rights.subst σ
  | .nil => rfl
  | .snocTy ω _ _ _ => by simp [Telco.subst, Telco.rights, Vec.subst, Telco.rights_subst σ ω]
  | .snocNon ω _ _ => by simp [Telco.subst, Telco.rights, Vec.subst, Telco.rights_subst σ ω]
  | .snocDyn ω => by simp [Telco.subst, Telco.rights, Vec.subst, Telco.rights_subst σ ω]

theorem Telco.append_subst (σ : Nat → Tm) (ω : Telco) : ∀ ω' : Telco,
    (ω.append ω').subst σ = (ω.subst σ).append (ω'.subst σ)
  | .nil => rfl
  | .snocTy ω' _ _ _ => by simp [Telco.append, Telco.subst, Telco.append_subst σ ω ω']
  | .snocNon ω' _ _ => by simp [Telco.append, Telco.subst, Telco.append_subst σ ω ω']
  | .snocDyn ω' => by simp [Telco.append, Telco.subst, Telco.append_subst σ ω ω']

theorem Alts.toList_subst (σ : Nat → Tm) : ∀ as : Alts, (as.subst σ).toList = as.toList.map (Alt.subst σ)
  | .nil => rfl
  | .cons a as => by simp [Alts.subst, Alts.toList, Alts.toList_subst σ as]

theorem Alts.map_subst (σ : Nat → Tm) (f g : Alt → Alt) (hfg : ∀ a, (f a).subst σ = g (a.subst σ)) :
    ∀ as : Alts, (as.map f).subst σ = (as.subst σ).map g
  | .nil => rfl
  | .cons a as => by simp [Alts.map, Alts.subst, hfg, Alts.map_subst σ f g hfg as]

theorem Alts.ne_nil_subst (σ : Nat → Tm) {as : Alts} (h : as ≠ .nil) : as.subst σ ≠ .nil := by
  cases as with
  | nil => exact absurd rfl h
  | cons => simp [Alts.subst]

theorem Alts.find?_subst (σ : Nat → Tm) (K : Name) : ∀ (as : Alts) {Δ : Tele} {b : Tm},
    as.find? K = some (Δ, b) → (as.subst σ).find? K = some (Δ.subst σ, b.subst (upSubN Δ.length σ))
  | .nil, _, _, h => nomatch h
  | .cons (.mk K' Δ' b') as, Δ, b, h => by
    simp only [Alts.find?] at h
    simp only [Alts.subst, Alt.subst, Alts.find?]
    split at h
    · cases h; simp [*]
    · simp [*, Alts.find?_subst σ K as h]

theorem Alts.mem_subst (σ : Nat → Tm) {as : Alts} {a : Alt} (h : a ∈ (as.subst σ).toList) :
    ∃ a₀ ∈ as.toList, a = a₀.subst σ := by
  rw [Alts.toList_subst] at h; simpa [eq_comm] using h

/-! ## Renamings that are shifts outside a local telescope -/

/-- `ρ` maps a context extended by `n` local bindings to one extended by `m`,
acting as the shift by `m - n` on the outer context. -/
def RenOK (n m : Nat) (ρ : Nat → Nat) : Prop := (∀ i, ρ (i + n) = i + m) ∧ ∀ i, i < n → ρ i < m

theorem Tm.ren_subst_comm {n m : Nat} {ρ : Nat → Nat} (h : RenOK n m ρ) (t : Tm) (σ : Nat → Tm) :
    (t.ren ρ).subst (upSubN m σ) = (t.subst (upSubN n σ)).ren ρ := by
  rw [Tm.subst_ren, Tm.ren_subst]; congr 1; funext i; simp only [Function.comp]
  by_cases hi : i < n
  · rw [upSubN_lt σ (h.2 i hi), upSubN_lt σ hi]; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + n := ⟨i - n, by omega⟩
    rw [h.1, upSubN_add, upSubN_add]
    simp only [Tm.shift, Tm.ren_ren]; congr 1; funext k; simp [Function.comp, h.1]

theorem lt_one_eq_zero : ∀ {i : Nat}, i < 1 → i = 0
  | 0, _ => rfl
  | _ + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)

theorem renOK_quant₁ : RenOK 1 3 quantRen₁ :=
  ⟨fun _ => rfl, fun i hi => by rw [lt_one_eq_zero hi]; decide⟩

theorem renOK_quant₂ : RenOK 1 3 quantRen₂ :=
  ⟨fun _ => rfl, fun i hi => by rw [lt_one_eq_zero hi]; decide⟩

theorem renOK_quantPrf₁ : RenOK 1 2 quantPrfRen₁ :=
  ⟨fun _ => rfl, fun i hi => by rw [lt_one_eq_zero hi]; decide⟩

theorem renOK_quantPrf₂ : RenOK 1 2 quantPrfRen₂ :=
  ⟨fun _ => rfl, fun i hi => by rw [lt_one_eq_zero hi]; decide⟩

theorem congQuantTele_subst (p : Phase) (κ₁ κ₂ : Tm) (σ : Nat → Tm) :
    (congQuantTele p κ₁ κ₂).subst σ = congQuantTele p (κ₁.subst σ) (κ₂.subst σ) := by
  simp only [congQuantTele, Tele.subst, Tele.length, Tm.eqTy_subst]
  have h1 := Tm.shift_subst_upSubN κ₂ 1 σ
  have h2 := Tm.shift_subst_upSubN κ₁ 2 σ
  have h3 := Tm.shift_subst_upSubN κ₂ 2 σ
  simp only [Nat.zero_add] at h1 h2 h3 ⊢
  rw [h1, h2, h3]; rfl

theorem Tele.length_congQuantTele (p : Phase) (κ₁ κ₂ : Tm) : (congQuantTele p κ₁ κ₂).length = 3 :=
  rfl

/-! ## Dependent case branches -/

theorem Tele.vars_subst (σ : Nat → Tm) : ∀ (Δ : Tele) (k m : Nat), k + Δ.length ≤ m →
    (Δ.vars k).map (fun a => (a.1, a.2.subst (upSubN m σ))) = Δ.vars k
  | .nil, _, _, _ => rfl
  | .snoc Δ p _, k, m, h => by
    simp only [Tele.vars, List.map_append, List.map_cons, List.map_nil]
    rw [Tele.vars_subst σ Δ (k + 1) m (by simp at h; omega)]
    simp only [Tm.subst]; rw [upSubN_lt σ (by simp at h; omega)]

theorem Tele.subst_closed' {Δ : Tele} {k : Nat} (h : ∀ i, Δ.Occ i → i < k) (σ : Nat → Tm)
    (δ : Vec) (hk : k ≤ δ.length) :
    (Δ.subst δ.toSubst).subst σ = Δ.subst (δ.subst σ).toSubst := by
  rw [Tele.toSubst_subst]
  congr 1
  exact Tele.subst_closed (fun i hi => by have := h i hi; omega) σ

theorem daltTele_subst (K D : Name) (fields : Tele) (υs : Vec) (s : Tm) (σ : Nat → Tm)
    (hf : ∀ i, fields.Occ i → i < υs.length) :
    (daltTele K D fields υs s).subst σ = daltTele K D fields (υs.subst σ) (s.subst σ) := by
  simp only [daltTele, Tele.subst, Tele.length_rel, Tele.length_subst, Tm.eqTy_subst]
  rw [Tele.rel_subst, Tele.subst_closed' hf σ υs (Nat.le_refl _)]
  congr 2
  · rw [Tm.shift_subst_upSubN, dtApp_subst, Vec.toList_subst]
  · rw [Tm.shift_subst_upSubN, dtApp_subst, Vec.toList_subst]
  · rw [Tm.shift_subst_upSubN]
  · rw [Tm.apps_subst, List.map_append, Tele.vars_subst σ fields 0 _ (by omega)]
    simp only [List.map_map, Vec.toList_subst, Tm.subst]
    congr 2
    apply List.map_congr_left
    intro u _
    simp [Function.comp, Tm.shift_subst_upSubN]

theorem dcastSubst_comm (n : Nat) (κ₁ κ₂ s s' r γ : Tm) (σ : Nat → Tm) :
    Tm.subst (upSubN (n + 1) σ) ∘ dcastSubst n κ₁ κ₂ s s' r γ =
      Tm.subst (dcastSubst n (κ₁.subst (upSubN n σ)) (κ₂.subst (upSubN n σ))
        (s.subst (upSubN n σ)) (s'.subst σ) (r.subst (upSubN n σ)) (γ.subst σ)) ∘
        upSubN (n + 1) σ := by
  funext i
  cases i with
  | zero =>
    simp only [Function.comp, dcastSubst, Tm.trans_subst]
    have e1 : ∀ t : Tm, (t.shift 1).subst (upSubN (n + 1) σ) = (t.subst (upSubN n σ)).shift 1 :=
      fun t => by rw [← Tm.shift_subst_upSubN, upSubN_upSubN_add]
    rw [e1, e1, e1, e1, Tm.shift_subst_upSubN, Tm.shift_subst_upSubN]
    rfl
  | succ i =>
    simp only [Function.comp, dcastSubst]
    show upSub (upSubN n σ) (i + 1) = ((upSub (upSubN n σ)) (i + 1)).subst _
    simp only [upSub, Tm.shift_subst]
    simp only [dcastSubst]
    rw [Tm.shift, Tm.ren_eq_subst]; rfl

theorem DCastAlt.subst {γ s' : Tm} {a a' : Alt} (h : DCastAlt γ s' a a') (σ : Nat → Tm) :
    DCastAlt (γ.subst σ) (s'.subst σ) (a.subst σ) (a'.subst σ) := by
  cases h with
  | @mk K Δ κ₁ κ₂ s r b =>
    simp only [Alt.subst, Tele.subst, Tele.length_snoc, Tm.eqTy_subst]
    rw [Tm.shift_subst_upSubN, Tm.subst_subst, dcastSubst_comm, ← Tm.subst_subst]
    have := DCastAlt.mk (γ := γ.subst σ) (s' := s'.subst σ) (K := K) (Δ := Δ.subst σ)
      (κ₁ := κ₁.subst (upSubN Δ.length σ)) (κ₂ := κ₂.subst (upSubN Δ.length σ))
      (s := s.subst (upSubN Δ.length σ)) (r := r.subst (upSubN Δ.length σ))
      (b := b.subst (upSubN (Δ.length + 1) σ))
    simpa using this

theorem DCastAlts.subst {γ s' : Tm} {as as' : Alts} (h : DCastAlts γ s' as as') (σ : Nat → Tm) :
    DCastAlts (γ.subst σ) (s'.subst σ) (as.subst σ) (as'.subst σ) := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (ha.subst σ) ih

/-! ## Merging telescopes -/

theorem Tele.merge_spec (pp : Phase) : ∀ (Δ Δ' : Tele) {M : Tele} {ρ ρ' : Nat → Nat},
    Δ.merge pp Δ' = some (M, ρ, ρ') →
    Δ.length = Δ'.length ∧ RenOK Δ.length M.length ρ ∧ RenOK Δ'.length M.length ρ' ∧
    ∀ σ : Nat → Tm, (Δ.subst σ).merge pp (Δ'.subst σ) = some (M.subst σ, ρ, ρ')
  | .nil, .nil, M, ρ, ρ', h => by
    simp only [Tele.merge, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, ⟨fun _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      ⟨fun _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ => rfl⟩
  | .nil, .snoc _ _ _, _, _, _, h => by simp [Tele.merge] at h
  | .snoc _ _ _, .nil, _, _, _, h => by simp [Tele.merge] at h
  | .snoc Δ p κ, .snoc Δ' p' κ', M, ρ, ρ', h => by
    simp only [Tele.merge] at h
    split at h
    · rename_i hp
      subst hp
      cases hm : Δ.merge pp Δ' with
      | none => simp [hm] at h
      | some r =>
        obtain ⟨M₀, ρ₀, ρ₀'⟩ := r
        obtain ⟨hl, hρ, hρ', hs⟩ := Tele.merge_spec pp Δ Δ' hm
        simp only [hm, Option.map_some, Option.some.injEq] at h
        have e1 : ∀ σ, (κ.subst (upSubN Δ.length σ)).ren ρ₀ = (κ.ren ρ₀).subst (upSubN M₀.length σ) :=
          fun σ => (Tm.ren_subst_comm hρ κ σ).symm
        have e2 : ∀ σ, (κ'.subst (upSubN Δ'.length σ)).ren ρ₀' =
            (κ'.ren ρ₀').subst (upSubN M₀.length σ) :=
          fun σ => (Tm.ren_subst_comm hρ' κ' σ).symm
        cases p with
        | all | pi =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨by simp [hl], ⟨fun i => ?_, fun i hi => ?_⟩, ⟨fun i => ?_, fun i hi => ?_⟩, fun σ => ?_⟩
          · simp only [Tele.length_snoc]
            show ρ₀ (i + Δ.length) + 3 = _; rw [hρ.1]; omega
          · cases i with
            | zero => simp
            | succ i => simp only [Tele.length_snoc]; have := hρ.2 i (by simp at hi; omega); omega
          · simp only [Tele.length_snoc]
            show ρ₀' (i + Δ'.length) + 3 = _; rw [hρ'.1]; omega
          · cases i with
            | zero => simp
            | succ i => simp only [Tele.length_snoc]; have := hρ'.2 i (by simp at hi; omega); omega
          · simp only [Tele.subst, Tele.merge, if_true, hs σ, Option.map_some, Tele.length_snoc,
              Tm.eqTy_subst, Tele.length_subst, e1, e2]
            rw [← upSubN_upSubN_add 1, ← upSubN_upSubN_add 2, Tm.shift_subst_upSubN,
              Tm.shift_subst_upSubN, Tm.shift_subst_upSubN]
            rfl
        | prf | irr | dyn =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨by simp [hl], ⟨fun i => ?_, fun i hi => ?_⟩, ⟨fun i => ?_, fun i hi => ?_⟩, fun σ => ?_⟩
          · simp only [Tele.length_snoc]
            show ρ₀ (i + Δ.length) + 2 = _; rw [hρ.1]; omega
          · cases i with
            | zero => simp
            | succ i => simp only [Tele.length_snoc]; have := hρ.2 i (by simp at hi; omega); omega
          · simp only [Tele.length_snoc]
            show ρ₀' (i + Δ'.length) + 2 = _; rw [hρ'.1]; omega
          · cases i with
            | zero => simp
            | succ i => simp only [Tele.length_snoc]; have := hρ'.2 i (by simp at hi; omega); omega
          · simp only [Tele.subst, Tele.merge, if_true, hs σ, Option.map_some, Tele.length_snoc,
              Tele.length_subst, e1, e2]
            rw [← upSubN_upSubN_add 1, Tm.shift_subst_upSubN]
    · simp at h

/-! ## The push rule for scrutinees -/

theorem Tele.subst_closed0 {Δ : Tele} (h : ∀ i, ¬ Δ.Occ i) (σ : Nat → Tm) : Δ.subst σ = Δ :=
  Tele.subst_closed (k := 0) (fun i hi => (h i hi).elim) σ

@[simp] theorem Tm.cast_subst (a b : Tm) (σ : Nat → Tm) :
    (Tm.cast a b).subst σ = .cast (a.subst σ) (b.subst σ) := rfl

@[simp] theorem Tm.coh_subst (a b : Tm) (σ : Nat → Tm) :
    (Tm.coh a b).subst σ = .coh (a.subst σ) (b.subst σ) := rfl

theorem Telco.length_append (ω : Telco) : ∀ ω' : Telco, (ω.append ω').length = ω.length + ω'.length
  | .nil => rfl
  | .snocTy ω' _ _ _ => by simp [Telco.append, Telco.length, Telco.length_append ω ω']; omega
  | .snocNon ω' _ _ => by simp [Telco.append, Telco.length, Telco.length_append ω ω']; omega
  | .snocDyn ω' => by simp [Telco.append, Telco.length, Telco.length_append ω ω']; omega

theorem Telco.length_lefts : ∀ ω : Telco, ω.lefts.length = ω.length
  | .nil => rfl
  | .snocTy ω _ _ _ => by simp [Telco.lefts, Telco.length, Telco.length_lefts ω]
  | .snocNon ω _ _ => by simp [Telco.lefts, Telco.length, Telco.length_lefts ω]
  | .snocDyn ω => by simp [Telco.lefts, Telco.length, Telco.length_lefts ω]

theorem Telco.length_rights : ∀ ω : Telco, ω.rights.length = ω.length
  | .nil => rfl
  | .snocTy ω _ _ _ => by simp [Telco.rights, Telco.length, Telco.length_rights ω]
  | .snocNon ω _ _ => by simp [Telco.rights, Telco.length, Telco.length_rights ω]
  | .snocDyn ω => by simp [Telco.rights, Telco.length, Telco.length_rights ω]

theorem tcext_length (ω : Telco) (Θ₀ : Tele) : ∀ (δ : Vec) (Θ : Tele), δ.length = Θ.length →
    (tcext ω Θ₀ δ Θ).1.length = Θ.length ∧ (tcext ω Θ₀ δ Θ).2.length = Θ.length
  | .nil, .nil, _ => ⟨rfl, rfl⟩
  | .nil, .snoc _ _ _, h => (Nat.succ_ne_zero _ h.symm).elim
  | .snoc _ _, .nil, h => (Nat.succ_ne_zero _ h).elim
  | .snoc δ τ, .snoc Θ p κ, h => by
    have ih := tcext_length ω Θ₀ δ Θ (Nat.succ.inj h)
    cases p <;> exact ⟨congrArg (· + 1) ih.1,
      (List.length_append ..).trans (congrArg (· + 1) ih.2)⟩

theorem Tele.occ_append (Γ : Tele) : ∀ (Δ : Tele) (i : Nat),
    (Γ.append Δ).Occ i ↔ Γ.Occ i ∨ Δ.Occ (i + Γ.length)
  | .nil, i => by simp [Tele.Occ]
  | .snoc Δ p κ, i => by
    simp only [Tele.append_snoc, Tele.Occ, Tele.occ_append Γ Δ i, Tele.length_append]
    rw [Nat.add_assoc]; exact or_assoc

theorem Tele.closed_last {Δ : Tele} {p : Phase} {κ : Tm} (h : ∀ i, ¬ (Tele.snoc Δ p κ).Occ i)
    (i : Nat) (hi : κ.Occ i) : i < Δ.length := by
  rcases Nat.lt_or_ge i Δ.length with h' | h'
  · exact h'
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + Δ.length := ⟨i - Δ.length, by omega⟩
    exact (h j (Or.inr hi)).elim

theorem Tele.closed_init {Δ : Tele} {p : Phase} {κ : Tm} (h : ∀ i, ¬ (Tele.snoc Δ p κ).Occ i)
    (i : Nat) : ¬ Δ.Occ i := fun hi => h i (Or.inl hi)

theorem tcext_subst (σ : Nat → Tm) (ω : Telco) (Θ₀ : Tele) (hω : ω.length = Θ₀.length) :
    ∀ (δ : Vec) (Θ : Tele), δ.length = Θ.length → (∀ i, ¬ (Θ₀.append Θ).Occ i) →
    (tcext (ω.subst σ) Θ₀ (δ.subst σ) Θ).1 = (tcext ω Θ₀ δ Θ).1.subst σ ∧
    (tcext (ω.subst σ) Θ₀ (δ.subst σ) Θ).2 = (tcext ω Θ₀ δ Θ).2.map (Tm.subst σ)
  | .nil, .nil, _, _ => ⟨rfl, rfl⟩
  | .nil, .snoc _ _ _, h, _ => (Nat.succ_ne_zero _ h.symm).elim
  | .snoc _ _, .nil, h, _ => (Nat.succ_ne_zero _ h).elim
  | .snoc δ τ, .snoc Θ p κ, hl, hc => by
    have hl' : δ.length = Θ.length := Nat.succ.inj hl
    have ih := tcext_subst σ ω Θ₀ hω δ Θ hl' (Tele.closed_init hc)
    have hlen := (tcext_length ω Θ₀ δ Θ hl').1
    -- the coercion `γ` used for this entry is unaffected by `σ`
    have hcκ : ∀ i, κ.Occ i → i < (Θ₀.append Θ).length := Tele.closed_last hc
    have hγ : (Tm.resp (ω.append (tcext ω Θ₀ δ Θ).1) (Θ₀.append Θ) κ).subst σ =
        Tm.resp ((ω.subst σ).append ((tcext ω Θ₀ δ Θ).1.subst σ)) (Θ₀.append Θ) κ := by
      simp only [Tm.subst, Telco.append_subst]
      rw [Tele.subst_closed0 (Tele.closed_init hc), Tm.subst_closed hcκ]
    have hL : ((ω.append (tcext ω Θ₀ δ Θ).1).lefts).length = (Θ₀.append Θ).length := by
      simp [Telco.length_lefts, Telco.length_append, hω, hlen]
    have hR : ((ω.append (tcext ω Θ₀ δ Θ).1).rights).length = (Θ₀.append Θ).length := by
      simp [Telco.length_rights, Telco.length_append, hω, hlen]
    have hκl : (κ.subst (ω.append (tcext ω Θ₀ δ Θ).1).lefts.toSubst).subst σ =
        κ.subst ((ω.subst σ).append ((tcext ω Θ₀ δ Θ).1.subst σ)).lefts.toSubst := by
      rw [Tm.toSubst_subst, hL, Tm.subst_closed hcκ, ← Telco.append_subst, Telco.lefts_subst]
    have hκr : (κ.subst (ω.append (tcext ω Θ₀ δ Θ).1).rights.toSubst).subst σ =
        κ.subst ((ω.subst σ).append ((tcext ω Θ₀ δ Θ).1.subst σ)).rights.toSubst := by
      rw [Tm.toSubst_subst, hR, Tm.subst_closed hcκ, ← Telco.append_subst, Telco.rights_subst]
    cases p <;>
      simp only [tcext, Vec.subst, Telco.subst, Tm.cast_subst, Tm.coh_subst, Tm.sym_subst,
        Tm.refl_subst, List.map_append, List.map_cons, List.map_nil, ih.1, ih.2, hγ, hκl, hκr] <;>
      simp

theorem kpushTelcoV_subst (σ : Nat → Tm) (n : Nat) (γ : Tm) : ∀ (τs υs : Vec),
    (kpushTelcoV n γ τs υs).subst σ = kpushTelcoV n (γ.subst σ) (τs.subst σ) (υs.subst σ)
  | .snoc τs _, .snoc υs _ => by
    simp [kpushTelcoV, Telco.subst, Vec.subst, kpushTelcoV_subst σ n γ τs υs]
  | .nil, _ => by cases ‹Vec› <;> rfl
  | .snoc _ _, .nil => rfl

theorem kpushTelco_subst (σ : Nat → Tm) (γ : Tm) (τs υs : List Tm) :
    (kpushTelco γ τs υs).subst σ =
      kpushTelco (γ.subst σ) (τs.map (Tm.subst σ)) (υs.map (Tm.subst σ)) := by
  simp [kpushTelco, kpushTelcoV_subst, Vec.ofList_subst]

theorem kpushTelcoV_length (n : Nat) (γ : Tm) : ∀ (τs υs : Vec), τs.length = υs.length →
    (kpushTelcoV n γ τs υs).length = τs.length
  | .snoc τs _, .snoc υs _, h =>
    congrArg (· + 1) (kpushTelcoV_length n γ τs υs (Nat.succ.inj h))
  | .nil, .nil, _ => rfl
  | .nil, .snoc _ _, h => (Nat.succ_ne_zero _ h.symm).elim
  | .snoc _ _, .nil, h => (Nat.succ_ne_zero _ h).elim

theorem kpushTelco_length (γ : Tm) (τs υs : List Tm) (h : τs.length = υs.length) :
    (kpushTelco γ τs υs).length = τs.length := by
  simp only [kpushTelco]; rw [kpushTelcoV_length _ _ _ _ (by simpa using h)]; simp

theorem kpushResult_subst (σ : Nat → Tm) (K : Name) (params fields : Tele) (γ : Tm)
    (τs υs : List Tm) (args : List (Phase × Tm))
    (hc : ∀ i, ¬ (params.append fields).Occ i) (hτ : τs.length = params.length)
    (hυ : υs.length = params.length) (ha : args.length = fields.length) :
    (kpushResult K params fields γ τs υs args).subst σ =
      kpushResult K params fields (γ.subst σ) (τs.map (Tm.subst σ)) (υs.map (Tm.subst σ))
        (args.map fun a => (a.1, a.2.subst σ)) := by
  simp only [kpushResult, Tm.apps_subst, Tm.subst, List.map_append, List.map_map]
  have hω : (kpushTelco γ τs υs).length = params.length := by
    rw [kpushTelco_length _ _ _ (by omega), hτ]
  have key := tcext_subst σ (kpushTelco γ τs υs) params hω (Vec.ofList (args.map Prod.snd))
    fields (by simp [ha]) hc
  rw [kpushTelco_subst, Vec.ofList_subst] at key
  simp only [List.map_map] at key
  have e : (Prod.snd ∘ fun a : Phase × Tm => (a.1, a.2.subst σ)) = Tm.subst σ ∘ Prod.snd := rfl
  have e' : (Prod.fst ∘ fun a : Phase × Tm => (a.1, a.2.subst σ)) = Prod.fst := rfl
  rw [e, e', ← List.map_map, key.2]
  congr 2
  · simp [Function.comp]
  · rw [List.zip_map_right]; rfl

end DependentCore.Evidence
