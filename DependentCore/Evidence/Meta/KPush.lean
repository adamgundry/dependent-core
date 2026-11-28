import DependentCore.Evidence.Meta.Spine

/-!
# The push rule for scrutinees

Typing of the telescoped coercion `(τᵢ, υᵢ, nthⁱ γ)ᵢ` and of telescoped
coercion extension `ω : Γ ≪ δ : Δ` (Lemma "Telescoped coercion extension").
-/

namespace DependentCore.Evidence

/-! ## Telescopes of parameters -/

theorem Tele.split_at : ∀ (Θ : Tele) (m : Nat), m ≤ Θ.length →
    ∃ P₁ P₂ : Tele, Θ = P₁.append P₂ ∧ P₁.length = m
  | .nil, m, h => ⟨.nil, .nil, rfl, by simp at h; simp [h]⟩
  | .snoc Θ p κ, m, h => by
    by_cases hm : m = Θ.length + 1
    · exact ⟨.snoc Θ p κ, .nil, rfl, by simp [hm]⟩
    · obtain ⟨P₁, P₂, e, hl⟩ := Tele.split_at Θ m (by simp at h; omega)
      exact ⟨P₁, .snoc P₂ p κ, by rw [e]; rfl, hl⟩

theorem Tele.allAt_append {p : Phase} (Γ : Tele) : ∀ Δ : Tele,
    (Γ.append Δ).AllAt p → Γ.AllAt p ∧ Δ.AllAt p
  | .nil, h => ⟨h, trivial⟩
  | .snoc Δ _ _, h => by
    obtain ⟨h₁, h₂⟩ := Tele.allAt_append Γ Δ h.1
    exact ⟨h₁, h₂, h.2⟩

theorem Tele.rel_allAt_all {q : Phase} : ∀ {Δ : Tele}, Δ.AllAt .all → Δ.rel q = Δ
  | .nil, _ => rfl
  | .snoc Δ _ _, h => by
    obtain ⟨h₁, rfl⟩ := h
    simp [Tele.rel, Tele.rel_allAt_all h₁, Phase.rel]

theorem Tele.phases_allAt {p : Phase} : ∀ {Δ : Tele}, Δ.AllAt p → Δ.phases = List.replicate Δ.length p
  | .nil, _ => rfl
  | .snoc Δ _ _, h => by
    obtain ⟨h₁, rfl⟩ := h
    simp [Tele.phases, Tele.phases_allAt h₁, List.replicate_succ']

theorem zip_replicate (p : Phase) : ∀ l : List Tm, (List.replicate l.length p).zip l = l.map (p, ·)
  | [] => rfl
  | a :: l => by simp [List.replicate_succ, zip_replicate p l]

/-- Applying a type constructor to a prefix of its parameters. -/
theorem dtApp_prefix_ty {S : Sig} {Γ : Tele} {D : Name} {params : Tele} {τs : List Tm}
    (hΓ : WfCtx S Γ) {Ks : List Name} (hD : .tycon D params Ks ∈ S) (hall : params.AllAt .all)
    (hτ : VecTy S Γ (Vec.ofList τs) params) (m : Nat) (hm : m ≤ τs.length) :
    ∃ K, HasType S Γ .all (dtApp D (τs.take m)) K := by
  have hl : τs.length = params.length := by rw [← hτ.length, Vec.length_ofList]
  obtain ⟨P₁, P₂, rfl, hP₁⟩ := Tele.split_at params m (by omega)
  have hl' : τs.length = P₁.length + P₂.length := by rw [hl, Tele.length_append]
  have hsplit := VecTy.split (δ₁ := Vec.ofList (τs.take m)) (δ₂ := Vec.ofList (τs.drop m))
    (Θ₁ := P₁) (Θ₂ := P₂) (by rw [← Vec.ofList_append, List.take_append_drop]; exact hτ)
    (by rw [Vec.length_ofList, List.length_drop]; omega)
  have hall₁ := (Tele.allAt_append P₁ P₂ hall).1
  have hf : HasType S Γ .all (.rigid (.tycon D)) (P₁.discharge (P₂.discharge .star)) := by
    have := HasType.tycon hΓ hD
    rwa [tyconKind, Tele.discharge_append] at this
  have := HasType.apps_vec (by rw [Tele.rel_allAt_all hall₁]; exact hsplit.1) hf
  rw [Tele.phases_allAt hall₁, Vec.toList_ofList] at this
  have hlen : P₁.length = (τs.take m).length := by simp [hP₁]; omega
  rw [hlen, zip_replicate] at this
  exact ⟨_, this⟩

theorem RigidSpine.apps' : ∀ {f : Tm} (l : List (Phase × Tm)), RigidSpine f →
    RigidSpine (Tm.apps f l)
  | _, [], h => h
  | _, (p, a) :: l, h => RigidSpine.apps' (f := .app _ p a) l (.app p a h)

theorem RigidSpine.apps (h : Head) (l : List (Phase × Tm)) : RigidSpine (Tm.apps (.rigid h) l) :=
  RigidSpine.apps' l (.rigid h)

theorem RigidSpine.dtApp (D : Name) (τs : List Tm) : RigidSpine (dtApp D τs) :=
  RigidSpine.apps _ _

theorem dtApp_take_succ (D : Name) {τs : List Tm} {j : Nat} (h : j < τs.length) :
    dtApp D (τs.take (j + 1)) = .app (dtApp D (τs.take j)) .all τs[j] := by
  rw [List.take_succ_eq_append_getElem h, dtApp, dtApp, List.map_append, List.map_singleton,
    Tm.apps_concat]

/-! ## Injectivity coercions -/

theorem lefts_ty {S : Sig} {Γ : Tele} {qc : Phase} (hqc : qc.IsPrf) {D : Name} {γ k k' : Tm} {τs υs : List Tm} {n : Nat}
    (hγ : HasType S Γ qc γ (Tm.eqTy k k' (dtApp D τs) (dtApp D υs)))
    (hτ : ∀ m, m ≤ n → ∃ K, HasType S Γ .all (dtApp D (τs.take m)) K)
    (hυ : ∀ m, m ≤ n → ∃ K, HasType S Γ .all (dtApp D (υs.take m)) K)
    (hlτ : τs.length = n) (hlυ : υs.length = n) :
    ∀ k, k ≤ n → ∃ K K', HasType S Γ qc (Tm.lefts k γ)
      (Tm.eqTy K K' (dtApp D (τs.take (n - k))) (dtApp D (υs.take (n - k))))
  | 0, _ => ⟨k, k', by
      rw [Nat.sub_zero, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      exact hγ⟩
  | k + 1, hk => by
    obtain ⟨K, K', ih⟩ := lefts_ty hqc hγ hτ hυ hlτ hlυ k (by omega)
    have e : n - k = (n - (k + 1)) + 1 := by omega
    rw [e, dtApp_take_succ D (by omega), dtApp_take_succ D (by omega)] at ih
    obtain ⟨K₁, h₁⟩ := hτ (n - (k + 1)) (by omega)
    obtain ⟨K₂, h₂⟩ := hυ (n - (k + 1)) (by omega)
    exact ⟨K₁, K₂, .left hqc ih h₁ h₂ (.dtApp _ _) (.dtApp _ _)⟩

theorem nth_ty {S : Sig} {Γ : Tele} {qc : Phase} (hqc : qc.IsPrf) {D : Name} {γ k k' κ κ' : Tm} {τs υs : List Tm} {n j : Nat}
    (hγ : HasType S Γ qc γ (Tm.eqTy k k' (dtApp D τs) (dtApp D υs)))
    (hτ : ∀ m, m ≤ n → ∃ K, HasType S Γ .all (dtApp D (τs.take m)) K)
    (hυ : ∀ m, m ≤ n → ∃ K, HasType S Γ .all (dtApp D (υs.take m)) K)
    (hlτ : τs.length = n) (hlυ : υs.length = n) (hj : j < n)
    (hτj : HasType S Γ .all τs[j] κ) (hυj : HasType S Γ .all υs[j] κ') :
    HasType S Γ qc (Tm.nth n j γ) (Tm.eqTy κ κ' τs[j] υs[j]) := by
  obtain ⟨K, K', h⟩ := lefts_ty hqc hγ hτ hυ hlτ hlυ (n - 1 - j) (by omega)
  have e : n - (n - 1 - j) = j + 1 := by omega
  rw [e, dtApp_take_succ D (by omega), dtApp_take_succ D (by omega)] at h
  exact .right hqc h hτj hυj (.dtApp _ _) (.dtApp _ _)

/-! ## The telescoped coercion for the parameters -/

theorem getElem_of_eq_append {l τs r : List Tm} {a : Tm} (h : τs = l ++ a :: r) :
    ∃ hj : l.length < τs.length, τs[l.length] = a := by
  subst h; exact ⟨by simp, by simp⟩

theorem kpushTelcoV_ty {S : Sig} {Γ : Tele} {qc : Phase} (hqc : qc.IsPrf) {D : Name} {γ k k' : Tm} {τs υs : List Tm} {n : Nat}
    (hγ : HasType S Γ qc γ (Tm.eqTy k k' (dtApp D τs) (dtApp D υs)))
    (hτ : ∀ m, m ≤ n → ∃ K, HasType S Γ .all (dtApp D (τs.take m)) K)
    (hυ : ∀ m, m ≤ n → ∃ K, HasType S Γ .all (dtApp D (υs.take m)) K)
    (hlτ : τs.length = n) (hlυ : υs.length = n) :
    ∀ (P : Tele) (τv υv : Vec), P.AllAt .all → VecTy S Γ τv P → VecTy S Γ υv P →
    (∃ r, τs = τv.toList ++ r) → (∃ r, υs = υv.toList ++ r) →
    TelcoTy S Γ qc (kpushTelcoV n γ τv υv) P ∧ (kpushTelcoV n γ τv υv).lefts = τv ∧
      (kpushTelcoV n γ τv υv).rights = υv
  | .nil, .nil, .nil, _, hτv, _, _, _ => ⟨.nil hτv.wfCtx, rfl, rfl⟩
  | .snoc P p κ, .snoc τv τ, .snoc υv υ, hall, hτv, hυv, ⟨rτ, eτ⟩, ⟨rυ, eυ⟩ => by
    obtain ⟨hall', rfl⟩ := hall
    cases hτv with
    | snoc hτv' hτe =>
      cases hυv with
      | snoc hυv' hυe =>
        simp only [Vec.toList, List.append_assoc, List.singleton_append] at eτ eυ
        obtain ⟨ih, ihL, ihR⟩ := kpushTelcoV_ty hqc hγ hτ hυ hlτ hlυ P τv υv hall' hτv' hυv'
          ⟨_, eτ⟩ ⟨_, eυ⟩
        obtain ⟨hjτ, eτj⟩ := getElem_of_eq_append eτ
        obtain ⟨hjυ, eυj⟩ := getElem_of_eq_append eυ
        have hlv : τv.toList.length = υv.toList.length := by
          rw [Vec.toList_length, Vec.toList_length, hτv'.length, hυv'.length]
        refine ⟨?_, by simp [kpushTelcoV, Telco.lefts, ihL], by simp [kpushTelcoV, Telco.rights, ihR]⟩
        simp only [kpushTelcoV]
        refine .ty ih trivial ?_ (by rw [ihL]; exact hτe) (by rw [ihR]; exact hυe)
        rw [ihL, ihR]
        have := nth_ty (j := τv.toList.length) hqc hγ hτ hυ hlτ hlυ (by omega)
          (by rw [eτj]; exact hτe) (by simp only [hlv]; rw [eυj]; exact hυe)
        have e₁ : υs[τv.toList.length]'(by omega) = υ := by simp only [hlv]; exact eυj
        rw [eτj, e₁] at this
        rw [← Vec.toList_length]
        exact this
  | .nil, .nil, .snoc _ _, _, _, hυv, _, _ => nomatch hυv
  | .nil, .snoc _ _, _, _, hτv, _, _, _ => nomatch hτv
  | .snoc _ _ _, .nil, _, _, hτv, _, _, _ => nomatch hτv
  | .snoc _ _ _, .snoc _ _, .nil, _, _, hυv, _, _ => nomatch hυv

/-! ## Telescoped coercion extension -/

/-- Two vectors agree on the non-runtime variables of a closed telescope. -/
def Agree (Θ : Tele) (v w : Vec) : Prop :=
  ∀ i p T, Lookup Θ i p T → p ≠ .dyn → v.toSubst i = w.toSubst i

theorem Agree.refl (Θ : Tele) (v : Vec) : Agree Θ v v := fun _ _ _ _ _ => rfl

theorem Agree.subst {S : Sig} {Θ : Tele} {κ T : Tm} {v w : Vec} (h : HasType S Θ .all κ T)
    (ha : Agree Θ v w) : κ.subst v.toSubst = κ.subst w.toSubst :=
  Tm.subst_congr κ _ _ fun i hi => by
    obtain ⟨p, T', hl, hp⟩ := h.scope.2 i hi
    exact ha i p T' hl (hp (by decide))

theorem Agree.snoc {Θ : Tele} {v w : Vec} {p : Phase} {κ a b : Tm} (ha : Agree Θ v w)
    (hab : p ≠ .dyn → a = b) : Agree (.snoc Θ p κ) (.snoc v a) (.snoc w b) := by
  intro i p' T hl hp'
  cases hl with
  | here => exact hab hp'
  | there hl' => exact ha _ _ _ hl' hp'

theorem Phase.rel_not_isPrf : ∀ (p q : Phase), ¬ p.IsPrf → ¬ (p.rel q).IsPrf := by decide

theorem Phase.coe_rel_in : ∀ (p q : Phase), ¬ p.IsPrf → ¬ q.IsPrf → PhaseIn q.coe (p.rel q).coe := by
  decide

theorem Phase.coe_rel_in_prf : ∀ (p q : Phase), p.IsPrf → ¬ q.IsPrf → PhaseIn q.coe (p.rel q) := by
  decide

theorem Phase.rel_isPrf_of_isPrf : ∀ (p q : Phase), p.IsPrf → (p.rel q).IsPrf := by decide

theorem Phase.isTy_rel_in_all : ∀ (p q : Phase), p.IsTy → PhaseIn (p.rel q) .all := by decide

theorem tcext_ty {S : Sig} {Γ : Tele} {q : Phase} {ω₀ : Telco} {Θ₀ : Tele} {τv υv : Vec}
    (hq : ¬ q.IsPrf) (hω₀ : TelcoTy S Γ q.coe ω₀ Θ₀) (hL₀ : Agree Θ₀ ω₀.lefts τv) (hR₀ : Agree Θ₀ ω₀.rights υv)
    (hlω : ω₀.length = Θ₀.length) (hlτ : τv.length = Θ₀.length) (hlυ : υv.length = Θ₀.length) :
    ∀ (F : Tele) (δ : Vec), WfCtx S (Θ₀.append F) → VecTy S Γ δ ((F.subst τv.toSubst).rel q) →
    TelcoTy S Γ q.coe (ω₀.append (tcext ω₀ Θ₀ δ F).1) (Θ₀.append F) ∧
    VecTy S Γ (Vec.ofList (tcext ω₀ Θ₀ δ F).2) ((F.subst υv.toSubst).rel q) ∧
    Agree (Θ₀.append F) (ω₀.append (tcext ω₀ Θ₀ δ F).1).lefts (τv.appendV δ) ∧
    Agree (Θ₀.append F) (ω₀.append (tcext ω₀ Θ₀ δ F).1).rights
      (υv.appendV (Vec.ofList (tcext ω₀ Θ₀ δ F).2))
  | .nil, .nil, _, hv => ⟨hω₀, .nil hv.wfCtx, hL₀, hR₀⟩
  | .snoc F p κ, .snoc δ e, hw, hv => by
    simp only [Tele.append_snoc] at hw
    obtain ⟨hκ, hκp⟩ := WfCtx.snoc_inv hw
    have hwF : WfCtx S (Θ₀.append F) := hκ.wfCtx
    cases hv with
    | snoc hv₀ he =>
      have hv₀' : VecTy S Γ δ ((F.subst τv.toSubst).rel q) := hv₀
      obtain ⟨hω, hv', hL, hR⟩ := tcext_ty hq hω₀ hL₀ hR₀ hlω hlτ hlυ F δ hwF hv₀'
      have hlδ : δ.length = F.length := by rw [hv₀'.length, Tele.length_rel, Tele.length_subst]
      have hlr : (Vec.ofList (tcext ω₀ Θ₀ δ F).2).length = F.length := by
        rw [Vec.length_ofList]; exact (tcext_length ω₀ Θ₀ δ F hlδ).2
      have κL : κ.subst (ω₀.append (tcext ω₀ Θ₀ δ F).1).lefts.toSubst =
          (κ.subst (upSubN F.length τv.toSubst)).subst δ.toSubst := by
        rw [Agree.subst hκ hL, Tm.subst_appendV, hlδ]
      have κR : κ.subst (ω₀.append (tcext ω₀ Θ₀ δ F).1).rights.toSubst =
          (κ.subst (upSubN F.length υv.toSubst)).subst (Vec.ofList (tcext ω₀ Θ₀ δ F).2).toSubst := by
        rw [Agree.subst hκ hR, Tm.subst_appendV, hlr]
      have hΓ := hω₀.wfCtx
      have hqc := Phase.coe_isPrf q
      have hγ := HasType.resp hqc hω (hκ.weaken_nil hΓ)
      simp only [Tm.star_subst] at hγ
      have he' : HasType S Γ (p.rel q) e (κ.subst (ω₀.append (tcext ω₀ Θ₀ δ F).1).lefts.toSubst) := by
        rw [κL]; exact he
      have hc : HasType S Γ (p.rel q)
          (.cast e (.resp (ω₀.append (tcext ω₀ Θ₀ δ F).1) (Θ₀.append F) κ))
          (κ.subst (ω₀.append (tcext ω₀ Θ₀ δ F).1).rights.toSubst) := by
        by_cases hp : p.IsPrf
        · exact .cast_prf (Phase.rel_isPrf_of_isPrf _ _ hp) he'
            (hγ.phaseIn (Phase.coe_rel_in_prf _ _ hp hq)) ((hκp hp).subst _)
        · exact .cast he' (hγ.phaseIn (Phase.coe_rel_in _ _ hp hq)) (Phase.rel_not_isPrf _ _ hp)
      have hc' : HasType S Γ (p.rel q)
          (.cast e (.resp (ω₀.append (tcext ω₀ Θ₀ δ F).1) (Θ₀.append F) κ))
          ((κ.subst (upSubN F.length υv.toSubst)).subst (Vec.ofList (tcext ω₀ Θ₀ δ F).2).toSubst) := by
        rw [← κR]; exact hc
      cases p with
      | all | pi =>
        have heA := he'.phaseIn (Phase.isTy_rel_in_all _ q trivial)
        have hcA : HasType S Γ .all (.cast e (.resp (ω₀.append (tcext ω₀ Θ₀ δ F).1) (Θ₀.append F) κ))
            (κ.subst (ω₀.append (tcext ω₀ Θ₀ δ F).1).rights.toSubst) :=
          .cast heA (hγ.phaseIn hqc.phaseIn_irr) (by decide)
        obtain ⟨-, -, -, -, hkL, hkR⟩ := hγ.sanity.eqTy_inv
        have hsym := HasType.sym' (HasType.coh hqc (HasType.refl' heA hqc) hγ) hkR hkL hcA heA hqc
        refine ⟨.ty hω trivial hsym heA hcA, ?_, ?_, ?_⟩
        · simp only [tcext, Vec.ofList_concat]
          exact .snoc hv' hc'
        · exact Agree.snoc hL fun _ => rfl
        · simp only [tcext, Vec.ofList_concat]
          exact Agree.snoc hR fun _ => rfl
      | prf =>
        have hirr := (Phase.rel_isPrf_of_isPrf .prf q trivial).phaseIn_irr
        refine ⟨.prf hω trivial (he'.phaseIn hirr) (hc.phaseIn hirr), ?_, ?_, ?_⟩
        · simp only [tcext, Vec.ofList_concat]
          exact .snoc hv' hc'
        · exact Agree.snoc hL fun _ => rfl
        · simp only [tcext, Vec.ofList_concat]
          exact Agree.snoc hR fun _ => rfl
      | irr =>
        have hirr := (Phase.rel_isPrf_of_isPrf .irr q trivial).phaseIn_irr
        refine ⟨.prf hω trivial (he'.phaseIn hirr) (hc.phaseIn hirr), ?_, ?_, ?_⟩
        · simp only [tcext, Vec.ofList_concat]
          exact .snoc hv' hc'
        · exact Agree.snoc hL fun _ => rfl
        · simp only [tcext, Vec.ofList_concat]
          exact Agree.snoc hR fun _ => rfl
      | dyn =>
        refine ⟨.dyn hω, ?_, ?_, ?_⟩
        · simp only [tcext, Vec.ofList_concat]
          exact .snoc hv' hc'
        · exact Agree.snoc hL fun h => absurd rfl h
        · simp only [tcext, Vec.ofList_concat]
          exact Agree.snoc hR fun h => absurd rfl h
  | .nil, .snoc _ _, _, hv => nomatch hv
  | .snoc _ _ _, .nil, _, hv => nomatch hv

end DependentCore.Evidence
