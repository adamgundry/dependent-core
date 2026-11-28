import DependentCore.Evidence.Meta.Substitution

/-!
# Weakening, phase inclusion and instantiation

Corollaries of the substitution lemma, and the phase inclusion lemma: a
judgment at phase `φ` also holds at any phase `ψ` with `φ ↪ ψ`.
-/

namespace DependentCore.Evidence

/-! ## Weakening -/

theorem Tm.shift_eq_subst (t : Tm) (n : Nat) : t.shift n = t.subst fun i => .var (i + n) := by
  rw [Tm.shift, Tm.ren_eq_subst]; rfl

theorem SubstOK.shift {S : Sig} {r : Phase} {Γ Θ : Tele} :
    SubstOK S r (Γ.append Θ) (fun i => .var (i + Θ.length)) Γ := by
  intro i p κ hl Θ' hw' q _ hp
  have hl' := hl.weaken (Θ.append Θ')
  rw [← Tele.append_assoc] at hl'
  rw [← Tm.shift_eq_subst, Tm.shift_shift]
  have : ((Tm.var (i + Θ.length)).shift Θ'.length) = .var (i + (Θ.append Θ').length) := by
    simp [Tm.shift, Tm.ren, Nat.add_assoc]
  rw [this]
  simp only [Tele.length_append] at hl' ⊢
  exact .var hw' hl' hp

theorem HasType.weaken {S : Sig} {Γ Θ : Tele} {q : Phase} {t κ : Tm} (h : HasType S Γ q t κ)
    (hw : WfCtx S (Γ.append Θ)) : HasType S (Γ.append Θ) q (t.shift Θ.length) (κ.shift Θ.length) := by
  have := HasType.substGen (r := q) SubstOK.shift hw h .nil rfl (Phase.Reach.refl q)
  simp only [Tele.subst, Tele.append_nil, Tele.length_nil, upSubN] at this
  rw [Tm.shift_eq_subst, Tm.shift_eq_subst]; exact this

theorem HasType.weaken1 {S : Sig} {Γ : Tele} {p q : Phase} {t κ κ' : Tm} (h : HasType S Γ q t κ)
    (hw : WfCtx S (.snoc Γ p κ')) : HasType S (.snoc Γ p κ') q (t.shift 1) (κ.shift 1) :=
  h.weaken (Θ := .snoc .nil p κ') hw

/-- A judgment in a closed telescope also holds in any valid context extended by
that telescope. -/
theorem HasType.weaken_nil {S : Sig} {Θ Γ : Tele} {q : Phase} {t κ : Tm} (h : HasType S Θ q t κ)
    (hΓ : WfCtx S Γ) : HasType S (Γ.append Θ) q t κ := by
  have hσ : SubstOK S q Γ Tm.var .nil := fun _ _ _ hl => nomatch hl
  have := HasType.substGen hσ hΓ h Θ (by simp) (Phase.Reach.refl q)
  simpa [upSubN_var, Tm.subst_var, Tele.subst_var] using this

theorem WfCtx.weaken_nil {S : Sig} {Θ Γ : Tele} (h : WfCtx S Θ) (hΓ : WfCtx S Γ) :
    WfCtx S (Γ.append Θ) := by
  have hσ : SubstOK S .dyn Γ Tm.var .nil := fun _ _ _ hl => nomatch hl
  have := WfCtx.substGen hσ hΓ h Θ (by simp)
  simpa [Tele.subst_var] using this

/-! ## Phase inclusion -/

theorem PhaseIn.all_eq {q : Phase} (h : PhaseIn .all q) : q = .all := by cases h; rfl

theorem Phase.IsPrf.of_phaseIn {p q : Phase} (hp : p.IsPrf) (h : PhaseIn p q) : q.IsPrf := by
  cases h <;> simp_all [Phase.IsPrf]

/-- Only proof phases may be used at proof phases. -/
theorem Phase.IsPrf.of_phaseIn' {p q : Phase} (hq : q.IsPrf) (h : PhaseIn p q) : p.IsPrf := by
  cases h <;> simp_all [Phase.IsPrf]

theorem Phase.coe_mono {p q : Phase} (h : PhaseIn p q) : PhaseIn p.coe q.coe := by
  cases h <;> first | exact .refl _ | exact .prf_irr | (cases p <;> exact .refl _)

theorem Phase.IsPrf.phaseIn_irr {q : Phase} (hq : q.IsPrf) : PhaseIn q .irr := by
  cases q <;> simp_all [Phase.IsPrf] <;> constructor

theorem Phase.not_isPrf_of_phaseIn {p q : Phase} (hp : ¬ p.IsPrf) (h : PhaseIn p q) :
    ¬ q.IsPrf := by
  cases h <;> simp_all [Phase.IsPrf]

theorem PhaseIn.dyn_eq {q : Phase} (h : PhaseIn .dyn q) : q = .dyn := by cases h; rfl

/-- Pointwise inclusion of the phases of two telescopes with the same types. -/
def Tele.PhLE : Tele → Tele → Prop
  | .nil, .nil => True
  | .snoc Δ p κ, .snoc Δ' p' κ' => Δ.PhLE Δ' ∧ PhaseIn p p' ∧ κ = κ'
  | _, _ => False

theorem Tele.phLE_rel {p q : Phase} (h : PhaseIn p q) : ∀ Δ : Tele, (Δ.rel p).PhLE (Δ.rel q)
  | .nil => trivial
  | .snoc Δ _ _ => ⟨Tele.phLE_rel h Δ, Phase.rel_mono _ _ _ h, rfl⟩

mutual

theorem HasType.phaseIn {S : Sig} {Γ : Tele} {p q : Phase} {t κ : Tm} :
    HasType S Γ p t κ → PhaseIn p q → HasType S Γ q t κ
  | .var hΓ hl hp, h => .var hΓ hl (hp.trans h)
  | d@(.tycon _ _), h => by cases h; exact d
  | .con hΓ hm hp, h => .con hΓ hm (hp.trans h)
  | .fn hm hv hp, h => .fn hm (hv.phaseIn _ (Tele.phLE_rel h _)) (hp.trans h)
  | .app h₁ h₂, h => .app (h₁.phaseIn h) (h₂.phaseIn (Phase.rel_mono _ _ _ h))
  | d@(.quant _ _), h => by cases h; exact d
  | .cast h₁ h₂ hq, h => .cast (h₁.phaseIn h) (h₂.phaseIn (Phase.coe_mono h)) (Phase.not_isPrf_of_phaseIn hq h)
  | d@(.star _), h => by cases h; exact d
  | d@(.eq _), h => by cases h; exact d
  | .lam hq hb, h => .lam (by cases h <;> simp_all [Phase.IsNonTy]) (hb.phaseIn h)
  | .case h₁ hq hne hD hex hs, h => .case (h₁.phaseIn h) (Phase.not_isPrf_of_phaseIn hq h) hne hD
      hex fun a ha => (hs a ha).phaseIn h
  | .dcase h₁ hq hne hD hex hs, h => .dcase (h₁.phaseIn (Phase.rel_mono _ _ _ h))
      (Phase.not_isPrf_of_phaseIn hq h) hne hD hex fun a ha => (hs a ha).phaseIn h
  | .resp hq hω hτ, h => .resp (hq.of_phaseIn h) (hω.phaseIn h) hτ
  | .left hq h₁ hτ hυ r₁ r₂, h => .left (hq.of_phaseIn h) (h₁.phaseIn h) hτ hυ r₁ r₂
  | .right hq h₁ hτ hυ r₁ r₂, h => .right (hq.of_phaseIn h) (h₁.phaseIn h) hτ hυ r₁ r₂
  | .dom hq h₁, h => .dom (hq.of_phaseIn h) (h₁.phaseIn h)
  | .cod hq h₁, h => .cod (hq.of_phaseIn h) (h₁.phaseIn h)
  | .ax hq hΓ hm, h => .ax (hq.of_phaseIn h) hΓ hm
  | .app_ty hq hp h₁ h₂, h => .app_ty (hq.of_phaseIn h) hp (h₁.phaseIn h) (h₂.phaseIn h)
  | .app_prf hq h₁ h₂ h₃, h => .app_prf (hq.of_phaseIn h) (h₁.phaseIn h) h₂ h₃
  | .quant_ty hq hp h₁ h₂ hη hγ, h =>
    .quant_ty (hq.of_phaseIn h) hp h₁ h₂ (hη.phaseIn h) (hγ.phaseIn h)
  | .quant_prf hq h₁ h₂ hη hγ, h =>
    .quant_prf (hq.of_phaseIn h) h₁ h₂ (hη.phaseIn h) (hγ.phaseIn h)
  | .dcase_cong hq hγ hc h₁ h₂, h =>
    .dcase_cong (hq.of_phaseIn h) (hγ.phaseIn h) (hc.phaseIn h) h₁ h₂
  | .cast_prf hq h₁ h₂ hφ, h => .cast_prf (hq.of_phaseIn h) (h₁.phaseIn h) (h₂.phaseIn h) hφ
  | .inst_ty hq hp h₁ h₂, h => .inst_ty (hq.of_phaseIn h) hp (h₁.phaseIn h) (h₂.phaseIn h)
  | .inst_prf hq hp h₁ h₂ h₃, h => .inst_prf (hq.of_phaseIn h) hp (h₁.phaseIn h) h₂ h₃
  | .coh hq h₁ h₂, h => .coh (hq.of_phaseIn h) (h₁.phaseIn h) (h₂.phaseIn h)
  | .step hq h₁ h₂ hk hc, h =>
    .step (hq.of_phaseIn h) h₁ h₂ hk fun t γ he => (hc t γ he).phaseIn h
  | .kind hq h₁, h => .kind (hq.of_phaseIn h) (h₁.phaseIn h)

theorem TelcoTy.phaseIn {S : Sig} {Γ : Tele} {p q : Phase} {ω : Telco} {Δ : Tele} :
    TelcoTy S Γ p ω Δ → PhaseIn p q → TelcoTy S Γ q ω Δ
  | .nil hΓ, _ => .nil hΓ
  | .ty hω hp hγ hτ hυ, h => .ty (hω.phaseIn h) hp (hγ.phaseIn h) hτ hυ
  | .prf hω hp h₁ h₂, h => .prf (hω.phaseIn h) hp h₁ h₂
  | .dyn hω, h => .dyn (hω.phaseIn h)

theorem CongAlts.phaseIn {S : Sig} {Γ : Tele} {p q : Phase} {ηs : List Tm} {as as' : List Alt} :
    CongAlts S Γ p ηs as as' → PhaseIn p q → CongAlts S Γ q ηs as as'
  | .nil, _ => .nil
  | .cons hm hb hb' hη hc, h => .cons hm hb hb' (hη.phaseIn h) (hc.phaseIn h)

theorem AltTy.phaseIn {S : Sig} {Γ : Tele} {p q : Phase} {a : Alt} {υ τ : Tm} :
    AltTy S Γ p a υ τ → PhaseIn p q → AltTy S Γ q a υ τ
  | .alt hm hl hb hτ hp, h => .alt hm hl (hb.phaseIn h) hτ (hp.trans h)

theorem DAltTy.phaseIn {S : Sig} {Γ : Tele} {p q : Phase} {a : Alt} {s υ τ : Tm} :
    DAltTy S Γ p a s υ τ → PhaseIn p q → DAltTy S Γ q a s υ τ
  | .dalt hm hl hb hτ hp, h => .dalt hm hl (hb.phaseIn h) hτ (hp.trans (Phase.rel_mono _ _ _ h))

theorem VecTy.phaseIn {S : Sig} {Γ : Tele} {δ : Vec} {Δ : Tele} :
    VecTy S Γ δ Δ → ∀ Δ', Δ.PhLE Δ' → VecTy S Γ δ Δ'
  | .nil hΓ, .nil, _ => .nil hΓ
  | .snoc hv ht, .snoc Δ' _ _, ⟨h₁, h₂, h₃⟩ => by
    subst h₃; exact .snoc (hv.phaseIn Δ' h₁) (ht.phaseIn h₂)

end

/-! ## Instantiating a telescope -/

theorem VecTy.lookup {S : Sig} {Γ : Tele} {q : Phase} :
    ∀ {δ : Vec} {Δ : Tele}, VecTy S Γ δ (Δ.rel q) → ∀ {i : Nat} {p : Phase} {T : Tm},
    Lookup (Γ.append Δ) i p T → i < Δ.length →
    HasType S Γ (p.rel q) (δ.toSubst i) (T.subst δ.toSubst)
  | _, .nil, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | .snoc δ t, .snoc Δ p₁ κ₁, .snoc hv ht, i, p, T, hl, hi => by
    simp only [Tele.append_snoc] at hl
    cases hl with
    | here =>
      show HasType S Γ (p₁.rel q) t ((κ₁.shift 1).subst (Vec.snoc δ t).toSubst)
      rw [Tm.shift_subst]; exact ht
    | there hl' =>
      rename_i j T₀
      show HasType S Γ (p.rel q) (δ.toSubst j) ((T₀.shift 1).subst (Vec.snoc δ t).toSubst)
      rw [Tm.shift_subst]
      exact VecTy.lookup hv hl' (by simp at hi; omega)

/-- The instantiation lemma ("substitution at phase"): if `δ` inhabits `Δ ⊘ q`
then `[δ/Δ]` preserves judgments at phase `q`. -/
theorem HasType.instantiate {S : Sig} {Γ Δ : Tele} {q : Phase} {δ : Vec} {t κ : Tm}
    (h : HasType S (Γ.append Δ) q t κ) (hv : VecTy S Γ δ (Δ.rel q)) :
    HasType S Γ q (t.subst δ.toSubst) (κ.subst δ.toSubst) := by
  have hlen : δ.length = Δ.length := by rw [hv.length, Tele.length_rel]
  have hΓ := hv.wfCtx
  have hσ : SubstOK S q Γ δ.toSubst (Γ.append Δ) := by
    intro i p T hl Θ hw q' hr hp
    apply HasType.weaken _ hw
    by_cases hi : i < Δ.length
    · exact (hv.lookup hl hi).phaseIn (Phase.rel_reach _ _ _ hr hp)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + Δ.length := ⟨i - Δ.length, by omega⟩
      obtain ⟨T₀, hl₀, rfl⟩ := Lookup.append_inv Δ hl (by omega)
      rw [← hlen, Vec.toSubst_add, Tm.shift_subst_toSubst]
      simp only [Nat.add_sub_cancel] at hl₀
      exact .var hΓ hl₀ hp
  simpa using HasType.substGen hσ hΓ h .nil rfl (Phase.Reach.refl q)

theorem HasType.instantiate1 {S : Sig} {Γ : Tele} {p q : Phase} {κ' t κ s : Tm}
    (h : HasType S (.snoc Γ p κ') q t κ) (hs : HasType S Γ (p.rel q) s κ') :
    HasType S Γ q (t.subst1 s) (κ.subst1 s) :=
  HasType.instantiate (Δ := .snoc .nil p κ') h
    (.snoc (.nil hs.wfCtx) (by simpa [Vec.toSubst, Tm.subst_var] using hs))

end DependentCore.Evidence
