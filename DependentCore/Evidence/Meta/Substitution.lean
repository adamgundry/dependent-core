import DependentCore.Evidence.Meta.Commute

/-!
# The substitution lemma

A single substitution lemma for all judgments (including the reduction
relations, which occur in the `step` coercion).  It is generalised over phases:
a substitution need only be well-typed at the phases where its variables may be
used, among those reachable from the phase of the judgment (`Phase.Reach`).  In
particular, the image of a runtime variable is unconstrained when substituting
into a static judgment, since runtime variables cannot be used there.  This one
lemma subsumes the thesis's substitution lemma, its "context for phase" lemma
and its "substitution at phase" lemma (whose proofs break down for the rules
as stated in the thesis).

The substitution `σ` maps the context `Γ₀` to `Δ₀`, and is lifted over an
arbitrary telescope `Γ'`.  Well-typedness of `σ` is stated for all extensions
of `Δ₀`, so that no separate weakening lemma is needed: weakening is the special
case where `σ` is a shift.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.Evidence

/-- `σ` is a well-typed substitution from `Γ₀` to `Δ₀` for judgments at phases
reachable from `r`, stable under extension of `Δ₀`. -/
def SubstOK (S : Sig) (r : Phase) (Δ₀ : Tele) (σ : Nat → Tm) (Γ₀ : Tele) : Prop :=
  ∀ i p κ, Lookup Γ₀ i p κ → ∀ Θ, WfCtx S (Δ₀.append Θ) → ∀ q, Phase.Reach r q → PhaseIn p q →
    HasType S (Δ₀.append Θ) q ((σ i).shift Θ.length) ((κ.subst σ).shift Θ.length)

/-- Every binding of the telescope is at a phase reachable from `r`. -/
def Tele.AllReach (r : Phase) : Tele → Prop
  | .nil => True
  | .snoc Δ p _ => Δ.AllReach r ∧ Phase.Reach r p

theorem Tele.allReach_rel {r q : Phase} (hq : Phase.Reach r q) : ∀ Δ : Tele, (Δ.rel q).AllReach r
  | .nil => trivial
  | .snoc Δ p _ => ⟨Tele.allReach_rel hq Δ, Phase.Reach.rel r q p hq⟩

theorem VecTy.length {S : Sig} {Γ : Tele} {δ : Vec} {Δ : Tele} :
    VecTy S Γ δ Δ → δ.length = Δ.length
  | .nil _ => rfl
  | .snoc h _ => by simp [Vec.length, h.length]

theorem TelcoTy.length {S : Sig} {Γ : Tele} {q : Phase} {ω : Telco} {Δ : Tele} :
    TelcoTy S Γ q ω Δ → ω.length = Δ.length
  | .nil _ => rfl
  | .ty h _ _ _ _ => by simp [Telco.length, h.length]
  | .prf h _ _ _ => by simp [Telco.length, h.length]
  | .dyn h => by simp [Telco.length, h.length]

theorem TelcoTy.lefts_length {S : Sig} {Γ : Tele} {q : Phase} {ω : Telco} {Δ : Tele}
    (h : TelcoTy S Γ q ω Δ) :
    ω.lefts.length = Δ.length := by rw [Telco.length_lefts, h.length]

theorem TelcoTy.rights_length {S : Sig} {Γ : Tele} {q : Phase} {ω : Telco} {Δ : Tele}
    (h : TelcoTy S Γ q ω Δ) :
    ω.rights.length = Δ.length := by rw [Telco.length_rights, h.length]

theorem WfSig.fields_closed {S : Sig} (hS : WfSig S) {p : Phase} {K D : Name} {params fields : Tele}
    (h : .con p K D params fields ∈ S) (i : Nat) (hi : fields.Occ i) : i < params.length := by
  obtain ⟨-, -, -, hty⟩ := hS.entry h
  rcases Nat.lt_or_ge i params.length with h' | h'
  · exact h'
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + params.length := ⟨i - params.length, by omega⟩
    exact (hty.wfCtx.closed ((Tele.occ_append params fields j).2 (Or.inr hi))).elim

theorem WfSig.conTele_closed {S : Sig} (hS : WfSig S) {p : Phase} {K D : Name}
    {params fields : Tele} (h : .con p K D params fields ∈ S) (i : Nat) :
    ¬ (params.append fields).Occ i := by
  obtain ⟨-, -, -, hty⟩ := hS.entry h
  exact hty.wfCtx.closed

theorem ctx_append_subst (Δ₀ Γ' Δ : Tele) (σ : Nat → Tm) :
    Δ₀.append ((Γ'.append Δ).subst σ) =
      (Δ₀.append (Γ'.subst σ)).append (Δ.subst (upSubN Γ'.length σ)) := by
  rw [Tele.subst_append, Tele.append_assoc]

theorem upSubN_append (Γ' Δ : Tele) (σ : Nat → Tm) :
    upSubN (Γ'.append Δ).length σ = upSubN Δ.length (upSubN Γ'.length σ) := by
  rw [Tele.length_append, upSubN_upSubN_add]

@[simp] theorem Tm.eqKind_subst (σ : Nat → Tm) : Tm.eqKind.subst σ = Tm.eqKind := rfl

theorem daltTele_length (K D : Name) (fields : Tele) (υs : Vec) (s : Tm) :
    (daltTele K D fields υs s).length = fields.length + 1 := by simp [daltTele]

theorem Tm.subst1_eq (κ s : Tm) : κ.subst1 s = κ.subst (Vec.snoc .nil s).toSubst := rfl

theorem Alts.exhaustive_subst {as : Alts} {Ks : List Name} (σ : Nat → Tm)
    (h : ∀ K ∈ Ks, ∃ Δ b, as.find? K = some (Δ, b)) :
    ∀ K ∈ Ks, ∃ Δ b, (as.subst σ).find? K = some (Δ, b) := fun K hK => by
  obtain ⟨Δ, b, hf⟩ := h K hK
  exact ⟨_, _, Alts.find?_subst σ K as hf⟩

section

variable {S : Sig} {r : Phase} {Δ₀ : Tele} {σ : Nat → Tm} {Γ₀ : Tele}

mutual

theorem WfCtx.substGen (hσ : SubstOK S r Δ₀ σ Γ₀) (hΔ : WfCtx S Δ₀) {Γ : Tele} :
    WfCtx S Γ → ∀ Γ', Γ = Γ₀.append Γ' → WfCtx S (Δ₀.append (Γ'.subst σ))
  | _, .nil, _ => hΔ
  | .empty _, .snoc .., e => nomatch e
  | .ty h hp, .snoc Γ' _ _, e => by
    obtain ⟨e₁, hp', hκ'⟩ := Tele.snoc_inj e
    subst hp' hκ'
    exact .ty (h.substGen hσ hΔ Γ' e₁ (Phase.Reach.all r)) hp
  | .prf h hφ, .snoc Γ' _ _, e => by
    obtain ⟨e₁, hp', hκ'⟩ := Tele.snoc_inj e
    subst hp' hκ'
    exact .prf (h.substGen hσ hΔ Γ' e₁ (Phase.Reach.all r)) (hφ.subst _)
  | .irr h hφ, .snoc Γ' _ _, e => by
    obtain ⟨e₁, hp', hκ'⟩ := Tele.snoc_inj e
    subst hp' hκ'
    exact .irr (h.substGen hσ hΔ Γ' e₁ (Phase.Reach.all r)) (hφ.subst _)

theorem HasType.substGen (hσ : SubstOK S r Δ₀ σ Γ₀) (hΔ : WfCtx S Δ₀)
    {Γ : Tele} {q : Phase} {t κ : Tm} :
    HasType S Γ q t κ → ∀ Γ', Γ = Γ₀.append Γ' → Phase.Reach r q →
    HasType S (Δ₀.append (Γ'.subst σ)) q (t.subst (upSubN Γ'.length σ))
      (κ.subst (upSubN Γ'.length σ))
  | .var (i := i) hΓ hl hp, Γ', e, hr => by
    have hw := WfCtx.substGen hσ hΔ hΓ Γ' e
    rw [e] at hl
    by_cases hi : i < Γ'.length
    · simp only [Tm.subst]; rw [upSubN_lt σ hi]
      exact .var hw (Lookup.subst_lt σ Γ' hl hi) hp
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + Γ'.length := ⟨i - Γ'.length, by omega⟩
      obtain ⟨κ₀, hl₀, rfl⟩ := Lookup.append_inv Γ' hl (by omega)
      simp only [Nat.add_sub_cancel] at hl₀
      simp only [Tm.subst]; rw [upSubN_add, Tm.shift_subst_upSubN]
      have := hσ j _ κ₀ hl₀ (Γ'.subst σ) hw q hr hp
      simpa using this
  | .tycon hΓ hm, Γ', e, _ => by
    have hS := hΔ.wfSig
    rw [(hS.tycon_closed hm _).2]
    exact .tycon (WfCtx.substGen hσ hΔ hΓ Γ' e) hm
  | .con hΓ hm hp, Γ', e, _ => by
    have hS := hΔ.wfSig
    rw [(hS.con_closed hm _).2]
    exact .con (WfCtx.substGen hσ hΔ hΓ Γ' e) hm hp
  | .fn hm hv hp, Γ', e, hr => by
    have hS := hΔ.wfSig
    have ih := hv.substGen hσ hΔ Γ' e (Tele.allReach_rel hr _)
    rw [Tele.rel_subst, (hS.fn_closed hm _).1] at ih
    simp only [Tm.subst]
    rw [Tm.toSubst_subst, hv.length, Tele.length_rel, (hS.fn_closed hm _).2]
    exact .fn hm ih hp
  | .app h₁ h₂, Γ', e, hr => by
    rw [Tm.subst1_subst]
    exact .app (h₁.substGen hσ hΔ Γ' e hr) (h₂.substGen hσ hΔ Γ' e (Phase.Reach.rel _ _ _ hr))
  | .quant h₁ h₂, Γ', e, hr => by
    exact .quant (h₁.substGen hσ hΔ Γ' e hr) (h₂.substGen hσ hΔ (.snoc Γ' _ _) (by rw [e]; rfl) hr)
  | .cast h₁ h₂ hq, Γ', e, hr => by
    exact .cast (h₁.substGen hσ hΔ Γ' e hr) (h₂.substGen hσ hΔ Γ' e (Phase.Reach.coe r _ hr hq)) hq
  | .star hΓ, Γ', e, _ => by exact .star (WfCtx.substGen hσ hΔ hΓ Γ' e)
  | .eq hΓ, Γ', e, _ => by exact .eq (WfCtx.substGen hσ hΔ hΓ Γ' e)
  | .lam hq h, Γ', e, hr => by
    exact .lam hq (h.substGen hσ hΔ (.snoc Γ' _ _) (by rw [e]; rfl) hr)
  | .case h hq hne hD hex hs, Γ', e, hr => by
    have ih := h.substGen hσ hΔ Γ' e hr
    rw [dtApp_subst] at ih
    refine .case ih hq (Alts.ne_nil_subst _ hne) hD (Alts.exhaustive_subst _ hex) fun a ha => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := Alts.mem_subst _ ha
    have := (hs a₀ ha₀).substGen hσ hΔ Γ' e hr
    rwa [dtApp_subst] at this
  | .dcase h hq hne hD hex hs, Γ', e, hr => by
    have ih := h.substGen hσ hΔ Γ' e (Phase.Reach.rel _ _ _ hr)
    rw [dtApp_subst] at ih
    refine .dcase ih hq (Alts.ne_nil_subst _ hne) hD (Alts.exhaustive_subst _ hex) fun a ha => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := Alts.mem_subst _ ha
    have := (hs a₀ ha₀).substGen hσ hΔ Γ' e hr
    rwa [dtApp_subst] at this
  | .resp (Δ := Δ) hq hω hτ, Γ', e, hr => by
    have ihω := hω.substGen hσ hΔ Γ' e hr
    have ihτ := hτ.substGen hσ hΔ (Γ'.append Δ) (by rw [e, Tele.append_assoc]) (Phase.Reach.all r)
    rw [ctx_append_subst, upSubN_append] at ihτ
    simp only [Tm.eqTy_subst, Tm.subst]
    rw [Tm.toSubst_subst, Tm.toSubst_subst, Tm.toSubst_subst, Tm.toSubst_subst,
      hω.lefts_length, hω.rights_length, ← Telco.lefts_subst, ← Telco.rights_subst]
    have := HasType.resp hq ihω (by simpa using ihτ)
    simpa using this
  | .left hq h hτ hυ r₁ r₂, Γ', e, hr => by
    exact .left hq (h.substGen hσ hΔ Γ' e hr)
      (hτ.substGen hσ hΔ Γ' e (Phase.Reach.all r)) (hυ.substGen hσ hΔ Γ' e (Phase.Reach.all r))
      (r₁.subst _) (r₂.subst _)
  | .right hq h hτ hυ r₁ r₂, Γ', e, hr => by
    exact .right hq (h.substGen hσ hΔ Γ' e hr)
      (hτ.substGen hσ hΔ Γ' e (Phase.Reach.all r)) (hυ.substGen hσ hΔ Γ' e (Phase.Reach.all r))
      (r₁.subst _) (r₂.subst _)
  | .dom hq h, Γ', e, hr => by
    exact .dom hq (h.substGen hσ hΔ Γ' e hr)
  | .cod hq h, Γ', e, hr => by
    have ih := h.substGen hσ hΔ Γ' e hr
    simp only [Tm.eqTy_subst, Tm.arr_subst] at ih
    exact .cod hq ih
  | .ax hq hΓ hm, Γ', e, _ => by
    rw [hΔ.wfSig.ax_closed hm _]
    exact .ax hq (WfCtx.substGen hσ hΔ hΓ Γ' e) hm
  | .app_ty hq hp h₁ h₂, Γ', e, hr => by
    simp only [Tm.eqTy_subst]; rw [Tm.subst1_subst, Tm.subst1_subst]
    exact .app_ty hq hp (h₁.substGen hσ hΔ Γ' e hr) (h₂.substGen hσ hΔ Γ' e hr)
  | .app_prf hq h₁ h₂ h₃, Γ', e, hr => by
    simp only [Tm.eqTy_subst]; rw [Tm.subst1_subst, Tm.subst1_subst]
    exact .app_prf hq (h₁.substGen hσ hΔ Γ' e hr)
      (h₂.substGen hσ hΔ Γ' e (Phase.Reach.irr r)) (h₃.substGen hσ hΔ Γ' e (Phase.Reach.irr r))
  | .quant_ty hq hp h₁ h₂ hη hγ, Γ', e, hr => by
    have ihγ := hγ.substGen hσ hΔ Γ' e hr
    rw [Tele.discharge_subst, congQuantTele_subst, Tele.length_congQuantTele] at ihγ
    simp only [Tm.eqTy_subst, Tm.star_subst] at ihγ
    rw [Tm.ren_subst_comm renOK_quant₁, Tm.ren_subst_comm renOK_quant₂] at ihγ
    exact .quant_ty hq hp (h₁.substGen hσ hΔ (.snoc Γ' _ _) (by rw [e]; rfl) (Phase.Reach.all r))
      (h₂.substGen hσ hΔ (.snoc Γ' _ _) (by rw [e]; rfl) (Phase.Reach.all r))
      (hη.substGen hσ hΔ Γ' e hr) ihγ
  | .quant_prf hq h₁ h₂ hη hγ, Γ', e, hr => by
    have ihγ := hγ.substGen hσ hΔ Γ' e hr
    rw [Tele.discharge_subst] at ihγ
    simp only [Tele.subst, Tele.length, Tm.eqTy_subst, Tm.star_subst] at ihγ
    rw [Tm.ren_subst_comm renOK_quantPrf₁, Tm.ren_subst_comm renOK_quantPrf₂,
      Tm.shift_subst_upSubN] at ihγ
    exact .quant_prf hq (h₁.substGen hσ hΔ (.snoc Γ' _ _) (by rw [e]; rfl) (Phase.Reach.all r))
      (h₂.substGen hσ hΔ (.snoc Γ' _ _) (by rw [e]; rfl) (Phase.Reach.all r))
      (hη.substGen hσ hΔ Γ' e hr) ihγ
  | .dcase_cong hq hγ hc h₁ h₂, Γ', e, hr => by
    have ihc := hc.substGen hσ hΔ Γ' e hr
    rw [← Vec.toList_subst, ← Alts.toList_subst, ← Alts.toList_subst] at ihc
    exact .dcase_cong hq (hγ.substGen hσ hΔ Γ' e hr) ihc
      (h₁.substGen hσ hΔ Γ' e (Phase.Reach.all r)) (h₂.substGen hσ hΔ Γ' e (Phase.Reach.all r))
  | .cast_prf hq h₁ h₂ hφ, Γ', e, hr => by
    exact .cast_prf hq (h₁.substGen hσ hΔ Γ' e hr) (h₂.substGen hσ hΔ Γ' e hr) (hφ.subst _)
  | .inst_ty hq hp h₁ h₂, Γ', e, hr => by
    simp only [Tm.eqTy_subst, Tm.star_subst]; rw [Tm.subst1_subst, Tm.subst1_subst]
    exact .inst_ty hq hp (h₁.substGen hσ hΔ Γ' e hr) (h₂.substGen hσ hΔ Γ' e hr)
  | .inst_prf hq hp h₁ h₂ h₃, Γ', e, hr => by
    simp only [Tm.eqTy_subst, Tm.star_subst]; rw [Tm.subst1_subst, Tm.subst1_subst]
    exact .inst_prf hq hp (h₁.substGen hσ hΔ Γ' e hr)
      (h₂.substGen hσ hΔ Γ' e (Phase.Reach.irr r)) (h₃.substGen hσ hΔ Γ' e (Phase.Reach.irr r))
  | .coh hq h₁ h₂, Γ', e, hr => by
    exact .coh hq (h₁.substGen hσ hΔ Γ' e hr) (h₂.substGen hσ hΔ Γ' e hr)
  | .step (τ := τ) (φ := φ) hq h₁ h₂ hk hc, Γ', e, hr => by
    have ihc := fun t γ (he : τ = .cast t γ) => (hc t γ he).substGen hσ hΔ Γ' e hr
    refine .step (φ := φ.subst (upSubN Γ'.length σ)) hq (h₁.substGen hσ hΔ Γ' e (Phase.Reach.all r))
      (h₂.substGen hσ hΔ Γ' e (Phase.Reach.all r)) (hk.substGen hσ hΔ Γ' e) fun t γ he => ?_
    cases τ with
    | cast t₀ γ₀ =>
      simp only [Tm.subst, Tm.cast.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact ihc t₀ γ₀ rfl
    | var i => exact absurd hk (fun h => by cases h with | on h => cases h)
    | _ => simp [Tm.subst] at he
  | .kind hq h, Γ', e, hr => by
    exact .kind hq (h.substGen hσ hΔ Γ' e hr)

theorem AltTy.substGen (hσ : SubstOK S r Δ₀ σ Γ₀) (hΔ : WfCtx S Δ₀)
    {Γ : Tele} {q : Phase} {a : Alt} {υ τ : Tm} :
    AltTy S Γ q a υ τ → ∀ Γ', Γ = Γ₀.append Γ' → Phase.Reach r q →
    AltTy S (Δ₀.append (Γ'.subst σ)) q (a.subst (upSubN Γ'.length σ))
      (υ.subst (upSubN Γ'.length σ)) (τ.subst (upSubN Γ'.length σ))
  | .alt (fields := fields) (υs := υs) hm hl hb hτ hp, Γ', e, hr => by
    have hS := hΔ.wfSig
    have ihb := hb.substGen hσ hΔ (Γ'.append _) (by rw [e, Tele.append_assoc]) hr
    rw [ctx_append_subst, upSubN_append, Tele.length_subst, Tm.shift_subst_upSubN] at ihb
    rw [Tele.subst_closed' (hS.fields_closed hm) _ υs (by omega)] at ihb
    simp only [Alt.subst, Tele.length_subst]
    rw [Tele.subst_closed' (hS.fields_closed hm) _ υs (by omega), dtApp_subst,
      ← Vec.toList_subst]
    exact .alt hm (by simpa using hl) ihb (hτ.substGen hσ hΔ Γ' e (Phase.Reach.all r)) hp

theorem DAltTy.substGen (hσ : SubstOK S r Δ₀ σ Γ₀) (hΔ : WfCtx S Δ₀)
    {Γ : Tele} {q : Phase} {a : Alt} {s υ τ : Tm} :
    DAltTy S Γ q a s υ τ → ∀ Γ', Γ = Γ₀.append Γ' → Phase.Reach r q →
    DAltTy S (Δ₀.append (Γ'.subst σ)) q (a.subst (upSubN Γ'.length σ))
      (s.subst (upSubN Γ'.length σ)) (υ.subst (upSubN Γ'.length σ)) (τ.subst (upSubN Γ'.length σ))
  | .dalt (fields := fields) (υs := υs) hm hl hb hτ hp, Γ', e, hr => by
    have hS := hΔ.wfSig
    have hf : ∀ i, fields.Occ i → i < υs.length := fun i hi => hl ▸ hS.fields_closed hm i hi
    have ihb := hb.substGen hσ hΔ (Γ'.append _) (by rw [e, Tele.append_assoc]) hr
    rw [ctx_append_subst, upSubN_append, daltTele_length, Tm.shift_subst_upSubN,
      daltTele_subst _ _ _ _ _ _ hf] at ihb
    simp only [Alt.subst]
    rw [daltTele_length, daltTele_subst _ _ _ _ _ _ hf, dtApp_subst, ← Vec.toList_subst]
    exact .dalt hm (by simpa using hl) ihb (hτ.substGen hσ hΔ Γ' e (Phase.Reach.all r)) hp

theorem VecTy.substGen (hσ : SubstOK S r Δ₀ σ Γ₀) (hΔ : WfCtx S Δ₀)
    {Γ : Tele} {δ : Vec} {Δ : Tele} :
    VecTy S Γ δ Δ → ∀ Γ', Γ = Γ₀.append Γ' → Δ.AllReach r →
    VecTy S (Δ₀.append (Γ'.subst σ)) (δ.subst (upSubN Γ'.length σ))
      (Δ.subst (upSubN Γ'.length σ))
  | .nil hΓ, Γ', e, _ => by exact .nil (WfCtx.substGen hσ hΔ hΓ Γ' e)
  | .snoc hv ht, Γ', e, hr => by
    have ih := ht.substGen hσ hΔ Γ' e hr.2
    rw [Tm.toSubst_subst, hv.length] at ih
    exact .snoc (hv.substGen hσ hΔ Γ' e hr.1) ih

theorem TelcoTy.substGen (hσ : SubstOK S r Δ₀ σ Γ₀) (hΔ : WfCtx S Δ₀)
    {Γ : Tele} {q : Phase} {ω : Telco} {Δ : Tele} :
    TelcoTy S Γ q ω Δ → ∀ Γ', Γ = Γ₀.append Γ' → Phase.Reach r q →
    TelcoTy S (Δ₀.append (Γ'.subst σ)) q (ω.subst (upSubN Γ'.length σ))
      (Δ.subst (upSubN Γ'.length σ))
  | .nil hΓ, Γ', e, _ => by exact .nil (WfCtx.substGen hσ hΔ hΓ Γ' e)
  | .ty hω hp hγ hτ hυ, Γ', e, hr => by
    have ihγ := hγ.substGen hσ hΔ Γ' e hr
    have ihτ := hτ.substGen hσ hΔ Γ' e (Phase.Reach.all r)
    have ihυ := hυ.substGen hσ hΔ Γ' e (Phase.Reach.all r)
    simp only [Tm.eqTy_subst] at ihγ
    rw [Tm.toSubst_subst, hω.lefts_length, ← Telco.lefts_subst] at ihγ ihτ
    rw [Tm.toSubst_subst, hω.rights_length, ← Telco.rights_subst] at ihγ ihυ
    exact .ty (hω.substGen hσ hΔ Γ' e hr) hp ihγ ihτ ihυ
  | .prf hω hp h₁ h₂, Γ', e, hr => by
    have ih₁ := h₁.substGen hσ hΔ Γ' e (Phase.Reach.irr r)
    have ih₂ := h₂.substGen hσ hΔ Γ' e (Phase.Reach.irr r)
    rw [Tm.toSubst_subst, hω.lefts_length, ← Telco.lefts_subst] at ih₁
    rw [Tm.toSubst_subst, hω.rights_length, ← Telco.rights_subst] at ih₂
    exact .prf (hω.substGen hσ hΔ Γ' e hr) hp ih₁ ih₂
  | .dyn hω, Γ', e, hr => by
    exact .dyn (hω.substGen hσ hΔ Γ' e hr)

theorem CongAlts.substGen (hσ : SubstOK S r Δ₀ σ Γ₀) (hΔ : WfCtx S Δ₀)
    {Γ : Tele} {q : Phase} {ηs : List Tm} {as as' : List Alt} :
    CongAlts S Γ q ηs as as' → ∀ Γ', Γ = Γ₀.append Γ' → Phase.Reach r q →
    CongAlts S (Δ₀.append (Γ'.subst σ)) q (ηs.map (Tm.subst (upSubN Γ'.length σ)))
      (as.map (Alt.subst (upSubN Γ'.length σ))) (as'.map (Alt.subst (upSubN Γ'.length σ)))
  | .nil, _, _, _ => .nil
  | .cons (Δ := Δ) (Δ' := Δ') (M := M) hm hb hb' hη hc, Γ', e, hr => by
    obtain ⟨hl, hρ, hρ', hs⟩ := Tele.merge_spec _ Δ Δ' hm
    have ihb := hb.substGen hσ hΔ (Γ'.append M) (by rw [e, Tele.append_assoc]) (Phase.Reach.all r)
    have ihb' := hb'.substGen hσ hΔ (Γ'.append M) (by rw [e, Tele.append_assoc]) (Phase.Reach.all r)
    have ihη := hη.substGen hσ hΔ Γ' e hr
    rw [ctx_append_subst, upSubN_append, Tm.ren_subst_comm hρ] at ihb
    rw [ctx_append_subst, upSubN_append, Tm.ren_subst_comm hρ'] at ihb'
    rw [Tele.discharge_subst] at ihη
    simp only [Tm.eqTy_subst] at ihη
    rw [Tm.ren_subst_comm hρ, Tm.ren_subst_comm hρ'] at ihη
    simp only [List.map_cons, Alt.subst]
    rw [hl] at ihb ihη ⊢
    exact .cons (hs _) ihb ihb' ihη (hc.substGen hσ hΔ Γ' e hr)

theorem Step.substGen (hσ : SubstOK S r Δ₀ σ Γ₀) (hΔ : WfCtx S Δ₀) {Γ : Tele} {t t' : Tm} :
    Step S Γ t t' → ∀ Γ', Γ = Γ₀.append Γ' →
    Step S (Δ₀.append (Γ'.subst σ)) (t.subst (upSubN Γ'.length σ)) (t'.subst (upSubN Γ'.length σ))
  | .cx_cast h, Γ', e => .cx_cast (h.substGen hσ hΔ Γ' e)
  | .cx_app h, Γ', e => .cx_app (h.substGen hσ hΔ Γ' e)
  | .cx_case h, Γ', e => .cx_case (h.substGen hσ hΔ Γ' e)
  | .cx_dcase h hd, Γ', e => .cx_dcase (h.substGen hσ hΔ Γ' e) (hd.subst _)
  | .case (K := K) (Δ := Δ) (b := b) (tys := tys) (args := args) hf hl, Γ', e => by
    have h1 : (Vec.ofList (args.map Prod.snd)).subst (upSubN Γ'.length σ) =
        Vec.ofList ((args.map fun a => (a.1, a.2.subst (upSubN Γ'.length σ))).map Prod.snd) := by
      rw [Vec.ofList_subst, List.map_map, List.map_map]; rfl
    have h2 : (Vec.ofList (args.map Prod.snd)).length = Δ.length := by simp [hl]
    have := Step.case (S := S) (Γ := Δ₀.append (Γ'.subst σ))
      (tys := tys.map fun a => (a.1, a.2.subst (upSubN Γ'.length σ)))
      (args := args.map fun a => (a.1, a.2.subst (upSubN Γ'.length σ)))
      (Alts.find?_subst (upSubN Γ'.length σ) K _ hf) (by simp [hl])
    simp only [Tm.subst, Tm.apps_subst, List.map_append]
    rw [Tm.toSubst_subst, h2, h1]
    exact this
  | .dcase (K := K) (Δ := Δ) (b := b) (tys := tys) (args := args) hf hl, Γ', e => by
    have h1 : (Vec.snoc (Vec.ofList (args.map Prod.snd))
        (Tm.refl (Tm.apps (.rigid (.con K)) (tys ++ args)))).subst (upSubN Γ'.length σ) =
        Vec.snoc (Vec.ofList ((args.map fun a => (a.1, a.2.subst (upSubN Γ'.length σ))).map Prod.snd))
          (Tm.refl (Tm.apps (.rigid (.con K))
            ((tys.map fun a => (a.1, a.2.subst (upSubN Γ'.length σ))) ++
              (args.map fun a => (a.1, a.2.subst (upSubN Γ'.length σ)))))) := by
      simp only [Vec.subst, Vec.ofList_subst, Tm.refl_subst, Tm.apps_subst, List.map_append,
        List.map_map]
      rfl
    have h2 : (Vec.snoc (Vec.ofList (args.map Prod.snd))
        (Tm.refl (Tm.apps (.rigid (.con K)) (tys ++ args)))).length = Δ.length := by simp [hl]
    have := Step.dcase (S := S) (Γ := Δ₀.append (Γ'.subst σ))
      (tys := tys.map fun a => (a.1, a.2.subst (upSubN Γ'.length σ)))
      (args := args.map fun a => (a.1, a.2.subst (upSubN Γ'.length σ)))
      (Alts.find?_subst (upSubN Γ'.length σ) K _ hf) (by simp [hl])
    simp only [Tm.subst, Tm.apps_subst, List.map_append]
    rw [Tm.toSubst_subst, h2, h1]
    exact this
  | .defn hm hl, Γ', e => by
    simp only [Tm.subst]
    rw [Tm.toSubst_subst, hl, hΔ.wfSig.fndef_closed hm]
    exact .defn hm (by simpa using hl)
  | .beta, Γ', e => by
    simp only [Tm.subst]; rw [Tm.subst1_subst]; exact .beta
  | .tpush hp hv hγ, Γ', e => by
    have ih := hγ.substGen hσ hΔ Γ' e (Phase.Reach.irr r)
    simp only [Tm.subst, Tm.sym_subst, Tm.refl_subst, Tm.star_subst] at ih ⊢
    exact .tpush hp (hv.subst _) ih
  | .cpush hp hv hγ, Γ', e => by
    have ih := hγ.substGen hσ hΔ Γ' e (Phase.Reach.irr r)
    simp only [Tm.subst, Tm.sym_subst, Tm.star_subst] at ih ⊢
    exact .cpush hp (hv.subst _) ih
  | .push hv hγ, Γ', e => by
    have ih := hγ.substGen hσ hΔ Γ' e (Phase.Reach.irr r)
    simp only [Tm.subst, Tm.sym_subst, Tm.star_subst] at ih ⊢
    exact .push (hv.subst _) ih
  | .coe hv h₁ h₂, Γ', e => by
    simp only [Tm.subst, Tm.trans_subst]
    exact .coe (hv.subst _) (h₁.substGen hσ hΔ Γ' e (Phase.Reach.irr r))
      (h₂.substGen hσ hΔ Γ' e (Phase.Reach.irr r))

theorem KStep.substGen (hσ : SubstOK S r Δ₀ σ Γ₀) (hΔ : WfCtx S Δ₀) {Γ : Tele} {t t' : Tm} :
    KStep S Γ t t' → ∀ Γ', Γ = Γ₀.append Γ' →
    KStep S (Δ₀.append (Γ'.subst σ)) (t.subst (upSubN Γ'.length σ)) (t'.subst (upSubN Γ'.length σ))
  | .kpush (args := args) hγ hm hτ hυ ha, Γ', e => by
    have hS := hΔ.wfSig
    have ih := hγ.substGen hσ hΔ Γ' e (Phase.Reach.irr r)
    simp only [Tm.eqTy_subst, Tm.star_subst, dtApp_subst] at ih
    rw [kpushResult_subst _ _ _ _ _ _ _ _ (hS.conTele_closed hm) hτ hυ ha]
    simp only [Tm.subst, Tm.apps_subst, List.map_append, List.map_map]
    have := KStep.kpush (Γ := Δ₀.append (Γ'.subst σ))
      (args := args.map fun a => (a.1, a.2.subst (upSubN Γ'.length σ)))
      ih hm (by simpa using hτ) (by simpa using hυ) (by simpa using ha)
    simp only [List.map_map] at this
    exact this
  | .on h, Γ', e => .on (h.substGen hσ hΔ Γ' e)

end

end

end DependentCore.Evidence
