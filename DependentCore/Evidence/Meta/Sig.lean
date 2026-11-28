import DependentCore.Evidence.Meta.Scope

/-!
# Signatures

Weakening of judgments along signature extension, the conditions satisfied by
the entries of a valid signature, uniqueness of declarations, and closedness of
the types and definitions recorded in a valid signature.
-/

namespace DependentCore.Evidence

/-! ## Signature weakening -/

mutual
theorem WfCtx.sigW {S S' : Sig} (hS : WfSig S) (hsub : ∀ e ∈ S', e ∈ S) {Γ : Tele} : WfCtx S' Γ → WfCtx S Γ
  | .empty h0 => .empty hS
  | .ty h0 h1 => .ty (HasType.sigW hS hsub h0) h1
  | .prf h0 h1 => .prf (HasType.sigW hS hsub h0) h1
  | .irr h0 h1 => .irr (HasType.sigW hS hsub h0) h1
theorem HasType.sigW {S S' : Sig} (hS : WfSig S) (hsub : ∀ e ∈ S', e ∈ S) {Γ : Tele} {q : Phase} {t κ : Tm} : HasType S' Γ q t κ → HasType S Γ q t κ
  | .var h0 h1 h2 => .var (WfCtx.sigW hS hsub h0) h1 h2
  | .tycon h0 h1 => .tycon (WfCtx.sigW hS hsub h0) (hsub _ h1)
  | .con h0 h1 h2 => .con (WfCtx.sigW hS hsub h0) (hsub _ h1) h2
  | .fn h0 h1 h2 => .fn (hsub _ h0) (VecTy.sigW hS hsub h1) h2
  | .app h0 h1 => .app (HasType.sigW hS hsub h0) (HasType.sigW hS hsub h1)
  | .quant h0 h1 => .quant (HasType.sigW hS hsub h0) (HasType.sigW hS hsub h1)
  | .cast h0 h1 h2 => .cast (HasType.sigW hS hsub h0) (HasType.sigW hS hsub h1) h2
  | .star h0 => .star (WfCtx.sigW hS hsub h0)
  | .eq h0 => .eq (WfCtx.sigW hS hsub h0)
  | .lam h0 h1 => .lam h0 (HasType.sigW hS hsub h1)
  | .case h0 h1 h2 h3 h4 h5 => .case (HasType.sigW hS hsub h0) h1 h2 (hsub _ h3) h4 (fun a ha => AltTy.sigW hS hsub (h5 a ha))
  | .dcase h0 h1 h2 h3 h4 h5 => .dcase (HasType.sigW hS hsub h0) h1 h2 (hsub _ h3) h4 (fun a ha => DAltTy.sigW hS hsub (h5 a ha))
  | .resp hq h0 h1 => .resp hq (TelcoTy.sigW hS hsub h0) (HasType.sigW hS hsub h1)
  | .left hq h0 h1 h2 r1 r2 => .left hq (HasType.sigW hS hsub h0) (HasType.sigW hS hsub h1) (HasType.sigW hS hsub h2) r1 r2
  | .right hq h0 h1 h2 r1 r2 => .right hq (HasType.sigW hS hsub h0) (HasType.sigW hS hsub h1) (HasType.sigW hS hsub h2) r1 r2
  | .dom hq h0 => .dom hq (HasType.sigW hS hsub h0)
  | .cod hq h0 => .cod hq (HasType.sigW hS hsub h0)
  | .ax hq h0 h1 => .ax hq (WfCtx.sigW hS hsub h0) (hsub _ h1)
  | .app_ty hq h0 h1 h2 => .app_ty hq h0 (HasType.sigW hS hsub h1) (HasType.sigW hS hsub h2)
  | .app_prf hq h0 h1 h2 => .app_prf hq (HasType.sigW hS hsub h0) (HasType.sigW hS hsub h1) (HasType.sigW hS hsub h2)
  | .quant_ty hq h0 h1 h2 h3 h4 => .quant_ty hq h0 (HasType.sigW hS hsub h1) (HasType.sigW hS hsub h2) (HasType.sigW hS hsub h3) (HasType.sigW hS hsub h4)
  | .quant_prf hq h0 h1 h2 h3 => .quant_prf hq (HasType.sigW hS hsub h0) (HasType.sigW hS hsub h1) (HasType.sigW hS hsub h2) (HasType.sigW hS hsub h3)
  | .dcase_cong hq h0 h1 h2 h3 => .dcase_cong hq (HasType.sigW hS hsub h0) (CongAlts.sigW hS hsub h1) (HasType.sigW hS hsub h2) (HasType.sigW hS hsub h3)
  | .cast_prf hq h0 h1 h2 => .cast_prf hq (HasType.sigW hS hsub h0) (HasType.sigW hS hsub h1) h2
  | .inst_ty hq h0 h1 h2 => .inst_ty hq h0 (HasType.sigW hS hsub h1) (HasType.sigW hS hsub h2)
  | .inst_prf hq hp h0 h1 h2 => .inst_prf hq hp (HasType.sigW hS hsub h0) (HasType.sigW hS hsub h1) (HasType.sigW hS hsub h2)
  | .coh hq h0 h1 => .coh hq (HasType.sigW hS hsub h0) (HasType.sigW hS hsub h1)
  | .step hq h0 h1 h2 h3 => .step hq (HasType.sigW hS hsub h0) (HasType.sigW hS hsub h1) (KStep.sigW hS hsub h2)
      (fun t γ e => HasType.sigW hS hsub (h3 t γ e))
  | .kind hq h0 => .kind hq (HasType.sigW hS hsub h0)
theorem AltTy.sigW {S S' : Sig} (hS : WfSig S) (hsub : ∀ e ∈ S', e ∈ S) {Γ : Tele} {q : Phase} {a : Alt} {υ τ : Tm} : AltTy S' Γ q a υ τ → AltTy S Γ q a υ τ
  | .alt h0 h1 h2 h3 h4 => .alt (hsub _ h0) h1 (HasType.sigW hS hsub h2) (HasType.sigW hS hsub h3) h4
theorem DAltTy.sigW {S S' : Sig} (hS : WfSig S) (hsub : ∀ e ∈ S', e ∈ S) {Γ : Tele} {q : Phase} {a : Alt} {s υ τ : Tm} : DAltTy S' Γ q a s υ τ → DAltTy S Γ q a s υ τ
  | .dalt h0 h1 h2 h3 h4 => .dalt (hsub _ h0) h1 (HasType.sigW hS hsub h2) (HasType.sigW hS hsub h3) h4
theorem VecTy.sigW {S S' : Sig} (hS : WfSig S) (hsub : ∀ e ∈ S', e ∈ S) {Γ : Tele} {δ : Vec} {Δ : Tele} : VecTy S' Γ δ Δ → VecTy S Γ δ Δ
  | .nil h0 => .nil (WfCtx.sigW hS hsub h0)
  | .snoc h0 h1 => .snoc (VecTy.sigW hS hsub h0) (HasType.sigW hS hsub h1)
theorem TelcoTy.sigW {S S' : Sig} (hS : WfSig S) (hsub : ∀ e ∈ S', e ∈ S) {Γ : Tele} {q : Phase} {ω : Telco} {Δ : Tele} : TelcoTy S' Γ q ω Δ → TelcoTy S Γ q ω Δ
  | .nil h0 => .nil (WfCtx.sigW hS hsub h0)
  | .ty h0 h1 h2 h3 h4 => .ty (TelcoTy.sigW hS hsub h0) h1 (HasType.sigW hS hsub h2) (HasType.sigW hS hsub h3) (HasType.sigW hS hsub h4)
  | .prf h0 hp h1 h2 => .prf (TelcoTy.sigW hS hsub h0) hp (HasType.sigW hS hsub h1) (HasType.sigW hS hsub h2)
  | .dyn h0 => .dyn (TelcoTy.sigW hS hsub h0)
theorem CongAlts.sigW {S S' : Sig} (hS : WfSig S) (hsub : ∀ e ∈ S', e ∈ S) {Γ : Tele} {q : Phase} {ηs : List Tm} {as as' : List Alt} : CongAlts S' Γ q ηs as as' → CongAlts S Γ q ηs as as'
  | .nil => .nil
  | .cons h0 h1 h2 h3 h4 => .cons h0 (HasType.sigW hS hsub h1) (HasType.sigW hS hsub h2) (HasType.sigW hS hsub h3) (CongAlts.sigW hS hsub h4)
theorem Step.sigW {S S' : Sig} (hS : WfSig S) (hsub : ∀ e ∈ S', e ∈ S) {Γ : Tele} {t t' : Tm} : Step S' Γ t t' → Step S Γ t t'
  | .cx_cast h0 => .cx_cast (Step.sigW hS hsub h0)
  | .cx_app h0 => .cx_app (Step.sigW hS hsub h0)
  | .cx_case h0 => .cx_case (KStep.sigW hS hsub h0)
  | .cx_dcase h0 h1 => .cx_dcase (KStep.sigW hS hsub h0) h1
  | .case h0 h1 => .case h0 h1
  | .dcase h0 h1 => .dcase h0 h1
  | .defn h0 h1 => .defn (hsub _ h0) h1
  | .beta => .beta
  | .tpush h0 h1 h2 => .tpush h0 h1 (HasType.sigW hS hsub h2)
  | .cpush hp h0 h1 => .cpush hp h0 (HasType.sigW hS hsub h1)
  | .push h0 h1 => .push h0 (HasType.sigW hS hsub h1)
  | .coe h0 h1 h2 => .coe h0 (HasType.sigW hS hsub h1) (HasType.sigW hS hsub h2)
theorem KStep.sigW {S S' : Sig} (hS : WfSig S) (hsub : ∀ e ∈ S', e ∈ S) {Γ : Tele} {t t' : Tm} : KStep S' Γ t t' → KStep S Γ t t'
  | .kpush h0 h1 h2 h3 h4 => .kpush (HasType.sigW hS hsub h0) (hsub _ h1) h2 h3 h4
  | .on h0 => .on (Step.sigW hS hsub h0)
end

/-! ## Entries of a valid signature -/

/-- The conditions checked when an entry is added to a signature `S`. -/
def SigEnt.Ok (S : Sig) : SigEnt → Prop
  | .tycon _ params _ => params.AllAt .all ∧ WfCtx S params
  | .con p K D params fields => ¬ p.IsPrf ∧ params.AllAt .all ∧
      (∃ Ks, .tycon D params Ks ∈ S ∧ K ∈ Ks) ∧
      HasType S (params.append fields) .all
        (Tm.apps (.rigid (.tycon D)) (params.vars fields.length)) .star
  | .fn p _ Δ κ => ¬ p.IsPrf ∧ HasType S Δ .all κ .star
  | .fndef p F Δ κ t => .fn p F Δ κ ∈ S ∧ HasType S Δ p t κ
  | .ax _ φ => IsProp φ ∧ HasType S .nil .all φ .star

theorem SigEnt.Ok.weaken {S S' : Sig} (hS : WfSig S) (hsub : ∀ e ∈ S', e ∈ S) :
    ∀ {e : SigEnt}, SigEnt.Ok S' e → SigEnt.Ok S e
  | .tycon .., ⟨h₁, h₂⟩ => ⟨h₁, h₂.sigW hS hsub⟩
  | .con .., ⟨h₁, h₂, ⟨Ks, h₃, hK⟩, h₄⟩ => ⟨h₁, h₂, ⟨Ks, hsub _ h₃, hK⟩, h₄.sigW hS hsub⟩
  | .fn .., ⟨h₁, h₂⟩ => ⟨h₁, h₂.sigW hS hsub⟩
  | .fndef .., ⟨h₁, h₂⟩ => ⟨hsub _ h₁, h₂.sigW hS hsub⟩
  | .ax .., ⟨h₁, h₂⟩ => ⟨h₁, h₂.sigW hS hsub⟩

theorem WfSig.entry {S : Sig} (hS : WfSig S) {e : SigEnt} (he : e ∈ S) : SigEnt.Ok S e := by
  cases hS with
  | empty => exact nomatch he
  | tycon h hf hall hctx =>
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨hall, hctx.sigW (.tycon h hf hall hctx) (fun _ h => List.mem_cons_of_mem _ h)⟩
    · exact (h.entry he).weaken (.tycon h hf hall hctx) (fun _ h => List.mem_cons_of_mem _ h)
  | con h hf hp hall hD hK hty =>
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨hp, hall, ⟨_, (fun _ h => List.mem_cons_of_mem _ h) _ hD, hK⟩,
        hty.sigW (.con h hf hp hall hD hK hty) (fun _ h => List.mem_cons_of_mem _ h)⟩
    · exact (h.entry he).weaken (.con h hf hp hall hD hK hty) (fun _ h => List.mem_cons_of_mem _ h)
  | fn hf hp h hty =>
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨hp, hty.sigW (.fn hf hp h hty) (fun _ h => List.mem_cons_of_mem _ h)⟩
    · exact (h.entry he).weaken (.fn hf hp h hty) (fun _ h => List.mem_cons_of_mem _ h)
  | fndef hF hd h hty =>
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨(fun _ h => List.mem_cons_of_mem _ h) _ hF, hty.sigW (.fndef hF hd h hty) (fun _ h => List.mem_cons_of_mem _ h)⟩
    · exact (h.entry he).weaken (.fndef hF hd h hty) (fun _ h => List.mem_cons_of_mem _ h)
  | ax h hf hφ hty =>
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨hφ, hty.sigW (.ax h hf hφ hty) (fun _ h => List.mem_cons_of_mem _ h)⟩
    · exact (h.entry he).weaken (.ax h hf hφ hty) (fun _ h => List.mem_cons_of_mem _ h)

/-! ## Uniqueness of declarations -/

theorem WfSig.decl_unique {S : Sig} (hS : WfSig S) {e₁ e₂ : SigEnt} (h₁ : e₁ ∈ S) (h₂ : e₂ ∈ S)
    {d : NameSort × Name} (hd₁ : e₁.decl = some d) (hd₂ : e₂.decl = some d) : e₁ = e₂ := by
  have key : ∀ {e : SigEnt} {S : Sig}, WfSig S → S.Fresh d.1 d.2 → e.decl = some d →
      ∀ x ∈ S, x.decl = some d → False := fun _ hf _ x hx hxd => hf x hx (by rw [hxd])
  cases hS with
  | empty => exact nomatch h₁
  | tycon h hf _ _ =>
    rcases List.mem_cons.1 h₁ with rfl | h₁ <;> rcases List.mem_cons.1 h₂ with rfl | h₂
    · rfl
    · simp only [SigEnt.decl, Option.some.injEq] at hd₁; subst hd₁; exact (hf _ h₂ hd₂).elim
    · simp only [SigEnt.decl, Option.some.injEq] at hd₂; subst hd₂; exact (hf _ h₁ hd₁).elim
    · exact h.decl_unique h₁ h₂ hd₁ hd₂
  | con h hf _ _ _ _ _ =>
    rcases List.mem_cons.1 h₁ with rfl | h₁ <;> rcases List.mem_cons.1 h₂ with rfl | h₂
    · rfl
    · simp only [SigEnt.decl, Option.some.injEq] at hd₁; subst hd₁; exact (hf _ h₂ hd₂).elim
    · simp only [SigEnt.decl, Option.some.injEq] at hd₂; subst hd₂; exact (hf _ h₁ hd₁).elim
    · exact h.decl_unique h₁ h₂ hd₁ hd₂
  | fn hf _ h _ =>
    rcases List.mem_cons.1 h₁ with rfl | h₁ <;> rcases List.mem_cons.1 h₂ with rfl | h₂
    · rfl
    · simp only [SigEnt.decl, Option.some.injEq] at hd₁; subst hd₁; exact (hf _ h₂ hd₂).elim
    · simp only [SigEnt.decl, Option.some.injEq] at hd₂; subst hd₂; exact (hf _ h₁ hd₁).elim
    · exact h.decl_unique h₁ h₂ hd₁ hd₂
  | fndef _ _ h _ =>
    rcases List.mem_cons.1 h₁ with rfl | h₁ <;> rcases List.mem_cons.1 h₂ with rfl | h₂
    · rfl
    · simp [SigEnt.decl] at hd₁
    · simp [SigEnt.decl] at hd₂
    · exact h.decl_unique h₁ h₂ hd₁ hd₂
  | ax h hf _ _ =>
    rcases List.mem_cons.1 h₁ with rfl | h₁ <;> rcases List.mem_cons.1 h₂ with rfl | h₂
    · rfl
    · simp only [SigEnt.decl, Option.some.injEq] at hd₁; subst hd₁; exact (hf _ h₂ hd₂).elim
    · simp only [SigEnt.decl, Option.some.injEq] at hd₂; subst hd₂; exact (hf _ h₁ hd₁).elim
    · exact h.decl_unique h₁ h₂ hd₁ hd₂

theorem WfSig.tycon_unique {S : Sig} (hS : WfSig S) {D : Name} {Δ Δ' : Tele} {Ks Ks' : List Name}
    (h₁ : .tycon D Δ Ks ∈ S) (h₂ : .tycon D Δ' Ks' ∈ S) : Δ = Δ' ∧ Ks = Ks' := by
  have := hS.decl_unique h₁ h₂ rfl rfl; cases this; exact ⟨rfl, rfl⟩

theorem WfSig.con_unique {S : Sig} (hS : WfSig S) {p p' : Phase} {K D D' : Name}
    {params params' fields fields' : Tele}
    (h₁ : .con p K D params fields ∈ S) (h₂ : .con p' K D' params' fields' ∈ S) :
    p = p' ∧ D = D' ∧ params = params' ∧ fields = fields' := by
  have := hS.decl_unique h₁ h₂ rfl rfl; cases this; exact ⟨rfl, rfl, rfl, rfl⟩

theorem WfSig.fn_unique {S : Sig} (hS : WfSig S) {p p' : Phase} {F : Name} {Δ Δ' : Tele}
    {κ κ' : Tm} (h₁ : .fn p F Δ κ ∈ S) (h₂ : .fn p' F Δ' κ' ∈ S) :
    p = p' ∧ Δ = Δ' ∧ κ = κ' := by
  have := hS.decl_unique h₁ h₂ rfl rfl; cases this; exact ⟨rfl, rfl, rfl⟩

theorem WfSig.ax_unique {S : Sig} (hS : WfSig S) {C : Name} {φ φ' : Tm}
    (h₁ : .ax C φ ∈ S) (h₂ : .ax C φ' ∈ S) : φ = φ' := by
  have := hS.decl_unique h₁ h₂ rfl rfl; cases this; rfl

theorem WfSig.fndef_unique {S : Sig} (hS : WfSig S) {p p' : Phase} {F : Name} {Δ Δ' : Tele}
    {κ κ' t t' : Tm} (h₁ : .fndef p F Δ κ t ∈ S) (h₂ : .fndef p' F Δ' κ' t' ∈ S) :
    p = p' ∧ Δ = Δ' ∧ κ = κ' ∧ t = t' := by
  cases hS with
  | empty => exact nomatch h₁
  | tycon h _ _ _ =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at h₁ h₂; exact h.fndef_unique h₁ h₂
  | con h _ _ _ _ _ =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at h₁ h₂; exact h.fndef_unique h₁ h₂
  | fn _ _ h _ =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at h₁ h₂; exact h.fndef_unique h₁ h₂
  | fndef _ hd h _ =>
    rcases List.mem_cons.1 h₁ with e₁ | m₁ <;> rcases List.mem_cons.1 h₂ with e₂ | m₂
    · cases e₁; cases e₂; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases e₁; exact (hd _ _ _ _ m₂).elim
    · cases e₂; exact (hd _ _ _ _ m₁).elim
    · exact h.fndef_unique m₁ m₂
  | ax h _ _ _ =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at h₁ h₂; exact h.fndef_unique h₁ h₂

/-! ## Closedness of signature entries -/

theorem WfSig.tycon_closed {S : Sig} (hS : WfSig S) {D : Name} {params : Tele} {Ks : List Name}
    (h : .tycon D params Ks ∈ S) (σ : Nat → Tm) :
    params.subst σ = params ∧ (tyconKind params).subst σ = tyconKind params := by
  have hc : params.subst σ = params :=
    Tele.subst_closed (k := 0) (fun _ hi => ((hS.entry h).2.closed hi).elim) σ
  refine ⟨hc, ?_⟩
  simp only [tyconKind, Tele.discharge_subst, hc]; rfl

theorem WfSig.con_closed {S : Sig} (hS : WfSig S) {p : Phase} {K D : Name} {params fields : Tele}
    (h : .con p K D params fields ∈ S) (σ : Nat → Tm) :
    (params.append fields).subst σ = params.append fields ∧
    (conType D params fields).subst σ = conType D params fields := by
  obtain ⟨-, -, -, hty⟩ := hS.entry h
  have hc : (params.append fields).subst σ = params.append fields :=
    Tele.subst_closed (k := 0) (fun _ hi => (hty.wfCtx.closed hi).elim) σ
  refine ⟨hc, ?_⟩
  simp only [conType, Tele.discharge_subst, hc]
  rw [Tm.subst_closed (fun i hi => hty.occ_lt hi)]

theorem WfSig.fn_closed {S : Sig} (hS : WfSig S) {p : Phase} {F : Name} {Δ : Tele} {κ : Tm}
    (h : .fn p F Δ κ ∈ S) (σ : Nat → Tm) :
    Δ.subst σ = Δ ∧ κ.subst (upSubN Δ.length σ) = κ := by
  obtain ⟨-, hty⟩ := hS.entry h
  exact ⟨Tele.subst_closed (k := 0) (fun _ hi => (hty.wfCtx.closed hi).elim) σ,
    Tm.subst_closed (fun i hi => hty.occ_lt hi) σ⟩

theorem WfSig.fndef_closed {S : Sig} (hS : WfSig S) {p : Phase} {F : Name} {Δ : Tele} {κ t : Tm}
    (h : .fndef p F Δ κ t ∈ S) (σ : Nat → Tm) : t.subst (upSubN Δ.length σ) = t := by
  obtain ⟨-, hty⟩ := hS.entry h
  exact Tm.subst_closed (fun i hi => hty.occ_lt hi) σ

theorem WfSig.ax_closed {S : Sig} (hS : WfSig S) {C : Name} {φ : Tm}
    (h : .ax C φ ∈ S) (σ : Nat → Tm) : φ.subst σ = φ := by
  obtain ⟨-, hty⟩ := hS.entry h
  exact Tm.subst_closed (k := 0) (fun i hi => hty.occ_lt hi) σ

end DependentCore.Evidence
