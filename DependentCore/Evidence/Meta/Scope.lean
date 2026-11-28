import DependentCore.Evidence.Meta.Occ

/-!
# Scoping

The free variables of a well-typed expression are bound in its context, and if
the expression is typed at a static phase (`∀`, `Π` or `prf`) then none of them
is a runtime (`dyn`) variable.  The latter is the phase distinction: runtime
variables cannot occur in types or proofs.  (This fails for the rules exactly
as stated in the thesis, because of the runtime pairs in telescoped coercions.)
-/

namespace DependentCore.Evidence

/-- All variables satisfying `P` are bound in `Γ`, and are not runtime variables
if `st` holds. -/
def VarsOK (Γ : Tele) (st : Prop) (P : Nat → Prop) : Prop :=
  ∀ i, P i → ∃ p κ, Lookup Γ i p κ ∧ (st → p ≠ .dyn)

/-- Each entry of the context only mentions earlier non-runtime variables. -/
def CtxOK : Tele → Prop
  | .nil => True
  | .snoc Γ _ κ => CtxOK Γ ∧ VarsOK Γ True κ.Occ

/-- No binding of the telescope is at phase `dyn`. -/
def Tele.Static : Tele → Prop
  | .nil => True
  | .snoc Δ p _ => Δ.Static ∧ p ≠ .dyn

theorem Tele.static_rel (q : Phase) (hq : q ≠ .dyn) : ∀ Δ : Tele, (Δ.rel q).Static
  | .nil => trivial
  | .snoc Δ p _ => ⟨Tele.static_rel q hq Δ, by cases p <;> cases q <;> simp_all [Phase.rel]⟩

namespace VarsOK

theorem mono {Γ : Tele} {st st' : Prop} {P : Nat → Prop} (h : VarsOK Γ st' P) (hs : st → st') :
    VarsOK Γ st P :=
  fun i hi => let ⟨p, κ, hl, hp⟩ := h i hi; ⟨p, κ, hl, fun s => hp (hs s)⟩

theorem or {Γ : Tele} {st : Prop} {P Q : Nat → Prop} (h₁ : VarsOK Γ st P) (h₂ : VarsOK Γ st Q) :
    VarsOK Γ st (fun i => P i ∨ Q i) :=
  fun i hi => hi.elim (h₁ i) (h₂ i)

theorem false {Γ : Tele} {st : Prop} : VarsOK Γ st (fun _ => False) := fun _ h => h.elim

theorem under {Γ Δ : Tele} {st : Prop} {P : Nat → Prop} (h : VarsOK (Γ.append Δ) st P) :
    VarsOK Γ st (fun i => P (i + Δ.length)) := fun i hi => by
  obtain ⟨p, κ, hl, hp⟩ := h _ hi
  obtain ⟨κ₀, hl₀, -⟩ := Lookup.append_inv Δ hl (by omega)
  exact ⟨p, κ₀, by simpa using hl₀, hp⟩

theorem under1 {Γ : Tele} {p : Phase} {κ : Tm} {st : Prop} {P : Nat → Prop}
    (h : VarsOK (.snoc Γ p κ) st P) : VarsOK Γ st (fun i => P (i + 1)) :=
  under (Δ := .snoc .nil p κ) h

end VarsOK

theorem CtxOK.append {Γ : Tele} : ∀ {Δ : Tele}, CtxOK (Γ.append Δ) → CtxOK Γ ∧ VarsOK Γ True Δ.Occ
  | .nil, h => ⟨h, VarsOK.false⟩
  | .snoc Δ _ _, h => by
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨hΓ, hΔ⟩ := CtxOK.append h₁
    exact ⟨hΓ, VarsOK.or hΔ (VarsOK.under h₂)⟩

theorem Alts.occ_iff (i : Nat) : ∀ as : Alts, as.Occ i ↔ ∃ a ∈ as.toList, a.Occ i
  | .nil => by simp [Alts.Occ, Alts.toList]
  | .cons a as => by simp [Alts.Occ, Alts.toList, Alts.occ_iff i as]

theorem Vec.occ_iff (i : Nat) : ∀ v : Vec, v.Occ i ↔ ∃ t ∈ v.toList, t.Occ i
  | .nil => by simp [Vec.Occ, Vec.toList]
  | .snoc v t => by simp [Vec.Occ, Vec.toList, Vec.occ_iff i v, or_comm]

theorem VarsOK.alts {Γ : Tele} {st : Prop} {as : Alts} (h : ∀ a ∈ as.toList, VarsOK Γ st a.Occ) :
    VarsOK Γ st as.Occ := fun i hi => by
  obtain ⟨a, ha, hi⟩ := (Alts.occ_iff i as).1 hi
  exact h a ha i hi

theorem VarsOK.caseAlts {Γ : Tele} {st : Prop} {d : CaseKind} {s : Tm} {as : Alts}
    (h : VarsOK Γ st (Tm.case d s as).Occ) : VarsOK Γ st as.Occ :=
  fun i hi => h i (Or.inr hi)

theorem PhaseIn.ne_dyn {p q : Phase} (h : PhaseIn p q) (hq : q ≠ .dyn) : p ≠ .dyn := by
  cases h <;> simp_all

theorem Phase.rel_ne_dyn (p q : Phase) (hq : q ≠ .dyn) : p.rel q ≠ .dyn := by
  cases p <;> cases q <;> simp_all [Phase.rel]

theorem Phase.coe_ne_dyn : ∀ q : Phase, q.coe ≠ .dyn := by decide

theorem Phase.IsPrf.ne_dyn {q : Phase} (hq : q.IsPrf) : q ≠ .dyn := by
  cases q <;> simp_all [Phase.IsPrf]

mutual

theorem WfCtx.scope {S : Sig} {Γ : Tele} : WfCtx S Γ → CtxOK Γ
  | .empty _ => trivial
  | .ty h _ => ⟨h.scope.1, h.scope.2.mono fun _ => by decide⟩
  | .prf h _ => ⟨h.scope.1, h.scope.2.mono fun _ => by decide⟩
  | .irr h _ => ⟨h.scope.1, h.scope.2.mono fun _ => by decide⟩

theorem HasType.scope {S : Sig} {Γ : Tele} {q : Phase} {t κ : Tm} :
    HasType S Γ q t κ → CtxOK Γ ∧ VarsOK Γ (q ≠ .dyn) t.Occ
  | .var hΓ hl hp => ⟨hΓ.scope, fun i hi => ⟨_, _, hi ▸ hl, hp.ne_dyn⟩⟩
  | .tycon hΓ _ => ⟨hΓ.scope, VarsOK.false⟩
  | .con hΓ _ _ => ⟨hΓ.scope, VarsOK.false⟩
  | .fn _ hv _ => ⟨hv.scope.1, hv.scope.2.mono fun hq => Tele.static_rel _ hq _⟩
  | .app h₁ h₂ => ⟨h₁.scope.1, VarsOK.or h₁.scope.2
      (h₂.scope.2.mono fun hq => Phase.rel_ne_dyn _ _ hq)⟩
  | .quant h₁ h₂ => ⟨h₁.scope.1, VarsOK.or h₁.scope.2 h₂.scope.2.under1⟩
  | .cast h₁ h₂ _ => ⟨h₁.scope.1, VarsOK.or h₁.scope.2 (h₂.scope.2.mono fun _ => Phase.coe_ne_dyn _)⟩
  | .star hΓ => ⟨hΓ.scope, VarsOK.false⟩
  | .eq hΓ => ⟨hΓ.scope, VarsOK.false⟩
  | .lam _ h => ⟨h.scope.1.1, VarsOK.or (h.scope.1.2.mono fun _ => trivial) h.scope.2.under1⟩
  | .case h _ _ _ _ hs => ⟨h.scope.1, VarsOK.or h.scope.2
      (VarsOK.alts fun a ha => (hs a ha).scope.2)⟩
  | .dcase h _ _ _ _ hs => ⟨h.scope.1, VarsOK.or (h.scope.2.mono fun hq => Phase.rel_ne_dyn _ _ hq)
      (VarsOK.alts fun a ha => (hs a ha).scope.2)⟩
  | .resp hq hω hτ => ⟨(hω.scope hq.ne_dyn).1, VarsOK.or ((hω.scope hq.ne_dyn).2.mono fun _ => trivial)
      (VarsOK.or ((CtxOK.append hτ.scope.1).2.mono fun _ => trivial)
        (hτ.scope.2.mono fun _ => by decide).under)⟩
  | .left _ h _ _ _ _ => ⟨h.scope.1, h.scope.2⟩
  | .right _ h _ _ _ _ => ⟨h.scope.1, h.scope.2⟩
  | .dom _ h => ⟨h.scope.1, h.scope.2⟩
  | .cod _ h => ⟨h.scope.1, h.scope.2⟩
  | .ax _ hΓ _ => ⟨hΓ.scope, VarsOK.false⟩
  | .app_ty _ _ h₁ h₂ => ⟨h₁.scope.1, VarsOK.or h₁.scope.2 h₂.scope.2⟩
  | .app_prf _ h₁ h₂ h₃ => ⟨h₁.scope.1, VarsOK.or h₁.scope.2
      (VarsOK.or (h₂.scope.2.mono fun _ => by decide) (h₃.scope.2.mono fun _ => by decide))⟩
  | .quant_ty _ _ _ _ h₁ h₂ => ⟨h₁.scope.1, VarsOK.or h₁.scope.2 h₂.scope.2⟩
  | .quant_prf _ _ _ h₁ h₂ => ⟨h₁.scope.1, VarsOK.or h₁.scope.2 h₂.scope.2⟩
  | .dcase_cong hq h hc h₁ h₂ => ⟨h.scope.1, VarsOK.or h.scope.2
      (VarsOK.or (h₁.scope.2.mono fun _ => by decide).caseAlts
        (VarsOK.or (h₂.scope.2.mono fun _ => by decide).caseAlts
          ((show VarsOK _ True _ from fun i hi => hc.scope hq.ne_dyn i ((Vec.occ_iff i _).1 hi)).mono
            fun _ => trivial)))⟩
  | .cast_prf _ h₁ h₂ _ => ⟨h₁.scope.1, VarsOK.or h₁.scope.2 h₂.scope.2⟩
  | .inst_ty _ _ h₁ h₂ => ⟨h₁.scope.1, VarsOK.or h₁.scope.2 h₂.scope.2⟩
  | .inst_prf _ _ h₁ h₂ h₃ => ⟨h₁.scope.1, VarsOK.or h₁.scope.2
      (VarsOK.or (h₂.scope.2.mono fun _ => by decide) (h₃.scope.2.mono fun _ => by decide))⟩
  | .coh _ h₁ h₂ => ⟨h₁.scope.1, VarsOK.or h₁.scope.2 h₂.scope.2⟩
  | .step _ h _ _ _ => ⟨h.scope.1, h.scope.2.mono fun _ => by decide⟩
  | .kind _ h => ⟨h.scope.1, h.scope.2⟩

theorem VecTy.scope {S : Sig} {Γ : Tele} {δ : Vec} {Δ : Tele} :
    VecTy S Γ δ Δ → CtxOK Γ ∧ VarsOK Γ Δ.Static δ.Occ
  | .nil hΓ => ⟨hΓ.scope, VarsOK.false⟩
  | .snoc hv ht => ⟨hv.scope.1, VarsOK.or (hv.scope.2.mono fun h => h.1)
      (ht.scope.2.mono fun h => h.2)⟩

theorem TelcoTy.scope {S : Sig} {Γ : Tele} {q : Phase} {ω : Telco} {Δ : Tele} :
    TelcoTy S Γ q ω Δ → q ≠ .dyn → CtxOK Γ ∧ VarsOK Γ True ω.Occ
  | .nil hΓ, _ => ⟨hΓ.scope, VarsOK.false⟩
  | .ty hω _ hγ hτ hυ, hq => ⟨(hω.scope hq).1, VarsOK.or (hω.scope hq).2
      (VarsOK.or (hτ.scope.2.mono fun _ => by decide)
        (VarsOK.or (hυ.scope.2.mono fun _ => by decide) (hγ.scope.2.mono fun _ => hq)))⟩
  | .prf hω _ h₁ h₂, hq => ⟨(hω.scope hq).1, VarsOK.or (hω.scope hq).2
      (VarsOK.or (h₁.scope.2.mono fun _ => by decide) (h₂.scope.2.mono fun _ => by decide))⟩
  | .dyn hω, hq => ⟨(hω.scope hq).1, (hω.scope hq).2⟩

theorem AltTy.scope {S : Sig} {Γ : Tele} {q : Phase} {a : Alt} {υ τ : Tm} :
    AltTy S Γ q a υ τ → CtxOK Γ ∧ VarsOK Γ (q ≠ .dyn) a.Occ
  | .alt _ _ hb _ _ => ⟨(CtxOK.append hb.scope.1).1,
      VarsOK.or ((CtxOK.append hb.scope.1).2.mono fun _ => trivial) hb.scope.2.under⟩

theorem DAltTy.scope {S : Sig} {Γ : Tele} {q : Phase} {a : Alt} {s υ τ : Tm} :
    DAltTy S Γ q a s υ τ → CtxOK Γ ∧ VarsOK Γ (q ≠ .dyn) a.Occ
  | .dalt _ _ hb _ _ => ⟨(CtxOK.append hb.scope.1).1,
      VarsOK.or ((CtxOK.append hb.scope.1).2.mono fun _ => trivial) hb.scope.2.under⟩

theorem CongAlts.scope {S : Sig} {Γ : Tele} {q : Phase} {ηs : List Tm} {as as' : List Alt} :
    CongAlts S Γ q ηs as as' → q ≠ .dyn → VarsOK Γ True (fun i => ∃ η ∈ ηs, η.Occ i)
  | .nil, _ => fun _ ⟨_, h, _⟩ => nomatch h
  | .cons _ _ _ hη hc, hq => fun i ⟨η, hm, hi⟩ => by
    cases hm with
    | head => exact (hη.scope.2.mono fun _ => hq) i hi
    | tail _ hm => exact hc.scope hq i ⟨η, hm, hi⟩

end

/-! ## Consequences -/

theorem HasType.occ_lt {S : Sig} {Γ : Tele} {q : Phase} {t κ : Tm} (h : HasType S Γ q t κ)
    {i : Nat} (hi : t.Occ i) : i < Γ.length :=
  let ⟨_, _, hl, _⟩ := h.scope.2 i hi; hl.lt

theorem HasType.occ_static {S : Sig} {Γ : Tele} {q : Phase} {t κ : Tm} (h : HasType S Γ q t κ)
    (hq : q ≠ .dyn) {i : Nat} {p : Phase} {κ' : Tm} (hl : Lookup Γ i p κ') (hi : t.Occ i) :
    p ≠ .dyn :=
  let ⟨_, _, hl', hp⟩ := h.scope.2 i hi; (Lookup.unique hl hl').1 ▸ hp hq

theorem VecTy.occ_lt {S : Sig} {Γ : Tele} {δ : Vec} {Δ : Tele} (h : VecTy S Γ δ Δ)
    {i : Nat} (hi : δ.Occ i) : i < Γ.length :=
  let ⟨_, _, hl, _⟩ := h.scope.2 i hi; hl.lt

/-- The entries of a context valid on its own are closed. -/
theorem WfCtx.closed {S : Sig} {Δ : Tele} (h : WfCtx S Δ) {i : Nat} : ¬ Δ.Occ i := fun hi => by
  have := (CtxOK.append (Γ := .nil) (by simpa using h.scope)).2 i hi
  obtain ⟨_, _, hl, _⟩ := this
  exact nomatch hl

end DependentCore.Evidence
