import DependentCore.Evidence.Meta.Basic

/-!
# Validity of contexts

Every judgment implies that its context (and every prefix of it) is valid, and
a valid context implies a valid signature.
-/

namespace DependentCore.Evidence

theorem Tele.snoc_inj {Γ Γ' : Tele} {p p' : Phase} {κ κ' : Tm}
    (h : Tele.snoc Γ p κ = Tele.snoc Γ' p' κ') : Γ = Γ' ∧ p = p' ∧ κ = κ' := by
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem Tele.append_eq_nil {Γ : Tele} : ∀ {Δ : Tele}, Γ.append Δ = .nil → Γ = .nil ∧ Δ = .nil
  | .nil, h => ⟨h, rfl⟩
  | .snoc _ _ _, h => by simp at h

/-- Every prefix of `Γ` is a valid context. -/
def Pre (S : Sig) (Γ : Tele) : Prop := ∀ Γ₀ Δ, Γ = Γ₀.append Δ → WfCtx S Γ₀

theorem Pre.snoc {S : Sig} {Γ : Tele} {p : Phase} {κ : Tm} (h : Pre S (.snoc Γ p κ)) : Pre S Γ :=
  fun Γ₀ Δ e => h Γ₀ (.snoc Δ p κ) (by rw [e]; rfl)

theorem Pre.append {S : Sig} {Γ Δ : Tele} (h : Pre S (Γ.append Δ)) : Pre S Γ :=
  fun Γ₀ Δ' e => h Γ₀ (Δ'.append Δ) (by rw [e, Tele.append_assoc])

theorem Pre.of_snoc {S : Sig} {Γ : Tele} {p : Phase} {κ : Tm}
    (hw : WfCtx S (.snoc Γ p κ)) (h : Pre S Γ) : Pre S (.snoc Γ p κ)
  | _, .nil, e => by simp only [Tele.append_nil] at e; exact e ▸ hw
  | Γ₀, .snoc Δ _ _, e => h Γ₀ Δ (Tele.snoc_inj e).1

theorem Pre.nil {S : Sig} (hw : WfCtx S .nil) : Pre S .nil := fun Γ₀ Δ e => by
  obtain ⟨rfl, rfl⟩ := Tele.append_eq_nil e.symm; exact hw

mutual

theorem WfCtx.pre {S : Sig} {Γ : Tele} : WfCtx S Γ → Pre S Γ
  | h@(.empty _) => Pre.nil h
  | h@(.ty h' _) => Pre.of_snoc h h'.pre
  | h@(.prf h' _) => Pre.of_snoc h h'.pre
  | h@(.irr h' _) => Pre.of_snoc h h'.pre

theorem HasType.pre {S : Sig} {Γ : Tele} {q : Phase} {t κ : Tm} : HasType S Γ q t κ → Pre S Γ
  | .var h _ _ => h.pre
  | .tycon h _ => h.pre
  | .con h _ _ => h.pre
  | .fn _ h _ => h.pre
  | .app h _ => h.pre
  | .quant h _ => h.pre
  | .cast h _ _ => h.pre
  | .star h => h.pre
  | .eq h => h.pre
  | .lam _ h => h.pre.snoc
  | .case h _ _ _ _ _ => h.pre
  | .dcase h _ _ _ _ _ => h.pre
  | .resp _ h _ => h.pre
  | .left _ h _ _ _ _ => h.pre
  | .right _ h _ _ _ _ => h.pre
  | .dom _ h => h.pre
  | .cod _ h => h.pre
  | .ax _ h _ => h.pre
  | .app_ty _ _ h _ => h.pre
  | .app_prf _ h _ _ => h.pre
  | .quant_ty _ _ _ _ h _ => h.pre
  | .quant_prf _ _ _ h _ => h.pre
  | .dcase_cong _ h _ _ _ => h.pre
  | .cast_prf _ h _ _ => h.pre
  | .inst_ty _ _ h _ => h.pre
  | .inst_prf _ _ h _ _ => h.pre
  | .coh _ h _ => h.pre
  | .step _ h _ _ _ => h.pre
  | .kind _ h => h.pre

theorem VecTy.pre {S : Sig} {Γ : Tele} {δ : Vec} {Δ : Tele} : VecTy S Γ δ Δ → Pre S Γ
  | .nil h => h.pre
  | .snoc h _ => h.pre

theorem TelcoTy.pre {S : Sig} {Γ : Tele} {q : Phase} {ω : Telco} {Δ : Tele} :
    TelcoTy S Γ q ω Δ → Pre S Γ
  | .nil h => h.pre
  | .ty h _ _ _ _ => h.pre
  | .prf h _ _ _ => h.pre
  | .dyn h => h.pre

end

theorem AltTy.pre {S : Sig} {Γ : Tele} {q : Phase} {a : Alt} {υ τ : Tm} :
    AltTy S Γ q a υ τ → Pre S Γ
  | .alt _ _ _ h _ => h.pre

theorem DAltTy.pre {S : Sig} {Γ : Tele} {q : Phase} {a : Alt} {s υ τ : Tm} :
    DAltTy S Γ q a s υ τ → Pre S Γ
  | .dalt _ _ _ h _ => h.pre

theorem HasType.wfCtx {S : Sig} {Γ : Tele} {q : Phase} {t κ : Tm} (h : HasType S Γ q t κ) :
    WfCtx S Γ := h.pre Γ .nil rfl

theorem VecTy.wfCtx {S : Sig} {Γ : Tele} {δ : Vec} {Δ : Tele} (h : VecTy S Γ δ Δ) :
    WfCtx S Γ := h.pre Γ .nil rfl

theorem TelcoTy.wfCtx {S : Sig} {Γ : Tele} {q : Phase} {ω : Telco} {Δ : Tele}
    (h : TelcoTy S Γ q ω Δ) :
    WfCtx S Γ := h.pre Γ .nil rfl

theorem WfCtx.prefix {S : Sig} {Γ Δ : Tele} (h : WfCtx S (Γ.append Δ)) : WfCtx S Γ :=
  h.pre Γ Δ rfl

theorem WfCtx.snoc_inv {S : Sig} {Γ : Tele} {p : Phase} {κ : Tm} (h : WfCtx S (.snoc Γ p κ)) :
    HasType S Γ .all κ .star ∧ (p.IsPrf → IsProp κ) := by
  cases h with
  | ty h hp => exact ⟨h, fun e => absurd e hp⟩
  | prf h hφ => exact ⟨h, fun _ => hφ⟩
  | irr h hφ => exact ⟨h, fun _ => hφ⟩

theorem WfCtx.wfSig {S : Sig} : ∀ {Γ : Tele}, WfCtx S Γ → WfSig S
  | .nil, h => by cases h; assumption
  | .snoc _ _ _, h => (WfCtx.snoc_inv h).1.wfCtx.wfSig

theorem HasType.wfSig {S : Sig} {Γ : Tele} {q : Phase} {t κ : Tm} (h : HasType S Γ q t κ) :
    WfSig S := h.wfCtx.wfSig

end DependentCore.Evidence
