import DependentCore.FC.Meta.CasePush

/-!
# GHC Core: instantiation lemmas for subject reduction

Single substitutions for each sort of variable, the typing of expressions with
no labels available, and the shapes of the types of function values.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

/-! ## Substitutions -/

theorem SubstOk.sub1 {Γ : Ctx} {e₀ : Entry} {x : Tm}
    (hx : ∀ Θ : Ctx, EntryOk S (Θ ++ Γ) (x.shift Θ.length) (e₀.shift Θ.length)) :
    SubstOk S Γ (sub1 x) (e₀ :: Γ) := by
  intro i e he Θ
  cases i with
  | zero =>
    cases he
    rw [Entry.shift1_subst_sub1]; exact hx Θ
  | succ i =>
    rw [Ctx.varEntry_cons_succ] at he
    obtain ⟨e₁, he₁, rfl⟩ := Option.map_eq_some_iff.1 he
    rw [Entry.shift1_subst_sub1]
    apply EntryOk.var
    show (Θ ++ Γ).varEntry (i + Θ.length) = _
    rw [Ctx.varEntry_append_ge, he₁]; rfl

theorem HasType.subst0 (hS : WfSig S) {Γ Γ₀ : Ctx} {σ : Nat → Tm} {e t : Tm}
    (h : HasType S Γ₀ e t) (hσ : SubstOk S Γ σ Γ₀) : HasType S Γ (e.subst σ) (t.subst σ) := by
  simpa [Ctx.substN, upSubN] using h.substGen hS [] rfl hσ

theorem SpineTy.subst0 (hS : WfSig S) {Γ Γ₀ : Ctx} {σ : Nat → Tm} {s t : Tm} {es : Tms}
    (h : SpineTy S Γ₀ s es t) (hσ : SubstOk S Γ σ Γ₀) :
    SpineTy S Γ (s.subst σ) (es.subst σ) (t.subst σ) := by
  simpa [Ctx.substN, upSubN] using h.substGen hS [] rfl hσ

theorem TyK.subst0 (hS : WfSig S) {Γ Γ₀ : Ctx} {σ : Nat → Tm} {t κ : Tm}
    (h : TyK S Γ₀ t κ) (hσ : SubstOk S Γ σ Γ₀) : TyK S Γ (t.subst σ) (κ.subst σ) := by
  simpa [Ctx.substN, upSubN] using h.substGen hS hσ.toTy [] rfl

theorem CoTy.subst0 (hS : WfSig S) {Γ Γ₀ : Ctx} {σ : Nat → Tm} {m : Mode} {γ t₁ κ₁ κ₂ t₂ : Tm}
    {R : Role} (h : CoTy S Γ₀ m γ t₁ κ₁ R κ₂ t₂) (hσ : SubstOk S Γ σ Γ₀) :
    CoTy S Γ m (γ.subst σ) (t₁.subst σ) (κ₁.subst σ) R (κ₂.subst σ) (t₂.subst σ) := by
  simpa [Ctx.substN, upSubN] using h.substGen hS hσ.toTy [] rfl

theorem EntryOk.ofId (hS : WfSig S) {Γ : Ctx} {x t : Tm} (h : HasType S (Ctx.reset Γ) x t)
    (Θ : Ctx) : EntryOk S (Θ ++ Γ) (x.shift Θ.length) ((Entry.id t).shift Θ.length) :=
  fun Γ' hΓ' => h.weakenReset hS Θ Γ' hΓ'

theorem EntryOk.ofTy (hS : WfSig S) {Γ : Ctx} {x κ : Tm} (h : TyK S Γ x κ) (Θ : Ctx) :
    EntryOk S (Θ ++ Γ) (x.shift Θ.length) ((Entry.ty κ).shift Θ.length) :=
  h.weaken hS Θ

theorem EntryOk.ofCo (hS : WfSig S) {Γ : Ctx} {x φ t₁ κ₁ κ₂ t₂ : Tm} {R : Role} {av : Bool}
    (hφ : φ.coParts? = some (t₁, κ₁, R, κ₂, t₂)) (h : CoTy S Γ (Mode.ofAv av) x t₁ κ₁ R κ₂ t₂)
    (Θ : Ctx) : EntryOk S (Θ ++ Γ) (x.shift Θ.length) ((Entry.co φ av).shift Θ.length) := by
  intro a b R' c d h'
  have := Tm.coParts?_ren (· + Θ.length) hφ

  rw [this] at h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h'
  exact h.weaken hS Θ

theorem EntryOk.ofLabelFalse {Γ : Ctx} {x σ : Tm} {I n : Nat} :
    EntryOk S Γ x ((Entry.label I σ false).shift n) := by
  intro h; simp [Entry.shift_def] at h

theorem HasType.subst1_id (hS : WfSig S) {Γ : Ctx} {s e t x : Tm}
    (h : HasType S (.id s :: Γ) e t) (hx : HasType S (Ctx.reset Γ) x s) :
    HasType S Γ (e.subst1 x) (t.subst1 x) := by
  rw [Tm.subst1_eq, Tm.subst1_eq]
  exact h.subst0 hS (SubstOk.sub1 (EntryOk.ofId hS hx))

theorem HasType.subst1_ty (hS : WfSig S) {Γ : Ctx} {κ e t x : Tm}
    (h : HasType S (.ty κ :: Γ) e t) (hx : TyK S Γ x κ) :
    HasType S Γ (e.subst1 x) (t.subst1 x) := by
  rw [Tm.subst1_eq, Tm.subst1_eq]
  exact h.subst0 hS (SubstOk.sub1 (EntryOk.ofTy hS hx))

theorem HasType.subst1_co (hS : WfSig S) {Γ : Ctx} {φ e t x t₁ κ₁ κ₂ t₂ : Tm} {R : Role}
    {av : Bool} (h : HasType S (.co φ av :: Γ) e t) (hφ : φ.coParts? = some (t₁, κ₁, R, κ₂, t₂))
    (hx : CoTy S Γ (Mode.ofAv av) x t₁ κ₁ R κ₂ t₂) :
    HasType S Γ (e.subst1 x) (t.subst1 x) := by
  rw [Tm.subst1_eq, Tm.subst1_eq]
  exact h.subst0 hS (SubstOk.sub1 (EntryOk.ofCo hS hφ hx))

theorem HasType.subst1_label (hS : WfSig S) {Γ : Ctx} {I : Nat} {σ e t x : Tm}
    (h : HasType S (.label I σ false :: Γ) e t) : HasType S Γ (e.subst1 x) (t.subst1 x) := by
  rw [Tm.subst1_eq, Tm.subst1_eq]
  exact h.subst0 hS (SubstOk.sub1 fun _ => EntryOk.ofLabelFalse)

/-! ## Expressions typed with no labels available -/

theorem Tms.apps_app : ∀ (args : Tms) (f : Tm), args ≠ .nil → ∃ g a, args.apps f = .app g a
  | .nil, _, h => absurd rfl h
  | .cons e .nil, f, _ => ⟨f, e, rfl⟩
  | .cons e (.cons e' es), f, _ => Tms.apps_app (.cons e' es) (.app f e) (by simp)

/-- The forms of expressions whose typing makes no use of labels. -/
def Tm.LabelFree (e : Tm) : Prop :=
  (∃ f a, e = .app f a) ∨ (∃ s κ b, e = .lam s κ b) ∨ (∃ l, e = .lit l) ∨ (∃ K, e = .con K) ∨
    ∃ e₀ γ, e = .cast e₀ γ

theorem HasType.reset_of_labelFree (hS : WfSig S) {Γ : Ctx} {e t : Tm} (h : HasType S Γ e t)
    (he : e.LabelFree) : HasType S (Ctx.reset Γ) e t := by
  have hs : Γ.SameTy (Ctx.reset Γ) := Ctx.sameTy_of_reset (by simp)
  rcases he with ⟨f, a, rfl⟩ | ⟨s, κ, b, rfl⟩ | ⟨l, rfl⟩ | ⟨K, rfl⟩ | ⟨e₀, γ, rfl⟩
  · cases h with
    | appTy h₁ h₂ => exact .appTy (by simpa using h₁) (h₂.sameTy hS hs)
    | appCo h₁ hφ h₂ => exact .appCo (by simpa using h₁) hφ (h₂.sameTy hS hs)
    | app h₁ h₂ => exact .app (by simpa using h₁) (by simpa using h₂)
  · cases h with
    | lamId h₁ hl h₂ h₃ => exact .lamId (h₁.sameTy hS hs) hl (h₂.sameTy hS hs) (by simpa using h₃)
    | lamTy h₁ h₂ h₃ h₄ =>
      exact .lamTy (TyK.sameTy hS h₁ hs) (by simpa using h₂) (h₃.sameTy hS (hs.cons _))
        (h₄.sameTy hS hs)
    | lamCo hφ h₁ h₂ h₃ h₄ =>
      exact .lamCo hφ (h₁.sameTy hS hs) (by simpa using h₂) (h₃.sameTy hS (hs.cons _))
        (h₄.sameTy hS hs)
  · cases h with
    | lit => exact .lit
  · cases h with
    | con h => exact .con h
  · cases h with
    | cast h₁ h₂ => exact .cast (by simpa using h₁) (h₂.sameTy hS hs)

theorem Value.labelFree {e : Tm} (hv : Value e) (h : ∃ t, HasType S Γ e t) : e.LabelFree := by
  cases hv with
  | lam => exact .inr (.inl ⟨_, _, _, rfl⟩)
  | lit => exact .inr (.inr (.inl ⟨_, rfl⟩))
  | coercion => obtain ⟨_, h⟩ := h; cases h
  | con K args =>
    by_cases ha : args = .nil
    · subst ha; exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
    · obtain ⟨g, a, he⟩ := Tms.apps_app args _ ha
      exact .inl ⟨g, a, he⟩
  | castLam => exact .inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))
  | castLit => exact .inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))
  | castCon => exact .inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))

theorem HasType.relabel_labelFree (hS : WfSig S) {Γ Γ' : Ctx} {e t : Tm} (h : HasType S Γ e t)
    (he : e.LabelFree) (hΓ : Ctx.reset Γ' = Ctx.reset Γ) : HasType S Γ' e t :=
  (h.reset_of_labelFree hS he).relabel hS hΓ

theorem HasType.relabel_value (hS : WfSig S) {Γ Γ' : Ctx} {e t : Tm} (h : HasType S Γ e t)
    (hv : Value e) (hΓ : Ctx.reset Γ' = Ctx.reset Γ) : HasType S Γ' e t :=
  h.relabel_labelFree hS (hv.labelFree ⟨_, h⟩) hΓ

end DependentCore.FC
