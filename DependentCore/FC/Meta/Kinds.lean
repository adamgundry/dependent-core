import DependentCore.FC.Meta.Weakening

/-!
# GHC Core: basic kinding facts

Kinding of the built-in kinds, and inversion of kinding for the built-in type
constructors and quantifiers.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

theorem TyK.closed (hS : WfSig S) {t κ : Tm} (h : TyK S [] t κ) (ht : t.Closed) (hκ : κ.Closed)
    (Γ : Ctx) : TyK S Γ t κ := by
  have := h.weaken hS Γ
  simpa [ht.shift_closed, hκ.shift_closed] using this

theorem TyK.levity (hS : WfSig S) (Γ : Ctx) : TyK S Γ Tm.levity Tm.star :=
  hS.levity_kind.closed hS (fun _ => rfl) (fun _ => rfl) Γ

theorem TyK.lifted (hS : WfSig S) (Γ : Ctx) : TyK S Γ Tm.lifted Tm.levity :=
  hS.lifted_kind.closed hS (fun _ => rfl) (fun _ => rfl) Γ

theorem TyK.unlifted (hS : WfSig S) (Γ : Ctx) : TyK S Γ Tm.unlifted Tm.levity :=
  hS.unlifted_kind.closed hS (fun _ => rfl) (fun _ => rfl) Γ

theorem TyK.typeOf {Γ : Ctx} {l : Tm} (h : TyK S Γ l Tm.levity) : TyK S Γ (Tm.typeOf l) Tm.star :=
  .tyConApp trivial (.inl fun h => h) (.cons h .nil) (.arrow .nil)

theorem TyK.star (hS : WfSig S) (Γ : Ctx) : TyK S Γ Tm.star Tm.star := (TyK.lifted hS Γ).typeOf

theorem TyK.hash (hS : WfSig S) (Γ : Ctx) : TyK S Γ Tm.hash Tm.star := (TyK.unlifted hS Γ).typeOf

/-! ## Inversion -/

theorem TyK.inv_tyConApp {Γ : Ctx} {T : TyCon} {ts : Tms} {κ : Tm}
    (h : TyK S Γ (.tyConApp T ts) κ) :
    ∃ κs, S.ValidTyCon T ∧ (¬ S.isUnLiftedTyCon T ∨ ts.length = S.tyConArity T) ∧
      TysK S Γ ts κs ∧ AppK ts κs (S.tyConKind T) κ := by
  cases h with
  | tyConApp h₁ h₂ h₃ h₄ => exact ⟨_, h₁, h₂, h₃, h₄⟩

theorem TyK.inv_typeOf {Γ : Ctx} {l κ : Tm} (h : TyK S Γ (Tm.typeOf l) κ) :
    κ = Tm.star ∧ TyK S Γ l Tm.levity := by
  obtain ⟨κs, -, -, hts, hk⟩ := h.inv_tyConApp
  cases hts with
  | cons hl hts =>
    cases hts
    cases hk with
    | arrow hk => cases hk; exact ⟨rfl, hl⟩

theorem TyK.inv_arrow {Γ : Ctx} {l₁ l₂ a b κ : Tm} (h : TyK S Γ (Tm.arrow l₁ l₂ a b) κ) :
    κ = Tm.star ∧ TyK S Γ l₁ Tm.levity ∧ TyK S Γ l₂ Tm.levity ∧
      TyK S Γ a (Tm.typeOf l₁) ∧ TyK S Γ b (Tm.typeOf l₂) := by
  obtain ⟨κs, -, -, hts, hk⟩ := h.inv_tyConApp
  cases hts with
  | cons h₁ hts =>
  cases hts with
  | cons h₂ hts =>
  cases hts with
  | cons h₃ hts =>
  cases hts with
  | cons h₄ hts =>
  cases hts
  cases hk with
  | forAll hk =>
  cases hk with
  | forAll hk =>
  cases hk with
  | arrow hk =>
  cases hk with
  | arrow hk =>
  cases hk
  refine ⟨rfl, h₁, h₂, ?_, h₄⟩
  have h₃' : TyK S Γ a (Tm.typeOf ((l₁.shift 1).subst1 l₂)) := h₃
  rwa [Tm.subst1_shift] at h₃'

theorem TyK.inv_eqTy {Γ : Ctx} {κ₁ κ₂ t₁ t₂ κ : Tm} (h : TyK S Γ (Tm.eqTy κ₁ κ₂ t₁ t₂) κ) :
    κ = Tm.coKind ∧ TyK S Γ κ₁ Tm.star ∧ TyK S Γ κ₂ Tm.star ∧ TyK S Γ t₁ κ₁ ∧ TyK S Γ t₂ κ₂ := by
  obtain ⟨κs, -, -, hts, hk⟩ := h.inv_tyConApp
  cases hts with
  | cons h₁ hts =>
  cases hts with
  | cons h₂ hts =>
  cases hts with
  | cons h₃ hts =>
  cases hts with
  | cons h₄ hts =>
  cases hts
  cases hk with
  | forAll hk =>
  cases hk with
  | forAll hk =>
  cases hk with
  | arrow hk =>
  cases hk with
  | arrow hk =>
  cases hk
  refine ⟨rfl, h₁, h₂, ?_, h₄⟩
  have h₃' : TyK S Γ t₁ ((κ₁.shift 1).subst1 κ₂) := h₃
  rwa [Tm.subst1_shift] at h₃'

theorem TyK.inv_eqRepTy {Γ : Ctx} {κ₁ κ₂ t₁ t₂ κ : Tm} (h : TyK S Γ (Tm.eqRepTy κ₁ κ₂ t₁ t₂) κ) :
    κ = Tm.coKind ∧ TyK S Γ κ₁ Tm.star ∧ TyK S Γ κ₂ Tm.star ∧ TyK S Γ t₁ κ₁ ∧ TyK S Γ t₂ κ₂ := by
  obtain ⟨κs, -, -, hts, hk⟩ := h.inv_tyConApp
  cases hts with
  | cons h₁ hts =>
  cases hts with
  | cons h₂ hts =>
  cases hts with
  | cons h₃ hts =>
  cases hts with
  | cons h₄ hts =>
  cases hts
  cases hk with
  | forAll hk =>
  cases hk with
  | forAll hk =>
  cases hk with
  | arrow hk =>
  cases hk with
  | arrow hk =>
  cases hk
  refine ⟨rfl, h₁, h₂, ?_, h₄⟩
  have h₃' : TyK S Γ t₁ ((κ₁.shift 1).subst1 κ₂) := h₃
  rwa [Tm.subst1_shift] at h₃'

theorem TyK.inv_coParts {Γ : Ctx} {φ κ t₁ κ₁ κ₂ t₂ : Tm} {R : Role} (h : TyK S Γ φ κ)
    (hφ : φ.coParts? = some (t₁, κ₁, R, κ₂, t₂)) :
    κ = Tm.coKind ∧ TyK S Γ κ₁ Tm.star ∧ TyK S Γ κ₂ Tm.star ∧ TyK S Γ t₁ κ₁ ∧ TyK S Γ t₂ κ₂ := by
  unfold Tm.coParts? at hφ
  split at hφ
  · simp only [Option.some.injEq, Prod.mk.injEq] at hφ
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hφ
    exact h.inv_eqTy
  · simp only [Option.some.injEq, Prod.mk.injEq] at hφ
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hφ
    exact h.inv_eqRepTy
  · exact absurd hφ (by simp)

theorem TyK.inv_forAllTy {Γ : Ctx} {κ t K : Tm} (h : TyK S Γ (.forAllTy .ty κ t) K) :
    ∃ r, K = Tm.typeOf r ∧ TyK S Γ κ Tm.star ∧ TyK S (.ty κ :: Γ) t (Tm.typeOf (r.shift 1)) ∧
      TyK S Γ r Tm.levity := by
  cases h with
  | forAllTy h₁ h₂ h₃ => exact ⟨_, rfl, h₁, h₂, h₃⟩

theorem TyK.inv_forAllTyCo {Γ : Ctx} {φ t K : Tm} (h : TyK S Γ (.forAllTy .co φ t) K) :
    ∃ r κ₁ κ₂ s₁ s₂, K = Tm.typeOf r ∧ φ = Tm.eqTy κ₁ κ₂ s₁ s₂ ∧ TyK S Γ φ Tm.coKind ∧
      TyK S (.co φ false :: Γ) t (Tm.typeOf (r.shift 1)) ∧ TyK S Γ r Tm.levity := by
  cases h with
  | forAllTyCo hφ h₁ h₂ h₃ => exact ⟨_, _, _, _, _, rfl, hφ, h₁, h₂, h₃⟩

theorem TyK.not_forAllTy_id {Γ : Ctx} {κ t K : Tm} (h : TyK S Γ (.forAllTy .id κ t) K) : False := by
  cases h

/-! ## Construction -/

theorem TyK.arrow {Γ : Ctx} {l₁ l₂ a b : Tm} (h₁ : TyK S Γ l₁ Tm.levity) (h₂ : TyK S Γ l₂ Tm.levity)
    (ha : TyK S Γ a (Tm.typeOf l₁)) (hb : TyK S Γ b (Tm.typeOf l₂)) :
    TyK S Γ (Tm.arrow l₁ l₂ a b) Tm.star := by
  refine .tyConApp trivial (.inl fun h => h) (.cons h₁ (.cons h₂ (.cons ?_ (.cons hb .nil))))
    (.forAll (.forAll (.arrow (.arrow .nil))))
  show TyK S Γ a (Tm.typeOf ((l₁.shift 1).subst1 l₂))
  rwa [Tm.subst1_shift]

theorem TyK.eqTy {Γ : Ctx} {κ₁ κ₂ t₁ t₂ : Tm} (h₁ : TyK S Γ κ₁ Tm.star) (h₂ : TyK S Γ κ₂ Tm.star)
    (ht₁ : TyK S Γ t₁ κ₁) (ht₂ : TyK S Γ t₂ κ₂) : TyK S Γ (Tm.eqTy κ₁ κ₂ t₁ t₂) Tm.coKind := by
  refine .tyConApp trivial (.inr rfl) (.cons h₁ (.cons h₂ (.cons ?_ (.cons ht₂ .nil))))
    (.forAll (.forAll (.arrow (.arrow .nil))))
  show TyK S Γ t₁ ((κ₁.shift 1).subst1 κ₂)
  rwa [Tm.subst1_shift]

theorem TyK.eqRepTy {Γ : Ctx} {κ₁ κ₂ t₁ t₂ : Tm} (h₁ : TyK S Γ κ₁ Tm.star) (h₂ : TyK S Γ κ₂ Tm.star)
    (ht₁ : TyK S Γ t₁ κ₁) (ht₂ : TyK S Γ t₂ κ₂) : TyK S Γ (Tm.eqRepTy κ₁ κ₂ t₁ t₂) Tm.coKind := by
  refine .tyConApp trivial (.inr rfl) (.cons h₁ (.cons h₂ (.cons ?_ (.cons ht₂ .nil))))
    (.forAll (.forAll (.arrow (.arrow .nil))))
  show TyK S Γ t₁ ((κ₁.shift 1).subst1 κ₂)
  rwa [Tm.subst1_shift]

theorem TyK.coType {Γ : Ctx} {κ₁ κ₂ t₁ t₂ : Tm} {R : Role} (hR : R ≠ .ph)
    (h₁ : TyK S Γ κ₁ Tm.star) (h₂ : TyK S Γ κ₂ Tm.star) (ht₁ : TyK S Γ t₁ κ₁)
    (ht₂ : TyK S Γ t₂ κ₂) : TyK S Γ (Tm.coType t₁ κ₁ R κ₂ t₂) Tm.coKind := by
  cases R with
  | nom => exact TyK.eqTy h₁ h₂ ht₁ ht₂
  | rep => exact TyK.eqRepTy h₁ h₂ ht₁ ht₂
  | ph => exact absurd rfl hR

end DependentCore.FC
