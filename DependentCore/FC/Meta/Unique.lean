import DependentCore.FC.Meta.Match

/-!
# GHC Core: uniqueness of kinds and coercion types

Kinding and coercion typing are syntax-directed: a type has at most one kind,
and a coercion relates at most one pair of types, at one role.
-/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace DependentCore.FC

variable {S : Sig}

theorem AppK.unique {ts : Tms} {κs : List Tm} {K κ κ' : Tm} :
    AppK ts κs K κ → AppK ts κs K κ' → κ = κ'
  | .nil, h => by cases h; rfl
  | .arrow h₁, h => by cases h with | arrow h₂ => exact h₁.unique h₂
  | .forAll h₁, h => by cases h with | forAll h₂ => exact h₁.unique h₂

theorem AppK.unique_args {ts : Tms} {κs κs' : List Tm} {K κ κ' : Tm} (h₁ : AppK ts κs K κ)
    (h₂ : AppK ts κs' K κ') (he : κs = κs') : κ = κ' := by
  subst he; exact h₁.unique h₂

mutual

theorem TyK.unique {Γ : Ctx} {t κ κ' : Tm} : TyK S Γ t κ → TyK S Γ t κ' → κ = κ'
  | .var h₁, .var h₂ => by rw [h₁] at h₂; cases h₂; rfl
  | .appTy h₁ h₂ h₃, .appTy h₁' h₂' h₃' => by
    have e₁ := h₁.unique h₁'
    have e₂ := h₂.unique h₂'
    subst e₁ e₂
    exact h₃.unique h₃'
  | .tyConApp _ _ h₃ h₄, .tyConApp _ _ h₃' h₄' => h₄.unique_args h₄' (h₃.unique h₃')
  | .forAllTy _ h₂ _, .forAllTy _ h₂' _ => by
    have := h₂.unique h₂'
    simp only [Tm.typeOf, Tm.tyConApp.injEq, Tms.cons.injEq, true_and, and_true] at this ⊢
    exact (Tm.shift_eq_shift_iff).1 this
  | .forAllTyCo _ _ h₂ _, .forAllTyCo _ _ h₂' _ => by
    have := h₂.unique h₂'
    simp only [Tm.typeOf, Tm.tyConApp.injEq, Tms.cons.injEq, true_and, and_true] at this ⊢
    exact (Tm.shift_eq_shift_iff).1 this
  | .lit, .lit => rfl
  | .castTy _ h₂, .castTy _ h₂' => (h₂.unique h₂').2.2.2.2
  | .coTy h₁ _ _, .coTy h₁' _ _ => by
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := h₁.unique h₁'; rfl
  | .coTyRep h₁ _ _, .coTyRep h₁' _ _ => by
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := h₁.unique h₁'; rfl
  | .coTy h₁ _ _, .coTyRep h₁' _ _ => by
    obtain ⟨-, -, h, -, -⟩ := h₁.unique h₁'; cases h
  | .coTyRep h₁ _ _, .coTy h₁' _ _ => by
    obtain ⟨-, -, h, -, -⟩ := h₁.unique h₁'; cases h
termination_by structural h _ => h

theorem TysK.unique {Γ : Ctx} {ts : Tms} {κs κs' : List Tm} :
    TysK S Γ ts κs → TysK S Γ ts κs' → κs = κs'
  | .nil, .nil => rfl
  | .cons h hs, .cons h' hs' => by rw [h.unique h', hs.unique hs']
termination_by structural h _ => h

theorem CoTy.unique {Γ : Ctx} {m m' : Mode} {γ t₁ κ₁ κ₂ t₂ t₁' κ₁' κ₂' t₂' : Tm} {R R' : Role} :
    CoTy S Γ m γ t₁ κ₁ R κ₂ t₂ → CoTy S Γ m' γ t₁' κ₁' R' κ₂' t₂' →
      t₁ = t₁' ∧ κ₁ = κ₁' ∧ R = R' ∧ κ₂ = κ₂' ∧ t₂ = t₂'
  | .refl h, .refl h' => by rw [h.unique h']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .grefl h, .grefl h' => by rw [h.unique h']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .greflCo h₁ h₂, .greflCo h₁' h₂' => by
    rw [h₁.unique h₁', (h₂.unique h₂').2.2.2.2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .funCo h₁ h₂, .funCo h₁' h₂' => by
    obtain ⟨rfl, e₁, -, e₂, rfl⟩ := h₁.unique h₁'
    obtain ⟨rfl, e₃, -, e₄, rfl⟩ := h₂.unique h₂'
    simp only [Tm.typeOf, Tm.tyConApp.injEq, Tms.cons.injEq, true_and, and_true] at e₁ e₂ e₃ e₄
    subst e₁ e₂ e₃ e₄
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .tyConAppCo _ _ _ h₄ h₅ h₆, .tyConAppCo _ _ _ h₄' h₅' h₆' => by
    obtain ⟨rfl, e₁, -, e₂, rfl⟩ := h₄.unique h₄'
    exact ⟨rfl, h₅.unique_args h₅' e₁, rfl, h₆.unique_args h₆' e₂, rfl⟩
  | .appCo h₁ h₂ h₃ h₄, .appCo h₁' h₂' h₃' h₄' => by
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h₁.unique h₁'
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := h₂.unique h₂'
    exact ⟨rfl, h₃.unique h₃', rfl, h₄.unique h₄', rfl⟩
  | .forAllCoTy h₁ h₂ _ _, .forAllCoTy h₁' h₂' _ _ => by
    obtain ⟨rfl, -, -, -, rfl⟩ := h₁.unique h₁'
    obtain ⟨rfl, e₁, rfl, e₂, rfl⟩ := h₂.unique h₂'
    simp only [Tm.typeOf, Tm.tyConApp.injEq, Tms.cons.injEq, true_and, and_true,
      Tm.shift_eq_shift_iff] at e₁ e₂
    subst e₁ e₂
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .forAllCoCo _ _ h₁ h₂ _ _, .forAllCoCo _ _ h₁' h₂' _ _ => by
    obtain ⟨rfl, -, -, -, rfl⟩ := h₁.unique h₁'
    obtain ⟨rfl, e₁, rfl, e₂, rfl⟩ := h₂.unique h₂'
    simp only [Tm.typeOf, Tm.tyConApp.injEq, Tms.cons.injEq, true_and, and_true,
      Tm.shift_eq_shift_iff] at e₁ e₂
    subst e₁ e₂
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .covar h₁ _ h₃, .covar h₁' _ h₃' => by
    rw [h₁] at h₁'; cases h₁'
    rw [h₃] at h₃'; cases h₃'
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .univUnsafe _ h₁ _ _, .univUnsafe _ h₁' _ _ => by
    obtain ⟨rfl, -, -, -, rfl⟩ := h₁.unique h₁'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .univPhantom h₁ _ _, .univPhantom h₁' _ _ => by
    obtain ⟨rfl, -, -, -, rfl⟩ := h₁.unique h₁'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .univIrrel h₁ _ _, .univIrrel h₁' _ _ => by
    obtain ⟨rfl, -, -, -, rfl⟩ := h₁.unique h₁'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .sym h, .sym h' => by
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h.unique h'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .trans h₁ h₂, .trans h₁' h₂' => by
    obtain ⟨rfl, rfl, rfl, -, -⟩ := h₁.unique h₁'
    obtain ⟨-, -, -, rfl, rfl⟩ := h₂.unique h₂'
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .nthTyCon h₁ _ _ h₄ h₅ h₆ h₇ _, h' => by
    have ih₁ : ∀ {m'' t₁'' κ₁'' R'' κ₂'' t₂''}, CoTy S Γ m'' _ t₁'' κ₁'' R'' κ₂'' t₂'' → _ :=
      fun h => h₁.unique h
    have ih₆ : ∀ {κ}, TyK S Γ _ κ → _ := fun h => h₆.unique h
    have ih₇ : ∀ {κ}, TyK S Γ _ κ → _ := fun h => h₇.unique h
    cases h' with
    | nthTyCon h₁' _ _ h₄' h₅' h₆' h₇' _ =>
      obtain ⟨e₁, -, -, -, e₂⟩ := ih₁ h₁'
      simp only [Tm.tyConApp.injEq] at e₁ e₂
      obtain ⟨-, rfl⟩ := e₁
      obtain ⟨-, rfl⟩ := e₂
      rw [h₄] at h₄'; cases h₄'
      rw [h₅] at h₅'; cases h₅'
      exact ⟨rfl, ih₆ h₆', rfl, ih₇ h₇', rfl⟩
    | nthForAll h₁' _ _ _ _ => obtain ⟨e, -⟩ := ih₁ h₁'; cases e
  | .nthForAll h₁ _ hK _ _, h' => by
    have ih₁ : ∀ {m'' t₁'' κ₁'' R'' κ₂'' t₂''}, CoTy S Γ m'' _ t₁'' κ₁'' R'' κ₂'' t₂'' → _ :=
      fun h => h₁.unique h
    cases h' with
    | nthTyCon h₁' _ _ _ _ _ _ _ => obtain ⟨e, -⟩ := ih₁ h₁'; cases e
    | nthForAll h₁' _ hK' _ _ =>
      obtain ⟨e₁, -, -, -, e₂⟩ := ih₁ h₁'
      simp only [Tm.forAllTy.injEq] at e₁ e₂
      obtain ⟨rfl, rfl, -⟩ := e₁
      obtain ⟨-, rfl, -⟩ := e₂
      subst hK hK'
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .left h₁ _ _ h₄ h₅, .left h₁' _ _ h₄' h₅' => by
    obtain ⟨e₁, -, -, -, e₂⟩ := h₁.unique h₁'
    simp only [Tm.appTy.injEq] at e₁ e₂
    obtain ⟨rfl, -⟩ := e₁
    obtain ⟨rfl, -⟩ := e₂
    exact ⟨rfl, h₄.unique h₄', rfl, h₅.unique h₅', rfl⟩
  | .right h₁ _ _ h₄ h₅, .right h₁' _ _ h₄' h₅' => by
    obtain ⟨e₁, -, -, -, e₂⟩ := h₁.unique h₁'
    simp only [Tm.appTy.injEq] at e₁ e₂
    obtain ⟨-, rfl⟩ := e₁
    obtain ⟨-, rfl⟩ := e₂
    exact ⟨rfl, h₄.unique h₄', rfl, h₅.unique h₅', rfl⟩
  | .inst h₁ h₂ _, .inst h₁' h₂' _ => by
    obtain ⟨e₁, rfl, rfl, rfl, e₂⟩ := h₁.unique h₁'
    obtain ⟨rfl, -, -, -, rfl⟩ := h₂.unique h₂'
    simp only [Tm.forAllTy.injEq] at e₁ e₂
    obtain ⟨rfl, -, rfl⟩ := e₁
    obtain ⟨-, -, rfl⟩ := e₂
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .axiomInstCo h₁ h₂ h₃ _ h₅ h₆, .axiomInstCo h₁' h₂' h₃' _ h₅' h₆' => by
    have ih₃ : ∀ {m'' l₁ r₁}, AxArgs S Γ m'' [] [] _ _ l₁ r₁ → _ := fun h => h₃.unique h
    have ih₅ : ∀ {κ}, TyK S Γ _ κ → _ := fun h => h₅.unique h
    have ih₆ : ∀ {κ}, TyK S Γ _ κ → _ := fun h => h₆.unique h
    rw [h₁] at h₁'; cases h₁'
    rw [h₂] at h₂'; cases h₂'
    obtain ⟨rfl, rfl⟩ := ih₃ h₃'
    exact ⟨rfl, ih₅ h₅', rfl, ih₆ h₆', rfl⟩
  | .kind h₁ _ _, .kind h₁' _ _ => by
    obtain ⟨-, rfl, -, rfl, -⟩ := h₁.unique h₁'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .sub h, .sub h' => by
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := h.unique h'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .axiomRuleCo h₁ _ _ h₄ h₅ h₆ h₇, .axiomRuleCo h₁' _ _ h₄' h₅' h₆' h₇' => by
    have ih₄ : ∀ {m'' ss κs₁ Rs κs₂ ts}, CosTy S Γ m'' _ ss κs₁ Rs κs₂ ts → _ :=
      fun h => h₄.unique h
    have ih₆ : ∀ {κ}, TyK S Γ _ κ → _ := fun h => h₆.unique h
    have ih₇ : ∀ {κ}, TyK S Γ _ κ → _ := fun h => h₇.unique h
    rw [h₁] at h₁'; cases h₁'
    obtain ⟨rfl, -, -, -, rfl⟩ := ih₄ h₄'
    rw [h₅] at h₅'; cases h₅'
    exact ⟨rfl, ih₆ h₆', rfl, ih₇ h₇', rfl⟩
termination_by structural h _ => h

theorem CosTy.unique {Γ : Ctx} {m m' : Mode} {γs ss ts ss' ts' : Tms} {κs₁ κs₂ κs₁' κs₂' : List Tm}
    {Rs Rs' : List Role} :
    CosTy S Γ m γs ss κs₁ Rs κs₂ ts → CosTy S Γ m' γs ss' κs₁' Rs' κs₂' ts' →
      ss = ss' ∧ κs₁ = κs₁' ∧ Rs = Rs' ∧ κs₂ = κs₂' ∧ ts = ts'
  | .nil, .nil => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .cons h hs, .cons h' hs' => by
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h.unique h'
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs.unique hs'
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
termination_by structural h _ => h

theorem AxArgs.unique {Γ : Ctx} {m m' : Mode} {l r l₁ r₁ l₂ r₂ : List Tm} {bs : List (Role × Tm)}
    {γs : Tms} :
    AxArgs S Γ m l r bs γs l₁ r₁ → AxArgs S Γ m' l r bs γs l₂ r₂ → l₁ = l₂ ∧ r₁ = r₂
  | .nil, .nil => ⟨rfl, rfl⟩
  | .cons h hs, .cons h' hs' => by
    obtain ⟨rfl, -, -, -, rfl⟩ := h.unique h'
    exact hs.unique hs'
termination_by structural h _ => h

end

end DependentCore.FC
