import DependentCore.Evidence.Meta.Unique

/-!
# Inversion lemmas and the derivable coercions

Inversion for applications, quantifiers and equations, and typing of the
derivable coercions `⟨τ⟩`, `sym` and `;` (figure "Derivable rules for
coercions").
-/

namespace DependentCore.Evidence

/-! ## Inversion -/

theorem HasType.app_inv {S : Sig} {Γ : Tele} {q p : Phase} {f s T : Tm}
    (h : HasType S Γ q (.app f p s) T) :
    ∃ A B, HasType S Γ q f (.quant p A B) ∧ HasType S Γ (p.rel q) s A ∧ T = B.subst1 s := by
  cases h with
  | app h₁ h₂ => exact ⟨_, _, h₁, h₂, rfl⟩

theorem HasType.quant_inv {S : Sig} {Γ : Tele} {q p : Phase} {κ τ T : Tm}
    (h : HasType S Γ q (.quant p κ τ) T) :
    q = .all ∧ T = .star ∧ HasType S Γ .all κ .star ∧ HasType S (.snoc Γ p κ) .all τ .star := by
  cases h with
  | quant h₁ h₂ => exact ⟨rfl, rfl, h₁, h₂⟩

theorem HasType.eq_inv {S : Sig} {Γ : Tele} {q : Phase} {T : Tm}
    (h : HasType S Γ q (.rigid .eq) T) : q = .all ∧ T = Tm.eqKind := by
  cases h with
  | eq => exact ⟨rfl, rfl⟩

theorem Tm.shift1_subst1 (t s : Tm) : (t.shift 1).subst1 s = t :=
  Tm.shift_subst_toSubst t (.snoc .nil s)

@[simp] theorem Tm.shift1_subst_single (t s : Tm) :
    (t.shift 1).subst (Vec.snoc .nil s).toSubst = t :=
  Tm.shift_subst_toSubst t (.snoc .nil s)

@[simp] theorem Tm.var_shift (i n : Nat) : (Tm.var i).shift n = .var (i + n) := rfl

@[simp] theorem upSub_one (σ : Nat → Tm) : upSub σ 1 = (σ 0).shift 1 := rfl

@[simp] theorem Vec.toSubst_snoc_zero (δ : Vec) (t : Tm) : (Vec.snoc δ t).toSubst 0 = t := rfl

@[simp] theorem Tm.subst_var_eq (σ : Nat → Tm) (i : Nat) : (Tm.var i).subst σ = σ i := rfl

theorem HasType.eqTy_inv {S : Sig} {Γ : Tele} {q : Phase} {κ₁ κ₂ τ₁ τ₂ T : Tm}
    (h : HasType S Γ q (Tm.eqTy κ₁ κ₂ τ₁ τ₂) T) :
    q = .all ∧ T = .star ∧ HasType S Γ .all κ₁ .star ∧ HasType S Γ .all κ₂ .star ∧
      HasType S Γ .all τ₁ κ₁ ∧ HasType S Γ .all τ₂ κ₂ := by
  obtain ⟨A₃, B₃, h₃, hτ₂, rfl⟩ := h.app_inv
  obtain ⟨A₂, B₂, h₂, hτ₁, e₂⟩ := h₃.app_inv
  obtain ⟨A₁, B₁, h₁, hκ₂, e₁⟩ := h₂.app_inv
  obtain ⟨A₀, B₀, h₀, hκ₁, e₀⟩ := h₁.app_inv
  obtain ⟨rfl, e⟩ := h₀.eq_inv
  simp only [Tm.eqKind, Tm.quant.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  simp only [Tm.subst1, Tm.subst, Tm.quant.injEq, true_and] at e₀
  obtain ⟨rfl, rfl⟩ := e₀
  have k₁ : (Tm.shift 1 κ₁).subst1 κ₂ = κ₁ := Tm.shift1_subst1 κ₁ κ₂
  simp only [Tm.subst1] at k₁
  simp only [Tm.subst1, Tm.subst, Tm.quant.injEq, true_and] at e₁
  obtain ⟨rfl, rfl⟩ := e₁
  simp only [Tm.subst1, Tm.subst, Tm.quant.injEq, true_and] at e₂
  obtain ⟨rfl, rfl⟩ := e₂
  refine ⟨rfl, rfl, hκ₁, hκ₂, ?_, ?_⟩
  · simpa [upSub, Vec.toSubst, k₁, Phase.rel] using hτ₁
  · simpa [upSub, Vec.toSubst, Phase.rel] using hτ₂

/-! ## Equations are types -/

theorem HasType.eqTy {S : Sig} {Γ : Tele} {κ₁ κ₂ τ₁ τ₂ : Tm}
    (hκ₁ : HasType S Γ .all κ₁ .star) (hκ₂ : HasType S Γ .all κ₂ .star)
    (hτ₁ : HasType S Γ .all τ₁ κ₁) (hτ₂ : HasType S Γ .all τ₂ κ₂) :
    HasType S Γ .all (Tm.eqTy κ₁ κ₂ τ₁ τ₂) .star := by
  have h₀ := HasType.eq hκ₁.wfCtx
  have h₁ := HasType.app (p := .all) (κ₁ := .star) (κ₂ := .quant .all .star
    (.quant .dyn (.var 1) (.quant .dyn (.var 1) .star))) h₀ hκ₁
  have e₁ : (Tm.quant .all .star (.quant .dyn (.var 1) (.quant .dyn (.var 1) .star))).subst1 κ₁ =
      .quant .all .star (.quant .dyn (κ₁.shift 1) (.quant .dyn (.var 1) .star)) := rfl
  rw [e₁] at h₁
  have h₂ := HasType.app h₁ hκ₂
  have e₂ : (Tm.quant .dyn (κ₁.shift 1) (.quant .dyn (.var 1) .star)).subst1 κ₂ =
      .quant .dyn κ₁ (.quant .dyn (κ₂.shift 1) .star) := by
    simp only [Tm.subst1, Tm.subst, Tm.shift1_subst_single] <;> rfl
  rw [e₂] at h₂
  have h₃ := HasType.app h₂ (by simpa [Phase.rel] using hτ₁)
  have e₃ : (Tm.quant .dyn (κ₂.shift 1) .star).subst1 τ₁ = .quant .dyn κ₂ .star := by
    simp only [Tm.subst1, Tm.subst, Tm.shift1_subst_single] <;> rfl
  rw [e₃] at h₃
  exact HasType.app h₃ (by simpa [Phase.rel] using hτ₂)

/-! ## Derivable coercions -/

theorem HasType.refl' {S : Sig} {Γ : Tele} {q : Phase} {τ κ : Tm} (h : HasType S Γ .all τ κ)
    (hq : q.IsPrf := by first | exact trivial | assumption) :
    HasType S Γ q (Tm.refl τ) (Tm.eqTy κ κ τ τ) := by
  have := HasType.resp (q := q) (ω := .nil) (Δ := .nil) hq (.nil h.wfCtx) h
  simpa [Telco.lefts, Telco.rights, Vec.toSubst, Tm.subst_var] using this

theorem WfCtx.symTele {S : Sig} {Γ : Tele} (hΓ : WfCtx S Γ) :
    WfCtx S (.snoc (.snoc Γ .all .star) .all (.var 0)) := by
  have h₁ : WfCtx S (.snoc Γ .all .star) := .ty (.star hΓ) (by decide)
  exact .ty (.var h₁ .here (.refl _)) (by decide)

theorem HasType.symBody {S : Sig} {Γ : Tele} {κ₁ τ₁ : Tm} (hκ₁ : HasType S Γ .all κ₁ .star)
    (hτ₁ : HasType S Γ .all τ₁ κ₁) (flip : Bool) :
    HasType S (Γ.append Tm.symTele) .all
      (if flip then Tm.eqTy (.var 1) (κ₁.shift 2) (.var 0) (τ₁.shift 2)
       else Tm.eqTy (κ₁.shift 2) (.var 1) (τ₁.shift 2) (.var 0)) .star := by
  have hw := hκ₁.wfCtx.symTele
  have ha : HasType S (Γ.append Tm.symTele) .all (.var 1) .star :=
    .var hw (.there .here) (.refl _)
  have hb : HasType S (Γ.append Tm.symTele) .all (.var 0) (.var 1) :=
    .var hw .here (.refl _)
  have hκ := hκ₁.weaken (Θ := Tm.symTele) hw
  have hτ := hτ₁.weaken (Θ := Tm.symTele) hw
  cases flip
  · exact HasType.eqTy hκ ha hτ hb
  · exact HasType.eqTy ha hκ hb hτ

theorem HasType.sym' {S : Sig} {Γ : Tele} {q : Phase} {κ₁ κ₂ τ₁ τ₂ γ : Tm}
    (hγ : HasType S Γ q γ (Tm.eqTy κ₁ κ₂ τ₁ τ₂))
    (hκ₁ : HasType S Γ .all κ₁ .star) (hκ₂ : HasType S Γ .all κ₂ .star)
    (hτ₁ : HasType S Γ .all τ₁ κ₁) (hτ₂ : HasType S Γ .all τ₂ κ₂)
    (hq : q.IsPrf := by first | exact trivial | assumption) :
    HasType S Γ q (Tm.sym κ₁ κ₂ τ₁ τ₂ γ) (Tm.eqTy κ₂ κ₁ τ₂ τ₁) := by
  have hω : TelcoTy S Γ q (.snocTy (.snocTy .nil κ₁ κ₂ (.kind γ)) τ₁ τ₂ γ) Tm.symTele :=
    .ty (.ty (.nil hκ₁.wfCtx) trivial (by simpa using HasType.kind hq hγ)
      (by simpa using hκ₁) (by simpa using hκ₂)) trivial
      (by simpa [Telco.lefts, Telco.rights, Vec.toSubst] using hγ)
      (by simpa [Telco.lefts, Vec.toSubst] using hτ₁)
      (by simpa [Telco.rights, Vec.toSubst] using hτ₂)
  have hr := HasType.resp hq hω (hκ₁.symBody hτ₁ true)
  have e : ∀ (a b : Tm), (κ₁.shift 2).subst (Vec.snoc (Vec.snoc .nil a) b).toSubst = κ₁ :=
    fun a b => Tm.shift_subst_toSubst κ₁ (.snoc (.snoc .nil a) b)
  have e' : ∀ (a b : Tm), (τ₁.shift 2).subst (Vec.snoc (Vec.snoc .nil a) b).toSubst = τ₁ :=
    fun a b => Tm.shift_subst_toSubst τ₁ (.snoc (.snoc .nil a) b)
  simp only [if_true, Telco.lefts, Telco.rights, Tm.eqTy_subst, Tm.star_subst, e, e'] at hr
  exact .cast_prf hq (HasType.refl' hτ₁ hq) hr (.eq _ _ _ _)

theorem HasType.trans' {S : Sig} {Γ : Tele} {q : Phase} {κ₁ κ₂ κ₃ τ₁ τ₂ τ₃ γ₁ γ₂ : Tm}
    (hγ₁ : HasType S Γ q γ₁ (Tm.eqTy κ₁ κ₂ τ₁ τ₂))
    (hγ₂ : HasType S Γ q γ₂ (Tm.eqTy κ₂ κ₃ τ₂ τ₃))
    (hκ₁ : HasType S Γ .all κ₁ .star) (hκ₂ : HasType S Γ .all κ₂ .star)
    (hκ₃ : HasType S Γ .all κ₃ .star)
    (hτ₁ : HasType S Γ .all τ₁ κ₁) (hτ₂ : HasType S Γ .all τ₂ κ₂) (hτ₃ : HasType S Γ .all τ₃ κ₃)
    (hq : q.IsPrf := by first | exact trivial | assumption) :
    HasType S Γ q (Tm.trans κ₁ τ₁ κ₂ τ₂ κ₃ τ₃ γ₁ γ₂) (Tm.eqTy κ₁ κ₃ τ₁ τ₃) := by
  have hω : TelcoTy S Γ q (.snocTy (.snocTy .nil κ₂ κ₃ (.kind γ₂)) τ₂ τ₃ γ₂) Tm.symTele :=
    .ty (.ty (.nil hκ₁.wfCtx) trivial (by simpa using HasType.kind hq hγ₂)
      (by simpa using hκ₂) (by simpa using hκ₃)) trivial
      (by simpa [Telco.lefts, Telco.rights, Vec.toSubst] using hγ₂)
      (by simpa [Telco.lefts, Vec.toSubst] using hτ₂)
      (by simpa [Telco.rights, Vec.toSubst] using hτ₃)
  have hr := HasType.resp hq hω (hκ₁.symBody hτ₁ false)
  have e : ∀ (a b : Tm), (κ₁.shift 2).subst (Vec.snoc (Vec.snoc .nil a) b).toSubst = κ₁ :=
    fun a b => Tm.shift_subst_toSubst κ₁ (.snoc (.snoc .nil a) b)
  have e' : ∀ (a b : Tm), (τ₁.shift 2).subst (Vec.snoc (Vec.snoc .nil a) b).toSubst = τ₁ :=
    fun a b => Tm.shift_subst_toSubst τ₁ (.snoc (.snoc .nil a) b)
  simp only [Bool.false_eq_true, if_false, Telco.lefts, Telco.rights, Tm.eqTy_subst,
    Tm.star_subst, e, e'] at hr
  exact .cast_prf hq hγ₁ hr (.eq _ _ _ _)

end DependentCore.Evidence
