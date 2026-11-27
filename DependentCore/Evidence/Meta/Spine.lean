import DependentCore.Evidence.Meta.Sanity

/-!
# Application spines

Typing of an expression applied to a vector of arguments (Lemma "vector
arguments" in the thesis), in both directions, for heads whose type is a
telescope discharged over a type that is not a quantifier.
-/

namespace DependentCore.Evidence

/-! ## Vectors and telescopes -/

/-- The phases of the bindings of a telescope, leftmost first. -/
def Tele.phases : Tele → List Phase
  | .nil => []
  | .snoc Δ p _ => Δ.phases ++ [p]

@[simp] theorem Tele.length_phases : ∀ Δ : Tele, Δ.phases.length = Δ.length
  | .nil => rfl
  | .snoc Δ _ _ => by simp [Tele.phases, Tele.length_phases Δ]

theorem Tele.phases_append (Γ : Tele) : ∀ Δ : Tele, (Γ.append Δ).phases = Γ.phases ++ Δ.phases
  | .nil => by simp [Tele.phases]
  | .snoc Δ _ _ => by simp [Tele.phases, Tele.phases_append Γ Δ]

theorem Tele.phases_subst (σ : Nat → Tm) : ∀ Δ : Tele, (Δ.subst σ).phases = Δ.phases
  | .nil => rfl
  | .snoc Δ _ _ => by simp [Tele.subst, Tele.phases, Tele.phases_subst σ Δ]

theorem Tele.phases_rel (q : Phase) : ∀ Δ : Tele, (Δ.rel q).phases = Δ.phases.map (·.rel q)
  | .nil => rfl
  | .snoc Δ _ _ => by simp [Tele.rel, Tele.phases, Tele.phases_rel q Δ]

theorem Tele.cons_view : ∀ {Θ : Tele}, Θ ≠ .nil →
    ∃ p κ Θ', Θ = (Tele.snoc .nil p κ).append Θ'
  | .nil, h => absurd rfl h
  | .snoc .nil p κ, _ => ⟨p, κ, .nil, rfl⟩
  | .snoc (.snoc Θ p' κ') p κ, _ => by
    obtain ⟨p₀, κ₀, Θ₀, e⟩ := Tele.cons_view (Θ := .snoc Θ p' κ') (by simp)
    exact ⟨p₀, κ₀, .snoc Θ₀ p κ, by rw [e]; rfl⟩

/-- Concatenation of vectors. -/
def Vec.appendV (δ₁ : Vec) : Vec → Vec
  | .nil => δ₁
  | .snoc δ t => .snoc (δ₁.appendV δ) t

@[simp] theorem Vec.length_appendV (δ₁ : Vec) : ∀ δ₂ : Vec, (δ₁.appendV δ₂).length = δ₁.length + δ₂.length
  | .nil => rfl
  | .snoc δ _ => by simp [Vec.appendV, Vec.length_appendV δ₁ δ]; omega

theorem Vec.toList_appendV (δ₁ : Vec) : ∀ δ₂ : Vec, (δ₁.appendV δ₂).toList = δ₁.toList ++ δ₂.toList
  | .nil => by simp [Vec.appendV, Vec.toList]
  | .snoc δ _ => by simp [Vec.appendV, Vec.toList, Vec.toList_appendV δ₁ δ]

theorem Vec.ofList_append (l₁ l₂ : List Tm) :
    Vec.ofList (l₁ ++ l₂) = (Vec.ofList l₁).appendV (Vec.ofList l₂) := by
  rw [← Vec.ofList_toList ((Vec.ofList l₁).appendV (Vec.ofList l₂)), Vec.toList_appendV]
  simp

theorem Vec.appendV_toSubst_lt (δ₁ : Vec) : ∀ (δ₂ : Vec) (i : Nat), i < δ₂.length →
    (δ₁.appendV δ₂).toSubst i = δ₂.toSubst i
  | .nil, _, h => absurd h (Nat.not_lt_zero _)
  | .snoc _ _, 0, _ => rfl
  | .snoc δ _, i + 1, h => Vec.appendV_toSubst_lt δ₁ δ i (by simp [Vec.length] at h; omega)

theorem Vec.appendV_toSubst_add (δ₁ : Vec) : ∀ (δ₂ : Vec) (j : Nat),
    (δ₁.appendV δ₂).toSubst (j + δ₂.length) = δ₁.toSubst j
  | .nil, _ => rfl
  | .snoc δ _, j => Vec.appendV_toSubst_add δ₁ δ j

theorem Vec.toSubst_appendV (δ₁ δ₂ : Vec) :
    (δ₁.appendV δ₂).toSubst = Tm.subst δ₂.toSubst ∘ upSubN δ₂.length δ₁.toSubst := by
  funext i
  simp only [Function.comp]
  by_cases h : i < δ₂.length
  · rw [Vec.appendV_toSubst_lt _ _ _ h, upSubN_lt _ h]; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + δ₂.length := ⟨i - δ₂.length, by omega⟩
    rw [Vec.appendV_toSubst_add, upSubN_add, Tm.shift_subst_toSubst]

theorem Tm.subst_appendV (t : Tm) (δ₁ δ₂ : Vec) :
    t.subst (δ₁.appendV δ₂).toSubst = (t.subst (upSubN δ₂.length δ₁.toSubst)).subst δ₂.toSubst := by
  rw [Tm.subst_subst, Vec.toSubst_appendV]

theorem Tm.subst_upSub_snoc (t : Tm) (δ : Vec) (a : Tm) :
    (t.subst (upSub δ.toSubst)).subst1 a = t.subst (Vec.snoc δ a).toSubst := by
  have := Tm.subst_appendV t δ (.snoc .nil a)
  simp only [Vec.appendV, Vec.length] at this
  rw [this]; rfl

/-! ## Splitting vectors -/

theorem VecTy.append {S : Sig} {Γ : Tele} {δ₁ : Vec} {Θ₁ : Tele} (h₁ : VecTy S Γ δ₁ Θ₁) :
    ∀ {δ₂ : Vec} {Θ₂ : Tele}, VecTy S Γ δ₂ (Θ₂.subst δ₁.toSubst) →
    VecTy S Γ (δ₁.appendV δ₂) (Θ₁.append Θ₂)
  | .nil, .nil, _ => h₁
  | .snoc δ₂ t, .snoc Θ₂ p κ, h₂ => by
    cases h₂ with
    | snoc hv ht =>
      have ih := VecTy.append h₁ hv
      have hl : δ₂.length = Θ₂.length := by rw [hv.length, Tele.length_subst]
      refine .snoc ih ?_
      rw [Tm.subst_appendV, hl]; exact ht
  | .nil, .snoc _ _ _, h₂ => nomatch h₂
  | .snoc _ _, .nil, h₂ => nomatch h₂

theorem VecTy.split {S : Sig} {Γ : Tele} {δ₁ : Vec} {Θ₁ : Tele} :
    ∀ {δ₂ : Vec} {Θ₂ : Tele}, VecTy S Γ (δ₁.appendV δ₂) (Θ₁.append Θ₂) → δ₂.length = Θ₂.length →
    VecTy S Γ δ₁ Θ₁ ∧ VecTy S Γ δ₂ (Θ₂.subst δ₁.toSubst)
  | .nil, .nil, h, _ => ⟨h, .nil h.wfCtx⟩
  | .snoc δ₂ t, .snoc Θ₂ p κ, h, hl => by
    cases h with
    | snoc hv ht =>
      have hl' : δ₂.length = Θ₂.length := Nat.succ.inj hl
      obtain ⟨h₁, h₂⟩ := VecTy.split hv hl'
      refine ⟨h₁, .snoc h₂ ?_⟩
      rw [Tm.subst_appendV, hl'] at ht; exact ht
  | .nil, .snoc _ _ _, _, hl => (Nat.succ_ne_zero _ hl.symm).elim
  | .snoc _ _, .nil, _, hl => (Nat.succ_ne_zero _ hl).elim

theorem Tele.rel_append (q : Phase) (Γ : Tele) : ∀ Δ : Tele,
    (Γ.append Δ).rel q = (Γ.rel q).append (Δ.rel q)
  | .nil => rfl
  | .snoc Δ _ _ => by simp [Tele.rel, Tele.rel_append q Γ Δ]

/-! ## Spines -/

/-- A type that cannot become a quantifier under substitution. -/
def NotQuant (B : Tm) : Prop := ∀ σ p κ τ, B.subst σ ≠ .quant p κ τ

theorem NotQuant.apps_rigid (h : Head) (l : List (Phase × Tm)) : NotQuant (Tm.apps (.rigid h) l) := by
  intro σ p κ τ e
  rw [Tm.apps_subst] at e
  have := congrArg (fun t => t.headArgs.1) e
  simp [Tm.headArgs_apps, Tm.headArgs, Tm.subst] at this

theorem NotQuant.star : NotQuant .star := fun _ _ _ _ e => nomatch e

/-- Forward direction: applying to a vector in the telescope. -/
theorem HasType.apps_vec {S : Sig} {Γ : Tele} {q : Phase} :
    ∀ {Δ : Tele} {δ : Vec} {f τ : Tm}, VecTy S Γ δ (Δ.rel q) → HasType S Γ q f (Δ.discharge τ) →
    HasType S Γ q (Tm.apps f (Δ.phases.zip δ.toList)) (τ.subst δ.toSubst)
  | .nil, .nil, _, _, _, hf => by
    simpa [Tele.phases, Vec.toList, Tele.discharge, show Vec.nil.toSubst = Tm.var from rfl,
      Tm.subst_var] using hf
  | .snoc Δ p κ, .snoc δ t, f, τ, hv, hf => by
    cases hv with
    | snoc hv' ht =>
      have ih := HasType.apps_vec (τ := .quant p κ τ) hv' hf
      have hl : Δ.phases.length = δ.toList.length := by
        rw [Tele.length_phases, Vec.toList_length, hv'.length, Tele.length_rel]
      simp only [Tele.phases, Vec.toList, List.zip_append hl, List.zip_cons_cons, List.zip_nil_left,
        Tm.apps_concat]
      rw [← Tm.subst_upSub_snoc]
      exact .app ih ht
  | .nil, .snoc _ _, _, _, hv, _ => nomatch hv
  | .snoc _ _ _, .nil, _, _, hv, _ => nomatch hv

/-- Inversion: the arguments of a well-typed application spine inhabit a prefix of
the telescope. -/
theorem HasType.apps_inv {S : Sig} (hS : WfSig S) {Γ : Tele} {q : Phase} {f B : Tm} (hB : NotQuant B) :
    ∀ (n : Nat) (args : List (Phase × Tm)), args.length = n → ∀ {Θ : Tele} {R : Tm},
    HasType S Γ q f (Θ.discharge B) → HasType S Γ q (Tm.apps f args) R →
    ∃ Θ₁ Θ₂ : Tele, Θ = Θ₁.append Θ₂ ∧ args.map Prod.fst = Θ₁.phases ∧
      VecTy S Γ (Vec.ofList (args.map Prod.snd)) (Θ₁.rel q) ∧
      R = (Θ₂.discharge B).subst (Vec.ofList (args.map Prod.snd)).toSubst := by
  intro n
  induction n with
  | zero =>
    intro args hl Θ R hf h
    obtain rfl : args = [] := List.eq_nil_of_length_eq_zero hl
    refine ⟨.nil, Θ, by simp, rfl, .nil hf.wfCtx, ?_⟩
    simp only [List.map_nil, Vec.ofList_nil]
    rw [show Vec.nil.toSubst = Tm.var from rfl, Tm.subst_var]
    exact (HasType.unique hS hf h).symm
  | succ n ih =>
    intro args hl Θ R hf h
    rcases List.eq_nil_or_concat args with rfl | ⟨args', ⟨p, a⟩, rfl⟩
    · exact (Nat.succ_ne_zero _ hl.symm).elim
    simp only [List.concat_eq_append, Tm.apps_concat] at h
    obtain ⟨A, Bq, h₁, h₂, rfl⟩ := h.app_inv
    obtain ⟨Θ₁, Θ₂, rfl, hph, hv, e⟩ :=
      ih args' (Nat.succ.inj ((List.length_concat ..).symm.trans hl)) hf h₁
    rcases Θ₂ with _ | ⟨Θ₂₀, p₂, κ₂⟩
    · exact absurd e.symm (hB _ _ _ _)
    · obtain ⟨p', κ', Θ₃, e₃⟩ := Tele.cons_view (Θ := .snoc Θ₂₀ p₂ κ₂) (by simp)
      rw [e₃, Tele.discharge_append] at e
      simp only [Tele.discharge, Tm.subst, Tm.quant.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine ⟨.snoc Θ₁ p κ', Θ₃, ?_, ?_, ?_, ?_⟩
      · rw [e₃, ← Tele.append_assoc]; rfl
      · simp [hph, Tele.phases]
      · simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
          Vec.ofList_concat]
        exact .snoc hv h₂
      · simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
          Vec.ofList_concat]
        rw [Tm.subst_upSub_snoc]

end DependentCore.Evidence
