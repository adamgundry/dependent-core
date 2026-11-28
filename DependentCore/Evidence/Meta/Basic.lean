import DependentCore.Evidence.Typing
import DependentCore.Evidence.SubstLemmas

/-!
# Basic facts used in the metatheory

Equations about shifting, telescopes, vectors, application spines and context
lookup, and the phase arithmetic used by the substitution lemma.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.Evidence

/-! ## Shifting -/

@[simp] theorem Tm.shift_zero (t : Tm) : t.shift 0 = t := by
  simp only [Tm.shift, Nat.add_zero]; exact Tm.ren_id t

theorem Tm.shift_shift (t : Tm) (m n : Nat) : (t.shift m).shift n = t.shift (m + n) := by
  simp only [Tm.shift, Tm.ren_ren]; congr 1; funext i; simp [Function.comp, Nat.add_assoc]

theorem upSubN_lt {n i : Nat} (σ : Nat → Tm) (h : i < n) : upSubN n σ i = .var i := by
  induction n generalizing i with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [upSubN, upSub, ih (Nat.lt_of_succ_lt_succ h)]; rfl

theorem upSubN_add (n i : Nat) (σ : Nat → Tm) : upSubN n σ (i + n) = (σ i).shift n := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    show upSub (upSubN n σ) ((i + n) + 1) = _
    simp only [upSub, ih, Tm.shift_shift]

theorem upRenN_lt {n i : Nat} (ρ : Nat → Nat) (h : i < n) : upRenN n ρ i = i := by
  induction n generalizing i with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [upRenN, upRen, ih (Nat.lt_of_succ_lt_succ h)]

theorem upRenN_add (n i : Nat) (ρ : Nat → Nat) : upRenN n ρ (i + n) = ρ i + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show upRen (upRenN n ρ) ((i + n) + 1) = _
    simp only [upRen, ih]; omega

/-- Substituting under `n` binders commutes with weakening by `n`. -/
theorem Tm.shift_subst_upSubN (t : Tm) (n : Nat) (σ : Nat → Tm) :
    (t.shift n).subst (upSubN n σ) = (t.subst σ).shift n := by
  simp only [Tm.shift, Tm.subst_ren, Tm.ren_subst]
  congr 1; funext i; simp only [Function.comp, upSubN_add]; rfl

theorem Tm.shift_ren_upRenN (t : Tm) (n : Nat) (ρ : Nat → Nat) :
    (t.shift n).ren (upRenN n ρ) = (t.ren ρ).shift n := by
  simp only [Tm.shift, Tm.ren_ren]
  congr 1; funext i; simp only [Function.comp, upRenN_add]

theorem Tm.shift1_subst_upSub (t : Tm) (σ : Nat → Tm) :
    (t.shift 1).subst (upSub σ) = (t.subst σ).shift 1 :=
  Tm.shift_subst_upSubN t 1 σ

theorem Tm.shift_subst (t : Tm) (n : Nat) (σ : Nat → Tm) :
    (t.shift n).subst σ = t.subst (fun i => σ (i + n)) := by
  simp only [Tm.shift, Tm.subst_ren]; rfl

/-! ## Vectors -/

@[simp] theorem Vec.length_snoc (δ : Vec) (t : Tm) : (Vec.snoc δ t).length = δ.length + 1 := rfl

theorem Vec.toSubst_add : ∀ (δ : Vec) (i : Nat), δ.toSubst (i + δ.length) = .var i
  | .nil, _ => rfl
  | .snoc δ _, i => Vec.toSubst_add δ i

/-- Weakening followed by substitution of a vector of the same length. -/
theorem Tm.shift_subst_toSubst (t : Tm) (δ : Vec) : (t.shift δ.length).subst δ.toSubst = t := by
  rw [Tm.shift_subst]; simp only [Vec.toSubst_add]; exact Tm.subst_var t

theorem Vec.toList_length : ∀ δ : Vec, δ.toList.length = δ.length
  | .nil => rfl
  | .snoc δ _ => by simp [Vec.toList, Vec.length, Vec.toList_length δ]

theorem Vec.toList_foldl (l : List Tm) (δ : Vec) : (l.foldl Vec.snoc δ).toList = δ.toList ++ l := by
  induction l generalizing δ with
  | nil => simp
  | cons t l ih => simp [List.foldl, ih, Vec.toList]

@[simp] theorem Vec.ofList_nil : Vec.ofList [] = .nil := rfl

@[simp] theorem Vec.ofList_concat (l : List Tm) (t : Tm) :
    Vec.ofList (l ++ [t]) = .snoc (Vec.ofList l) t := by
  simp [Vec.ofList, List.foldl_append]

@[simp] theorem Vec.toList_ofList (l : List Tm) : (Vec.ofList l).toList = l := by
  simp [Vec.ofList, Vec.toList_foldl, Vec.toList]

@[simp] theorem Vec.ofList_toList : ∀ δ : Vec, Vec.ofList δ.toList = δ
  | .nil => rfl
  | .snoc δ t => by simp [Vec.toList, Vec.ofList_toList δ]

@[simp] theorem Vec.length_ofList (l : List Tm) : (Vec.ofList l).length = l.length := by
  rw [← Vec.toList_length, Vec.toList_ofList]

@[simp] theorem Vec.length_subst (σ : Nat → Tm) : ∀ δ : Vec, (δ.subst σ).length = δ.length
  | .nil => rfl
  | .snoc δ _ => by simp [Vec.subst, Vec.length, Vec.length_subst σ δ]

theorem Vec.subst_toSubst_lt (σ : Nat → Tm) : ∀ (δ : Vec) (i : Nat), i < δ.length →
    (δ.subst σ).toSubst i = (δ.toSubst i).subst σ
  | .nil, _, h => absurd h (Nat.not_lt_zero _)
  | .snoc _ _, 0, _ => rfl
  | .snoc δ _, i + 1, h => Vec.subst_toSubst_lt σ δ i (by simp [Vec.length] at h; omega)

theorem Vec.toSubst_ge : ∀ (δ : Vec) (i : Nat), δ.length ≤ i → δ.toSubst i = .var (i - δ.length)
  | .nil, i, _ => by show Tm.var i = Tm.var (i - 0); rw [Nat.sub_zero]
  | .snoc _ _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | .snoc δ _, i + 1, h => by
    simp only [Vec.toSubst, Vec.length] at h ⊢
    rw [Vec.toSubst_ge δ i (by omega)]; congr 1; omega

/-- The key commutation between substitution and instantiation of a telescope:
`[δ/Δ] (σ⁺ t) = σ ([δ/Δ] t)` where `σ⁺` is `σ` lifted over `Δ`. -/
theorem Tm.subst_upSubN_toSubst (t : Tm) (δ : Vec) (σ : Nat → Tm) :
    (t.subst (upSubN δ.length σ)).subst (δ.subst σ).toSubst = (t.subst δ.toSubst).subst σ := by
  simp only [Tm.subst_subst]
  congr 1; funext i
  simp only [Function.comp]
  by_cases h : i < δ.length
  · rw [upSubN_lt σ h]
    exact Vec.subst_toSubst_lt σ δ i h
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + δ.length := ⟨i - δ.length, by omega⟩
    rw [upSubN_add, Vec.toSubst_add]
    have := Tm.shift_subst_toSubst (σ j) (δ.subst σ)
    rw [Vec.length_subst] at this
    exact this

/-! ## Lifting over several binders -/

theorem upSubN_upSubN_add (m n : Nat) (σ : Nat → Tm) :
    upSubN m (upSubN n σ) = upSubN (n + m) σ := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [upSubN, ih]; rfl

theorem upRenN_upRenN_add (m n : Nat) (ρ : Nat → Nat) :
    upRenN m (upRenN n ρ) = upRenN (n + m) ρ := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [upRenN, ih]; rfl

/-! ## Telescopes -/

@[simp] theorem Tele.append_nil (Γ : Tele) : Γ.append .nil = Γ := rfl

@[simp] theorem Tele.append_snoc (Γ Δ : Tele) (p : Phase) (κ : Tm) :
    Γ.append (.snoc Δ p κ) = .snoc (Γ.append Δ) p κ := rfl

@[simp] theorem Tele.length_nil : Tele.nil.length = 0 := rfl

@[simp] theorem Tele.length_snoc (Δ : Tele) (p : Phase) (κ : Tm) :
    (Tele.snoc Δ p κ).length = Δ.length + 1 := rfl

@[simp] theorem Tele.nil_append : ∀ Δ : Tele, Tele.nil.append Δ = Δ
  | .nil => rfl
  | .snoc Δ p κ => by simp [Tele.nil_append Δ]

@[simp] theorem Tele.length_append (Γ : Tele) : ∀ Δ : Tele, (Γ.append Δ).length = Γ.length + Δ.length
  | .nil => rfl
  | .snoc Δ p κ => by simp [Tele.length_append Γ Δ]; omega

theorem Tele.append_assoc (Γ Δ : Tele) : ∀ Θ : Tele, (Γ.append Δ).append Θ = Γ.append (Δ.append Θ)
  | .nil => rfl
  | .snoc Θ p κ => by simp [Tele.append_assoc Γ Δ Θ]

theorem Tele.subst_append (σ : Nat → Tm) (Δ : Tele) : ∀ Θ : Tele,
    (Δ.append Θ).subst σ = (Δ.subst σ).append (Θ.subst (upSubN Δ.length σ))
  | .nil => rfl
  | .snoc Θ p κ => by
    simp only [Tele.append_snoc, Tele.subst, Tele.subst_append σ Δ Θ, Tele.length_append,
      upSubN_upSubN_add]

theorem Tele.ren_append (ρ : Nat → Nat) (Δ : Tele) : ∀ Θ : Tele,
    (Δ.append Θ).ren ρ = (Δ.ren ρ).append (Θ.ren (upRenN Δ.length ρ))
  | .nil => rfl
  | .snoc Θ p κ => by
    simp only [Tele.append_snoc, Tele.ren, Tele.ren_append ρ Δ Θ, Tele.length_append,
      upRenN_upRenN_add]

@[simp] theorem Tele.length_rel (q : Phase) : ∀ Δ : Tele, (Δ.rel q).length = Δ.length
  | .nil => rfl
  | .snoc Δ _ _ => by simp [Tele.rel, Tele.length_rel q Δ]

theorem Tele.rel_subst (q : Phase) (σ : Nat → Tm) : ∀ Δ : Tele,
    (Δ.rel q).subst σ = (Δ.subst σ).rel q
  | .nil => rfl
  | .snoc Δ _ _ => by simp [Tele.rel, Tele.subst, Tele.rel_subst q σ Δ]

theorem Tele.rel_ren (q : Phase) (ρ : Nat → Nat) : ∀ Δ : Tele,
    (Δ.rel q).ren ρ = (Δ.ren ρ).rel q
  | .nil => rfl
  | .snoc Δ _ _ => by simp [Tele.rel, Tele.ren, Tele.rel_ren q ρ Δ]

theorem Tele.discharge_subst (σ : Nat → Tm) : ∀ (Δ : Tele) (τ : Tm),
    (Δ.discharge τ).subst σ = (Δ.subst σ).discharge (τ.subst (upSubN Δ.length σ))
  | .nil, _ => rfl
  | .snoc Δ p κ, τ => by
    simp only [Tele.discharge, Tele.subst, Tele.discharge_subst σ Δ, Tm.subst, Tele.length]; rfl

theorem Tele.discharge_ren (ρ : Nat → Nat) : ∀ (Δ : Tele) (τ : Tm),
    (Δ.discharge τ).ren ρ = (Δ.ren ρ).discharge (τ.ren (upRenN Δ.length ρ))
  | .nil, _ => rfl
  | .snoc Δ p κ, τ => by
    simp only [Tele.discharge, Tele.ren, Tele.discharge_ren ρ Δ, Tm.ren, Tele.length]; rfl

theorem Tele.discharge_append (Δ : Tele) : ∀ (Θ : Tele) (τ : Tm),
    (Δ.append Θ).discharge τ = Δ.discharge (Θ.discharge τ)
  | .nil, _ => rfl
  | .snoc Θ p κ, τ => by simp [Tele.discharge, Tele.discharge_append Δ Θ]

/-! ## Application spines -/

@[simp] theorem Tm.apps_nil (f : Tm) : Tm.apps f [] = f := rfl

theorem Tm.apps_append (f : Tm) (l₁ l₂ : List (Phase × Tm)) :
    Tm.apps f (l₁ ++ l₂) = Tm.apps (Tm.apps f l₁) l₂ := by
  simp [Tm.apps, List.foldl_append]

@[simp] theorem Tm.apps_concat (f : Tm) (l : List (Phase × Tm)) (p : Phase) (a : Tm) :
    Tm.apps f (l ++ [(p, a)]) = .app (Tm.apps f l) p a := by
  simp [Tm.apps_append]; rfl

theorem Tm.apps_subst (σ : Nat → Tm) (f : Tm) (l : List (Phase × Tm)) :
    (Tm.apps f l).subst σ = Tm.apps (f.subst σ) (l.map fun a => (a.1, a.2.subst σ)) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [Tm.apps, List.foldl, List.map] at ih ⊢; rw [ih]; rfl

theorem Tm.apps_ren (ρ : Nat → Nat) (f : Tm) (l : List (Phase × Tm)) :
    (Tm.apps f l).ren ρ = Tm.apps (f.ren ρ) (l.map fun a => (a.1, a.2.ren ρ)) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [Tm.apps, List.foldl, List.map] at ih ⊢; rw [ih]; rfl

/-! ## Context lookup -/

theorem Lookup.lt {Γ : Tele} {i : Nat} {p : Phase} {κ : Tm} (h : Lookup Γ i p κ) :
    i < Γ.length := by
  induction h with
  | here => simp
  | there _ ih => simp; omega

theorem Lookup.unique {Γ : Tele} {i : Nat} {p p' : Phase} {κ κ' : Tm}
    (h : Lookup Γ i p κ) (h' : Lookup Γ i p' κ') : p = p' ∧ κ = κ' := by
  induction h generalizing p' κ' with
  | here => cases h'; exact ⟨rfl, rfl⟩
  | there _ ih => cases h' with
    | there h' => obtain ⟨rfl, rfl⟩ := ih h'; exact ⟨rfl, rfl⟩

theorem Lookup.weaken {Γ : Tele} {i : Nat} {p : Phase} {κ : Tm} (h : Lookup Γ i p κ) :
    ∀ Θ : Tele, Lookup (Γ.append Θ) (i + Θ.length) p (κ.shift Θ.length)
  | .nil => by simpa using h
  | .snoc Θ _ _ => by
    have := (h.weaken Θ).there (p' := ‹_›) (κ' := ‹_›)
    simp only [Tm.shift_shift] at this
    simpa [Nat.add_assoc] using this

theorem Lookup.append_inv {Γ : Tele} : ∀ (Θ : Tele) {j : Nat} {p : Phase} {κ : Tm},
    Lookup (Γ.append Θ) j p κ → Θ.length ≤ j →
    ∃ κ₀, Lookup Γ (j - Θ.length) p κ₀ ∧ κ = κ₀.shift Θ.length
  | .nil, _, _, κ, h, _ => ⟨κ, by simpa using h, by simp⟩
  | .snoc Θ p' κ', j, p, κ, h, hj => by
    simp only [Tele.append_snoc] at h
    cases h with
    | here => exact absurd hj (Nat.not_succ_le_zero _)
    | there h' =>
      rename_i i κ₁
      obtain ⟨κ₀, h0, rfl⟩ := Lookup.append_inv Θ h' (Nat.le_of_succ_le_succ hj)
      refine ⟨κ₀, ?_, ?_⟩
      · simpa using h0
      · simp [Tm.shift_shift]

theorem Lookup.subst_lt {Γ₀ Δ₀ : Tele} (σ : Nat → Tm) : ∀ (Θ : Tele) {i : Nat} {p : Phase} {κ : Tm},
    Lookup (Γ₀.append Θ) i p κ → i < Θ.length →
    Lookup (Δ₀.append (Θ.subst σ)) i p (κ.subst (upSubN Θ.length σ))
  | .nil, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | .snoc Θ p' κ', i, p, κ, h, hi => by
    simp only [Tele.append_snoc] at h
    simp only [Tele.subst, Tele.append_snoc, Tele.length_snoc]
    cases h with
    | here =>
      show Lookup _ 0 _ ((κ'.shift 1).subst (upSub (upSubN Θ.length σ)))
      rw [Tm.shift1_subst_upSub]; exact .here
    | there h' =>
      rename_i j κ₁
      have := Lookup.subst_lt (Δ₀ := Δ₀) σ Θ h' (by simp at hi; omega)
      show Lookup _ (j + 1) _ ((κ₁.shift 1).subst (upSub (upSubN Θ.length σ)))
      rw [Tm.shift1_subst_upSub]; exact .there this

/-- Lookup in a telescope appended to an arbitrary context. -/
theorem Lookup.append_nil {Γ : Tele} : ∀ (Θ : Tele) {i : Nat} {p : Phase} {κ : Tm},
    Lookup (Tele.nil.append Θ) i p κ → Lookup (Γ.append Θ) i p κ
  | .nil, _, _, _, h => nomatch h
  | .snoc Θ p' κ', i, p, κ, h => by
    simp only [Tele.append_snoc] at h ⊢
    cases h with
    | here => exact .here
    | there h' => exact .there (Lookup.append_nil Θ h')

/-! ## Phases -/

namespace Phase

instance decForall {P : Phase → Prop} [DecidablePred P] : Decidable (∀ p, P p) :=
  if h : P .all ∧ P .pi ∧ P .prf ∧ P .dyn ∧ P .irr then
    .isTrue (fun p => by cases p <;> simp_all)
  else .isFalse (fun h' => h ⟨h' _, h' _, h' _, h' _, h' _⟩)

instance (p q : Phase) : Decidable (PhaseIn p q) :=
  if h : p = q then .isTrue (h ▸ .refl p)
  else if h' : p = .pi ∧ q = .all then .isTrue (h'.1 ▸ h'.2 ▸ .pi_all)
  else if h'' : p = .pi ∧ q = .dyn then .isTrue (h''.1 ▸ h''.2 ▸ .pi_dyn)
  else if h''' : p = .prf ∧ q = .irr then .isTrue (h'''.1 ▸ h'''.2 ▸ .prf_irr)
  else .isFalse (by intro hp; cases hp <;> simp_all)

instance (p : Phase) : Decidable p.IsTy := by
  cases p <;> simp only [Phase.IsTy] <;> infer_instance

instance (p : Phase) : Decidable p.IsNonTy := by
  cases p <;> simp only [Phase.IsNonTy] <;> infer_instance

instance (p : Phase) : Decidable p.IsPrf := by
  cases p <;> simp only [Phase.IsPrf] <;> infer_instance

/-- `Reach q q'`: a judgment at phase `q` may have premises at phase `q'`.  The
phases reachable from `dyn` are all phases; from `Π`, all but `dyn`; from `∀`
and `irr`, only `∀` and `irr`; from `prf`, `∀`, `prf` and `irr`.  In
particular, relevant proofs (`prf`) are not reachable from types. -/
def Reach : Phase → Phase → Prop
  | dyn, _ => True
  | pi, q => q ≠ dyn
  | all, q => q = all ∨ q = irr
  | irr, q => q = all ∨ q = irr
  | prf, q => q = all ∨ q = prf ∨ q = irr

instance (q q' : Phase) : Decidable (Reach q q') := by
  cases q <;> simp only [Reach] <;> infer_instance

theorem isPrf_prf : Phase.prf.IsPrf := trivial

theorem isPrf_irr : Phase.irr.IsPrf := trivial

theorem Reach.refl : ∀ q : Phase, Reach q q := by decide

theorem Reach.all : ∀ q : Phase, Reach q .all := by decide

theorem Reach.irr : ∀ q : Phase, Reach q .irr := by decide

theorem coe_isPrf : ∀ q : Phase, q.coe.IsPrf := by decide

theorem Reach.coe : ∀ r q : Phase, Reach r q → ¬ q.IsPrf → Reach r q.coe := by decide

theorem Reach.rel : ∀ (q q' p : Phase), Reach q q' → Reach q (p.rel q') := by decide

theorem Reach.trans : ∀ (q q' q'' : Phase), Reach q q' → Reach q' q'' → Reach q q'' := by decide

/-- An argument checked at `p ⊘ q` may be used wherever a variable bound at `p`
may be used, among the phases reachable from `q`. -/
theorem rel_reach : ∀ (q q' p : Phase), Reach q q' → PhaseIn p q' → PhaseIn (p.rel q) q' := by
  decide

theorem PhaseIn.trans' : ∀ (p q r : Phase), PhaseIn p q → PhaseIn q r → PhaseIn p r := by
  decide

theorem rel_mono : ∀ (p q q' : Phase), PhaseIn q q' → PhaseIn (p.rel q) (p.rel q') := by
  decide

theorem rel_assoc : ∀ (p r q : Phase), q ≠ .prf → (p.rel r).rel q = p.rel (r.rel q) := by
  decide

end Phase

theorem PhaseIn.trans {p q r : Phase} (h : PhaseIn p q) (h' : PhaseIn q r) : PhaseIn p r :=
  Phase.PhaseIn.trans' p q r h h'

end DependentCore.Evidence
