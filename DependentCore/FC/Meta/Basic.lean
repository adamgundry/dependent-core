import DependentCore.FC.Step

/-!
# GHC Core: basic facts

Lifting of substitutions, shifting, context lookup, label availability, and
substitution into the derived forms.
-/

set_option linter.unusedSimpArgs false

/-! ## Constructive arithmetic simplification -/

@[simp high] theorem Nat.zero_eq_add_one_iff' (n : Nat) : (0 = n + 1) ↔ False :=
  ⟨fun h => Nat.noConfusion h, False.elim⟩

@[simp high] theorem Nat.add_one_eq_zero_iff' (n : Nat) : (n + 1 = 0) ↔ False :=
  ⟨fun h => Nat.noConfusion h, False.elim⟩

@[simp high] theorem Nat.add_one_inj' (a b : Nat) : (a + 1 = b + 1) ↔ a = b :=
  ⟨Nat.succ.inj, congrArg (· + 1)⟩

/-! ## Indexed maps -/

@[simp] theorem List.imap_nil {α β : Type} (f : Nat → α → β) : List.imap f [] = [] := rfl

@[simp] theorem List.imap_cons {α β : Type} (f : Nat → α → β) (a : α) (l : List α) :
    List.imap f (a :: l) = f 0 a :: List.imap (fun i => f (i + 1)) l := rfl

@[simp] theorem List.length_imap {α β : Type} : ∀ (f : Nat → α → β) (l : List α),
    (List.imap f l).length = l.length
  | _, [] => rfl
  | f, _ :: l => by simp only [List.imap_cons, List.length_cons, List.length_imap _ l]

@[simp] theorem List.getElem?_imap {α β : Type} : ∀ (f : Nat → α → β) (l : List α) (i : Nat),
    (List.imap f l)[i]? = l[i]?.map (f i)
  | _, [], _ => rfl
  | _, _ :: _, 0 => rfl
  | f, _ :: l, i + 1 => List.getElem?_imap (fun i => f (i + 1)) l i

@[simp] theorem List.getElem_imap {α β : Type} (f : Nat → α → β) (l : List α) (i : Nat)
    (h : i < (List.imap f l).length) : (List.imap f l)[i] = f i (l[i]'(by simpa using h)) := by
  have := List.getElem?_imap f l i
  rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by simpa using h)] at this
  simpa using this

theorem List.imap_concat {α β : Type} : ∀ (f : Nat → α → β) (l : List α) (a : α),
    List.imap f (l ++ [a]) = List.imap f l ++ [f l.length a]
  | _, [], _ => rfl
  | f, b :: l, a => by
    simp only [List.cons_append, List.imap_cons, List.imap_concat _ l a, List.length_cons]

namespace DependentCore.FC

/-! ## Decidable shapes -/

instance Tms.decEqNil (ts : Tms) : Decidable (ts = .nil) :=
  match ts with
  | .nil => isTrue rfl
  | .cons _ _ => isFalse (fun h => Tms.noConfusion h)

/-- Whether a term is a cast. -/
def Tm.isCast : Tm → Bool
  | .cast _ _ => true
  | _ => false

theorem Tm.isCast_true {e : Tm} (h : e.isCast = true) : ∃ e₀ γ₀, e = .cast e₀ γ₀ := by
  cases e <;> first | exact ⟨_, _, rfl⟩ | cases h

theorem Tm.isCast_false {e : Tm} (h : e.isCast = false) : ∀ e₀ γ₀, e ≠ .cast e₀ γ₀ := by
  intro e₀ γ₀ he; subst he; cases h


/-! ## Lifting of renamings and substitutions -/

theorem upRenN_lt {n i : Nat} (ρ : Nat → Nat) (h : i < n) : upRenN n ρ i = i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [upRenN, upRen]; rw [ih (by omega)]

theorem upRenN_add (n : Nat) (ρ : Nat → Nat) (i : Nat) : upRenN n ρ (i + n) = ρ i + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show upRen (upRenN n ρ) (i + n + 1) = ρ i + (n + 1)
    simp only [upRen, ih]; omega

theorem upSubN_lt {n i : Nat} (σ : Nat → Tm) (h : i < n) : upSubN n σ i = .var i := by
  induction n generalizing i with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [upSubN, upSub]; rw [ih (by omega)]; rfl

theorem Tm.shift_shift (t : Tm) (a b : Nat) : (t.shift a).shift b = t.shift (a + b) := by
  simp only [Tm.shift, Tm.ren_ren]; congr 1; funext i; simp [Function.comp]; omega

theorem Tm.shift_zero (t : Tm) : t.shift 0 = t := by
  simp only [Tm.shift, Nat.add_zero]; exact Tm.ren_id t

theorem upSubN_add (n : Nat) (σ : Nat → Tm) (i : Nat) :
    upSubN n σ (i + n) = (σ i).shift n := by
  induction n with
  | zero => exact (Tm.shift_zero _).symm
  | succ n ih =>
    show upSub (upSubN n σ) (i + n + 1) = (σ i).shift (n + 1)
    simp only [upSub, ih, Tm.shift_shift]

theorem upSubN_succ (n : Nat) (σ : Nat → Tm) : upSubN (n + 1) σ = upSub (upSubN n σ) := rfl

theorem upSubN_upSubN_add (a b : Nat) (σ : Nat → Tm) :
    upSubN a (upSubN b σ) = upSubN (a + b) σ := by
  induction a with
  | zero => simp [upSubN]
  | succ a ih => rw [Nat.add_right_comm]; simp only [upSubN, ih]

/-- Shifting commutes with substitution under binders. -/
theorem upSubN_shift_comm (k a : Nat) (σ : Nat → Tm) (j : Nat) :
    upSubN (k + a) σ (j + a) = (upSubN k σ j).shift a := by
  rcases Nat.lt_or_ge j k with h | h
  · rw [upSubN_lt σ (by omega), upSubN_lt σ h]; rfl
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + k := ⟨j - k, by omega⟩
    rw [show i + k + a = i + (k + a) by omega, upSubN_add, upSubN_add, Tm.shift_shift]

theorem Tm.shift_subst_upSubN (t : Tm) (n : Nat) (σ : Nat → Tm) :
    (t.shift n).subst (upSubN n σ) = (t.subst σ).shift n := by
  simp only [Tm.shift, Tm.subst_ren, Tm.ren_subst]
  congr 1; funext i; simp only [Function.comp, upSubN_add, Tm.shift]

theorem Tm.shift_subst_shift (t : Tm) (k a : Nat) (σ : Nat → Tm) :
    (t.shift a).subst (upSubN (k + a) σ) = (t.subst (upSubN k σ)).shift a := by
  simp only [Tm.shift, Tm.subst_ren, Tm.ren_subst]
  congr 1; funext i; simp only [Function.comp, upSubN_shift_comm, Tm.shift]

theorem Tm.subst1_shift (t s : Tm) : (t.shift 1).subst1 s = t := by
  simp only [Tm.subst1, Tm.shift, Tm.subst_ren]
  conv => rhs; rw [← Tm.subst_var t]
  rfl

theorem Tm.shift_eq_ren (t : Tm) (n : Nat) : t.shift n = t.ren (· + n) := rfl

/-- Substitution after single substitution. -/
theorem Tm.subst1_subst (t s : Tm) (σ : Nat → Tm) :
    (t.subst1 s).subst σ = (t.subst (upSub σ)).subst1 (s.subst σ) := by
  simp only [Tm.subst1, Tm.subst_subst]
  congr 1; funext i
  cases i with
  | zero => rfl
  | succ i =>
    show σ i = ((σ i).shift 1).subst1 (s.subst σ)
    rw [Tm.subst1_shift]

theorem Tm.subst1_ren (t s : Tm) (ρ : Nat → Nat) :
    (t.subst1 s).ren ρ = (t.ren (upRen ρ)).subst1 (s.ren ρ) := by
  simp only [Tm.ren_eq_subst, Tm.subst1_subst, ← upSub_varRen]

/-! ## Substitution into derived forms -/

@[simp] theorem Tm.typeOf_subst (s : Tm) (σ : Nat → Tm) :
    (Tm.typeOf s).subst σ = Tm.typeOf (s.subst σ) := rfl

@[simp] theorem Tm.typeOf_ren (s : Tm) (ρ : Nat → Nat) :
    (Tm.typeOf s).ren ρ = Tm.typeOf (s.ren ρ) := rfl

@[simp] theorem Tm.typeOf_shift (s : Tm) (n : Nat) :
    (Tm.typeOf s).shift n = Tm.typeOf (s.shift n) := rfl

@[simp] theorem Tm.star_subst (σ : Nat → Tm) : Tm.star.subst σ = Tm.star := rfl
@[simp] theorem Tm.star_ren (ρ : Nat → Nat) : Tm.star.ren ρ = Tm.star := rfl
@[simp] theorem Tm.star_shift (n : Nat) : Tm.star.shift n = Tm.star := rfl
@[simp] theorem Tm.hash_subst (σ : Nat → Tm) : Tm.hash.subst σ = Tm.hash := rfl
@[simp] theorem Tm.hash_ren (ρ : Nat → Nat) : Tm.hash.ren ρ = Tm.hash := rfl
@[simp] theorem Tm.hash_shift (n : Nat) : Tm.hash.shift n = Tm.hash := rfl
@[simp] theorem Tm.lifted_subst (σ : Nat → Tm) : Tm.lifted.subst σ = Tm.lifted := rfl
@[simp] theorem Tm.lifted_ren (ρ : Nat → Nat) : Tm.lifted.ren ρ = Tm.lifted := rfl
@[simp] theorem Tm.lifted_shift (n : Nat) : Tm.lifted.shift n = Tm.lifted := rfl
@[simp] theorem Tm.unlifted_subst (σ : Nat → Tm) : Tm.unlifted.subst σ = Tm.unlifted := rfl
@[simp] theorem Tm.unlifted_ren (ρ : Nat → Nat) : Tm.unlifted.ren ρ = Tm.unlifted := rfl
@[simp] theorem Tm.unlifted_shift (n : Nat) : Tm.unlifted.shift n = Tm.unlifted := rfl
@[simp] theorem Tm.levity_subst (σ : Nat → Tm) : Tm.levity.subst σ = Tm.levity := rfl
@[simp] theorem Tm.levity_shift (n : Nat) : Tm.levity.shift n = Tm.levity := rfl

@[simp] theorem Tm.arrow_subst (l₁ l₂ t₁ t₂ : Tm) (σ : Nat → Tm) :
    (Tm.arrow l₁ l₂ t₁ t₂).subst σ = Tm.arrow (l₁.subst σ) (l₂.subst σ) (t₁.subst σ) (t₂.subst σ) := rfl

@[simp] theorem Tm.arrow_ren (l₁ l₂ t₁ t₂ : Tm) (ρ : Nat → Nat) :
    (Tm.arrow l₁ l₂ t₁ t₂).ren ρ = Tm.arrow (l₁.ren ρ) (l₂.ren ρ) (t₁.ren ρ) (t₂.ren ρ) := rfl

@[simp] theorem Tm.arrow_shift (l₁ l₂ t₁ t₂ : Tm) (n : Nat) :
    (Tm.arrow l₁ l₂ t₁ t₂).shift n = Tm.arrow (l₁.shift n) (l₂.shift n) (t₁.shift n) (t₂.shift n) := rfl

@[simp] theorem Tm.eqTy_subst (κ₁ κ₂ t₁ t₂ : Tm) (σ : Nat → Tm) :
    (Tm.eqTy κ₁ κ₂ t₁ t₂).subst σ = Tm.eqTy (κ₁.subst σ) (κ₂.subst σ) (t₁.subst σ) (t₂.subst σ) := rfl

@[simp] theorem Tm.eqRepTy_subst (κ₁ κ₂ t₁ t₂ : Tm) (σ : Nat → Tm) :
    (Tm.eqRepTy κ₁ κ₂ t₁ t₂).subst σ =
      Tm.eqRepTy (κ₁.subst σ) (κ₂.subst σ) (t₁.subst σ) (t₂.subst σ) := rfl

@[simp] theorem Tm.eqTy_shift (κ₁ κ₂ t₁ t₂ : Tm) (n : Nat) :
    (Tm.eqTy κ₁ κ₂ t₁ t₂).shift n = Tm.eqTy (κ₁.shift n) (κ₂.shift n) (t₁.shift n) (t₂.shift n) := rfl

@[simp] theorem Tm.eqRepTy_shift (κ₁ κ₂ t₁ t₂ : Tm) (n : Nat) :
    (Tm.eqRepTy κ₁ κ₂ t₁ t₂).shift n =
      Tm.eqRepTy (κ₁.shift n) (κ₂.shift n) (t₁.shift n) (t₂.shift n) := rfl

theorem Tm.coParts?_subst {φ t₁ κ₁ κ₂ t₂ : Tm} {R : Role} (σ : Nat → Tm)
    (h : φ.coParts? = some (t₁, κ₁, R, κ₂, t₂)) :
    (φ.subst σ).coParts? = some (t₁.subst σ, κ₁.subst σ, R, κ₂.subst σ, t₂.subst σ) := by
  unfold Tm.coParts? at h
  split at h <;> (try (cases h)) <;> (simp only [Tm.subst, Tms.subst]; rfl)

theorem Tm.coParts?_ren {φ t₁ κ₁ κ₂ t₂ : Tm} {R : Role} (ρ : Nat → Nat)
    (h : φ.coParts? = some (t₁, κ₁, R, κ₂, t₂)) :
    (φ.ren ρ).coParts? = some (t₁.ren ρ, κ₁.ren ρ, R, κ₂.ren ρ, t₂.ren ρ) := by
  simp only [Tm.ren_eq_subst]; exact Tm.coParts?_subst _ h

theorem Tm.coParts?_shift {φ t₁ κ₁ κ₂ t₂ : Tm} {R : Role} (n : Nat)
    (h : φ.coParts? = some (t₁, κ₁, R, κ₂, t₂)) :
    (φ.shift n).coParts? = some (t₁.shift n, κ₁.shift n, R, κ₂.shift n, t₂.shift n) :=
  Tm.coParts?_ren _ h

/-! ## Entries -/

namespace Entry

theorem ren_ren (e : Entry) (ρ ρ' : Nat → Nat) : (e.ren ρ).ren ρ' = e.ren (ρ' ∘ ρ) := by
  cases e <;> simp [Entry.ren, Tm.ren_ren]

theorem subst_ren (e : Entry) (ρ : Nat → Nat) (σ : Nat → Tm) :
    (e.ren ρ).subst σ = e.subst (σ ∘ ρ) := by
  cases e <;> simp [Entry.ren, Entry.subst, Tm.subst_ren]

theorem ren_subst (e : Entry) (σ : Nat → Tm) (ρ : Nat → Nat) :
    (e.subst σ).ren ρ = e.subst (Tm.ren ρ ∘ σ) := by
  cases e <;> simp [Entry.ren, Entry.subst, Tm.ren_subst]

theorem subst_subst (e : Entry) (σ τ : Nat → Tm) :
    (e.subst σ).subst τ = e.subst (Tm.subst τ ∘ σ) := by
  cases e <;> simp [Entry.subst, Tm.subst_subst]

/-- Entry shifting is shifting of the type. -/
theorem shift_def (e : Entry) (n : Nat) : e.shift n =
    match e with
    | .ty κ => .ty (κ.shift n)
    | .id t => .id (t.shift n)
    | .co φ av => .co (φ.shift n) av
    | .label I σ av => .label I (σ.shift n) av := by
  cases e <;> rfl

theorem shift_shift (e : Entry) (a b : Nat) : (e.shift a).shift b = e.shift (a + b) := by
  cases e <;> simp only [shift_def, Tm.shift_shift]

theorem shift_zero (e : Entry) : e.shift 0 = e := by
  cases e <;> simp only [shift_def, Tm.shift_zero]

theorem shift_subst_upSubN (e : Entry) (n : Nat) (σ : Nat → Tm) :
    (e.shift n).subst (upSubN n σ) = (e.subst σ).shift n := by
  cases e <;> simp only [shift_def, Entry.subst, Tm.shift_subst_upSubN]

theorem shift_subst_shift (e : Entry) (k a : Nat) (σ : Nat → Tm) :
    (e.shift a).subst (upSubN (k + a) σ) = (e.subst (upSubN k σ)).shift a := by
  cases e <;> simp only [shift_def, Entry.subst, Tm.shift_subst_shift]

@[simp] theorem reset_reset (e : Entry) : e.reset.reset = e.reset := by cases e <;> rfl

theorem reset_ren (e : Entry) (ρ : Nat → Nat) : (e.ren ρ).reset = e.reset.ren ρ := by
  cases e <;> rfl

theorem reset_subst (e : Entry) (σ : Nat → Tm) : (e.subst σ).reset = e.reset.subst σ := by
  cases e <;> rfl

theorem reset_shift (e : Entry) (n : Nat) : (e.shift n).reset = e.reset.shift n := reset_ren e _

end Entry

/-! ## Contexts -/

namespace Ctx

theorem varEntry_append_lt : ∀ (Θ Γ : Ctx) {i : Nat}, i < Θ.length →
    (Θ ++ Γ).varEntry i = Θ.varEntry i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: Θ, Γ, i + 1, h => by
    simp only [List.cons_append, varEntry]
    rw [varEntry_append_lt Θ Γ (by simp at h; omega)]

theorem varEntry_append_ge : ∀ (Θ Γ : Ctx) (i : Nat),
    (Θ ++ Γ).varEntry (i + Θ.length) = (Γ.varEntry i).map (Entry.shift Θ.length)
  | [], Γ, i => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    cases Γ.varEntry i <;> simp [Entry.shift_zero]
  | e :: Θ, Γ, i => by
    simp only [List.cons_append, List.length_cons]
    rw [show i + (Θ.length + 1) = (i + Θ.length) + 1 by omega]
    simp only [varEntry, varEntry_append_ge Θ Γ i, Option.map_map]
    congr 1; funext e'; simp [Function.comp, Entry.shift_shift]

theorem varEntry_cons_succ (e : Entry) (Γ : Ctx) (i : Nat) :
    varEntry (e :: Γ) (i + 1) = (Γ.varEntry i).map (Entry.shift 1) := rfl

theorem varEntry_cons_zero (e : Entry) (Γ : Ctx) : varEntry (e :: Γ) 0 = some (e.shift 1) := rfl

/-- Substitution into a context extension: each entry is substituted under the
entries after it. -/
def substN (σ : Nat → Tm) : Ctx → Ctx
  | [] => []
  | e :: Θ => e.subst (upSubN Θ.length σ) :: substN σ Θ

@[simp] theorem length_substN (σ : Nat → Tm) : ∀ Θ : Ctx, (substN σ Θ).length = Θ.length
  | [] => rfl
  | _ :: Θ => by simp [substN, length_substN σ Θ]

theorem varEntry_substN (σ : Nat → Tm) : ∀ (Θ : Ctx) (i : Nat),
    varEntry (substN σ Θ) i = (varEntry Θ i).map (Entry.subst (upSubN Θ.length σ))
  | [], _ => rfl
  | e :: Θ, 0 => by
    simp only [substN, varEntry, Option.map_some, List.length_cons]
    rw [show Θ.length + 1 = Θ.length + 1 from rfl, Entry.shift_subst_shift]
  | e :: Θ, i + 1 => by
    simp only [substN, varEntry, varEntry_substN σ Θ i, Option.map_map, List.length_cons]
    congr 1; funext e'
    simp only [Function.comp]
    exact (Entry.shift_subst_shift e' Θ.length 1 σ).symm

theorem varEntry_isSome_iff : ∀ (Γ : Ctx) (i : Nat), (Γ.varEntry i).isSome ↔ i < Γ.length
  | [], i => by simp [varEntry]
  | _ :: _, 0 => by simp [varEntry]
  | _ :: Γ, i + 1 => by
    simp only [varEntry, Option.isSome_map, List.length_cons]
    rw [varEntry_isSome_iff Γ i]; exact ⟨Nat.succ_lt_succ, Nat.lt_of_succ_lt_succ⟩

theorem varEntry_reset : ∀ (Γ : Ctx) (i : Nat),
    varEntry (reset Γ) i = (varEntry Γ i).map Entry.reset
  | [], _ => rfl
  | e :: Γ, 0 => by simp [reset, varEntry, Entry.reset_shift]
  | e :: Γ, i + 1 => by
    have ih := varEntry_reset Γ i
    simp only [reset, List.map_cons, varEntry] at *
    rw [ih, Option.map_map, Option.map_map]
    congr 1; funext e'; simp [Function.comp, Entry.reset_shift]

@[simp] theorem reset_reset (Γ : Ctx) : reset (reset Γ) = reset Γ := by
  simp [reset, List.map_map, Function.comp]

@[simp] theorem reset_append (Θ Γ : Ctx) : reset (Θ ++ Γ) = reset Θ ++ reset Γ := by
  simp [reset]

@[simp] theorem length_reset (Γ : Ctx) : (reset Γ).length = Γ.length := by simp [reset]

@[simp] theorem reset_cons (e : Entry) (Γ : Ctx) : reset (e :: Γ) = e.reset :: reset Γ := rfl

theorem substN_reset (σ : Nat → Tm) : ∀ Θ : Ctx, reset (substN σ Θ) = substN σ (reset Θ)
  | [] => rfl
  | e :: Θ => by
    simp only [substN, reset_cons, Entry.reset_subst, length_reset]
    rw [substN_reset σ Θ]

@[simp] theorem extend_eq (Γ : Ctx) (es : List Entry) : Γ.extend es = es.reverse ++ Γ := rfl

end Ctx

end DependentCore.FC
