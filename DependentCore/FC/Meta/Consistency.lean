import DependentCore.FC.Meta.Erase

/-!
# GHC Core: consistency

In a signature without coercion axioms, axiom rules or unsafe coercions, a
coercion usable at runtime relates types with the same rigid head
(`consistent`).  With progress, this gives type safety
(`type_safety_of_no_axioms`).

The proof interprets a coercion at role `ρ` between `t₁ : κ₁` and `t₂ : κ₂` as
the statement that the erasures of `κ₁` and `κ₂` are equal and the erasures of
`t₁` and `t₂` are equal (at the nominal role) or representationally equal (at
the representational role) (`CoJ`), and shows by induction on coercion typing
that every coercion usable at runtime, in a context with no coercion
assumptions, is sound.  The cases of interest are:

* `ForAllCo` over a coercion variable checks its body with the variable
  *unavailable*, so the body is interpreted in a context with no coercion
  assumptions (this is where the specification's rules fail);
* erasure drops the casts introduced by `ForAllCo` and by `GReflCo`, and the
  coercion variables of a type occur only inside its casts and coercion types;
* the kinds of related types are related because the arguments that a kind
  depends on have the nominal role (`WfSig.tycon_roles`), and `LRCo` is
  restricted to rigid spines, whose kinds are determined by their erasures.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

/-! ## Kinds of applications -/

theorem DepRolesNom.of_nom {f : Nat → Role} (n : Nat) :
    ∀ (i : Nat) (K : Tm), (∀ j, i ≤ j → f j = .nom) → DepRolesNom f n i K := by
  induction n with
  | zero => intro i K _; simp [DepRolesNom]
  | succ n ih =>
    intro i K h
    unfold DepRolesNom
    split
    all_goals (try (rename_i heq; have e := Nat.succ.inj heq; subst e))
    all_goals first
      | (exfalso; omega)
      | exact h
      | exact ⟨h _ (Nat.le_refl _), ih _ _ fun j hj => h j (by omega)⟩
      | exact ih _ _ fun j hj => h j (by omega)

theorem DepRolesNom.nom (n i : Nat) (K : Tm) : DepRolesNom (fun _ => Role.nom) n i K :=
  DepRolesNom.of_nom n i K fun _ _ => rfl

theorem DepRolesNom.subst {f : Nat → Role} (n : Nat) :
    ∀ (i : Nat) (K : Tm) (σ : Nat → Tm), DepRolesNom f n i K → DepRolesNom f n i (K.subst σ) := by
  induction n with
  | zero => intro i K σ _; simp [DepRolesNom]
  | succ n ih =>
    intro i K σ h
    unfold DepRolesNom at h
    split at h
    all_goals (try (rename_i heq; have e := Nat.succ.inj heq; subst e))
    all_goals first
      | (exfalso; omega)
      | (simp only [Tm.subst, Tms.subst, DepRolesNom]; exact ⟨h.1, ih _ _ _ h.2⟩)
      | (simp only [Tm.subst, Tms.subst, DepRolesNom]; exact ih _ _ _ h)
      | exact DepRolesNom.of_nom _ _ _ h

theorem Tm.erase_arrow (l₁ l₂ a b : Tm) :
    (Tm.arrow l₁ l₂ a b).erase = Tm.arrow l₁.erase l₂.erase a.erase b.erase := rfl

theorem Tm.erase_subst1 {P : Nat → Prop} {t : Tm} (h : IsTy P t) (x : Tm) :
    (t.subst1 x).erase = t.erase.subst1 x.erase := by
  rw [Tm.subst1_eq, h.erase_subst, Tm.subst1_eq]
  congr 1; funext i; cases i <;> rfl

theorem IsTy.subst1 {P : Nat → Prop} {b : Prop} {t x : Tm} (h : IsTy (consP b P) t) (hx : IsTy P x) :
    IsTy P (t.subst1 x) := by
  rw [Tm.subst1_eq]
  exact h.subst fun i hi => by
    cases i with
    | zero => exact hx
    | succ i => exact .var hi

theorem IsTys.get {P : Nat → Prop} : ∀ {ts : Tms}, IsTys P ts → ∀ {j : Nat} {t : Tm},
    ts.get? j = some t → IsTy P t
  | _, .nil, _, _, h => nomatch h
  | _, .cons h _, 0, _, ht => by simp only [Tms.get?, Option.some.injEq] at ht; subst ht; exact h
  | _, .cons _ hs, _ + 1, _, ht => hs.get ht

/-- The kinds computed by `AppK` from erasure-equal function kinds and
arguments (equal at the positions the kind depends on) have equal erasures. -/
theorem AppK.erase_eq {P : Nat → Prop} {f : Nat → Role} {as : Tms} {αs : List Tm} {K κ : Tm}
    (h₁ : AppK as αs K κ) :
    ∀ {bs : Tms} {βs : List Tm} {K' κ' : Tm} {n i₀ : Nat},
    AppK bs βs K' κ' → IsTy P K → IsTy P K' → IsTys P as → IsTys P bs →
    K.erase = K'.erase → as.length = bs.length → as.length ≤ n → DepRolesNom f n i₀ K →
    (∀ (j : Nat) (a b : Tm), as.get? j = some a → bs.get? j = some b → f (i₀ + j) = .nom →
      a.erase = b.erase) →
    κ.erase = κ'.erase ∧
      ∀ (j : Nat) (α β : Tm), αs[j]? = some α → βs[j]? = some β → α.erase = β.erase := by
  induction h₁ with
  | nil =>
    intro bs βs K' κ' n i₀ h₂ _ _ _ _ he hl _ _ _
    cases h₂ with
    | nil => exact ⟨he, fun _ _ _ h => by simp at h⟩
    | arrow => exact absurd hl (Nat.succ_ne_zero _).symm
    | forAll => exact absurd hl (Nat.succ_ne_zero _).symm
  | @arrow a as α αs l₁ l₂ K₂ κ h₁ ih =>
    intro bs βs K' κ' n i₀ h₂ hK hK' has hbs he hl hn hd hargs
    cases h₂ with
    | nil => exact absurd hl (Nat.succ_ne_zero _)
    | forAll => cases he
    | @arrow b bs β βs l₁' l₂' K₂' κ' h₂ =>
      simp only [Tm.arrow, Tm.erase, Tms.erase, Tm.tyConApp.injEq, Tms.cons.injEq, true_and] at he
      have hα := he.2.2.1
      have hK₂ := he.2.2.2.1
      cases hK with | tyConApp hK => ?_
      cases hK' with | tyConApp hK' => ?_
      cases has with | cons _ has => ?_
      cases hbs with | cons _ hbs => ?_
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [Tms.length] at hn; omega⟩
      simp only [Tm.arrow, DepRolesNom] at hd
      obtain ⟨h₁', h₂'⟩ := ih (n := n) (i₀ := i₀ + 1) h₂ (hK.get (j := 3) rfl) (hK'.get (j := 3) rfl) has hbs hK₂
        (Nat.succ.inj hl) (by simp only [Tms.length] at hn; omega) hd
        (fun j a b ha hb hf => hargs (j + 1) a b ha hb (by rwa [show i₀ + (j + 1) = i₀ + 1 + j by omega]))
      refine ⟨h₁', fun j α β hα' hβ' => ?_⟩
      cases j with
      | zero => simp at hα' hβ'; subst hα' hβ'; exact hα
      | succ j => exact h₂' j α β (by simpa using hα') (by simpa using hβ')
  | @forAll a as α αs K₂ κ h₁ ih =>
    intro bs βs K' κ' n i₀ h₂ hK hK' has hbs he hl hn hd hargs
    cases h₂ with
    | nil => exact absurd hl (Nat.succ_ne_zero _)
    | arrow => cases he
    | @forAll b bs β βs K₂' κ' h₂ =>
      simp only [Tm.erase, Tm.forAllTy.injEq, true_and] at he
      obtain ⟨hα, hK₂⟩ := he
      cases hK with | forAllTy _ hK => ?_
      cases hK' with | forAllTy _ hK' => ?_
      cases has with | cons ha has => ?_
      cases hbs with | cons hb hbs => ?_
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp only [Tms.length] at hn; omega⟩
      simp only [DepRolesNom] at hd
      have hab : a.erase = b.erase := hargs 0 a b rfl rfl (by simpa using hd.1)
      obtain ⟨h₁', h₂'⟩ := ih (n := n) (i₀ := i₀ + 1) h₂ (hK.subst1 ha) (hK'.subst1 hb) has hbs
        (by rw [Tm.erase_subst1 hK, Tm.erase_subst1 hK', hK₂, hab])
        (Nat.succ.inj hl) (by simp only [Tms.length] at hn; omega)
        (by rw [Tm.subst1_eq]; exact hd.2.subst _ _ _ _)
        (fun j a b ha hb hf => hargs (j + 1) a b ha hb (by rwa [show i₀ + (j + 1) = i₀ + 1 + j by omega]))
      refine ⟨h₁', fun j α β hα' hβ' => ?_⟩
      cases j with
      | zero => simp at hα' hβ'; subst hα' hβ'; exact hα
      | succ j => exact h₂' j α β (by simpa using hα') (by simpa using hβ')

/-! ## Lists of erased types -/

theorem Tms.get?_erase : ∀ (ts : Tms) (j : Nat), ts.erase.get? j = (ts.get? j).map Tm.erase
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ ts, j + 1 => Tms.get?_erase ts j

theorem Tms.length_erase : ∀ ts : Tms, ts.erase.length = ts.length
  | .nil => rfl
  | .cons _ ts => by simp [Tms.erase, Tms.length, Tms.length_erase ts]

theorem Tms.erase_get {ts ts' : Tms} (h : ts.erase = ts'.erase) {j : Nat} {a b : Tm}
    (ha : ts.get? j = some a) (hb : ts'.get? j = some b) : a.erase = b.erase := by
  have := congrArg (fun us => Tms.get? us j) h
  simp only [Tms.get?_erase, ha, hb, Option.map_some, Option.some.injEq] at this
  exact this

theorem Tms.erase_eq_of_get : ∀ {ts ts' : Tms}, ts.length = ts'.length →
    (∀ j a b, ts.get? j = some a → ts'.get? j = some b → a.erase = b.erase) → ts.erase = ts'.erase
  | .nil, .nil, _, _ => rfl
  | .nil, .cons _ _, hl, _ => absurd hl (Nat.succ_ne_zero _).symm
  | .cons _ _, .nil, hl, _ => absurd hl (Nat.succ_ne_zero _)
  | .cons a ts, .cons b ts', hl, h => by
    simp only [Tms.erase, Tms.cons.injEq]
    exact ⟨h 0 a b rfl rfl, Tms.erase_eq_of_get (Nat.succ.inj hl)
      fun j a b ha hb => h (j + 1) a b ha hb⟩

theorem RepArgs.of_get {T : TyCon} : ∀ {i : Nat} {ts ts' : Tms}, ts.length = ts'.length →
    (∀ j a b, ts.get? j = some a → ts'.get? j = some b →
      (S.roleAt .rep T (i + j) = .nom → a = b) ∧ (S.roleAt .rep T (i + j) = .rep → RepEq S a b)) →
    RepArgs S T i ts ts'
  | _, .nil, .nil, _, _ => .nil
  | _, .nil, .cons _ _, hl, _ => absurd hl (Nat.succ_ne_zero _).symm
  | _, .cons _ _, .nil, hl, _ => absurd hl (Nat.succ_ne_zero _)
  | i, .cons a ts, .cons b ts', hl, h =>
    .cons (h 0 a b rfl rfl).1 (h 0 a b rfl rfl).2 (RepArgs.of_get (Nat.succ.inj hl)
      fun j a b ha hb => by
        have := h (j + 1) a b ha hb
        rwa [show i + (j + 1) = i + 1 + j by omega] at this)

theorem RepEq.arrow {l₁ l₂ a b l₁' l₂' a' b' : Tm} (h₁ : l₁ = l₁') (h₂ : l₂ = l₂') (ha : RepEq S a a')
    (hb : RepEq S b b') : RepEq S (Tm.arrow l₁ l₂ a b) (Tm.arrow l₁' l₂' a' b') := by
  subst h₁ h₂
  exact .tyConApp (.cons (fun _ => rfl) (fun h => by cases h)
    (.cons (fun _ => rfl) (fun h => by cases h)
      (.cons (fun h => by cases h) (fun _ => ha) (.cons (fun h => by cases h) (fun _ => hb) .nil))))

/-! ## Kinds of rigid spines -/

theorem RigidSpine.kind_erase (hS : WfSig S) {Γ : Ctx} (hΓ : WfCtx S Γ) :
    ∀ {a b κ κ' : Tm}, RigidSpine a → RigidSpine b → TyK S Γ a κ → TyK S Γ b κ' →
      a.erase = b.erase → κ.erase = κ'.erase
  | _, _, _, _, .tyConApp T ts, .tyConApp T' ts', h₁, h₂, he => by
    simp only [Tm.erase, Tm.tyConApp.injEq] at he
    obtain ⟨rfl, hts⟩ := he
    obtain ⟨κs, hT, _, hk, ha⟩ := TyK.inv_tyConApp h₁
    obtain ⟨κs', _, _, hk', ha'⟩ := TyK.inv_tyConApp h₂
    obtain ⟨l, hK⟩ := hS.tyConKind_kind (Γ := Γ) hT
    have hl : ts.length = ts'.length := by rw [← Tms.length_erase, hts, Tms.length_erase]
    exact (AppK.erase_eq (f := fun _ => .nom) (n := ts.length) (i₀ := 0) ha ha' hK.isTy hK.isTy
      hk.isTy hk'.isTy rfl hl (Nat.le_refl _) (DepRolesNom.nom _ _ _)
      (fun j a b ha hb _ => Tms.erase_get hts ha hb)).1
  | _, _, _, _, .tyConApp _ _, .appTy _ _, _, _, he => by simp [Tm.erase] at he
  | _, _, _, _, .appTy _ _, .tyConApp _ _, _, _, he => by simp [Tm.erase] at he
  | _, _, _, _, .appTy t hf, .appTy t' hf', h₁, h₂, he => by
    simp only [Tm.erase, Tm.appTy.injEq] at he
    cases h₁ with
    | appTy hf₁ ht₁ hA₁ =>
      cases h₂ with
      | appTy hf₂ ht₂ hA₂ =>
        have ih := RigidSpine.kind_erase hS hΓ hf hf' hf₁ hf₂ he.1
        obtain ⟨_, hK₁⟩ := hf₁.regular hS hΓ
        obtain ⟨_, hK₂⟩ := hf₂.regular hS hΓ
        exact (AppK.erase_eq (f := fun _ => .nom) (n := 1) (i₀ := 0) hA₁ hA₂ hK₁.isTy hK₂.isTy
          (.cons ht₁.isTy .nil) (.cons ht₂.isTy .nil) ih rfl (by simp [Tms.length])
          (DepRolesNom.nom _ _ _) (fun j a b ha hb _ => by
            cases j with
            | zero => simp [Tms.get?] at ha hb; subst ha hb; exact he.2
            | succ j => simp [Tms.get?] at ha)).1

/-! ## Soundness of coercions -/

/-- The interpretation of a coercion `t₁ ^κ₁~ρ^κ₂ t₂`: the kinds have equal
erasures, and so do the types at the nominal role; at the representational
role, their erasures are representationally equal. -/
def CoJ (S : Sig) (R : Role) (t₁ κ₁ κ₂ t₂ : Tm) : Prop :=
  κ₁.erase = κ₂.erase ∧ (R = .nom → t₁.erase = t₂.erase) ∧ (R = .rep → RepEq S t₁.erase t₂.erase)

/-- `S` has no coercion axioms, no axiom rules and no unsafe coercions. -/
structure NoAxioms (S : Sig) : Prop where
  coAxiom : ∀ C, S.coAxiom C = none
  axRule : ∀ M, S.axRule M = none
  noUnsafe : ¬ S.unsafeCoerceOk

theorem Ctx.NoCoAssumptions.cons_ty {Γ : Ctx} (h : Γ.NoCoAssumptions) (κ : Tm) :
    Ctx.NoCoAssumptions (.ty κ :: Γ) := by
  intro i φ hi
  cases i with
  | zero => simp [Ctx.varEntry_cons_zero, Entry.shift_def] at hi
  | succ i =>
    rw [Ctx.varEntry_cons_succ] at hi
    obtain ⟨e, he, h'⟩ := Option.map_eq_some_iff.1 hi
    cases e <;> simp [Entry.shift_def] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact h i _ he

theorem Ctx.NoCoAssumptions.cons_co {Γ : Ctx} (h : Γ.NoCoAssumptions) (φ : Tm) :
    Ctx.NoCoAssumptions (.co φ false :: Γ) := by
  intro i φ' hi
  cases i with
  | zero => simp [Ctx.varEntry_cons_zero, Entry.shift_def] at hi
  | succ i =>
    rw [Ctx.varEntry_cons_succ] at hi
    obtain ⟨e, he, h'⟩ := Option.map_eq_some_iff.1 hi
    cases e <;> simp [Entry.shift_def] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact h i _ he

theorem Tm.shift1_inj {a b : Tm} (h : a.shift 1 = b.shift 1) : a = b := by
  have := congrArg (fun t => t.subst1 (.var 0)) h
  simpa [Tm.subst1_shift] using this

theorem Tm.erase_typeOf_inj {a b : Tm} (h : (Tm.typeOf a).erase = (Tm.typeOf b).erase) :
    a.erase = b.erase := by
  simpa [Tm.typeOf, Tm.erase, Tms.erase] using h

theorem Sig.tyConRolesX_get (R : Role) (T : TyCon) {n j : Nat} (h : j < n) :
    (S.tyConRolesX R T n)[j]? = some (S.roleAt R T j) := by
  simp [Sig.tyConRolesX, h]

theorem Sig.roleAt_nom (T : TyCon) (i : Nat) : S.roleAt .nom T i = .nom := rfl

theorem Tms.get?_lt : ∀ {ts : Tms} {j : Nat} {a : Tm}, ts.get? j = some a → j < ts.length
  | .nil, _, _, h => nomatch h
  | .cons _ _, 0, _, _ => by simp [Tms.length]
  | .cons _ ts, j + 1, _, h => by have := Tms.get?_lt (ts := ts) h; simp [Tms.length]; omega

theorem Tms.get?_erase_some {ts : Tms} {j : Nat} {a : Tm} (h : ts.erase.get? j = some a) :
    ∃ a₀, ts.get? j = some a₀ ∧ a = a₀.erase := by
  rw [Tms.get?_erase] at h
  obtain ⟨a₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨a₀, h₀, rfl⟩

/-- Instantiating the bodies of related `∀` types. -/
theorem inst_erase {P₁ P : Nat → Prop} {t₁ t₂ x₁ x₂ : Tm} (ht₁ : IsTy P₁ t₁) (ht₂ : IsTy P t₂)
    (hx : ∀ i, P i → (sub1 x₁ i).erase = (sub1 x₂ i).erase) :
    (t₁.subst1 x₁).erase = t₁.erase.subst (Tm.erase ∘ sub1 x₁) ∧
      (t₂.subst1 x₂).erase = t₂.erase.subst (Tm.erase ∘ sub1 x₁) := by
  rw [Tm.subst1_eq, Tm.subst1_eq, ht₁.erase_subst, ht₂.erase_subst]
  exact ⟨rfl, ht₂.erase_subst_congr fun i hi => (hx i hi).symm⟩

theorem depRoles_of (hS : WfSig S) {R : Role} {T : TyCon} (hR : R ≠ .ph) (hT : S.ValidTyCon T)
    (n : Nat) : DepRolesNom (S.roleAt R T) n 0 (S.tyConKind T) := by
  cases R with
  | nom => exact DepRolesNom.nom n 0 _
  | rep => exact hS.tycon_roles T hT n
  | ph => exact absurd rfl hR

mutual

/-- Soundness: a coercion usable at runtime, in a valid context with no
coercion assumptions, satisfies its interpretation. -/
theorem CoTy.sound (hS : WfSig S) (hno : NoAxioms S) :
    ∀ {Γ : Ctx} {γ t₁ κ₁ κ₂ t₂ : Tm} {R : Role}, CoTy S Γ .rel γ t₁ κ₁ R κ₂ t₂ → WfCtx S Γ →
      Γ.NoCoAssumptions → CoJ S R t₁ κ₁ κ₂ t₂
  | _, _, _, _, _, _, _, .refl _, _, _ => ⟨rfl, fun _ => rfl, fun _ => .refl _⟩
  | _, _, _, _, _, _, _, .grefl _, _, _ => ⟨rfl, fun _ => rfl, fun _ => .refl _⟩
  | _, _, _, _, _, _, _, .greflCo _ h, hΓ, hn =>
    ⟨(h.sound hS hno hΓ hn).2.1 rfl, fun _ => rfl, fun _ => .refl _⟩
  | _, _, _, _, _, _, _, .funCo h₁ h₂, hΓ, hn => by
    have J₁ := h₁.sound hS hno hΓ hn
    have J₂ := h₂.sound hS hno hΓ hn
    have hl₁ := Tm.erase_typeOf_inj J₁.1
    have hl₂ := Tm.erase_typeOf_inj J₂.1
    refine ⟨rfl, fun hR => ?_, fun hR => ?_⟩
    · rw [Tm.erase_arrow, Tm.erase_arrow, hl₁, hl₂, J₁.2.1 hR, J₂.2.1 hR]
    · rw [Tm.erase_arrow, Tm.erase_arrow]
      exact RepEq.arrow hl₁ hl₂ (J₁.2.2 hR) (J₂.2.2 hR)
  | Γ, _, _, _, _, _, R, .tyConAppCo (T := T) (γs := γs) (ss := ss) (ts := ts) (κs' := κs')
      (κs := κs) hR hT _ hγs hA hA', hΓ, hn => by
    have J := hγs.sound hS hno hΓ hn
    have hlen := hγs.length
    obtain ⟨hss, hts⟩ := hγs.regular hS hΓ
    have hl : ss.length = ts.length := by rw [hlen.1, hlen.2]
    have hJ : ∀ j a b, ss.get? j = some a → ts.get? j = some b →
        ∃ κa κb, CoJ S (S.roleAt R T j) a κa κb b := by
      intro j a b ha hb
      have hj : j < ss.length := Tms.get?_lt ha
      have hk' : j < κs'.length := by rw [hss.length]; exact hj
      have hk : j < κs.length := by rw [hts.length, ← hl]; exact hj
      exact ⟨_, _, J j _ a _ _ b (Sig.tyConRolesX_get R T (by omega)) ha
        (List.getElem?_eq_getElem hk') (List.getElem?_eq_getElem hk) hb⟩
    obtain ⟨_, hK⟩ := hS.tyConKind_kind (Γ := Γ) hT
    have hκ := (AppK.erase_eq (f := S.roleAt R T) (n := ss.length) (i₀ := 0) hA hA' hK.isTy hK.isTy
      hss.isTy hts.isTy rfl hl (Nat.le_refl _) (depRoles_of hS hR hT _)
      (fun j a b ha hb hf => let ⟨_, _, J⟩ := hJ j a b ha hb; J.2.1 (by simpa using hf))).1
    refine ⟨hκ, fun hR' => ?_, fun hR' => ?_⟩
    · subst hR'
      simp only [Tm.erase, Tm.tyConApp.injEq, true_and]
      exact Tms.erase_eq_of_get hl fun j a b ha hb =>
        let ⟨_, _, J⟩ := hJ j a b ha hb; J.2.1 rfl
    · subst hR'
      simp only [Tm.erase]
      refine .tyConApp (RepArgs.of_get (by rw [Tms.length_erase, Tms.length_erase, hl]) ?_)
      intro j a b ha hb
      obtain ⟨a₀, ha₀, rfl⟩ := Tms.get?_erase_some ha
      obtain ⟨b₀, hb₀, rfl⟩ := Tms.get?_erase_some hb
      obtain ⟨_, _, J⟩ := hJ j a₀ b₀ ha₀ hb₀
      rw [Nat.zero_add]
      exact ⟨J.2.1, J.2.2⟩
  | _, _, _, _, _, _, _, .appCo h₁ h₂ hA₁ hA₂, hΓ, hn => by
    have J₁ := h₁.sound hS hno hΓ hn
    have J₂ := h₂.sound hS hno hΓ hn
    obtain ⟨_, _, ⟨_, hK₁⟩, ⟨_, hK₂⟩⟩ := h₁.regular hS hΓ
    obtain ⟨ht₁, ht₂, _, _⟩ := h₂.regular hS hΓ
    have hκ := (AppK.erase_eq (f := fun _ => .nom) (n := 1) (i₀ := 0) hA₁ hA₂ hK₁.isTy hK₂.isTy
      (.cons ht₁.isTy .nil) (.cons ht₂.isTy .nil) J₁.1 rfl (by simp [Tms.length])
      (DepRolesNom.nom _ _ _) (fun j a b ha hb _ => by
        cases j with
        | zero => simp [Tms.get?] at ha hb; subst ha hb; exact J₂.2.1 rfl
        | succ j => simp [Tms.get?] at ha)).1
    refine ⟨hκ, fun hR => ?_, fun hR => ?_⟩
    · simp only [Tm.erase, J₁.2.1 hR, J₂.2.1 rfl]
    · simp only [Tm.erase]; rw [J₂.2.1 rfl]; exact .appTy (J₁.2.2 hR)
  | Γ, _, _, _, _, _, _, .forAllCoTy (η := η) hη hγ _ _, hΓ, hn => by
    have Jη := hη.sound hS hno hΓ hn
    obtain ⟨hκ₁, _, _, _⟩ := hη.regular hS hΓ
    have hΓ' : WfCtx S (.ty _ :: Γ) := .ty hΓ hκ₁
    have Jγ := hγ.sound hS hno hΓ' (hn.cons_ty _)
    obtain ⟨_, ht₂, _, _⟩ := hγ.regular hS hΓ'
    have hr : _ := Tm.erase_typeOf_inj Jγ.1
    rw [Tm.erase_shift, Tm.erase_shift] at hr
    have hr' := Tm.shift1_inj hr
    have hsub := ht₂.isTy.erase_subst_eq (σ := castSub η) (τ := Tm.var) (fun i _ => by
      cases i <;> rfl)
    rw [Tm.subst_var] at hsub
    refine ⟨by simp only [Tm.typeOf, Tm.erase, Tms.erase, hr'], fun hR => ?_, fun hR => ?_⟩
    · simp only [Tm.erase]; rw [hsub, Jη.2.1 rfl, Jγ.2.1 hR]
    · simp only [Tm.erase]; rw [hsub, Jη.2.1 rfl]; exact .forAllTy (Jγ.2.2 hR)
  | Γ, _, _, _, _, _, _, .forAllCoCo (κ₁ := κ₁) (η := η) hκ₁ _ hη hγ _ _, hΓ, hn => by
    have Jη := hη.sound hS hno hΓ hn
    obtain ⟨hκ, _, _, _⟩ := hη.regular hS hΓ
    have hΓ' : WfCtx S (.co κ₁ false :: Γ) := .co hΓ hκ (by rw [hκ₁]; rfl)
    have Jγ := hγ.sound hS hno hΓ' (hn.cons_co _)
    obtain ⟨_, ht₂, _, _⟩ := hγ.regular hS hΓ'
    have hr : _ := Tm.erase_typeOf_inj Jγ.1
    rw [Tm.erase_shift, Tm.erase_shift] at hr
    have hr' := Tm.shift1_inj hr
    have hsub := ht₂.isTy.erase_subst_eq (σ := coSub η) (τ := Tm.var) (fun i hi => by
      cases i with
      | zero =>
        obtain ⟨_, h⟩ := hi
        simp [Ctx.varEntry_cons_zero, Entry.shift_def] at h
      | succ i => rfl)
    rw [Tm.subst_var] at hsub
    refine ⟨by simp only [Tm.typeOf, Tm.erase, Tms.erase, hr'], fun hR => ?_, fun hR => ?_⟩
    · simp only [Tm.erase]; rw [hsub, Jη.2.1 rfl, Jγ.2.1 hR]
    · simp only [Tm.erase]; rw [hsub, Jη.2.1 rfl]; exact .forAllTy (Jγ.2.2 hR)
  | _, _, _, _, _, _, _, .covar hv hav _, _, hn => absurd hv (by rw [hav rfl]; exact hn _ _)
  | _, _, _, _, _, _, _, .univUnsafe hu _ _ _, _, _ => absurd hu hno.noUnsafe
  | _, _, _, _, _, _, _, .univPhantom h _ _, hΓ, hn =>
    ⟨(h.sound hS hno hΓ hn).2.1 rfl, (fun h => by cases h), (fun h => by cases h)⟩
  | _, _, _, _, _, _, _, .univIrrel h _ _, hΓ, hn =>
    ⟨(h.sound hS hno hΓ hn).2.1 rfl, fun _ => rfl, fun _ => .refl _⟩
  | _, _, _, _, _, _, _, .sym h, hΓ, hn => by
    have J := h.sound hS hno hΓ hn
    exact ⟨J.1.symm, fun hR => (J.2.1 hR).symm, fun hR => (J.2.2 hR).symm⟩
  | _, _, _, _, _, _, _, .trans h₁ h₂, hΓ, hn => by
    have J₁ := h₁.sound hS hno hΓ hn
    have J₂ := h₂.sound hS hno hΓ hn
    exact ⟨J₁.1.trans J₂.1, fun hR => (J₁.2.1 hR).trans (J₂.2.1 hR),
      fun hR => (J₁.2.2 hR).trans (J₂.2.2 hR)⟩
  | Γ, _, _, _, _, _, _, .nthTyCon (R := R) (T := T) (ss := ss) (ts := ts) (i := i) hγ hR hlen hs ht
      hks hkt hR', hΓ, hn => by
    have J := hγ.sound hS hno hΓ hn
    obtain ⟨h₁, h₂, _, _⟩ := hγ.regular hS hΓ
    obtain ⟨κs', hT, _, hk', hA⟩ := TyK.inv_tyConApp h₁
    obtain ⟨κs, _, _, hk, hA'⟩ := TyK.inv_tyConApp h₂
    have hargs : ∀ j a b, ss.get? j = some a → ts.get? j = some b →
        (S.roleAt R T j = .nom → a.erase = b.erase) ∧
          (S.roleAt R T j = .rep → RepEq S a.erase b.erase) := by
      intro j a b ha hb
      cases R with
      | nom =>
        have he := J.2.1 rfl
        simp only [Tm.erase, Tm.tyConApp.injEq, true_and] at he
        exact ⟨fun _ => Tms.erase_get he ha hb, fun h => by cases h⟩
      | rep =>
        obtain ⟨ts', he, hra⟩ := (J.2.2 rfl).inv_tyConApp
        simp only [Tm.erase, Tm.tyConApp.injEq, true_and] at he
        subst he
        have := hra.get (j := j) (by rw [Tms.get?_erase, ha]; rfl) (by rw [Tms.get?_erase, hb]; rfl)
        rw [Nat.zero_add] at this
        exact this
      | ph => exact absurd rfl hR
    obtain ⟨_, hK⟩ := hS.tyConKind_kind (Γ := Γ) hT
    obtain ⟨hκ, hκs⟩ := AppK.erase_eq (f := S.roleAt R T) (n := ss.length) (i₀ := 0) hA hA'
      hK.isTy hK.isTy hk'.isTy hk.isTy rfl hlen (Nat.le_refl _) (depRoles_of hS hR hT _)
      (fun j a b ha hb hf => (hargs j a b ha hb).1 (by simpa using hf))
    have hj : i < ss.length := Tms.get?_lt hs
    have hk₁ : i < κs'.length := by rw [hk'.length]; exact hj
    have hk₂ : i < κs.length := by rw [hk.length, ← hlen]; exact hj
    have e₁ := hks.unique (hk'.get hs (List.getElem?_eq_getElem hk₁))
    have e₂ := hkt.unique (hk.get ht (List.getElem?_eq_getElem hk₂))
    subst e₁ e₂ hR'
    exact ⟨hκs i _ _ (List.getElem?_eq_getElem hk₁) (List.getElem?_eq_getElem hk₂),
      (hargs i _ _ hs ht).1, (hargs i _ _ hs ht).2⟩
  | _, _, _, _, _, _, _, .nthForAll (R := R) hγ hR hK _ _, hΓ, hn => by
    have J := hγ.sound hS hno hΓ hn
    refine ⟨by rw [hK], fun _ => ?_, (fun h => by cases h)⟩
    cases R with
    | nom => have := J.2.1 rfl; simp only [Tm.erase, Tm.forAllTy.injEq] at this; exact this.2.1
    | rep =>
      obtain ⟨t', he, _⟩ := (J.2.2 rfl).inv_forAllTy
      simp only [Tm.erase, Tm.forAllTy.injEq] at he
      exact he.2.1.symm
    | ph => exact absurd rfl hR
  | _, _, _, _, _, _, _, .left hγ hs₁ ht₁ hk₁ hk₁', hΓ, hn => by
    have J := hγ.sound hS hno hΓ hn
    have he := J.2.1 rfl
    simp only [Tm.erase, Tm.appTy.injEq] at he
    exact ⟨RigidSpine.kind_erase hS hΓ hs₁ ht₁ hk₁ hk₁' he.1, fun _ => he.1, (fun h => by cases h)⟩
  | _, _, _, _, _, _, _, .right hγ hs₁ ht₁ hk₂ hk₂', hΓ, hn => by
    have J := hγ.sound hS hno hΓ hn
    have he := J.2.1 rfl
    simp only [Tm.erase, Tm.appTy.injEq] at he
    obtain ⟨h₁, h₂, _, _⟩ := hγ.regular hS hΓ
    cases h₁ with
    | appTy hf₁ ha₁ hA₁ =>
      cases h₂ with
      | appTy hf₂ ha₂ hA₂ =>
        have hf := RigidSpine.kind_erase hS hΓ hs₁ ht₁ hf₁ hf₂ he.1
        obtain ⟨_, hK₁⟩ := hf₁.regular hS hΓ
        obtain ⟨_, hK₂⟩ := hf₂.regular hS hΓ
        have hκ := (AppK.erase_eq (f := fun _ => .nom) (n := 1) (i₀ := 0) hA₁ hA₂ hK₁.isTy hK₂.isTy
          (.cons ha₁.isTy .nil) (.cons ha₂.isTy .nil) hf rfl (by simp [Tms.length])
          (DepRolesNom.nom _ _ _) (fun j a b ha hb _ => by
            cases j with
            | zero => simp [Tms.get?] at ha hb; subst ha hb; exact he.2
            | succ j => simp [Tms.get?] at ha)).2 0 _ _ rfl rfl
        rw [hk₂.unique ha₁, hk₂'.unique ha₂]
        exact ⟨hκ, fun _ => he.2, (fun h => by cases h)⟩
  | Γ, _, _, _, _, _, R, .inst (s := s) (κ₁ := κ₁) (κ₂ := κ₂) (t₁ := t₁) (t₂ := t₂) (u₁ := u₁)
      (u₂ := u₂) hγ hη hside, hΓ, hn => by
    have J := hγ.sound hS hno hΓ hn
    have Jη := hη.sound hS hno hΓ hn
    obtain ⟨h₁, h₂, _, _⟩ := hγ.regular hS hΓ
    obtain ⟨P₁, P, ht₁, ht₂, hx⟩ : ∃ P₁ P : Nat → Prop, IsTy P₁ t₁ ∧ IsTy P t₂ ∧
        ∀ i, P i → (sub1 (instArg s u₁) i).erase = (sub1 (instArg s u₂) i).erase := by
      cases s with
      | ty =>
        obtain ⟨_, _, _, hb₁, _⟩ := TyK.inv_forAllTy h₁
        obtain ⟨_, _, _, hb₂, _⟩ := TyK.inv_forAllTy h₂
        refine ⟨_, _, hb₁.isTy, hb₂.isTy, fun i _ => ?_⟩
        cases i with
        | zero => exact Jη.2.1 rfl
        | succ i => rfl
      | co =>
        obtain ⟨_, _, _, _, _, _, _, _, hb₁, _⟩ := TyK.inv_forAllTyCo h₁
        obtain ⟨_, _, _, _, _, _, _, _, hb₂, _⟩ := TyK.inv_forAllTyCo h₂
        refine ⟨_, _, hb₁.isTy, hb₂.isTy, fun i hi => ?_⟩
        cases i with
        | zero =>
          obtain ⟨_, h⟩ := hi
          simp [Ctx.varEntry_cons_zero, Entry.shift_def] at h
        | succ i => rfl
      | id => exact (TyK.not_forAllTy_id h₁).elim
    obtain ⟨e₁, e₂⟩ := inst_erase ht₁ ht₂ hx
    refine ⟨J.1, fun hR => ?_, fun hR => ?_⟩
    · have he := J.2.1 hR
      simp only [Tm.erase, Tm.forAllTy.injEq, true_and] at he
      rw [e₁, e₂, he.2]
    · obtain ⟨t', he, hr⟩ := (J.2.2 hR).inv_forAllTy
      simp only [Tm.erase, Tm.forAllTy.injEq, true_and] at he
      rw [e₁, e₂, he.2]
      exact hr.subst _
  | _, _, _, _, _, _, _, .axiomInstCo hC _ _ _ _ _, _, _ => by rw [hno.coAxiom] at hC; cases hC
  | _, _, _, _, _, _, _, .kind h _ _, hΓ, hn =>
    ⟨rfl, fun _ => (h.sound hS hno hΓ hn).1, (fun h => by cases h)⟩
  | _, _, _, _, _, _, _, .sub h, hΓ, hn => by
    have J := h.sound hS hno hΓ hn
    exact ⟨J.1, (fun h => by cases h), fun _ => by rw [J.2.1 rfl]; exact .refl _⟩
  | _, _, _, _, _, _, _, .axiomRuleCo hM _ _ _ _ _ _, _, _ => by rw [hno.axRule] at hM; cases hM

theorem CosTy.sound (hS : WfSig S) (hno : NoAxioms S) :
    ∀ {Γ : Ctx} {γs ss ts : Tms} {κs' κs : List Tm} {Rs : List Role},
      CosTy S Γ .rel γs ss κs' Rs κs ts → WfCtx S Γ → Γ.NoCoAssumptions →
      ∀ (j : Nat) (R : Role) (a κa κb b : Tm), Rs[j]? = some R → ss.get? j = some a →
        κs'[j]? = some κa → κs[j]? = some κb → ts.get? j = some b → CoJ S R a κa κb b
  | _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | _, _, _, _, _, _, _, .cons h _, hΓ, hn, 0, _, _, _, _, _, hR, ha, hκa, hκb, hb => by
    simp only [List.getElem?_cons_zero, Tms.get?, Option.some.injEq] at hR ha hκa hκb hb
    subst hR ha hκa hκb hb
    exact h.sound hS hno hΓ hn
  | _, _, _, _, _, _, _, .cons _ hs, hΓ, hn, j + 1, _, _, _, _, _, hR, ha, hκa, hκb, hb => by
    simp only [List.getElem?_cons_succ, Tms.get?] at hR ha hκa hκb hb
    exact hs.sound hS hno hΓ hn j _ _ _ _ _ hR ha hκa hκb hb

end

/-! ## Consistency and type safety -/

theorem Tm.rhead_erase {t : Tm} {h : RHead} (ht : t.rhead? = some h) : t.erase.rhead? = some h := by
  cases t with
  | tyConApp T ts => cases T <;> first | exact ht | cases ht
  | forAllTy => exact ht
  | _ => cases ht

/-- Consistency: in a signature without coercion axioms, axiom rules or unsafe
coercions, a coercion usable at runtime relates types with the same rigid
head. -/
theorem consistent (hS : WfSig S) (hno : NoAxioms S) : Consistent S := by
  intro Γ γ t₁ κ₁ κ₂ t₂ R h₁ h₂ hΓ hn hγ hR ht₁ ht₂
  have J := hγ.sound hS hno hΓ hn
  have e₁ := Tm.rhead_erase ht₁
  have e₂ := Tm.rhead_erase ht₂
  cases R with
  | nom => rw [J.2.1 rfl, e₂] at e₁; exact Option.some.inj e₁.symm
  | rep => rw [(J.2.2 rfl).rhead, e₂] at e₁; exact Option.some.inj e₁.symm
  | ph => exact absurd rfl hR

/-- Type safety for signatures without coercion axioms, axiom rules or unsafe
coercions: a closed well-typed expression never reaches a stuck state. -/
theorem type_safety_of_no_axioms (hS : WfSig S) (hno : NoAxioms S) {e e' t : Tm}
    (h : HasType S [] e t) (hst : Steps S e e') : Value e' ∨ ∃ e'', Step S e' e'' :=
  type_safety hS (consistent hS hno) h hst

end DependentCore.FC
