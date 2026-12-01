import DependentCore.FC.Meta.Wf

/-!
# GHC Core: substitution for kinding and coercion typing

A single substitution lemma for the kinding and coercion judgments.  The
substitution `σ` maps the context `Γ₀` to `Δ₀` and is lifted over an arbitrary
extension `Θ`.  Well-typedness of `σ` is stated for all extensions of `Δ₀`, so
that no separate weakening lemma is needed: weakening is the special case where
`σ` is a shift (as in `DependentCore.Evidence.Meta.Substitution`).
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

/-! ## Modes -/

/-- The mode of a coercion variable of the given availability. -/
def Mode.ofAv (av : Bool) : Mode := if av then .rel else .irr

mutual

/-- Coercions checked at mode `rel` also check at `irr`. -/
theorem CoTy.toIrr {S : Sig} {Γ : Ctx} {m : Mode} {γ t₁ κ₁ κ₂ t₂ : Tm} {R : Role} :
    CoTy S Γ m γ t₁ κ₁ R κ₂ t₂ → CoTy S Γ .irr γ t₁ κ₁ R κ₂ t₂
  | .refl h => .refl h
  | .grefl h => .grefl h
  | .greflCo h₁ h₂ => .greflCo h₁ h₂.toIrr
  | .funCo h₁ h₂ => .funCo h₁.toIrr h₂.toIrr
  | .tyConAppCo h₁ h₂ h₃ h₄ h₅ h₆ => .tyConAppCo h₁ h₂ h₃ h₄.toIrr h₅ h₆
  | .appCo h₁ h₂ h₃ h₄ => .appCo h₁.toIrr h₂.toIrr h₃ h₄
  | .forAllCoTy h₁ h₂ h₃ h₄ => .forAllCoTy h₁.toIrr h₂.toIrr h₃ h₄
  | .forAllCoCo e₁ e₂ h₁ h₂ h₃ h₄ => .forAllCoCo e₁ e₂ h₁.toIrr h₂.toIrr h₃ h₄
  | .covar h₁ _ h₃ => .covar h₁ (fun h => nomatch h) h₃
  | .univUnsafe hu h₁ h₂ h₃ => .univUnsafe hu h₁.toIrr h₂ h₃
  | .univPhantom h₁ h₂ h₃ => .univPhantom h₁.toIrr h₂ h₃
  | .univIrrel h₁ h₂ h₃ => .univIrrel h₁.toIrr h₂ h₃
  | .sym h => .sym h.toIrr
  | .trans h₁ h₂ => .trans h₁.toIrr h₂.toIrr
  | .nthTyCon h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => .nthTyCon h₁.toIrr h₂ h₃ h₄ h₅ h₆ h₇ h₈
  | .nthForAll h₁ h₂ h₃ h₄ h₅ => .nthForAll h₁.toIrr h₂ h₃ h₄ h₅
  | .left h₁ h₂ h₃ h₄ h₅ => .left h₁.toIrr h₂ h₃ h₄ h₅
  | .right h₁ h₂ h₃ h₄ h₅ => .right h₁.toIrr h₂ h₃ h₄ h₅
  | .inst h₁ h₂ h₃ => .inst h₁.toIrr h₂.toIrr h₃
  | .axiomInstCo h₁ h₂ h₃ h₄ h₅ h₆ => .axiomInstCo h₁ h₂ h₃.toIrr h₄ h₅ h₆
  | .kind h₁ h₂ h₃ => .kind h₁.toIrr h₂ h₃
  | .sub h => .sub h.toIrr
  | .axiomRuleCo h₁ h₂ h₃ h₄ h₅ h₆ h₇ => .axiomRuleCo h₁ h₂ h₃ h₄.toIrr h₅ h₆ h₇

theorem CosTy.toIrr {S : Sig} {Γ : Ctx} {m : Mode} {γs ss ts : Tms} {κs' κs : List Tm}
    {Rs : List Role} :
    CosTy S Γ m γs ss κs' Rs κs ts → CosTy S Γ .irr γs ss κs' Rs κs ts
  | .nil => .nil
  | .cons h hs => .cons h.toIrr hs.toIrr

theorem AxArgs.toIrr {S : Sig} {Γ : Ctx} {m : Mode} {l r l' r' : List Tm}
    {bs : List (Role × Tm)} {γs : Tms} :
    AxArgs S Γ m l r bs γs l' r' → AxArgs S Γ .irr l r bs γs l' r'
  | .nil => .nil
  | .cons h hs => .cons h.toIrr hs.toIrr

end

theorem CoTy.ofAv {S : Sig} {Γ : Ctx} {av : Bool} {m : Mode} {γ t₁ κ₁ κ₂ t₂ : Tm} {R : Role}
    (h : CoTy S Γ (Mode.ofAv av) γ t₁ κ₁ R κ₂ t₂) (hm : m = .rel → av = true) :
    CoTy S Γ m γ t₁ κ₁ R κ₂ t₂ := by
  cases m with
  | rel => rw [hm rfl] at h; exact h
  | irr => exact h.toIrr

/-! ## Well-typed substitutions -/

/-- The conditions on the image `x` of a variable with entry `e`, for kinding
and coercion typing. -/
def EntryOkTy (S : Sig) (Γ : Ctx) (x : Tm) : Entry → Prop
  | .ty κ => TyK S Γ x κ
  | .co φ av => ∀ t₁ κ₁ R κ₂ t₂, φ.coParts? = some (t₁, κ₁, R, κ₂, t₂) →
      CoTy S Γ (Mode.ofAv av) x t₁ κ₁ R κ₂ t₂
  | _ => True

/-- `σ` is a well-typed substitution from `Γ₀` to `Δ₀` for kinding and coercion
typing, stable under extension of `Δ₀`. -/
def SubstOkTy (S : Sig) (Δ₀ : Ctx) (σ : Nat → Tm) (Γ₀ : Ctx) : Prop :=
  ∀ i e, Γ₀.varEntry i = some e → ∀ Θ : Ctx,
    EntryOkTy S (Θ ++ Δ₀) ((σ i).shift Θ.length) ((e.subst σ).shift Θ.length)

/-! ## Commutation lemmas -/

theorem Tm.shift1_subst_of {τ : Nat → Tm} (h : ∀ i, τ (i + 1) = .var (i + 1)) (x : Tm) :
    (x.shift 1).subst τ = x.shift 1 := by
  rw [Tm.shift, Tm.subst_ren]
  have : (τ ∘ fun x => x + 1) = Tm.var ∘ (fun x => x + 1) := by funext i; simp [Function.comp, h]
  rw [this, ← Tm.ren_eq_subst]

theorem castSub_subst (t₂ η : Tm) (n : Nat) (σ : Nat → Tm) :
    (t₂.subst (castSub η)).subst (upSubN (n + 1) σ) =
      (t₂.subst (upSubN (n + 1) σ)).subst (castSub (η.subst (upSubN n σ))) := by
  simp only [Tm.subst_subst]
  congr 1; funext i
  cases i with
  | zero =>
    simp only [Function.comp, castSub, Tm.subst]
    rw [Tm.shift_subst_shift η n 1 σ]; rfl
  | succ i =>
    simp only [Function.comp, castSub, Tm.subst]
    show upSubN (n + 1) σ (i + 1) = (upSubN (n + 1) σ (i + 1)).subst (castSub _)
    rw [show upSubN (n + 1) σ (i + 1) = (upSubN n σ i).shift 1 from upSubN_shift_comm n 1 σ i]
    exact (Tm.shift1_subst_of (τ := castSub _) (fun _ => rfl) _).symm

theorem coSub_subst (t₂ η : Tm) (n : Nat) (σ : Nat → Tm) :
    (t₂.subst (coSub η)).subst (upSubN (n + 1) σ) =
      (t₂.subst (upSubN (n + 1) σ)).subst (coSub (η.subst (upSubN n σ))) := by
  simp only [Tm.subst_subst]
  congr 1; funext i
  cases i with
  | zero =>
    simp only [Function.comp, coSub, Tm.subst]
    rw [Tm.shift_subst_shift η n 1 σ]; rfl
  | succ i =>
    simp only [Function.comp, coSub, Tm.subst]
    show upSubN (n + 1) σ (i + 1) = (upSubN (n + 1) σ (i + 1)).subst (coSub _)
    rw [show upSubN (n + 1) σ (i + 1) = (upSubN n σ i).shift 1 from upSubN_shift_comm n 1 σ i]
    exact (Tm.shift1_subst_of (τ := coSub _) (fun _ => rfl) _).symm

theorem instArg_subst {s : VarSort} {u : Tm} (σ : Nat → Tm)
    (h : s = .co → ∃ g, u = .coTy g) : (instArg s u).subst σ = instArg s (u.subst σ) := by
  cases s with
  | ty => rfl
  | id => rfl
  | co => obtain ⟨g, rfl⟩ := h rfl; rfl

theorem AppK.subst {ts : Tms} {κs : List Tm} {κ κ' : Tm} (σ : Nat → Tm) :
    AppK ts κs κ κ' → AppK (ts.subst σ) (κs.map (·.subst σ)) (κ.subst σ) (κ'.subst σ)
  | .nil => .nil
  | .arrow h => .arrow (h.subst σ)
  | .forAll (κ₂ := κ₂) (t := t) h => by
    refine .forAll ?_
    rw [← Tm.subst1_subst]; exact h.subst σ

theorem Tms.toList_subst (σ : Nat → Tm) : ∀ ts : Tms, (ts.subst σ).toList = ts.toList.map (·.subst σ)
  | .nil => rfl
  | .cons t ts => by simp [Tms.subst, Tms.toList, Tms.toList_subst σ ts]

theorem Tms.ofList_map_subst (σ : Nat → Tm) : ∀ ts : List Tm,
    Tms.ofList (ts.map (·.subst σ)) = (Tms.ofList ts).subst σ
  | [] => rfl
  | t :: ts => by simp [Tms.ofList, Tms.subst, Tms.ofList_map_subst σ ts]

theorem Tms.length_ofList : ∀ ts : List Tm, (Tms.ofList ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [Tms.ofList, Tms.length, Tms.length_ofList ts]

theorem Tms.length_toList : ∀ ts : Tms, ts.toList.length = ts.length
  | .nil => rfl
  | .cons _ ts => by simp [Tms.toList, Tms.length, Tms.length_toList ts]

theorem AxArgs.length {S : Sig} {Γ : Ctx} {m : Mode} {l r l' r' : List Tm}
    {bs : List (Role × Tm)} {γs : Tms} :
    AxArgs S Γ m l r bs γs l' r' → l'.length = l.length + bs.length ∧ r'.length = r.length + bs.length
  | .nil => by simp
  | .cons _ h => by
    obtain ⟨h₁, h₂⟩ := h.length
    simp only [List.length_append, List.length_cons, List.length_nil] at h₁ h₂ ⊢
    exact ⟨by omega, by omega⟩



/-! ## Variables -/

theorem EntryOkTy.var {S : Sig} {Γ : Ctx} {i : Nat} {e : Entry} (h : Γ.varEntry i = some e) :
    EntryOkTy S Γ (.var i) e := by
  cases e with
  | ty κ => exact TyK.var h
  | co φ av =>
    intro t₁ κ₁ R κ₂ t₂ hφ
    exact CoTy.covar h (fun hm => by cases av <;> simp_all [Mode.ofAv]) hφ
  | id => trivial
  | label => trivial

theorem lookup_substGen {S : Sig} {Δ₀ Γ₀ Θ : Ctx} {σ : Nat → Tm} {i : Nat} {e : Entry}
    (hσ : SubstOkTy S Δ₀ σ Γ₀) (h : (Θ ++ Γ₀).varEntry i = some e) :
    EntryOkTy S (Ctx.substN σ Θ ++ Δ₀) (upSubN Θ.length σ i) (e.subst (upSubN Θ.length σ)) := by
  rcases Nat.lt_or_ge i Θ.length with hi | hi
  · rw [Ctx.varEntry_append_lt _ _ hi] at h
    rw [upSubN_lt σ hi]
    apply EntryOkTy.var
    rw [Ctx.varEntry_append_lt _ _ (by simpa using hi), Ctx.varEntry_substN, h]; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + Θ.length := ⟨i - Θ.length, by omega⟩
    rw [Ctx.varEntry_append_ge] at h
    obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.1 h
    have := hσ j e₀ he₀ (Ctx.substN σ Θ)
    rw [Ctx.length_substN] at this
    rw [upSubN_add, Entry.shift_subst_upSubN]
    exact this

theorem binderKind_subst (s : VarSort) (σ : Nat → Tm) : (binderKind s).subst σ = binderKind s := by
  cases s <;> rfl

theorem Tms.get?_subst (σ : Nat → Tm) : ∀ (ts : Tms) (i : Nat) {t : Tm}, ts.get? i = some t →
    (ts.subst σ).get? i = some (t.subst σ)
  | .nil, _, _, h => nomatch h
  | .cons _ _, 0, _, h => by cases h; rfl
  | .cons _ ts, i + 1, _, h => Tms.get?_subst σ ts i h

theorem RigidSpine.subst (σ : Nat → Tm) {t : Tm} : RigidSpine t → RigidSpine (t.subst σ)
  | .tyConApp T ts => .tyConApp T _
  | .appTy u h => .appTy _ (h.subst σ)

theorem NoConflict.subst {S : Sig} (hS : WfSig S) {ax : CoAxiom} {ss : List Tm} {ind : Nat}
    (σ : Nat → Tm) (h : NoConflict S ax ss ind) : NoConflict S ax (ss.map (·.subst σ)) ind := by
  intro j b b' hj hb hb'
  rcases h j b b' hj hb hb' with h | h | h
  · exact .inl (hS.apart_subst _ _ σ h)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem branch_lhs_subst {b : AxBranch} (hb : b.Closed) {l : List Tm} (hl : l.length = b.binders.length)
    (σ : Nat → Tm) :
    (b.lhs.map (·.subst (substOfList l))).map (·.subst σ) =
      b.lhs.map (·.subst (substOfList (l.map (·.subst σ)))) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro t ht
  exact (hb.lhs t ht |>.mono (by omega) : t.ClosedUnder l.length).substOfList_subst σ

section

variable {S : Sig} {Δ₀ Γ₀ : Ctx} {σ : Nat → Tm}

mutual

theorem TyK.substGen (hS : WfSig S) (hσ : SubstOkTy S Δ₀ σ Γ₀) {Γ : Ctx} {t κ : Tm} :
    TyK S Γ t κ → ∀ Θ, Γ = Θ ++ Γ₀ →
      TyK S (Ctx.substN σ Θ ++ Δ₀) (t.subst (upSubN Θ.length σ)) (κ.subst (upSubN Θ.length σ))
  | .var (κ := κ) h, Θ, e => by
    have := lookup_substGen (Θ := Θ) (e := .ty κ) hσ (e ▸ h)
    exact this
  | .appTy h₁ h₂ h₃, Θ, e =>
    .appTy (h₁.substGen hS hσ Θ e) (h₂.substGen hS hσ Θ e) (h₃.subst _)
  | .tyConApp hT hl hts hk, Θ, e => by
    have := hk.subst (upSubN Θ.length σ)
    rw [(hS.tyConKind_closed hT).subst_closed] at this
    exact .tyConApp hT (by simpa [Tms.length_subst] using hl) (hts.substGen hS hσ Θ e) this
  | .forAllTy (κ := κ) (r := r) h₁ h₂ h₃, Θ, e => by
    have ih₂ := h₂.substGen hS hσ (.ty κ :: Θ) (by rw [e]; rfl)
    have ih₁ := h₁.substGen hS hσ Θ e
    simp only [Tm.typeOf_subst, List.length_cons] at ih₂
    rw [Tm.shift_subst_shift r Θ.length 1 σ] at ih₂
    exact .forAllTy ih₁ ih₂ (h₃.substGen hS hσ Θ e)
  | .forAllTyCo (φ := φ) (r := r) hφ h₁ h₂ h₃, Θ, e => by
    have ih₂ := h₂.substGen hS hσ (.co φ false :: Θ) (by rw [e]; rfl)
    have ih₁ := h₁.substGen hS hσ Θ e
    simp only [Tm.typeOf_subst, List.length_cons] at ih₂
    rw [Tm.shift_subst_shift r Θ.length 1 σ] at ih₂
    exact .forAllTyCo (by rw [hφ]; rfl) ih₁ ih₂ (h₃.substGen hS hσ Θ e)
  | .lit, Θ, _ => by
    rw [(hS.litKind_closed _).subst_closed]; exact .lit
  | .castTy h₁ h₂, Θ, e => .castTy (h₁.substGen hS hσ Θ e) (h₂.substGen hS hσ Θ e)
  | .coTy h₁ h₂ h₃, Θ, e =>
    .coTy (h₁.substGen hS hσ Θ e) (h₂.substGen hS hσ Θ e) (h₃.substGen hS hσ Θ e)
  | .coTyRep h₁ h₂ h₃, Θ, e =>
    .coTyRep (h₁.substGen hS hσ Θ e) (h₂.substGen hS hσ Θ e) (h₃.substGen hS hσ Θ e)

theorem TysK.substGen (hS : WfSig S) (hσ : SubstOkTy S Δ₀ σ Γ₀) {Γ : Ctx} {ts : Tms}
    {κs : List Tm} :
    TysK S Γ ts κs → ∀ Θ, Γ = Θ ++ Γ₀ →
      TysK S (Ctx.substN σ Θ ++ Δ₀) (ts.subst (upSubN Θ.length σ))
        (κs.map (·.subst (upSubN Θ.length σ)))
  | .nil, _, _ => .nil
  | .cons h hs, Θ, e => .cons (h.substGen hS hσ Θ e) (hs.substGen hS hσ Θ e)

theorem CoTy.substGen (hS : WfSig S) (hσ : SubstOkTy S Δ₀ σ Γ₀) {Γ : Ctx} {m : Mode}
    {γ t₁ κ₁ κ₂ t₂ : Tm} {R : Role} :
    CoTy S Γ m γ t₁ κ₁ R κ₂ t₂ → ∀ Θ, Γ = Θ ++ Γ₀ →
      CoTy S (Ctx.substN σ Θ ++ Δ₀) m (γ.subst (upSubN Θ.length σ))
        (t₁.subst (upSubN Θ.length σ)) (κ₁.subst (upSubN Θ.length σ)) R
        (κ₂.subst (upSubN Θ.length σ)) (t₂.subst (upSubN Θ.length σ))
  | .refl h, Θ, e => .refl (h.substGen hS hσ Θ e)
  | .grefl h, Θ, e => .grefl (h.substGen hS hσ Θ e)
  | .greflCo h₁ h₂, Θ, e => .greflCo (h₁.substGen hS hσ Θ e) (h₂.substGen hS hσ Θ e)
  | .funCo h₁ h₂, Θ, e => .funCo (h₁.substGen hS hσ Θ e) (h₂.substGen hS hσ Θ e)
  | .tyConAppCo (γs := γs) h₁ h₂ h₃ h₄ h₅ h₆, Θ, e => by
    have ih := h₄.substGen hS hσ Θ e
    have h₅' := h₅.subst (upSubN Θ.length σ)
    have h₆' := h₆.subst (upSubN Θ.length σ)
    rw [(hS.tyConKind_closed h₂).subst_closed] at h₅' h₆'
    refine .tyConAppCo h₁ h₂ (by simpa [Tms.length_subst] using h₃) ?_ h₅' h₆'
    rw [Tms.length_subst]; exact ih
  | .appCo h₁ h₂ h₃ h₄, Θ, e =>
    .appCo (h₁.substGen hS hσ Θ e) (h₂.substGen hS hσ Θ e) (h₃.subst _) (h₄.subst _)
  | .forAllCoTy (η := η) (κ₁ := κ₁) (t₂ := t₂) (r₁ := r₁) (r₂ := r₂) h₁ h₂ h₃ h₄, Θ, e => by
    have ih₂ := h₂.substGen hS hσ (.ty κ₁ :: Θ) (by rw [e]; rfl)
    have ih₁ := h₁.substGen hS hσ Θ e
    simp only [Tm.typeOf_subst, List.length_cons] at ih₂
    rw [Tm.shift_subst_shift r₁ Θ.length 1 σ, Tm.shift_subst_shift r₂ Θ.length 1 σ] at ih₂
    have := CoTy.forAllCoTy ih₁ ih₂ (h₃.substGen hS hσ Θ e) (h₄.substGen hS hσ Θ e)
    simp only [Tm.subst, Tm.typeOf_subst] at this ⊢
    rw [← castSub_subst] at this
    exact this
  | .forAllCoCo (η := η) (κ₁ := κ₁) (t₂ := t₂) (r₁ := r₁) (r₂ := r₂) e₁ e₂ h₁ h₂ h₃ h₄, Θ, e => by
    have ih₂ := h₂.substGen hS hσ (.co κ₁ false :: Θ) (by rw [e]; rfl)
    have ih₁ := h₁.substGen hS hσ Θ e
    simp only [Tm.typeOf_subst, List.length_cons] at ih₂
    rw [Tm.shift_subst_shift r₁ Θ.length 1 σ, Tm.shift_subst_shift r₂ Θ.length 1 σ] at ih₂
    have := CoTy.forAllCoCo (by rw [e₁]; rfl) (by rw [e₂]; rfl) ih₁ ih₂
      (h₃.substGen hS hσ Θ e) (h₄.substGen hS hσ Θ e)
    simp only [Tm.subst, Tm.typeOf_subst] at this ⊢
    rw [← coSub_subst] at this
    exact this
  | .covar h hm hφ, Θ, e => by
    have := lookup_substGen hσ (e ▸ h)
    exact (this _ _ _ _ _ (Tm.coParts?_subst _ hφ)).ofAv hm
  | .univUnsafe hu h₁ h₂ h₃, Θ, e =>
    .univUnsafe hu (h₁.substGen hS hσ Θ e) (h₂.substGen hS hσ Θ e) (h₃.substGen hS hσ Θ e)
  | .univPhantom h₁ h₂ h₃, Θ, e =>
    .univPhantom (h₁.substGen hS hσ Θ e) (h₂.substGen hS hσ Θ e) (h₃.substGen hS hσ Θ e)
  | .univIrrel h₁ h₂ h₃, Θ, e =>
    .univIrrel (h₁.substGen hS hσ Θ e) (h₂.substGen hS hσ Θ e) (h₃.substGen hS hσ Θ e)
  | .sym h, Θ, e => .sym (h.substGen hS hσ Θ e)
  | .trans h₁ h₂, Θ, e => .trans (h₁.substGen hS hσ Θ e) (h₂.substGen hS hσ Θ e)
  | .nthTyCon h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, Θ, e =>
    .nthTyCon (h₁.substGen hS hσ Θ e) h₂ (by simp [Tms.length_subst, h₃])
      (Tms.get?_subst _ _ _ h₄) (Tms.get?_subst _ _ _ h₅)
      (h₆.substGen hS hσ Θ e) (h₇.substGen hS hσ Θ e) h₈
  | .nthForAll (s := s) h₁ h₂ hK h₃ h₄, Θ, e => by
    have k₁ := h₁.substGen hS hσ Θ e
    have k₃ := h₃.substGen hS hσ Θ e
    have k₄ := h₄.substGen hS hσ Θ e
    subst hK
    rw [binderKind_subst] at k₃ k₄ ⊢
    exact .nthForAll k₁ h₂ rfl k₃ k₄
  | .left h₁ h₂ h₃ h₄ h₅, Θ, e =>
    .left (h₁.substGen hS hσ Θ e) (h₂.subst _) (h₃.subst _) (h₄.substGen hS hσ Θ e)
      (h₅.substGen hS hσ Θ e)
  | .right h₁ h₂ h₃ h₄ h₅, Θ, e =>
    .right (h₁.substGen hS hσ Θ e) (h₂.subst _) (h₃.subst _) (h₄.substGen hS hσ Θ e)
      (h₅.substGen hS hσ Θ e)
  | .inst (s := s) (t₁ := t₁) (t₂ := t₂) (u₁ := u₁) (u₂ := u₂) h₁ h₂ h₃, Θ, e => by
    have := CoTy.inst (h₁.substGen hS hσ Θ e) (h₂.substGen hS hσ Θ e) (fun hs => by
      obtain ⟨⟨g₁, rfl⟩, ⟨g₂, rfl⟩⟩ := h₃ hs
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩)
    rw [Tm.subst1_subst, Tm.subst1_subst, instArg_subst _ (fun hs => (h₃ hs).1),
      instArg_subst _ (fun hs => (h₃ hs).2)]
    exact this
  | .axiomInstCo (b := b) (l := l) (r := r) h₁ h₂ h₃ h₄ h₅ h₆, Θ, e => by
    have hb : b.Closed := hS.axiom_closed _ _ h₁ b (List.mem_of_getElem? h₂)
    have hlen := h₃.length
    simp only [List.length_nil, Nat.zero_add] at hlen
    have ih₃ := h₃.substGen hS hσ Θ e (fun j R κ hj => by simpa using hb.binders j R κ hj) rfl
    have ih₅ := h₅.substGen hS hσ Θ e
    have ih₆ := h₆.substGen hS hσ Θ e
    simp only [List.map_nil] at ih₃
    have hl := branch_lhs_subst hb hlen.1 (upSubN Θ.length σ)
    have hr : (b.rhs.subst (substOfList r)).subst (upSubN Θ.length σ) =
        b.rhs.subst (substOfList (r.map (·.subst (upSubN Θ.length σ)))) :=
      (hb.rhs.mono (by omega) : b.rhs.ClosedUnder r.length).substOfList_subst _
    simp only [Tm.subst] at ih₅ ⊢
    rw [← Tms.ofList_map_subst, hl] at ih₅ ⊢
    rw [hr] at ih₆ ⊢
    exact .axiomInstCo h₁ h₂ ih₃ (hl ▸ h₄.subst hS _) ih₅ ih₆
  | .kind h₁ h₂ h₃, Θ, e =>
    .kind (h₁.substGen hS hσ Θ e) (h₂.substGen hS hσ Θ e) (h₃.substGen hS hσ Θ e)
  | .sub h, Θ, e => .sub (h.substGen hS hσ Θ e)
  | .axiomRuleCo (ts := ts) (ss := ss) (ss' := ss') h₁ h₂ h₃ h₄ h₅ h₆ h₇, Θ, e => by
    have h₅' := hS.coaxrProves_subst _ _ _ _ _ (upSubN Θ.length σ) h₅
    refine .axiomRuleCo h₁ (h₂.substGen hS hσ Θ e) (by simpa [Tms.length_subst] using h₃)
      (h₄.substGen hS hσ Θ e) ?_ (h₆.substGen hS hσ Θ e) (h₇.substGen hS hσ Θ e)
    rw [Tms.toList_subst, Tms.toList_subst, Tms.toList_subst, ← h₅']
    congr 1
    simp [List.zip_map]

theorem CosTy.substGen (hS : WfSig S) (hσ : SubstOkTy S Δ₀ σ Γ₀) {Γ : Ctx} {m : Mode}
    {γs ss ts : Tms} {κs' κs : List Tm} {Rs : List Role} :
    CosTy S Γ m γs ss κs' Rs κs ts → ∀ Θ, Γ = Θ ++ Γ₀ →
      CosTy S (Ctx.substN σ Θ ++ Δ₀) m (γs.subst (upSubN Θ.length σ))
        (ss.subst (upSubN Θ.length σ)) (κs'.map (·.subst (upSubN Θ.length σ))) Rs
        (κs.map (·.subst (upSubN Θ.length σ))) (ts.subst (upSubN Θ.length σ))
  | .nil, _, _ => .nil
  | .cons h hs, Θ, e => .cons (h.substGen hS hσ Θ e) (hs.substGen hS hσ Θ e)

theorem AxArgs.substGen (hS : WfSig S) (hσ : SubstOkTy S Δ₀ σ Γ₀) {Γ : Ctx} {m : Mode}
    {l r l' r' : List Tm} {bs : List (Role × Tm)} {γs : Tms} :
    AxArgs S Γ m l r bs γs l' r' → ∀ Θ, Γ = Θ ++ Γ₀ →
      (∀ j R (κ : Tm), bs[j]? = some (R, κ) → κ.ClosedUnder (l.length + j)) →
      l.length = r.length →
      AxArgs S (Ctx.substN σ Θ ++ Δ₀) m (l.map (·.subst (upSubN Θ.length σ)))
        (r.map (·.subst (upSubN Θ.length σ))) bs (γs.subst (upSubN Θ.length σ))
        (l'.map (·.subst (upSubN Θ.length σ))) (r'.map (·.subst (upSubN Θ.length σ)))
  | .nil, _, _, _, _ => .nil
  | .cons (κ := κ) h hs, Θ, e, hc, hlr => by
    have hκ : κ.ClosedUnder l.length := by simpa using hc 0 _ κ rfl
    have ih := h.substGen hS hσ Θ e
    rw [hκ.substOfList_subst, (hlr ▸ hκ : κ.ClosedUnder r.length).substOfList_subst] at ih
    have ih' := hs.substGen hS hσ Θ e (fun j R κ' hj => by
      have := hc (j + 1) R κ' (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this) (by simp [hlr])
    simp only [List.map_append, List.map_cons, List.map_nil] at ih'
    exact .cons ih ih'

end

end

end DependentCore.FC
