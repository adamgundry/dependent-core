import DependentCore.FC.Meta.Kinds

/-!
# GHC Core: context validity and regularity

Valid contexts, single substitutions, and regularity: the kinds of well-kinded
types are well-kinded, and the types related by a coercion are well-kinded.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

/-! ## Valid contexts -/

/-- `⊢ Γ ok`: each entry is well-formed in the context before it. -/
inductive WfCtx (S : Sig) : Ctx → Prop where
  | nil : WfCtx S []
  | ty {Γ : Ctx} {κ : Tm} : WfCtx S Γ → TyK S Γ κ Tm.star → WfCtx S (.ty κ :: Γ)
  | id {Γ : Ctx} {t l : Tm} : WfCtx S Γ → TyK S Γ t (Tm.typeOf l) → WfCtx S (.id t :: Γ)
  | co {Γ : Ctx} {φ t₁ κ₁ κ₂ t₂ : Tm} {R : Role} {av : Bool} :
      WfCtx S Γ → TyK S Γ φ Tm.coKind → φ.coParts? = some (t₁, κ₁, R, κ₂, t₂) →
      WfCtx S (.co φ av :: Γ)
  | label {Γ : Ctx} {I : Nat} {σ l : Tm} {av : Bool} :
      WfCtx S Γ → TyK S Γ σ (Tm.typeOf l) → WfCtx S (.label I σ av :: Γ)

/-- A well-formed entry. -/
def EntryWf (S : Sig) (Γ : Ctx) : Entry → Prop
  | .ty κ => TyK S Γ κ Tm.star
  | .id t => ∃ l, TyK S Γ t (Tm.typeOf l)
  | .co φ _ => TyK S Γ φ Tm.coKind ∧ ∃ t₁ κ₁ R κ₂ t₂, φ.coParts? = some (t₁, κ₁, R, κ₂, t₂)
  | .label _ σ _ => ∃ l, TyK S Γ σ (Tm.typeOf l)

theorem EntryWf.weaken1 (hS : WfSig S) {Γ : Ctx} {e : Entry} (h : EntryWf S Γ e) (x : Entry) :
    EntryWf S (x :: Γ) (e.shift 1) := by
  cases e with
  | ty κ => exact TyK.weaken1 hS h x
  | id t => obtain ⟨l, h⟩ := h; exact ⟨_, TyK.weaken1 hS h x⟩
  | co φ av =>
    obtain ⟨h, t₁, κ₁, R, κ₂, t₂, hφ⟩ := h
    exact ⟨TyK.weaken1 hS h x, _, _, _, _, _, Tm.coParts?_shift 1 hφ⟩
  | label I σ av => obtain ⟨l, h⟩ := h; exact ⟨_, TyK.weaken1 hS h x⟩

theorem WfCtx.lookup (hS : WfSig S) : ∀ {Γ : Ctx} {i : Nat} {e : Entry}, WfCtx S Γ →
    Γ.varEntry i = some e → EntryWf S Γ e
  | _, 0, _, .ty _ h, rfl => EntryWf.weaken1 (e := .ty _) hS h _
  | _, 0, _, .id _ h, rfl => EntryWf.weaken1 (e := .id _) hS ⟨_, h⟩ _
  | _, 0, _, .co _ h hφ, rfl => EntryWf.weaken1 (e := .co _ _) hS ⟨h, _, _, _, _, _, hφ⟩ _
  | _, 0, _, .label _ h, rfl => EntryWf.weaken1 (e := .label _ _ _) hS ⟨_, h⟩ _
  | _ :: Γ, i + 1, e, hΓ, h => by
    rw [Ctx.varEntry_cons_succ] at h
    obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.1 h
    have hΓ' : WfCtx S Γ := by cases hΓ <;> assumption
    exact (hΓ'.lookup hS he₀).weaken1 hS _

theorem EntryWf.sameTy (hS : WfSig S) {Γ Γ' : Ctx} {e : Entry} (h : EntryWf S Γ e)
    (hΓ : Γ.SameTy Γ') : EntryWf S Γ' e := by
  cases e with
  | ty κ => exact TyK.sameTy hS h hΓ
  | id t => obtain ⟨l, h⟩ := h; exact ⟨_, TyK.sameTy hS h hΓ⟩
  | co φ av => obtain ⟨h, hφ⟩ := h; exact ⟨TyK.sameTy hS h hΓ, hφ⟩
  | label I σ av => obtain ⟨l, h⟩ := h; exact ⟨_, TyK.sameTy hS h hΓ⟩

theorem Ctx.SameTy.cons {Γ Γ' : Ctx} (h : Γ.SameTy Γ') (e : Entry) :
    Ctx.SameTy (e :: Γ) (e :: Γ') := by
  constructor
  · intro i κ hi
    cases i with
    | zero => exact hi
    | succ i =>
      rw [Ctx.varEntry_cons_succ] at hi ⊢
      obtain ⟨e₀, he₀, h₀⟩ := Option.map_eq_some_iff.1 hi
      cases e₀ <;> simp [Entry.shift_def] at h₀
      subst h₀
      rw [h.1 _ _ he₀]; rfl
  · intro i φ av hi
    cases i with
    | zero => exact hi
    | succ i =>
      rw [Ctx.varEntry_cons_succ] at hi ⊢
      obtain ⟨e₀, he₀, h₀⟩ := Option.map_eq_some_iff.1 hi
      cases e₀ <;> simp [Entry.shift_def] at h₀
      obtain ⟨rfl, rfl⟩ := h₀
      rw [h.2 _ _ _ he₀]; rfl

theorem WfCtx.reset (hS : WfSig S) : ∀ {Γ : Ctx}, WfCtx S Γ → WfCtx S (Ctx.reset Γ)
  | _, .nil => .nil
  | _, .ty (Γ := Γ) h hκ =>
    .ty (WfCtx.reset hS h) (TyK.sameTy hS hκ (Ctx.sameTy_of_reset (Ctx.reset_reset Γ).symm))
  | _, .id (Γ := Γ) h ht =>
    .id (WfCtx.reset hS h) (TyK.sameTy hS ht (Ctx.sameTy_of_reset (Ctx.reset_reset Γ).symm))
  | _, .co (Γ := Γ) h hφ hp =>
    .co (WfCtx.reset hS h) (TyK.sameTy hS hφ (Ctx.sameTy_of_reset (Ctx.reset_reset Γ).symm)) hp
  | _, .label (Γ := Γ) h hσ =>
    .label (WfCtx.reset hS h) (TyK.sameTy hS hσ (Ctx.sameTy_of_reset (Ctx.reset_reset Γ).symm))

/-! ## Single substitution -/

/-- The substitution `[0 ↦ x]`. -/
def sub1 (x : Tm) : Nat → Tm
  | 0 => x
  | i + 1 => .var i

theorem Tm.subst1_eq (t x : Tm) : t.subst1 x = t.subst (sub1 x) := by
  simp only [Tm.subst1]; congr 1

theorem Entry.shift1_subst_sub1 (e : Entry) (x : Tm) : (e.shift 1).subst (sub1 x) = e := by
  cases e <;> simp only [Entry.shift_def, Entry.subst, ← Tm.subst1_eq, Tm.subst1_shift]

theorem SubstOkTy.sub1 {Γ : Ctx} {e₀ : Entry} {x : Tm}
    (hx : ∀ Θ : Ctx, EntryOkTy S (Θ ++ Γ) (x.shift Θ.length) (e₀.shift Θ.length)) :
    SubstOkTy S Γ (sub1 x) (e₀ :: Γ) := by
  intro i e he Θ
  cases i with
  | zero =>
    cases he
    rw [Entry.shift1_subst_sub1]; exact hx Θ
  | succ i =>
    rw [Ctx.varEntry_cons_succ] at he
    obtain ⟨e₁, he₁, rfl⟩ := Option.map_eq_some_iff.1 he
    rw [Entry.shift1_subst_sub1]
    apply EntryOkTy.var
    show (Θ ++ Γ).varEntry (i + Θ.length) = _
    rw [Ctx.varEntry_append_ge, he₁]; rfl

theorem TyK.subst1_ty (hS : WfSig S) {Γ : Ctx} {κ t K x : Tm} (h : TyK S (.ty κ :: Γ) t K)
    (hx : TyK S Γ x κ) : TyK S Γ (t.subst1 x) (K.subst1 x) := by
  have hσ : SubstOkTy S Γ (sub1 x) (.ty κ :: Γ) :=
    SubstOkTy.sub1 (e₀ := .ty κ) fun Θ => hx.weaken hS Θ
  have := h.substGen hS hσ [] rfl
  simpa [Ctx.substN, upSubN, ← Tm.subst1_eq] using this

theorem TyK.subst1_co (hS : WfSig S) {Γ : Ctx} {φ t K x t₁ κ₁ κ₂ t₂ : Tm} {R : Role} {av : Bool}
    (h : TyK S (.co φ av :: Γ) t K) (hφ : φ.coParts? = some (t₁, κ₁, R, κ₂, t₂))
    (hx : CoTy S Γ (Mode.ofAv av) x t₁ κ₁ R κ₂ t₂) : TyK S Γ (t.subst1 x) (K.subst1 x) := by
  have hσ : SubstOkTy S Γ (sub1 x) (.co φ av :: Γ) := by
    apply SubstOkTy.sub1 (e₀ := .co φ av)
    intro Θ t₁' κ₁' R' κ₂' t₂' hφ'
    rw [Tm.coParts?_ren _ hφ] at hφ'
    simp only [Option.some.injEq, Prod.mk.injEq] at hφ'
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hφ'
    exact hx.weaken hS Θ
  have := h.substGen hS hσ [] rfl
  simpa [Ctx.substN, upSubN, ← Tm.subst1_eq] using this

/-! ## Kinds of type constructors -/

theorem TyK.var0 {Γ : Ctx} {κ : Tm} : TyK S (.ty κ :: Γ) (.var 0) (κ.shift 1) := .var rfl

theorem TyK.coKind {Γ : Ctx} : TyK S Γ Tm.coKind Tm.star :=
  .tyConApp trivial (.inl fun h => h) .nil .nil

theorem WfSig.tyConKind_kind (hS : WfSig S) {Γ : Ctx} {T : TyCon} (hT : S.ValidTyCon T) :
    ∃ l, TyK S Γ (S.tyConKind T) (Tm.typeOf l) := by
  cases T with
  | fn =>
    refine ⟨Tm.lifted, .forAllTy (TyK.levity hS Γ) (.forAllTy (TyK.levity hS _) ?_ (TyK.lifted hS _))
      (TyK.lifted hS Γ)⟩
    refine TyK.arrow (TyK.lifted hS _) (TyK.lifted hS _) (TyK.typeOf (.var rfl))
      (TyK.arrow (TyK.lifted hS _) (TyK.lifted hS _) (TyK.typeOf (.var rfl)) (TyK.star hS _))
  | eq | eqRep =>
    refine ⟨Tm.lifted, .forAllTy (TyK.star hS Γ) (.forAllTy (TyK.star hS _) ?_ (TyK.lifted hS _))
      (TyK.lifted hS Γ)⟩
    exact TyK.arrow (TyK.lifted hS _) (TyK.lifted hS _) (.var rfl)
      (TyK.arrow (TyK.lifted hS _) (TyK.lifted hS _) (.var rfl) TyK.coKind)
  | type => exact ⟨_, TyK.arrow (TyK.lifted hS _) (TyK.lifted hS _) (TyK.levity hS _) (TyK.star hS _)⟩
  | coKind => exact ⟨_, TyK.star hS _⟩
  | alg N =>
    simp only [Sig.ValidTyCon] at hT
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hT
    have := (hS.tycon_kind N i hi).closed hS (hS.tycon_closed N i hi) (fun _ => rfl) Γ
    simp only [Sig.tyConKind, hi, Option.elim]
    exact ⟨_, this⟩
  | promoted K =>
    obtain ⟨l, hl⟩ := hS.datacon_kind K hT
    have hc := hS.dataConRepType_closed hT
    have := hl.weaken hS Γ
    rw [hc.shift_closed, List.append_nil, Tm.typeOf_shift] at this
    exact ⟨_, this⟩

/-- The result of applying a well-kinded kind is well-kinded. -/
theorem AppK.regular (hS : WfSig S) {Γ : Ctx} {ts : Tms} {κs : List Tm} {K κ : Tm} :
    AppK ts κs K κ → TysK S Γ ts κs → (∃ K', TyK S Γ K K') → ∃ K', TyK S Γ κ K'
  | .nil, _, hK => hK
  | .arrow h, .cons _ hts, ⟨_, hK⟩ => h.regular hS hts ⟨_, (TyK.inv_arrow hK).2.2.2.2⟩
  | .forAll (t := t) h, .cons ht hts, ⟨_, hK⟩ => by
    obtain ⟨r, he, -, hb, -⟩ := TyK.inv_forAllTy hK
    have := TyK.subst1_ty hS hb ht
    have e : (Tm.typeOf (r.shift 1)).subst1 t = Tm.typeOf r := by
      rw [Tm.subst1_eq, Tm.typeOf_subst, ← Tm.subst1_eq, Tm.subst1_shift]
    rw [e] at this
    exact h.regular hS hts ⟨_, this⟩

/-! ## The substitutions of `ForAllCo` -/

theorem Entry.shift1_subst_of {τ : Nat → Tm} (h : ∀ i, τ (i + 1) = .var (i + 1)) (e : Entry) :
    (e.shift 1).subst τ = e.shift 1 := by
  cases e <;> simp only [Entry.shift_def, Entry.subst, Tm.shift1_subst_of h]

theorem SubstOkTy.ofZero {Γ : Ctx} {e₁ e₂ : Entry} {τ : Nat → Tm} (h : ∀ i, τ (i + 1) = .var (i + 1))
    (h₀ : ∀ Θ : Ctx, EntryOkTy S (Θ ++ e₂ :: Γ) ((τ 0).shift Θ.length)
      (((e₁.shift 1).subst τ).shift Θ.length)) :
    SubstOkTy S (e₂ :: Γ) τ (e₁ :: Γ) := by
  intro i e he Θ
  cases i with
  | zero => cases he; exact h₀ Θ
  | succ i =>
    rw [Ctx.varEntry_cons_succ] at he
    obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.1 he
    rw [h, Entry.shift1_subst_of h]
    apply EntryOkTy.var
    show (Θ ++ e₂ :: Γ).varEntry (i + 1 + Θ.length) = _
    rw [Ctx.varEntry_append_ge, Ctx.varEntry_cons_succ, he₀]
    simp [Entry.shift_shift, Nat.add_comm]

theorem SubstOkTy.ofCastSub (hS : WfSig S) {Γ : Ctx} {m : Mode} {η κ₁ κ₂ : Tm}
    (hη : CoTy S Γ m η κ₁ Tm.star .nom Tm.star κ₂) :
    SubstOkTy S (.ty κ₂ :: Γ) (castSub η) (.ty κ₁ :: Γ) := by
  apply SubstOkTy.ofZero (τ := castSub η) (fun _ => rfl)
  intro Θ
  rw [Entry.shift1_subst_of (τ := castSub η) (fun _ => rfl)]
  have : TyK S (.ty κ₂ :: Γ) (.castTy (.var 0) (.sym (η.shift 1))) (κ₁.shift 1) :=
    .castTy .var0 (.sym (hη.toIrr.weaken1 hS _))
  exact this.weaken hS Θ

theorem SubstOkTy.ofCoSub (hS : WfSig S) {Γ : Ctx} {m : Mode} {η κ₁ κ₂ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Tm}
    (e₁ : κ₁ = Tm.eqTy a₁ b₁ c₁ d₁) (e₂ : κ₂ = Tm.eqTy a₂ b₂ c₂ d₂)
    (hη : CoTy S Γ m η κ₁ Tm.coKind .nom Tm.coKind κ₂) (hκ₁ : TyK S Γ κ₁ Tm.coKind)
    (hκ₂ : TyK S Γ κ₂ Tm.coKind) :
    SubstOkTy S (.co κ₂ false :: Γ) (coSub η) (.co κ₁ false :: Γ) := by
  subst e₁ e₂
  obtain ⟨-, ha₁, hb₁, hc₁, hd₁⟩ := hκ₁.inv_eqTy
  obtain ⟨-, ha₂, hb₂, hc₂, hd₂⟩ := hκ₂.inv_eqTy
  apply SubstOkTy.ofZero (τ := coSub η) (fun _ => rfl)
  intro Θ t₁ k₁ R k₂ t₂ hφ
  have e : ((Tm.eqTy a₁ b₁ c₁ d₁).shift 1).subst (coSub η) = (Tm.eqTy a₁ b₁ c₁ d₁).shift 1 :=
    Tm.shift1_subst_of (τ := coSub η) (fun _ => rfl) _
  change ((((Tm.eqTy a₁ b₁ c₁ d₁).shift 1).subst (coSub η)).shift Θ.length).coParts? = _ at hφ
  rw [e, Tm.shift_shift, Tm.eqTy_shift] at hφ
  simp only [Tm.eqTy, Tm.coParts?, Option.some.injEq, Prod.mk.injEq] at hφ
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hφ
  let Γ' : Ctx := .co (Tm.eqTy a₂ b₂ c₂ d₂) false :: Γ
  have hη' := hη.toIrr.weaken1 hS (.co (Tm.eqTy a₂ b₂ c₂ d₂) false)
  have hn₂ : CoTy S Γ' .irr (.nth .nom 2 (η.shift 1)) (c₁.shift 1) (a₁.shift 1) .nom (a₂.shift 1)
      (c₂.shift 1) :=
    .nthTyCon (T := .eq) hη' (by decide) rfl rfl rfl (hc₁.weaken1 hS _) (hc₂.weaken1 hS _) rfl
  have hn₃ : CoTy S Γ' .irr (.nth .nom 3 (η.shift 1)) (d₁.shift 1) (b₁.shift 1) .nom (b₂.shift 1)
      (d₂.shift 1) :=
    .nthTyCon (T := .eq) hη' (by decide) rfl rfl rfl (hd₁.weaken1 hS _) (hd₂.weaken1 hS _) rfl
  have hv : CoTy S Γ' .irr (.var 0) (c₂.shift 1) (a₂.shift 1) .nom (b₂.shift 1) (d₂.shift 1) :=
    .covar rfl (fun h => nomatch h) rfl
  have := (CoTy.trans (CoTy.trans hn₂ hv) (CoTy.sym hn₃)).weaken hS Θ
  simp only [Tm.shift_shift] at this
  exact this

/-! ## Regularity -/

theorem CosTy.length {Γ : Ctx} {m : Mode} {γs ss ts : Tms} {κs' κs : List Tm} {Rs : List Role} :
    CosTy S Γ m γs ss κs' Rs κs ts → ss.length = γs.length ∧ ts.length = γs.length
  | .nil => ⟨rfl, rfl⟩
  | .cons _ h => by obtain ⟨h₁, h₂⟩ := h.length; exact ⟨by simp [Tms.length, h₁], by simp [Tms.length, h₂]⟩

theorem TyK.inv_coTy {Γ : Ctx} {γ κ : Tm} (h : TyK S Γ (.coTy γ) κ) :
    ∃ t₁ κ₁ κ₂ t₂, (κ = Tm.eqTy κ₁ κ₂ t₁ t₂ ∧ CoTy S Γ .irr γ t₁ κ₁ .nom κ₂ t₂) ∨
      (κ = Tm.eqRepTy κ₁ κ₂ t₁ t₂ ∧ CoTy S Γ .irr γ t₁ κ₁ .rep κ₂ t₂) := by
  cases h with
  | coTy h => exact ⟨_, _, _, _, .inl ⟨rfl, h⟩⟩
  | coTyRep h => exact ⟨_, _, _, _, .inr ⟨rfl, h⟩⟩

theorem Tm.typeOf_shift_subst1 (r x : Tm) : (Tm.typeOf (r.shift 1)).subst1 x = Tm.typeOf r := by
  rw [Tm.subst1_eq, Tm.typeOf_subst, ← Tm.subst1_eq, Tm.subst1_shift]

theorem inst_side (hS : WfSig S) {Γ : Ctx} {s : VarSort} {κ t K u : Tm}
    (hf : TyK S Γ (.forAllTy s κ t) K) (hu : TyK S Γ u κ) (h : s = .co → ∃ g, u = .coTy g) :
    TyK S Γ (t.subst1 (instArg s u)) K := by
  cases s with
  | ty =>
    obtain ⟨r, rfl, -, hb, -⟩ := hf.inv_forAllTy
    have k := TyK.subst1_ty hS hb hu
    rwa [Tm.typeOf_shift_subst1] at k
  | co =>
    obtain ⟨g, rfl⟩ := h rfl
    obtain ⟨r, a, b, c, d, rfl, rfl, -, hb, -⟩ := hf.inv_forAllTyCo
    obtain ⟨_, _, _, _, ⟨e, hg⟩ | ⟨e, -⟩⟩ := hu.inv_coTy
    · simp only [Tm.eqTy, Tm.tyConApp.injEq, Tms.cons.injEq] at e
      obtain ⟨-, rfl, rfl, rfl, rfl, -⟩ := e
      have k := TyK.subst1_co hS hb rfl hg
      rwa [Tm.typeOf_shift_subst1] at k
    · simp [Tm.eqTy, Tm.eqRepTy] at e
  | id => exact (TyK.not_forAllTy_id hf).elim

/-- A well-kinded kind. -/
def KindOk (S : Sig) (Γ : Ctx) (κ : Tm) : Prop := ∃ K, TyK S Γ κ K

theorem KindOk.star {Γ : Ctx} {κ : Tm} (h : TyK S Γ κ Tm.star) : KindOk S Γ κ := ⟨_, h⟩

mutual

theorem TyK.regular (hS : WfSig S) {Γ : Ctx} {t κ : Tm} :
    TyK S Γ t κ → WfCtx S Γ → KindOk S Γ κ
  | .var h, hΓ => ⟨_, (hΓ.lookup hS h : TyK S Γ _ Tm.star)⟩
  | .appTy h₁ hk₂ h₃, hΓ => h₃.regular hS (.cons hk₂ .nil) (h₁.regular hS hΓ)
  | .tyConApp hT _ hts hk, _ => hk.regular hS hts (let ⟨_, h⟩ := hS.tyConKind_kind (Γ := _) hT; ⟨_, h⟩)
  | .forAllTy _ _ hr, _ => ⟨_, hr.typeOf⟩
  | .forAllTyCo _ _ _ hr, _ => ⟨_, hr.typeOf⟩
  | .lit, _ => ⟨_, (hS.litKind_kind _).closed hS (hS.litKind_closed _) (fun _ => rfl) _⟩
  | .castTy _ hγ, hΓ => ⟨_, (hγ.regular hS hΓ).2.1⟩
  | .coTy hγ h₁ h₂, hΓ =>
    ⟨_, TyK.eqTy h₁ h₂ (hγ.regular hS hΓ).1 (hγ.regular hS hΓ).2.1⟩
  | .coTyRep hγ h₁ h₂, hΓ =>
    ⟨_, TyK.eqRepTy h₁ h₂ (hγ.regular hS hΓ).1 (hγ.regular hS hΓ).2.1⟩

/-- Regularity of coercions: the related types are well-kinded, at well-kinded
kinds. -/
theorem CoTy.regular (hS : WfSig S) {Γ : Ctx} {m : Mode} {γ t₁ κ₁ κ₂ t₂ : Tm} {R : Role} :
    CoTy S Γ m γ t₁ κ₁ R κ₂ t₂ → WfCtx S Γ →
      TyK S Γ t₁ κ₁ ∧ TyK S Γ t₂ κ₂ ∧ KindOk S Γ κ₁ ∧ KindOk S Γ κ₂
  | .refl h, hΓ => ⟨h, h, h.regular hS hΓ, h.regular hS hΓ⟩
  | .grefl h, hΓ => ⟨h, h, h.regular hS hΓ, h.regular hS hΓ⟩
  | .greflCo h₁ h₂, hΓ =>
    ⟨h₁, .castTy h₁ h₂.toIrr, h₁.regular hS hΓ, .star (h₂.regular hS hΓ).2.1⟩
  | .funCo h₁ h₂, hΓ => by
    obtain ⟨a₁, b₁, ⟨_, ka₁⟩, ⟨_, kb₁⟩⟩ := h₁.regular hS hΓ
    obtain ⟨a₂, b₂, ⟨_, ka₂⟩, ⟨_, kb₂⟩⟩ := h₂.regular hS hΓ
    exact ⟨TyK.arrow ka₁.inv_typeOf.2 ka₂.inv_typeOf.2 a₁ a₂,
      TyK.arrow kb₁.inv_typeOf.2 kb₂.inv_typeOf.2 b₁ b₂, .star (TyK.star hS Γ),
      .star (TyK.star hS Γ)⟩
  | .tyConAppCo _ hT hsat hcos hk' hk, hΓ => by
    have ⟨hss, hts⟩ := hcos.regular hS hΓ
    have ⟨l₁, l₂⟩ := hcos.length
    have hK : KindOk S Γ (S.tyConKind _) := let ⟨_, h⟩ := hS.tyConKind_kind (Γ := Γ) hT; ⟨_, h⟩
    exact ⟨.tyConApp hT (by rwa [l₁]) hss hk', .tyConApp hT (by rwa [l₂]) hts hk,
      hk'.regular hS hss hK, hk.regular hS hts hK⟩
  | .appCo h₁ h₂ h₃ h₄, hΓ => by
    have r₁ := h₁.regular hS hΓ
    have r₂ := h₂.regular hS hΓ
    exact ⟨.appTy r₁.1 r₂.1 h₃, .appTy r₁.2.1 r₂.2.1 h₄,
      h₃.regular hS (.cons r₂.1 .nil) r₁.2.2.1, h₄.regular hS (.cons r₂.2.1 .nil) r₁.2.2.2⟩
  | .forAllCoTy (κ₁ := κ₁) (t₂ := t₂) (r₂ := r₂) h₁ h₂ h₃ h₄, hΓ => by
    obtain ⟨hκ₁, hκ₂, -, -⟩ := h₁.regular hS hΓ
    obtain ⟨ht₁, ht₂, -, -⟩ := h₂.regular hS (hΓ.ty hκ₁)
    refine ⟨.forAllTy hκ₁ ht₁ h₃, .forAllTy hκ₂ ?_ h₄, .star h₃.typeOf, .star h₄.typeOf⟩
    have := ht₂.substGen hS (SubstOkTy.ofCastSub hS h₁) [] rfl
    simp only [Ctx.substN, upSubN, List.nil_append, List.length_nil, Tm.typeOf_subst] at this
    rwa [Tm.shift1_subst_of (τ := castSub _) (fun _ => rfl)] at this
  | .forAllCoCo (κ₁ := κ₁) (t₂ := t₂) (r₂ := r₂) e₁ e₂ h₁ h₂ h₃ h₄, hΓ => by
    obtain ⟨hκ₁, hκ₂, -, -⟩ := h₁.regular hS hΓ
    have hΓ' : WfCtx S (.co κ₁ false :: Γ) := .co hΓ hκ₁ (by rw [e₁]; rfl)
    obtain ⟨ht₁, ht₂, -, -⟩ := h₂.regular hS hΓ'
    refine ⟨.forAllTyCo e₁ hκ₁ ht₁ h₃, .forAllTyCo e₂ hκ₂ ?_ h₄, .star h₃.typeOf,
      .star h₄.typeOf⟩
    have := ht₂.substGen hS (SubstOkTy.ofCoSub hS e₁ e₂ h₁ hκ₁ hκ₂) [] rfl
    simp only [Ctx.substN, upSubN, List.nil_append, List.length_nil, Tm.typeOf_subst] at this
    rwa [Tm.shift1_subst_of (τ := coSub _) (fun _ => rfl)] at this
  | .covar h _ hφ, hΓ => by
    have ⟨hφ', _⟩ := (hΓ.lookup hS h : EntryWf S Γ (.co _ _))
    have := hφ'.inv_coParts hφ
    exact ⟨this.2.2.2.1, this.2.2.2.2, .star this.2.1, .star this.2.2.1⟩
  | .univUnsafe _ h₁ h₂ h₃, hΓ =>
    ⟨h₂, h₃, .star (h₁.regular hS hΓ).1, .star (h₁.regular hS hΓ).2.1⟩
  | .univPhantom h₁ h₂ h₃, hΓ =>
    ⟨h₂, h₃, .star (h₁.regular hS hΓ).1, .star (h₁.regular hS hΓ).2.1⟩
  | .univIrrel h₁ h₂ h₃, hΓ =>
    ⟨h₂, h₃, ⟨_, (h₁.regular hS hΓ).1⟩, ⟨_, (h₁.regular hS hΓ).2.1⟩⟩
  | .sym h, hΓ => by
    have r := h.regular hS hΓ
    exact ⟨r.2.1, r.1, r.2.2.2, r.2.2.1⟩
  | .trans h₁ h₂, hΓ => by
    have r₁ := h₁.regular hS hΓ
    have r₂ := h₂.regular hS hΓ
    exact ⟨r₁.1, r₂.2.1, r₁.2.2.1, r₂.2.2.2⟩
  | .nthTyCon _ _ _ _ _ h₆ h₇ _, hΓ => ⟨h₆, h₇, h₆.regular hS hΓ, h₇.regular hS hΓ⟩
  | .nthForAll (s := s) _ _ hK h₃ h₄, hΓ => by
    subst hK
    have : KindOk S Γ (binderKind s) := by cases s <;> exact ⟨_, by first | exact TyK.star hS Γ | exact TyK.coKind⟩
    exact ⟨h₃, h₄, this, this⟩
  | .left _ _ _ h₄ h₅, hΓ => ⟨h₄, h₅, h₄.regular hS hΓ, h₅.regular hS hΓ⟩
  | .right _ _ _ h₄ h₅, hΓ => ⟨h₄, h₅, h₄.regular hS hΓ, h₅.regular hS hΓ⟩
  | .inst h₁ h₂ h₃, hΓ => by
    have ⟨hf₁, hf₂, k₃, k₄⟩ := h₁.regular hS hΓ
    obtain ⟨hu₁, hu₂, -, -⟩ := h₂.regular hS hΓ
    exact ⟨inst_side hS hf₁ hu₁ fun h => (h₃ h).1, inst_side hS hf₂ hu₂ fun h => (h₃ h).2, k₃, k₄⟩
  | .axiomInstCo _ _ _ _ h₅ h₆, hΓ => ⟨h₅, h₆, h₅.regular hS hΓ, h₆.regular hS hΓ⟩
  | .kind _ h₂ h₃, _ => ⟨h₂, h₃, .star (TyK.star hS _), .star (TyK.star hS _)⟩
  | .sub h, hΓ => h.regular hS hΓ
  | .axiomRuleCo _ _ _ _ _ h₆ h₇, hΓ => ⟨h₆, h₇, h₆.regular hS hΓ, h₇.regular hS hΓ⟩

theorem CosTy.regular (hS : WfSig S) {Γ : Ctx} {m : Mode} {γs ss ts : Tms} {κs' κs : List Tm}
    {Rs : List Role} :
    CosTy S Γ m γs ss κs' Rs κs ts → WfCtx S Γ → TysK S Γ ss κs' ∧ TysK S Γ ts κs
  | .nil, _ => ⟨.nil, .nil⟩
  | .cons h hs, hΓ =>
    ⟨.cons (h.regular hS hΓ).1 (hs.regular hS hΓ).1, .cons (h.regular hS hΓ).2.1 (hs.regular hS hΓ).2⟩

end

end DependentCore.FC
