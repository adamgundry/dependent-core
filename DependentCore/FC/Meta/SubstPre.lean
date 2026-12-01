import DependentCore.FC.Meta.SubstTy

/-!
# GHC Core: preliminaries for the substitution lemma for expressions

Changing the context of kinding and coercion typing (only type and coercion
variables matter), well-typed substitutions for expressions, and substitution
into the auxiliary constructions of the expression rules.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

/-! ## Changing the context of kinding and coercion typing -/

/-- Two contexts with the same type and coercion variables. -/
def Ctx.SameTy (Γ Γ' : Ctx) : Prop :=
  (∀ i κ, Γ.varEntry i = some (.ty κ) → Γ'.varEntry i = some (.ty κ)) ∧
  (∀ i φ av, Γ.varEntry i = some (.co φ av) → Γ'.varEntry i = some (.co φ av))

theorem Ctx.SameTy.substOkTy {S : Sig} {Γ Γ' : Ctx} (h : Γ.SameTy Γ') :
    SubstOkTy S Γ' Tm.var Γ := by
  intro i e he Θ
  have hv : ∀ e', Γ'.varEntry i = some e' →
      EntryOkTy S (Θ ++ Γ') ((Tm.var i).shift Θ.length) ((e'.subst Tm.var).shift Θ.length) := by
    intro e' he'
    have : (e'.subst Tm.var) = e' := by cases e' <;> simp [Entry.subst, Tm.subst_var]
    rw [this]
    apply EntryOkTy.var
    show (Θ ++ Γ').varEntry (i + Θ.length) = _
    rw [Ctx.varEntry_append_ge, he']; rfl
  cases e with
  | ty κ => exact hv _ (h.1 i κ he)
  | co φ av => exact hv _ (h.2 i φ av he)
  | id => trivial
  | label => trivial

theorem TyK.sameTy {S : Sig} (hS : WfSig S) {Γ Γ' : Ctx} {t κ : Tm} (h : TyK S Γ t κ)
    (hΓ : Γ.SameTy Γ') : TyK S Γ' t κ := by
  have := h.substGen hS hΓ.substOkTy [] rfl
  simpa [Ctx.substN, upSubN, Tm.subst_var] using this

theorem CoTy.sameTy {S : Sig} (hS : WfSig S) {Γ Γ' : Ctx} {m : Mode} {γ t₁ κ₁ κ₂ t₂ : Tm}
    {R : Role} (h : CoTy S Γ m γ t₁ κ₁ R κ₂ t₂) (hΓ : Γ.SameTy Γ') :
    CoTy S Γ' m γ t₁ κ₁ R κ₂ t₂ := by
  have := h.substGen hS hΓ.substOkTy [] rfl
  simpa [Ctx.substN, upSubN, Tm.subst_var] using this

theorem Ctx.sameTy_of_reset {Γ Γ' : Ctx} (h : Ctx.reset Γ = Ctx.reset Γ') : Γ.SameTy Γ' := by
  constructor
  · intro i κ hi
    have := congrArg (fun Γ => Ctx.varEntry Γ i) h
    simp only [Ctx.varEntry_reset, hi] at this
    cases h' : Γ'.varEntry i with
    | none => simp [h'] at this
    | some e => rw [h'] at this; cases e <;> simp [Entry.reset] at this <;> simp [this]
  · intro i φ av hi
    have := congrArg (fun Γ => Ctx.varEntry Γ i) h
    simp only [Ctx.varEntry_reset, hi] at this
    cases h' : Γ'.varEntry i with
    | none => simp [h'] at this
    | some e => rw [h'] at this; cases e <;> simp [Entry.reset] at this <;> simp [this]

theorem Ctx.varEntry_id_of_reset {Γ Γ' : Ctx} (h : Ctx.reset Γ = Ctx.reset Γ') {i : Nat} {t : Tm}
    (hi : Γ.varEntry i = some (.id t)) : Γ'.varEntry i = some (.id t) := by
  have := congrArg (fun Γ => Ctx.varEntry Γ i) h
  simp only [Ctx.varEntry_reset, hi] at this
  cases h' : Γ'.varEntry i with
  | none => simp [h'] at this
  | some e => rw [h'] at this; cases e <;> simp [Entry.reset] at this <;> simp [this]

/-! ## Well-typed substitutions -/

/-- The conditions on the image `x` of a variable with entry `e`.  An
expression substituted for a term variable must be typable whatever labels are
available (it occurs in positions where none are); a label is replaced by an
available label, or by an expression to apply to the arguments of each jump. -/
def EntryOk (S : Sig) (Γ : Ctx) (x : Tm) : Entry → Prop
  | .ty κ => TyK S Γ x κ
  | .co φ av => ∀ t₁ κ₁ R κ₂ t₂, φ.coParts? = some (t₁, κ₁, R, κ₂, t₂) →
      CoTy S Γ (Mode.ofAv av) x t₁ κ₁ R κ₂ t₂
  | .id t => ∀ Γ', Ctx.reset Γ' = Ctx.reset Γ → HasType S Γ' x t
  | .label I σ av => av = true →
      (∃ j, x = .var j ∧ (Γ.varEntry j = some (.label I σ true) ∨ Γ.varEntry j = some (.id σ))) ∨
      (x.isVar? = none ∧ ∀ Γ', Ctx.reset Γ' = Ctx.reset Γ → HasType S Γ' x σ)

/-- `σ` is a well-typed substitution from `Γ₀` to `Δ₀`, stable under extension
of `Δ₀`. -/
def SubstOk (S : Sig) (Δ₀ : Ctx) (σ : Nat → Tm) (Γ₀ : Ctx) : Prop :=
  ∀ i e, Γ₀.varEntry i = some e → ∀ Θ : Ctx,
    EntryOk S (Θ ++ Δ₀) ((σ i).shift Θ.length) ((e.subst σ).shift Θ.length)

theorem SubstOk.toTy {S : Sig} {Δ₀ Γ₀ : Ctx} {σ : Nat → Tm} (h : SubstOk S Δ₀ σ Γ₀) :
    SubstOkTy S Δ₀ σ Γ₀ := by
  intro i e he Θ
  have := h i e he Θ
  cases e <;> first | exact this | trivial

theorem EntryOk.var {S : Sig} {Γ : Ctx} {i : Nat} {e : Entry} (h : Γ.varEntry i = some e) :
    EntryOk S Γ (.var i) e := by
  cases e with
  | ty κ => exact TyK.var h
  | co φ av =>
    intro t₁ κ₁ R κ₂ t₂ hφ
    exact CoTy.covar h (fun hm => by cases av <;> simp_all [Mode.ofAv]) hφ
  | id t => intro Γ' hΓ'; exact HasType.var (Ctx.varEntry_id_of_reset hΓ'.symm h)
  | label I σ av => intro hav; subst hav; exact .inl ⟨i, rfl, .inl h⟩

theorem lookup_subst {S : Sig} {Δ₀ Γ₀ Θ : Ctx} {σ : Nat → Tm} {i : Nat} {e : Entry}
    (hσ : SubstOk S Δ₀ σ Γ₀) (h : (Θ ++ Γ₀).varEntry i = some e) :
    EntryOk S (Ctx.substN σ Θ ++ Δ₀) (upSubN Θ.length σ i) (e.subst (upSubN Θ.length σ)) := by
  rcases Nat.lt_or_ge i Θ.length with hi | hi
  · rw [Ctx.varEntry_append_lt _ _ hi] at h
    rw [upSubN_lt σ hi]
    apply EntryOk.var
    rw [Ctx.varEntry_append_lt _ _ (by simpa using hi), Ctx.varEntry_substN, h]; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + Θ.length := ⟨i - Θ.length, by omega⟩
    rw [Ctx.varEntry_append_ge] at h
    obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.1 h
    have := hσ j e₀ he₀ (Ctx.substN σ Θ)
    rw [Ctx.length_substN] at this
    rw [upSubN_add, Entry.shift_subst_upSubN]
    exact this

theorem SubstOk.reset {S : Sig} (hS : WfSig S) {Δ₀ Γ₀ : Ctx} {σ : Nat → Tm}
    (h : SubstOk S Δ₀ σ Γ₀) : SubstOk S (Ctx.reset Δ₀) σ (Ctx.reset Γ₀) := by
  intro i e he Θ
  rw [Ctx.varEntry_reset] at he
  obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.1 he
  have h₀ := h i e₀ he₀ Θ
  have hsame : (Θ ++ Δ₀).SameTy (Θ ++ Ctx.reset Δ₀) :=
    Ctx.sameTy_of_reset (by simp)
  cases e₀ with
  | ty κ => exact TyK.sameTy hS h₀ hsame
  | co φ av => exact fun t₁ κ₁ R κ₂ t₂ hφ => CoTy.sameTy hS (h₀ t₁ κ₁ R κ₂ t₂ hφ) hsame
  | id t => exact fun Γ' hΓ' => h₀ Γ' (by rw [hΓ']; simp)
  | label I s av => intro hav; exact nomatch hav

theorem Ctx.substN_append (σ : Nat → Tm) : ∀ (Θ₁ Θ₂ : Ctx),
    Ctx.substN σ (Θ₁ ++ Θ₂) = Ctx.substN (upSubN Θ₂.length σ) Θ₁ ++ Ctx.substN σ Θ₂
  | [], _ => rfl
  | e :: Θ₁, Θ₂ => by
    simp only [List.cons_append, Ctx.substN, List.length_append]
    rw [Ctx.substN_append σ Θ₁ Θ₂, upSubN_upSubN_add]

/-! ## Substitution into telescopes of entries -/

/-- Substitution into a telescope given outermost first. -/
theorem Ctx.substN_reverse (τ : Nat → Tm) : ∀ es : List Entry,
    Ctx.substN τ es.reverse = (es.imap fun i e => e.subst (upSubN i τ)).reverse
  | [] => rfl
  | e :: es => by
    rw [List.reverse_cons, Ctx.substN_append, Ctx.substN_reverse _ es, List.imap_cons,
      List.reverse_cons]
    simp only [List.length_reverse, List.length_singleton, Ctx.substN, List.length_nil,
      upSubN_upSubN_add]

theorem Binds.types_subst (σ σ' : Nat → Tm) : ∀ bs : Binds,
    (bs.subst σ σ').types = bs.types.map (·.subst σ)
  | .nil => rfl
  | .cons _ _ bs => by simp [Binds.subst, Binds.types, Binds.types_subst σ σ' bs]

theorem Binds.entries_subst (τ τ' : Nat → Tm) (bs : Binds) :
    Ctx.substN τ bs.entries.reverse = (bs.subst τ τ').entries.reverse := by
  rw [Ctx.substN_reverse]
  congr 1
  apply List.ext_getElem (by simp [Binds.entries, Binds.types_subst])
  intro i h₁ h₂
  simp [Binds.entries, Binds.types_subst, List.getElem_imap, Entry.subst,
    Tm.shift_subst_upSubN]

theorem JBinds.toList_subst (σ : Nat → Tm) (n : Nat) : ∀ bs : JBinds,
    (bs.subst σ n).toList =
      bs.toList.map fun (I, s, u) => (I, s.subst σ, u.subst (upSubN n (upSubN I σ)))
  | .nil => rfl
  | .cons _ _ _ bs => by simp [JBinds.subst, JBinds.toList, JBinds.toList_subst σ n bs]

theorem JBinds.toList_ren (ρ : Nat → Nat) (n : Nat) : ∀ bs : JBinds,
    (bs.ren ρ n).toList =
      bs.toList.map fun (I, s, u) => (I, s.ren ρ, u.ren (upRenN n (upRenN I ρ)))
  | .nil => rfl
  | .cons _ _ _ bs => by simp [JBinds.ren, JBinds.toList, JBinds.toList_ren ρ n bs]

theorem JBinds.entries_subst (τ : Nat → Tm) (n : Nat) (bs : JBinds) :
    Ctx.substN τ bs.entries.reverse = (bs.subst τ n).entries.reverse := by
  rw [Ctx.substN_reverse]
  congr 1
  apply List.ext_getElem (by simp [JBinds.entries, JBinds.toList_subst])
  intro i h₁ h₂
  simp [JBinds.entries, JBinds.toList_subst, List.getElem_imap, Entry.subst,
    Tm.shift_subst_upSubN]

theorem Binds.length_types : ∀ bs : Binds, bs.types.length = bs.length
  | .nil => rfl
  | .cons _ _ bs => by simp [Binds.types, Binds.length, Binds.length_types bs]

theorem JBinds.length_toList : ∀ bs : JBinds, bs.toList.length = bs.length
  | .nil => rfl
  | .cons _ _ _ bs => by simp [JBinds.toList, JBinds.length, JBinds.length_toList bs]

@[simp] theorem Binds.length_entries (bs : Binds) : bs.entries.length = bs.length := by
  simp [Binds.entries, Binds.length_types]

@[simp] theorem JBinds.length_entries (bs : JBinds) : bs.entries.length = bs.length := by
  simp [JBinds.entries, JBinds.length_toList]

/-! ## Join points -/

theorem Entry.ofBinder_subst (s : VarSort) (κ : Tm) (τ : Nat → Tm) :
    (Entry.ofBinder s κ).subst τ = Entry.ofBinder s (κ.subst τ) := by
  cases s <;> rfl

theorem upSubN_upSub (i : Nat) (τ : Nat → Tm) : upSubN i (upSub τ) = upSub (upSubN i τ) := by
  rw [show upSub τ = upSubN 1 τ from rfl, upSubN_upSubN_add]; rfl

theorem split_subst : ∀ (n : Nat) (t : Tm) (τ : Nat → Tm) {Δ : List Entry} {r : Tm},
    split n t = some (Δ, r) →
    split n (t.subst τ) = some (Δ.imap (fun i e => e.subst (upSubN i τ)), r.subst (upSubN n τ))
  | 0, t, τ, Δ, r, h => by
    simp only [split, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, t, τ, Δ, r, h => by
    rw [split.eq_def] at h
    split at h
    · exfalso; omega
    · rename_i n' s κ t' heq
      obtain rfl : n = n' := by omega
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨Δ', r'⟩, h', he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have ih := split_subst n t' (upSub τ) h'
      simp only [Tm.subst, split, ih, Option.map_some, List.imap_cons, Entry.ofBinder_subst,
        upSubN_upSub]
      rfl
    · rename_i n' l₁ l₂ a b heq
      obtain rfl : n = n' := by omega
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨Δ', r'⟩, h', he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have ih := split_subst n (b.shift 1) (upSub τ) h'
      rw [show (b.shift 1).subst (upSub τ) = (b.subst τ).shift 1 from
        Tm.shift_subst_upSubN b 1 τ] at ih
      simp only [Tm.subst, Tms.subst, split, ih, Option.map_some, List.imap_cons,
        upSubN_upSub]
      rfl
    · simp at h

theorem JoinParamsOk.subst : ∀ (n : Nat) (t : Tm) (τ : Nat → Tm),
    JoinParamsOk n t → JoinParamsOk n (t.subst τ)
  | 0, _, _, _ => trivial
  | n + 1, t, τ, h => by
    rw [JoinParamsOk.eq_def] at h
    split at h
    · exfalso; omega
    · rename_i n' κ t' heq
      obtain rfl : n = n' := by omega
      exact JoinParamsOk.subst n t' (upSub τ) h
    · rename_i n' φ t' heq
      obtain rfl : n = n' := by omega
      obtain ⟨⟨κ₁, κ₂, s₁, s₂, rfl⟩, h'⟩ := h
      exact ⟨⟨_, _, _, _, rfl⟩, JoinParamsOk.subst n t' (upSub τ) h'⟩
    · rename_i n' l₁ l₂ a b heq
      obtain rfl : n = n' := by omega
      obtain ⟨hl, h'⟩ := h
      have ih := JoinParamsOk.subst n (b.shift 1) (upSub τ) h'
      rw [show (b.shift 1).subst (upSub τ) = (b.subst τ).shift 1 from
        Tm.shift_subst_upSubN b 1 τ] at ih
      refine ⟨by rcases hl with rfl | rfl <;> simp, ih⟩
    · exact h.elim

theorem LabelOk.substGen {S : Sig} (hS : WfSig S) {Δ₀ Γ₀ Θ Γ : Ctx} {σ : Nat → Tm}
    (hσ : SubstOkTy S Δ₀ σ Γ₀) {I : Nat} {s t : Tm} (h : LabelOk S Γ I s t) (e : Γ = Θ ++ Γ₀) :
    LabelOk S (Ctx.substN σ Θ ++ Δ₀) I (s.subst (upSubN Θ.length σ))
      (t.subst (upSubN Θ.length σ)) := by
  obtain ⟨⟨l, h₁⟩, ⟨Δ, h₂⟩, ⟨l', h₃⟩, h₄⟩ := h
  refine ⟨⟨_, h₁.substGen hS hσ Θ e⟩,
    ⟨Δ.imap fun i e => e.subst (upSubN i (upSubN Θ.length σ)), ?_⟩,
    ⟨_, h₃.substGen hS hσ Θ e⟩, h₄.subst _ _ _⟩
  rw [split_subst _ _ _ h₂, upSubN_upSubN_add, Nat.add_comm, Tm.shift_subst_shift t _ I σ]

/-! ## Alternatives -/

theorem Tm.ClosedUnder.subst_upSubN_substOfList {t : Tm} {ss : List Tm} {j : Nat}
    (h : t.ClosedUnder (ss.length + j)) (τ : Nat → Tm) :
    (t.subst (upSubN j (substOfList ss))).subst (upSubN j τ) =
      t.subst (upSubN j (substOfList (ss.map (·.subst τ)))) := by
  rw [Tm.subst_subst]
  apply h.subst_congr
  intro i hi
  simp only [Function.comp]
  rcases Nat.lt_or_ge i j with hij | hij
  · rw [upSubN_lt _ hij, upSubN_lt _ hij]; simp only [Tm.subst]; rw [upSubN_lt _ hij]
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + j := ⟨i - j, by omega⟩
    rw [upSubN_add, upSubN_add, Tm.shift_subst_upSubN]
    have hk : k < ss.length := by omega
    rw [substOfList_lt hk, substOfList_lt (by simpa using hk)]
    simp

theorem DataConInfo.altEntries_subst {d : DataConInfo} (hd : d.Closed) {ss : List Tm}
    (hss : ss.length = d.univs.length) (τ : Nat → Tm) :
    Ctx.substN τ (d.altEntries ss).reverse = (d.altEntries (ss.map (·.subst τ))).reverse := by
  rw [Ctx.substN_reverse]
  congr 1
  apply List.ext_getElem (by simp [DataConInfo.altEntries])
  intro p h₁ h₂
  simp only [DataConInfo.altEntries, List.getElem_imap, List.length_imap] at h₁ ⊢
  rcases Nat.lt_or_ge p d.exs.length with hp | hp
  · rw [List.getElem_append_left (by simpa using hp), List.getElem_append_left (by simpa using hp)]
    simp only [List.getElem_imap, Entry.subst]
    congr 1
    have hκ := hd.exs p d.exs[p] (by simp [hp])
    rw [← hss] at hκ
    exact hκ.subst_upSubN_substOfList τ
  · rw [List.getElem_append_right (by simpa using hp), List.getElem_append_right (by simpa using hp)]
    simp only [List.getElem_imap, List.length_imap]
    have hmem : d.fields[p - d.exs.length]'(by simp at h₁; omega) ∈ d.fields := List.getElem_mem _
    have hf := hd.fields _ hmem
    generalize d.fields[p - d.exs.length]'_ = f at hf ⊢
    obtain ⟨c, rfl⟩ : ∃ c, p = c + d.exs.length := ⟨p - d.exs.length, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.add_comm c]
    cases f with
    | tm l t =>
      simp only [Entry.subst]
      have ht := hf.2
      rw [← hss] at ht
      rw [Tm.shift_subst_shift, ht.subst_upSubN_substOfList τ]
    | co φ =>
      simp only [Entry.subst]
      rw [Tm.shift_subst_shift]
      congr 2
      rw [← hss] at hf
      exact hf.subst_upSubN_substOfList τ

theorem Alts.findData?_subst (τ : Nat → Tm) (K : Name) : ∀ alts : Alts,
    (alts.subst τ).findData? K = (alts.findData? K).map fun (n, e) => (n, e.subst (upSubN n τ))
  | .nil => rfl
  | .cons (.dflt _) as => by simp [Alts.subst, Alt.subst, Alts.findData?, Alts.findData?_subst τ K as]
  | .cons (.litAlt _ _) as => by
    simp [Alts.subst, Alt.subst, Alts.findData?, Alts.findData?_subst τ K as]
  | .cons (.dataAlt K' n e) as => by
    simp only [Alts.subst, Alt.subst, Alts.findData?]
    split <;> simp [Alts.findData?_subst τ K as]

theorem Alts.findLit?_subst (τ : Nat → Tm) (l : Lit) : ∀ alts : Alts,
    (alts.subst τ).findLit? l = (alts.findLit? l).map (·.subst τ)
  | .nil => rfl
  | .cons (.dflt _) as => by simp [Alts.subst, Alt.subst, Alts.findLit?, Alts.findLit?_subst τ l as]
  | .cons (.dataAlt _ _ _) as => by
    simp [Alts.subst, Alt.subst, Alts.findLit?, Alts.findLit?_subst τ l as]
  | .cons (.litAlt l' e) as => by
    simp only [Alts.subst, Alt.subst, Alts.findLit?]
    split <;> simp [Alts.findLit?_subst τ l as]

theorem Alts.findDefault?_subst (τ : Nat → Tm) : ∀ alts : Alts,
    (alts.subst τ).findDefault? = alts.findDefault?.map (·.subst τ)
  | .nil => rfl
  | .cons (.dflt _) as => rfl
  | .cons (.dataAlt _ _ _) as => by
    simp [Alts.subst, Alt.subst, Alts.findDefault?, Alts.findDefault?_subst τ as]
  | .cons (.litAlt _ _) as => by
    simp [Alts.subst, Alt.subst, Alts.findDefault?, Alts.findDefault?_subst τ as]

theorem Exhaustive.subst {S : Sig} {s : Tm} {alts : Alts} (τ τ' : Nat → Tm)
    (h : Exhaustive S s alts) : Exhaustive S (s.subst τ) (alts.subst τ') := by
  rcases h with h | ⟨N, ss, info, rfl, hN, hfl, hlit, hK⟩
  · left; simp [Alts.findDefault?_subst, h]
  · right
    refine ⟨N, ss.subst τ, info, rfl, hN, hfl, hlit, fun K hK' => ?_⟩
    simp [Alts.findData?_subst, hK K hK']

/-! ## Jumps to expressions -/

theorem SpineTy.apps {S : Sig} (hS : WfSig S) {Γ : Ctx} {σ t : Tm} {es : Tms} :
    SpineTy S Γ σ es t → ∀ {f : Tm},
      (∀ Γ', Ctx.reset Γ' = Ctx.reset Γ → HasType S Γ' f σ) → HasType S Γ (es.apps f) t
  | .nil, _, hf => hf _ rfl
  | .ty hk hs, _, hf => hs.apps hS fun Γ' hΓ' =>
    .appTy (hf _ (by simp [hΓ'])) (hk.sameTy hS (Ctx.sameTy_of_reset hΓ'.symm))
  | .co hφ hγ hs, _, hf => hs.apps hS fun Γ' hΓ' =>
    .appCo (hf _ (by simp [hΓ'])) hφ (hγ.sameTy hS (Ctx.sameTy_of_reset hΓ'.symm))
  | .tm he hs, _, hf => hs.apps hS fun Γ' hΓ' =>
    .app (hf _ (by simp [hΓ'])) (by rw [hΓ']; exact he)

end DependentCore.FC
