import DependentCore.FC.Meta.SubjectReduction

/-!
# GHC Core: progress and type safety

A well-typed expression with no free term or coercion variables is a value,
reduces, or (under join points) is a jump.  Progress needs the signature to be
*consistent*: no coercion usable at runtime relates types with different
rigid heads (an algebraic type constructor, the function type constructor, or
a `∀` over a type or a coercion).  Exhaustiveness of `case` is part of its
typing rule.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

/-! ## Consistency -/

/-- The rigid head of a type. -/
inductive RHead where
  | alg (N : Name)
  | fn
  | forAll (s : VarSort)

/-- The rigid head of a type, if it has one. -/
def Tm.rhead? : Tm → Option RHead
  | .tyConApp (.alg N) _ => some (.alg N)
  | .tyConApp .fn _ => some .fn
  | .forAllTy s _ _ => some (.forAll s)
  | _ => none

/-- No coercion assumption is available. -/
def Ctx.NoCoAssumptions (Γ : Ctx) : Prop := ∀ i φ, Γ.varEntry i ≠ some (.co φ true)

/-- `S` is consistent: in a valid context with no coercion assumptions, a
coercion at a non-phantom role relates only types with the same rigid head. -/
def Consistent (S : Sig) : Prop :=
  ∀ (Γ : Ctx) (γ t₁ κ₁ κ₂ t₂ : Tm) (R : Role) (h₁ h₂ : RHead), WfCtx S Γ → Γ.NoCoAssumptions →
    CoTy S Γ .rel γ t₁ κ₁ R κ₂ t₂ → R ≠ .ph → t₁.rhead? = some h₁ → t₂.rhead? = some h₂ →
    h₁ = h₂

/-! ## Contexts of labels -/

/-- A context binding only labels (the context of the body of join points at
top level). -/
def Ctx.LabelsOnly (Γ : Ctx) : Prop := ∀ x ∈ Γ, ∃ I σ av, x = Entry.label I σ av

theorem Ctx.LabelsOnly.varEntry {Γ : Ctx} (h : Γ.LabelsOnly) {i : Nat} {x : Entry}
    (hx : Γ.varEntry i = some x) : ∃ I σ av, x = .label I σ av := by
  have hi : i < Γ.length := (Ctx.varEntry_isSome_iff Γ i).1 (by simp [hx])
  rw [Ctx.varEntry_lt _ _ hi] at hx
  cases hx
  obtain ⟨I, σ, av, he⟩ := h _ (List.getElem_mem hi)
  rw [he]; exact ⟨_, _, _, rfl⟩

theorem Ctx.LabelsOnly.noCo {Γ : Ctx} (h : Γ.LabelsOnly) : Γ.NoCoAssumptions := fun _ _ hx => by
  obtain ⟨_, _, _, he⟩ := h.varEntry hx; cases he

theorem Ctx.LabelsOnly.reset {Γ : Ctx} (h : Γ.LabelsOnly) : Ctx.LabelsOnly (Ctx.reset Γ) := by
  intro x hx
  simp only [Ctx.reset, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨I, σ, av, rfl⟩ := h y hy
  exact ⟨_, _, _, rfl⟩

theorem Ctx.LabelsOnly.cons {Γ : Ctx} (h : Γ.LabelsOnly) (I : Nat) (σ : Tm) (av : Bool) :
    Ctx.LabelsOnly (Entry.label I σ av :: Γ) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨_, _, _, rfl⟩
  · exact h x hx

theorem Ctx.LabelsOnly.extend_jbinds {Γ : Ctx} (h : Γ.LabelsOnly) (bs : JBinds) :
    Ctx.LabelsOnly (Γ.extend bs.entries) := by
  intro x hx
  rw [Ctx.extend_eq, List.mem_append, List.mem_reverse] at hx
  rcases hx with hx | hx
  · obtain ⟨I, σ, rfl⟩ := bs.entries_label x hx; exact ⟨_, _, _, rfl⟩
  · exact h x hx

theorem Ctx.LabelsOnly.not_id {Γ : Ctx} (h : Γ.LabelsOnly) {i : Nat} {t : Tm}
    (hx : Γ.varEntry i = some (.id t)) : False := by
  obtain ⟨_, _, _, he⟩ := h.varEntry hx; cases he

theorem Ctx.LabelsOnly.reset_jump {Γ : Ctx} (hΓ : Γ.LabelsOnly) {l : Nat} {es : Tms} {t : Tm}
    (h : HasType S (Ctx.reset Γ) (.jump l es) t) : False := by
  cases h with
  | jump hv _ _ =>
    rw [Ctx.varEntry_reset] at hv
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨I, σ, av, rfl⟩ := hΓ.varEntry hx
    simp [Entry.reset] at he
  | jumpVar hv _ =>
    rw [Ctx.varEntry_reset] at hv
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨I, σ, av, rfl⟩ := hΓ.varEntry hx
    simp [Entry.reset] at he

/-! ## Canonical forms -/

/-- The rigid head of the type of a function taking an argument of sort `s`. -/
def VarSort.rhead : VarSort → RHead
  | .id => .fn
  | .ty => .forAll .ty
  | .co => .forAll .co

theorem Tm.FunTyOf.rhead {s : VarSort} {T : Tm} (h : Tm.FunTyOf s T) : T.rhead? = some s.rhead := by
  cases s
  · obtain ⟨_, _, rfl⟩ := h; rfl
  · obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  · obtain ⟨_, _, rfl⟩ := h; rfl

theorem VarSort.rhead_inj {s s' : VarSort} (h : s.rhead = s'.rhead) : s = s' := by
  cases s <;> cases s' <;> first | rfl | cases h

/-- The head of an application spine. -/
def Tm.appHead : Tm → Tm
  | .app f _ => f.appHead
  | t => t

theorem Tms.appHead_apps : ∀ (args : Tms) (f : Tm), (args.apps f).appHead = f.appHead
  | .nil, _ => rfl
  | .cons e es, f => by rw [Tms.apps, Tms.appHead_apps es (.app f e)]; rfl

theorem Tms.apps_con_inj {K K' : Name} {args args' : Tms}
    (h : args.apps (.con K) = args'.apps (.con K')) : K = K' := by
  have := congrArg Tm.appHead h
  rw [Tms.appHead_apps, Tms.appHead_apps] at this
  cases this; rfl

theorem Tms.apps_con_ne {K : Name} {args : Tms} {e : Tm} (he : e.appHead = e)
    (hne : ∀ K', e ≠ .con K') (h : args.apps (.con K) = e) : False := by
  have := congrArg Tm.appHead h
  rw [Tms.appHead_apps, he] at this
  exact hne K this.symm

theorem Tms.apps_append_one : ∀ (args : Tms) (f a : Tm),
    (args.append (.cons a .nil)).apps f = .app (args.apps f) a
  | .nil, _, _ => rfl
  | .cons e es, f, a => Tms.apps_append_one es (.app f e) a

theorem SpineTy.fields_over {Γ : Ctx} {θ : Nat → Tm} {l r : Tm} (hr : ∃ N ts, r.subst θ = .tyConApp (.alg N) ts) :
    ∀ (fs : List Field) (es : Tms) (t : Tm),
    SpineTy S Γ ((fieldsTy fs 0 l r).subst θ) es t → fs.length < es.length → False
  | [], es, t, h, hlt => by
    obtain ⟨N, ts, hr⟩ := hr
    simp only [fieldsTy, Tm.shift_zero, hr] at h
    cases h with
    | nil => simp [Tms.length] at hlt
  | .tm lf ft :: fs, es, t, h, hlt => by
    rw [fieldsTy_tm_subst] at h
    obtain ⟨e, es', rfl, _, hs⟩ := h.inv_arrow (by intro e; subst e; simp [Tms.length] at hlt)
    exact SpineTy.fields_over hr fs es' t hs (by simp [Tms.length] at hlt; omega)
  | .co φ :: fs, es, t, h, hlt => by
    rw [fieldsTy_co_subst] at h
    obtain ⟨g, es', _, _, _, _, _, rfl, _, _, hs⟩ :=
      h.inv_forAllTyCo (by intro e; subst e; simp [Tms.length] at hlt)
    rw [Tm.subst1_shift] at hs
    exact SpineTy.fields_over hr fs es' t hs (by simp [Tms.length] at hlt; omega)

/-- The type of an application of a data constructor: the data type when it is
saturated, and a function type of the sort of the next binder when partial. -/
theorem HasType.conApp_cases (hS : WfSig S) {Γ : Ctx} {K : Name} {args : Tms} {T : Tm}
    (h : HasType S Γ (Tms.apps (.con K) args) T) :
    ∃ d, S.datacon K = some d ∧
      ((args.length = d.univs.length + d.arity ∧ T.rhead? = some (.alg d.tycon)) ∨
        ∃ s, d.binderAt args.length = some s ∧ T.rhead? = some s.rhead) := by
  obtain ⟨σ, h₁, h₂, hsp⟩ := h.inv_apps hS
  have hc : HasType S Γ (.con K) σ ∨ HasType S (Ctx.reset Γ) (.con K) σ := by
    by_cases he : args = .nil
    · exact .inl (h₁ he)
    · exact .inr (h₂ he)
  obtain ⟨hK, hσ⟩ : (S.datacon K).isSome ∧ σ = S.dataConRepType K := by
    rcases hc with hc | hc <;> exact hc.inv_con
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hK
  refine ⟨d, hd, ?_⟩
  cases hb : d.binderAt args.length with
  | some s =>
    exact .inr ⟨s, rfl, (h.funTyOf hS (.inr ⟨K, args, d, rfl, hd, hb⟩)).rhead⟩
  | none =>
    left
    have hge : d.univs.length + d.arity ≤ args.length := by
      simp only [DataConInfo.binderAt] at hb
      split at hb
      · cases hb
      · split at hb
        · cases hb
        · cases hb
        · rename_i hn _ hf
          have := List.getElem?_eq_none_iff.1 hf
          simp only [DataConInfo.arity]; omega
    rcases Nat.lt_or_ge (d.univs.length + d.arity) args.length with hlt | hle
    · exfalso
      subst hσ
      rw [Sig.dataConRepType_eq hd, ← Tm.subst_var (Tm.forAllTys _ _)] at hsp
      obtain ⟨ts, rest₁, rfl, hts, _, hs₁⟩ :=
        SpineTy.forAllTys (S := S) d.univs _ [] Tm.var args T (by rwa [extendSub_nil])
          (by simp only [DataConInfo.arity] at hlt; omega)
      rw [Tms.length_append, Tms.length_ofList, List.length_map, hts] at hlt
      obtain ⟨ss, rest₂, rfl, hss, _, hs₂⟩ :=
        SpineTy.forAllTys (S := S) d.exs _ ts Tm.var rest₁ T (by simpa using hs₁)
          (by simp only [DataConInfo.arity] at hlt; omega)
      rw [Tms.length_append, Tms.length_ofList, List.length_map, hss] at hlt
      rw [extendSub_var] at hs₂
      exact SpineTy.fields_over ⟨d.tycon, _, rfl⟩ d.fields rest₂ T hs₂
        (by simp only [DataConInfo.arity] at hlt; omega)
    · have hlen : args.length = d.univs.length + d.arity := by omega
      obtain ⟨_, _, _, _, _, rfl⟩ := h.inv_conApp hS hd hlen
      exact ⟨hlen, rfl⟩

theorem HasType.isTermArg {Γ : Ctx} {e t : Tm} (h : HasType S Γ e t) : e.IsTermArg :=
  ⟨fun _ he => (by subst he; cases h), fun _ he => (by subst he; cases h)⟩

theorem WfSig.litType_rhead (hS : WfSig S) (l : Lit) : ∃ N, (S.litType l).rhead? = some (.alg N) := by
  obtain ⟨N, ts, h⟩ := hS.litType_alg l
  exact ⟨N, by rw [h]; rfl⟩

theorem Tm.rhead_shift_alg {s : Tm} {N : Name} {ts : Tms} (h : s.shift 1 = .tyConApp (.alg N) ts) :
    ∃ ts', s = .tyConApp (.alg N) ts' := by
  cases s <;> simp [Tm.shift, Tm.ren] at h
  obtain ⟨rfl, _⟩ := h
  exact ⟨_, rfl⟩

/-- The data alternatives of a `case` on `s` are for constructors of the type
constructor of `s`. -/
theorem AltsTy.findData_shape {Γ : Ctx} {s t u : Tm} {alts : Alts} {K : Name} {n : Nat}
    (h : AltsTy S (.id s :: Γ) (s.shift 1) alts (t.shift 1)) (hf : alts.findData? K = some (n, u)) :
    ∃ d ts, S.datacon K = some d ∧ s = .tyConApp (.alg d.tycon) ts := by
  obtain ⟨d, ss, hd, hs, _⟩ := h.findData hf
  obtain ⟨ts, rfl⟩ := Tm.rhead_shift_alg hs
  exact ⟨d, ts, hd, rfl⟩

theorem AltsTy.findData_none {Γ : Ctx} {s t : Tm} {alts : Alts}
    (h : AltsTy S (.id s :: Γ) (s.shift 1) alts (t.shift 1)) (hs : ∀ N, s.rhead? ≠ some (.alg N))
    (K : Name) : alts.findData? K = none := by
  cases hf : alts.findData? K with
  | none => rfl
  | some p =>
    obtain ⟨d, ts, _, rfl⟩ := h.findData_shape hf
    exact absurd rfl (hs d.tycon)

theorem VarSort.rhead_ne_alg (s : VarSort) (N : Name) : s.rhead ≠ .alg N := by
  cases s <;> simp [VarSort.rhead]

/-! ## Progress -/

/-- `e` is a value, reduces, or is a jump to an enclosing join point. -/
def Progresses (S : Sig) (e : Tm) : Prop :=
  Value e ∨ (∃ e', Step S e e') ∨ ∃ l es, e = .jump l es

theorem app_progress (hS : WfSig S) (hcons : Consistent S) {Γ : Ctx} {v σ a : Tm} {s : VarSort}
    (hΓ : Ctx.LabelsOnly Γ) (hΓw : WfCtx S Γ) (hv : Value v) (h : HasType S (Ctx.reset Γ) v σ)
    (hσ : Tm.FunTyOf s σ)
    (hpush : ∀ v γ, FunValue S s v → ∃ e', Step S (.app (.cast v γ) a) e') :
    Value (.app v a) ∨ ∃ e', Step S (.app v a) e' := by
  have hσh := hσ.rhead
  cases hv with
  | lam => exact .inr ⟨_, .beta⟩
  | lit l =>
    cases h
    obtain ⟨N, hN⟩ := hS.litType_rhead l
    rw [hN] at hσh; cases s <;> cases hσh
  | coercion => cases h
  | con K args => left; rw [← Tms.apps_append_one]; exact .con K _
  | castLam s' κ b γ =>
    cases h with
    | cast h₀ hγ =>
      have h₀h := (h₀.funTyOf hS (.inl ⟨κ, b, rfl⟩)).rhead
      have := hcons _ _ _ _ _ _ _ _ _ (hΓw.reset hS) hΓ.reset.noCo hγ (by decide) h₀h hσh
      cases VarSort.rhead_inj this
      exact .inr (hpush _ _ (.inl ⟨κ, b, rfl⟩))
  | castLit l γ =>
    cases h with
    | cast h₀ hγ =>
      cases h₀
      obtain ⟨N, hN⟩ := hS.litType_rhead l
      have := hcons _ _ _ _ _ _ _ _ _ (hΓw.reset hS) hΓ.reset.noCo hγ (by decide) hN hσh
      exact absurd this.symm (VarSort.rhead_ne_alg _ _)
  | castCon K args γ =>
    cases h with
    | cast h₀ hγ =>
      obtain ⟨d, hd, ⟨_, h₀h⟩ | ⟨s', hb, h₀h⟩⟩ := h₀.conApp_cases hS
      · have := hcons _ _ _ _ _ _ _ _ _ (hΓw.reset hS) hΓ.reset.noCo hγ (by decide) h₀h hσh
        exact absurd this.symm (VarSort.rhead_ne_alg _ _)
      · have := hcons _ _ _ _ _ _ _ _ _ (hΓw.reset hS) hΓ.reset.noCo hγ (by decide) h₀h hσh
        cases VarSort.rhead_inj this
        exact .inr (hpush _ _ (.inr ⟨K, args, d, rfl, hd, hb⟩))

theorem case_progress (hS : WfSig S) (hcons : Consistent S) {Γ : Ctx} {e s t : Tm} {alts : Alts}
    (hΓ : Ctx.LabelsOnly Γ) (hΓw : WfCtx S Γ) (hv : Value e) (h : HasType S (Ctx.reset Γ) e s)
    (halts : AltsTy S (.id s :: Γ) (s.shift 1) alts (t.shift 1)) (hex : Exhaustive S s alts) :
    ∃ e', Step S (.case e s t alts) e' := by
  have hdflt : alts.findDefault?.isSome → NoMatch e alts → ∃ e', Step S (.case e s t alts) e' :=
    fun hd hnm => let ⟨_, hu⟩ := Option.isSome_iff_exists.1 hd; ⟨_, .matchDefault hv hnm hu⟩
  have hncast : ∀ e₀ γ, (∀ K args, e₀ ≠ Tms.apps (.con K) args) → (∀ l, e₀ ≠ .lit l) →
      NoMatch (.cast e₀ γ) alts := by
    intro e₀ γ h₁ h₂
    refine ⟨fun K args he => (Tms.apps_con_ne rfl (by simp) he.symm).elim, ?_, ?_⟩
    · intro K args γ' he; cases he; exact absurd rfl (h₁ K args)
    · intro l hl
      rcases hl with hl | ⟨_, hl⟩
      · cases hl
      · cases hl; exact absurd rfl (h₂ l)
  cases hv with
  | lam s' κ b =>
    have hT := (h.funTyOf hS (.inl ⟨κ, b, rfl⟩)).rhead
    have hnm : NoMatch (.lam s' κ b) alts := by
      refine ⟨fun K args he => (Tms.apps_con_ne rfl (by simp) he.symm).elim, ?_, ?_⟩
      · intro _ _ _ he; cases he
      · intro l hl; rcases hl with hl | ⟨_, hl⟩ <;> cases hl
    rcases hex with hd | ⟨N, ss, info, rfl, _⟩
    · exact hdflt hd hnm
    · exact absurd (Option.some.inj hT).symm (VarSort.rhead_ne_alg _ _)
  | lit l =>
    cases h
    cases hfl : alts.findLit? l with
    | some u => exact ⟨_, .matchLit (.inl rfl) hfl⟩
    | none =>
      have hnm : NoMatch (.lit l) alts := by
        refine ⟨fun K args he => (Tms.apps_con_ne rfl (by simp) he.symm).elim, ?_, ?_⟩
        · intro _ _ _ he; cases he
        · intro l' hl; rcases hl with hl | ⟨_, hl⟩ <;> cases hl; exact hfl
      rcases hex with hd | ⟨N, ss, info, hs, _, _, hlit, _⟩
      · exact hdflt hd hnm
      · exact absurd hs (hlit l ss)
  | coercion => cases h
  | con K args =>
    have hnc : ∀ γ, Tms.apps (.con K) args ≠ .cast (Tms.apps (.con K) args) γ :=
      fun γ he => Tms.apps_con_ne rfl (by simp) he
    obtain ⟨d, hd, ⟨hsat, hT⟩ | ⟨s', _, hT⟩⟩ := h.conApp_cases hS
    · cases hfd : alts.findData? K with
      | some p => obtain ⟨n, u⟩ := p; exact ⟨_, .matchData rfl hd hsat hfd⟩
      | none =>
        have hnm : NoMatch (Tms.apps (.con K) args) alts := by
          refine ⟨?_, fun K' args' γ he => (Tms.apps_con_ne rfl (by simp) he).elim, ?_⟩
          · intro K' args' he; rw [← Tms.apps_con_inj he]; exact hfd
          · intro l hl
            rcases hl with hl | ⟨_, hl⟩
            · exact (Tms.apps_con_ne rfl (by simp) hl).elim
            · exact (Tms.apps_con_ne rfl (by simp) hl).elim
        rcases hex with hdf | ⟨N, ss, info, rfl, hinfo, _, _, hall⟩
        · exact hdflt hdf hnm
        · cases hT
          obtain ⟨info', hinfo', hK⟩ := hS.datacon_tycon K d hd
          rw [hinfo] at hinfo'; cases hinfo'
          have := hall K hK
          rw [hfd] at this; cases this
    · have hnone := halts.findData_none (fun N hN => by
        rw [hT] at hN; exact VarSort.rhead_ne_alg _ _ (Option.some.inj hN))
      have hnm : NoMatch (Tms.apps (.con K) args) alts := by
        refine ⟨fun K' _ _ => hnone K', fun K' args' γ he => (Tms.apps_con_ne rfl (by simp) he).elim, ?_⟩
        intro l hl
        rcases hl with hl | ⟨_, hl⟩
        · exact (Tms.apps_con_ne rfl (by simp) hl).elim
        · exact (Tms.apps_con_ne rfl (by simp) hl).elim
      rcases hex with hdf | ⟨N, ss, info, rfl, _⟩
      · exact hdflt hdf hnm
      · exact absurd (Option.some.inj hT).symm (VarSort.rhead_ne_alg _ _)
  | castLam s' κ b γ =>
    cases h with
    | cast h₀ hγ =>
      have h₀h := (h₀.funTyOf hS (.inl ⟨κ, b, rfl⟩)).rhead
      have hnm := hncast (.lam s' κ b) γ (fun K args he => (Tms.apps_con_ne rfl (by simp) he.symm).elim)
        (fun l he => by cases he)
      rcases hex with hdf | ⟨N, ss, info, rfl, _⟩
      · exact hdflt hdf hnm
      · have := hcons _ _ _ _ _ _ _ _ _ (hΓw.reset hS) hΓ.reset.noCo hγ (by decide) h₀h rfl
        exact absurd this (VarSort.rhead_ne_alg _ _)
  | castLit l γ =>
    cases h with
    | cast h₀ hγ =>
      cases h₀
      cases hfl : alts.findLit? l with
      | some u => exact ⟨_, .matchLit (.inr ⟨γ, rfl⟩) hfl⟩
      | none =>
        have hnm : NoMatch (.cast (.lit l) γ) alts := by
          refine ⟨fun K args he => (Tms.apps_con_ne rfl (by simp) he.symm).elim, ?_, ?_⟩
          · intro K args γ' he
            simp only [Tm.cast.injEq] at he
            exact (Tms.apps_con_ne rfl (by simp) he.1.symm).elim
          · intro l' hl; rcases hl with hl | ⟨_, hl⟩ <;> cases hl; exact hfl
        rcases hex with hdf | ⟨N, ss, info, rfl, _, _, hlit, _⟩
        · exact hdflt hdf hnm
        · obtain ⟨N', ts, hN'⟩ := hS.litType_alg l
          have := hcons _ _ _ _ _ _ _ _ _ (hΓw.reset hS) hΓ.reset.noCo hγ (by decide) (by rw [hN']; rfl) rfl
          cases this
          exact absurd hN' (hlit l ts)
  | castCon K args γ =>
    cases h with
    | cast h₀ hγ =>
      obtain ⟨d, hd, ⟨hsat, h₀h⟩ | ⟨s', _, h₀h⟩⟩ := h₀.conApp_cases hS
      · cases hfd : alts.findData? K with
        | some p =>
          obtain ⟨n, u⟩ := p
          obtain ⟨d', ts, hd', hs⟩ := halts.findData_shape hfd
          rw [hd] at hd'; cases hd'
          exact ⟨_, .casePush hd hsat (by simp [hfd]) hs⟩
        | none =>
          have hnm : NoMatch (.cast (Tms.apps (.con K) args) γ) alts := by
            refine ⟨fun K' args' he => (Tms.apps_con_ne rfl (by simp) he.symm).elim, ?_, ?_⟩
            · intro K' args' γ' he
              simp only [Tm.cast.injEq] at he
              rw [← Tms.apps_con_inj he.1]; exact hfd
            · intro l hl
              rcases hl with hl | ⟨_, hl⟩
              · cases hl
              · simp only [Tm.cast.injEq] at hl
                exact (Tms.apps_con_ne rfl (by simp) hl.1).elim
          rcases hex with hdf | ⟨N, ss, info, rfl, hinfo, _, _, hall⟩
          · exact hdflt hdf hnm
          · have := hcons _ _ _ _ _ _ _ _ _ (hΓw.reset hS) hΓ.reset.noCo hγ (by decide) h₀h rfl
            cases this
            obtain ⟨info', hinfo', hK⟩ := hS.datacon_tycon K d hd
            rw [hinfo] at hinfo'; cases hinfo'
            have := hall K hK
            rw [hfd] at this; cases this
      · have hnone := halts.findData_none (fun N hN => by
          have := hcons _ _ _ _ _ _ _ _ _ (hΓw.reset hS) hΓ.reset.noCo hγ (by decide) h₀h hN
          exact VarSort.rhead_ne_alg _ _ this) K
        have hnm : NoMatch (.cast (Tms.apps (.con K) args) γ) alts := by
          refine ⟨fun K' args' he => (Tms.apps_con_ne rfl (by simp) he.symm).elim, ?_, ?_⟩
          · intro K' args' γ' he
            simp only [Tm.cast.injEq] at he
            rw [← Tms.apps_con_inj he.1]; exact hnone
          · intro l hl
            rcases hl with hl | ⟨_, hl⟩
            · cases hl
            · simp only [Tm.cast.injEq] at hl
              exact (Tms.apps_con_ne rfl (by simp) hl.1).elim
        rcases hex with hdf | ⟨N, ss, info, rfl, _⟩
        · exact hdflt hdf hnm
        · have := hcons _ _ _ _ _ _ _ _ _ (hΓw.reset hS) hΓ.reset.noCo hγ (by decide) h₀h rfl
          exact absurd this (VarSort.rhead_ne_alg _ _)

/-- Progress in a context of labels. -/
theorem progress_gen (hS : WfSig S) (hcons : Consistent S) :
    ∀ {Γ : Ctx} {e t : Tm}, HasType S Γ e t → Ctx.LabelsOnly Γ → WfCtx S Γ → Progresses S e
  | _, _, _, .var hv, hΓ, hΓw => (hΓ.not_id hv).elim
  | _, _, _, .lit, _, _ => .inl (.lit _)
  | _, _, _, .con _, _, _ => .inl (.con _ .nil)
  | _, _, _, .cast (e := e) (γ := γ) h₁ _, hΓ, hΓw => by
    rcases progress_gen hS hcons h₁ hΓ.reset (hΓw.reset hS) with hv | ⟨e', hst⟩ | ⟨l, es, rfl⟩
    · cases hv with
      | lam => exact .inl (.castLam _ _ _ _)
      | lit => exact .inl (.castLit _ _)
      | coercion => cases h₁
      | con K args => exact .inl (.castCon K args γ)
      | castLam => exact .inr (.inl ⟨_, .trans⟩)
      | castLit => exact .inr (.inl ⟨_, .trans⟩)
      | castCon => exact .inr (.inl ⟨_, .trans⟩)
    · cases hc : e.isCast
      · exact .inr (.inl ⟨_, .cast hst (Tm.isCast_false hc)⟩)
      · obtain ⟨e₀, γ₀, rfl⟩ := Tm.isCast_true hc; exact .inr (.inl ⟨_, .trans⟩)
    · exact (hΓ.reset_jump h₁).elim
  | _, _, _, .tick _, _, _ => .inr (.inl ⟨_, .tick⟩)
  | _, _, _, .letTy _ _ _, _, _ => .inr (.inl ⟨_, .letNonRec⟩)
  | _, _, _, .letId _ _ _ _ _, _, _ => .inr (.inl ⟨_, .letNonRec⟩)
  | _, _, _, .letRec _ _ _, _, _ => .inr (.inl ⟨_, .letRec⟩)
  | _, _, _, .joinNonRec (I := I) (σ := σ) hl _ _ he, hΓ, hΓw => by
    rcases progress_gen hS hcons he (hΓ.cons I σ true) (by obtain ⟨⟨_, h⟩, _⟩ := hl; exact hΓw.label h) with hv | ⟨e', hst⟩ | ⟨l, es, rfl⟩
    · exact .inr (.inl ⟨_, .joinDrop (.inl hv)⟩)
    · exact .inr (.inl ⟨_, .join hst⟩)
    · cases l with
      | zero =>
        cases he with
        | jump hv hlen _ =>
          simp only [Ctx.varEntry_cons_zero, Entry.shift_def, Option.some.injEq,
            Entry.label.injEq] at hv
          obtain ⟨rfl, -, -⟩ := hv
          exact .inr (.inl ⟨_, .jump hlen⟩)
        | jumpVar hv _ => simp [Ctx.varEntry_cons_zero, Entry.shift_def] at hv
      | succ l => exact .inr (.inl ⟨_, .joinDrop (.inr ⟨l, es, rfl⟩)⟩)
  | Γ, _, _, .joinRec (bs := bs) hbs he _, hΓ, hΓw => by
    rcases progress_gen hS hcons he (hΓ.extend_jbinds bs) (hΓw.extend_jbinds hS hbs) with hv | ⟨e', hst⟩ | ⟨l, es, rfl⟩
    · exact .inr (.inl ⟨_, .joinRecDrop (.inl hv)⟩)
    · exact .inr (.inl ⟨_, .joinRecBody hst⟩)
    · by_cases hl : l < bs.length
      · have hl' : l < bs.toList.reverse.length := by simp [JBinds.length_toList]; exact hl
        obtain ⟨⟨I, σ, u⟩, hb⟩ : ∃ x, bs.toList.reverse[l]? = some x :=
          ⟨_, List.getElem?_eq_getElem hl'⟩
        have hve := JBinds.varEntry_extend Γ hb
        cases he with
        | jump hv hlen _ => rw [hve] at hv; cases hv; exact .inr (.inl ⟨_, .joinRecJump hb hlen⟩)
        | jumpVar hv _ => rw [hve] at hv; cases hv
      · exact .inr (.inl ⟨_, .joinRecDrop (.inr ⟨l, es, rfl, by omega⟩)⟩)
  | _, _, _, .appTy h₁ hk, hΓ, hΓw => by
    rcases progress_gen hS hcons h₁ hΓ.reset (hΓw.reset hS) with hv | ⟨e', hst⟩ | ⟨l, es, rfl⟩
    · rcases app_progress (s := .ty) hS hcons hΓ hΓw hv h₁ ⟨_, _, rfl⟩ (fun v γ hv => ⟨_, .tpush hv⟩) with
        hv' | hst
      · exact .inl hv'
      · exact .inr (.inl hst)
    · exact .inr (.inl ⟨_, .app hst⟩)
    · exact (hΓ.reset_jump h₁).elim
  | _, _, _, .appCo h₁ _ _, hΓ, hΓw => by
    rcases progress_gen hS hcons h₁ hΓ.reset (hΓw.reset hS) with hv | ⟨e', hst⟩ | ⟨l, es, rfl⟩
    · rcases app_progress (s := .co) hS hcons hΓ hΓw hv h₁ ⟨_, _, rfl⟩ (fun v γ hv => ⟨_, .copush hv⟩) with
        hv' | hst
      · exact .inl hv'
      · exact .inr (.inl hst)
    · exact .inr (.inl ⟨_, .app hst⟩)
    · exact (hΓ.reset_jump h₁).elim
  | _, _, _, .app h₁ h₂, hΓ, hΓw => by
    rcases progress_gen hS hcons h₁ hΓ.reset (hΓw.reset hS) with hv | ⟨e', hst⟩ | ⟨l, es, rfl⟩
    · rcases app_progress (s := .id) hS hcons hΓ hΓw hv h₁ ⟨_, _, _, _, rfl⟩
        (fun v γ hv => ⟨_, .push hv h₂.isTermArg⟩) with hv' | hst
      · exact .inl hv'
      · exact .inr (.inl hst)
    · exact .inr (.inl ⟨_, .app hst⟩)
    · exact (hΓ.reset_jump h₁).elim
  | _, _, _, .jump _ _ _, _, _ => .inr (.inr ⟨_, _, rfl⟩)
  | _, _, _, .jumpVar hv _, hΓ, hΓw => (hΓ.not_id hv).elim
  | _, _, _, .lamId _ _ _ _, _, _ => .inl (.lam _ _ _)
  | _, _, _, .lamTy _ _ _ _, _, _ => .inl (.lam _ _ _)
  | _, _, _, .lamCo _ _ _ _ _, _, _ => .inl (.lam _ _ _)
  | _, _, _, .case h₁ _ _ _ halts hex, hΓ, hΓw => by
    rcases progress_gen hS hcons h₁ hΓ.reset (hΓw.reset hS) with hv | ⟨e', hst⟩ | ⟨l, es, rfl⟩
    · exact .inr (.inl (case_progress hS hcons hΓ hΓw hv h₁ halts hex))
    · exact .inr (.inl ⟨_, .case hst⟩)
    · exact (hΓ.reset_jump h₁).elim

/-- Progress: a closed well-typed expression is a value or reduces, provided
the signature is consistent. -/
theorem progress (hS : WfSig S) (hcons : Consistent S) {e t : Tm} (h : HasType S [] e t) :
    Value e ∨ ∃ e', Step S e e' := by
  rcases progress_gen hS hcons h (fun _ hx => by cases hx) .nil with hv | hst | ⟨l, es, rfl⟩
  · exact .inl hv
  · exact .inr hst
  · cases h with
    | jump hv _ _ => simp [Ctx.varEntry] at hv
    | jumpVar hv _ => simp [Ctx.varEntry] at hv

/-- Type safety: a closed well-typed expression never reaches a stuck state,
provided the signature is consistent. -/
theorem type_safety (hS : WfSig S) (hcons : Consistent S) {e e' t : Tm} (h : HasType S [] e t)
    (hst : Steps S e e') : Value e' ∨ ∃ e'', Step S e' e'' :=
  progress hS hcons (subject_reduction_steps hS .nil h hst)

end DependentCore.FC
