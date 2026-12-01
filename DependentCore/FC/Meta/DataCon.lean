import DependentCore.FC.Meta.Inversion

/-!
# GHC Core: data constructor applications

The type of a data constructor is a telescope `∀ ā. ∀ b̄. t̄ → T ā`.  Applying
it to arguments instantiates the telescope; this file relates the typing of
such applications to the typing of the arguments, one binder at a time.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

/-! ## Extending a substitution by a list -/

/-- `extendSub τs σ`: the substitution replacing the `|τs|` most recent
variables by `τs` (the last element for index `0`) and the others according to
`σ`. -/
def extendSub (τs : List Tm) (σ : Nat → Tm) (i : Nat) : Tm :=
  if h : i < τs.length then τs[τs.length - 1 - i] else σ (i - τs.length)

theorem extendSub_nil (σ : Nat → Tm) : extendSub [] σ = σ := by
  funext i; simp [extendSub]

theorem extendSub_var (τs : List Tm) : extendSub τs Tm.var = substOfList τs := by
  funext i; simp [extendSub, substOfList]

theorem extendSub_append (τs ss : List Tm) (σ : Nat → Tm) :
    extendSub ss (extendSub τs σ) = extendSub (τs ++ ss) σ := by
  funext i
  simp only [extendSub, List.length_append]
  by_cases h₁ : i < ss.length
  · rw [dif_pos h₁, dif_pos (by omega), List.getElem_append_right (by omega)]
    congr 1; omega
  · rw [dif_neg h₁]
    by_cases h₂ : i - ss.length < τs.length
    · rw [dif_pos h₂, dif_pos (by omega), List.getElem_append_left (by omega)]
      congr 1; omega
    · rw [dif_neg h₂, dif_neg (by omega)]; congr 1; omega

/-- Instantiating the most recent binder after extending. -/
theorem sub1_upSub_extendSub (τs : List Tm) (σ : Nat → Tm) (x : Tm) :
    Tm.subst (sub1 x) ∘ upSub (extendSub τs σ) = extendSub (τs ++ [x]) σ := by
  funext i
  cases i with
  | zero => simp [Function.comp, upSub, sub1, extendSub, Tm.subst]
  | succ i =>
    simp only [Function.comp, upSub]
    rw [← Tm.subst1_eq, Tm.subst1_shift]
    simp only [extendSub, List.length_append, List.length_singleton]
    by_cases h : i < τs.length
    · rw [dif_pos h, dif_pos (by omega), List.getElem_append_left (by omega)]
      congr 1; omega
    · rw [dif_neg h, dif_neg (by omega)]; congr 1; omega

/-! ## Inversion of spines -/

theorem SpineTy.inv_forAllTy {Γ : Ctx} {κ t r : Tm} {es : Tms}
    (h : SpineTy S Γ (.forAllTy .ty κ t) es r) (hes : es ≠ .nil) :
    ∃ x es', es = .cons (.type x) es' ∧ TyK S Γ x κ ∧ SpineTy S Γ (t.subst1 x) es' r := by
  cases h with
  | nil => exact absurd rfl hes
  | ty hk hs => exact ⟨_, _, rfl, hk, hs⟩

theorem SpineTy.inv_forAllTyCo {Γ : Ctx} {φ t r : Tm} {es : Tms}
    (h : SpineTy S Γ (.forAllTy .co φ t) es r) (hes : es ≠ .nil) :
    ∃ g es' t₁ κ₁ R κ₂ t₂, es = .cons (.coercion g) es' ∧
      φ.coParts? = some (t₁, κ₁, R, κ₂, t₂) ∧ CoTy S Γ .rel g t₁ κ₁ R κ₂ t₂ ∧
      SpineTy S Γ (t.subst1 g) es' r := by
  cases h with
  | nil => exact absurd rfl hes
  | co hφ hγ hs => exact ⟨_, _, _, _, _, _, _, rfl, hφ, hγ, hs⟩

theorem SpineTy.inv_arrow {Γ : Ctx} {l₁ l₂ a b r : Tm} {es : Tms}
    (h : SpineTy S Γ (Tm.arrow l₁ l₂ a b) es r) (hes : es ≠ .nil) :
    ∃ e es', es = .cons e es' ∧ HasType S (Ctx.reset Γ) e a ∧ SpineTy S Γ b es' r := by
  cases h with
  | nil => exact absurd rfl hes
  | tm he hs => exact ⟨_, _, rfl, he, hs⟩

/-! ## Instantiating `∀ ā:κ̄.` -/

theorem Tm.forAllTys_cons_subst (σ : Nat → Tm) (κ : Tm) (κs : List Tm) (b : Tm) :
    (Tm.forAllTys (κ :: κs) b).subst σ =
      .forAllTy .ty (κ.subst σ) ((Tm.forAllTys κs b).subst (upSub σ)) := rfl

/-- The arguments of a spine instantiating `∀ κ̄.` are types of the instantiated
kinds. -/
theorem SpineTy.forAllTys {Γ : Ctx} : ∀ (κs : List Tm) (b : Tm) (τs : List Tm) (σ : Nat → Tm)
    (es : Tms) (r : Tm),
    SpineTy S Γ ((Tm.forAllTys κs b).subst (extendSub τs σ)) es r → κs.length ≤ es.length →
    ∃ xs rest, es = (Tms.ofList (xs.map .type)).append rest ∧ xs.length = κs.length ∧
      (∀ (j : Nat) (x κ : Tm), xs[j]? = some x → κs[j]? = some κ →
        TyK S Γ x (κ.subst (extendSub (τs ++ xs.take j) σ))) ∧
      SpineTy S Γ (b.subst (extendSub (τs ++ xs) σ)) rest r
  | [], b, τs, σ, es, r, h, _ =>
    ⟨[], es, rfl, rfl, fun _ _ _ h => by simp at h, by simpa using h⟩
  | κ :: κs, b, τs, σ, es, r, h, hlen => by
    rw [Tm.forAllTys_cons_subst] at h
    obtain ⟨x, es', rfl, hx, hs⟩ := h.inv_forAllTy (by intro e; subst e; simp [Tms.length] at hlen)
    rw [Tm.subst1_eq, Tm.subst_subst, sub1_upSub_extendSub] at hs
    obtain ⟨xs, rest, rfl, hl, hk, hs'⟩ :=
      SpineTy.forAllTys κs b (τs ++ [x]) σ es' r hs (by simp [Tms.length] at hlen; omega)
    refine ⟨x :: xs, rest, rfl, by simp [hl], ?_, by simpa using hs'⟩
    intro j y κ' hy hκ'
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy hκ'
      subst hy hκ'
      simpa using hx
    | succ j =>
      simp only [List.getElem?_cons_succ] at hy hκ'
      have := hk j y κ' hy hκ'
      simpa using this

theorem SpineTy.ofForAllTys {Γ : Ctx} : ∀ (κs : List Tm) (b : Tm) (τs : List Tm) (σ : Nat → Tm)
    (xs : List Tm) (rest : Tms) (r : Tm), xs.length = κs.length →
    (∀ (j : Nat) (x κ : Tm), xs[j]? = some x → κs[j]? = some κ →
      TyK S Γ x (κ.subst (extendSub (τs ++ xs.take j) σ))) →
    SpineTy S Γ (b.subst (extendSub (τs ++ xs) σ)) rest r →
    SpineTy S Γ ((Tm.forAllTys κs b).subst (extendSub τs σ))
      ((Tms.ofList (xs.map .type)).append rest) r
  | [], b, τs, σ, [], rest, r, _, _, h => by simpa [Tm.forAllTys, Tms.ofList, Tms.append] using h
  | κ :: κs, b, τs, σ, x :: xs, rest, r, hl, hk, h => by
    rw [Tm.forAllTys_cons_subst]
    refine .ty (by simpa using hk 0 x κ rfl rfl) ?_
    rw [Tm.subst1_eq, Tm.subst_subst, sub1_upSub_extendSub]
    refine SpineTy.ofForAllTys κs b (τs ++ [x]) σ xs rest r (by simpa using hl) ?_ (by simpa using h)
    intro j y κ' hy hκ'
    have := hk (j + 1) y κ' (by simpa using hy) (by simpa using hκ')
    simpa using this

/-! ## Instantiating the fields -/

theorem fieldsTy_shift (l r : Tm) : ∀ (fs : List Field) (c : Nat),
    fieldsTy fs c l r = (fieldsTy fs 0 l r).shift c
  | [], c => by simp [fieldsTy, Tm.shift_zero]
  | .tm lf t :: fs, c => by
    simp only [fieldsTy, Tm.arrow_shift, Tm.shift_zero, Tm.shift_shift, Nat.zero_add]
    rw [fieldsTy_shift l r fs c]
  | .co φ :: fs, c => by
    simp only [fieldsTy, Tm.shift_zero]
    rw [fieldsTy_shift l r fs (c + 1), fieldsTy_shift l r fs 1]
    simp only [Tm.shift, Tm.ren, Tm.ren_ren]
    congr 2

/-- The arguments for the fields of a data constructor, against the field types
instantiated by `θ`. -/
inductive FieldsOk (S : Sig) (Γ : Ctx) (θ : Nat → Tm) : List Field → List Tm → Prop where
  | nil : FieldsOk S Γ θ [] []
  | tm {l t e : Tm} {fs : List Field} {es : List Tm} :
      HasType S (Ctx.reset Γ) e (t.subst θ) → FieldsOk S Γ θ fs es →
      FieldsOk S Γ θ (.tm l t :: fs) (e :: es)
  | co {φ g t₁ κ₁ κ₂ t₂ : Tm} {R : Role} {fs : List Field} {es : List Tm} :
      (φ.subst θ).coParts? = some (t₁, κ₁, R, κ₂, t₂) → CoTy S Γ .rel g t₁ κ₁ R κ₂ t₂ →
      FieldsOk S Γ θ fs es → FieldsOk S Γ θ (.co φ :: fs) (.coercion g :: es)

theorem FieldsOk.length {Γ : Ctx} {θ : Nat → Tm} {fs : List Field} {es : List Tm}
    (h : FieldsOk S Γ θ fs es) : es.length = fs.length := by
  induction h <;> simp_all

theorem fieldsTy_co_subst (θ : Nat → Tm) (φ l r : Tm) (fs : List Field) :
    (fieldsTy (.co φ :: fs) 0 l r).subst θ =
      .forAllTy .co (φ.subst θ) (((fieldsTy fs 0 l r).subst θ).shift 1) := by
  simp only [fieldsTy, Tm.shift_zero, Tm.subst]
  rw [fieldsTy_shift l r fs 1, show upSub θ = upSubN 1 θ from rfl, Tm.shift_subst_upSubN]

theorem fieldsTy_tm_subst (θ : Nat → Tm) (lf t l r : Tm) (fs : List Field) :
    (fieldsTy (.tm lf t :: fs) 0 l r).subst θ =
      Tm.arrow (lf.subst θ) ((fieldsLev fs l).subst θ) (t.subst θ) ((fieldsTy fs 0 l r).subst θ) := by
  simp only [fieldsTy, Tm.shift_zero, Tm.arrow_subst]

/-- Inversion of the field arguments. -/
theorem SpineTy.fields {Γ : Ctx} {θ : Nat → Tm} {l r : Tm} : ∀ (fs : List Field) (es : Tms) (t : Tm),
    SpineTy S Γ ((fieldsTy fs 0 l r).subst θ) es t → es.length = fs.length →
    FieldsOk S Γ θ fs es.toList ∧ t = r.subst θ
  | [], .nil, t, h, _ => by
    simp only [fieldsTy, Tm.shift_zero] at h
    exact ⟨.nil, (h.inv_nil rfl).symm⟩
  | [], .cons _ _, _, _, h => absurd h (Nat.succ_ne_zero _)
  | .tm lf ft :: fs, es, t, h, hlen => by
    rw [fieldsTy_tm_subst] at h
    obtain ⟨e, es', rfl, he, hs⟩ := h.inv_arrow (by
      intro e; subst e; exact absurd hlen (Nat.succ_ne_zero _).symm)
    obtain ⟨hf, rfl⟩ := SpineTy.fields fs es' t hs (Nat.succ.inj hlen)
    exact ⟨.tm he hf, rfl⟩
  | .co φ :: fs, es, t, h, hlen => by
    rw [fieldsTy_co_subst] at h
    obtain ⟨g, es', t₁, κ₁, R, κ₂, t₂, rfl, hφ, hg, hs⟩ :=
      h.inv_forAllTyCo (by intro e; subst e; exact absurd hlen (Nat.succ_ne_zero _).symm)
    rw [Tm.subst1_shift] at hs
    obtain ⟨hf, rfl⟩ := SpineTy.fields fs es' t hs (Nat.succ.inj hlen)
    exact ⟨.co hφ hg hf, rfl⟩

theorem SpineTy.ofFields {Γ : Ctx} {θ : Nat → Tm} {l r : Tm} {fs : List Field} {es : List Tm}
    (h : FieldsOk S Γ θ fs es) : SpineTy S Γ ((fieldsTy fs 0 l r).subst θ) (Tms.ofList es) (r.subst θ) := by
  induction h with
  | nil => simp [fieldsTy, Tm.shift_zero, Tms.ofList]; exact .nil
  | tm he _ ih => rw [fieldsTy_tm_subst]; exact .tm he ih
  | co hφ hg _ ih =>
    rw [fieldsTy_co_subst]
    refine .co hφ hg ?_
    rw [Tm.subst1_shift]; exact ih

/-! ## Data constructor applications -/

theorem HasType.inv_con {Γ : Ctx} {K : Name} {σ : Tm} (h : HasType S Γ (.con K) σ) :
    (S.datacon K).isSome ∧ σ = S.dataConRepType K := by
  cases h with
  | con h => exact ⟨h, rfl⟩

theorem Tm.boundVars_subst {ts ss : List Tm} :
    (Tm.boundVars ts.length ss.length).map (·.subst (substOfList (ts ++ ss))) = ts := by
  apply List.ext_getElem (by simp [Tm.boundVars])
  intro i h₁ h₂
  have hn : i < ts.length := by simpa [Tm.boundVars] using h₁
  simp only [Tm.boundVars, List.getElem_map, List.getElem_reverse, List.getElem_range, Tm.subst,
    List.length_range]
  have e : ts.length - 1 - i + ss.length < (ts ++ ss).length := by simp; omega
  rw [substOfList_lt e]
  have e' : (ts ++ ss).length - 1 - (ts.length - 1 - i + ss.length) = i := by simp; omega
  simp only [e', List.getElem_append_left hn]

theorem DataConInfo.result_subst (d : DataConInfo) {ts ss : List Tm}
    (h₁ : ts.length = d.univs.length) (h₂ : ss.length = d.exs.length) :
    d.result.subst (substOfList (ts ++ ss)) = .tyConApp (.alg d.tycon) (Tms.ofList ts) := by
  simp only [DataConInfo.result, Tm.subst, ← Tms.ofList_map_subst, ← h₁, ← h₂, Tm.boundVars_subst]

theorem Sig.dataConRepType_eq {K : Name} {d : DataConInfo} (hd : S.datacon K = some d) :
    S.dataConRepType K = Tm.forAllTys d.univs (Tm.forAllTys d.exs
      (fieldsTy d.fields 0 (d.resLev.shift d.exs.length) d.result)) := by
  simp [Sig.dataConRepType, hd]

/-- The arguments of a saturated data constructor application: the universal
and existential types, and the fields. -/
structure ConArgs (S : Sig) (Γ : Ctx) (d : DataConInfo) (ts ss es : List Tm) : Prop where
  univs_length : ts.length = d.univs.length
  exs_length : ss.length = d.exs.length
  univs : ∀ (a : Nat) (x κ : Tm), ts[a]? = some x → d.univs[a]? = some κ →
    TyK S Γ x (κ.subst (substOfList (ts.take a)))
  exs : ∀ (j : Nat) (x κ : Tm), ss[j]? = some x → d.exs[j]? = some κ →
    TyK S Γ x (κ.subst (substOfList (ts ++ ss.take j)))
  fields : FieldsOk S Γ (substOfList (ts ++ ss)) d.fields es

theorem Tms.ofList_toList : ∀ ts : Tms, Tms.ofList ts.toList = ts
  | .nil => rfl
  | .cons t ts => by simp [Tms.toList, Tms.ofList, Tms.ofList_toList ts]

/-- The arguments of a data constructor application, in order. -/
def conArgList (ts ss es : List Tm) : Tms :=
  (Tms.ofList (ts.map .type)).append ((Tms.ofList (ss.map .type)).append (Tms.ofList es))

theorem Tms.length_append : ∀ (ts ts' : Tms), (ts.append ts').length = ts.length + ts'.length
  | .nil, _ => by simp [Tms.append, Tms.length]
  | .cons _ ts, ts' => by simp [Tms.append, Tms.length, Tms.length_append ts ts']; omega

theorem HasType.inv_conApp (hS : WfSig S) {Γ : Ctx} {K : Name} {args : Tms} {s : Tm} {d : DataConInfo}
    (h : HasType S Γ (Tms.apps (.con K) args) s) (hd : S.datacon K = some d)
    (hlen : args.length = d.univs.length + d.arity) :
    ∃ ts ss es, args = conArgList ts ss es ∧ ConArgs S Γ d ts ss es ∧
      s = .tyConApp (.alg d.tycon) (Tms.ofList ts) := by
  obtain ⟨σ, h₁, h₂, hsp⟩ := h.inv_apps hS
  have hσ : σ = S.dataConRepType K := by
    by_cases he : args = .nil
    · exact (h₁ he).inv_con.2
    · exact (h₂ he).inv_con.2
  subst hσ
  rw [Sig.dataConRepType_eq hd, ← Tm.subst_var (Tm.forAllTys _ _)] at hsp
  have hl : d.univs.length ≤ args.length := by rw [hlen]; omega
  obtain ⟨ts, rest₁, rfl, hts, hkts, hs₁⟩ :=
    SpineTy.forAllTys (S := S) d.univs _ [] Tm.var args s (by rwa [extendSub_nil]) hl
  rw [Tms.length_append, Tms.length_ofList, List.length_map] at hlen
  obtain ⟨ss, rest₂, rfl, hss, hkss, hs₂⟩ :=
    SpineTy.forAllTys (S := S) d.exs _ ts Tm.var rest₁ s (by simpa using hs₁)
      (by simp only [DataConInfo.arity] at hlen; omega)
  rw [Tms.length_append, Tms.length_ofList, List.length_map] at hlen
  have hes : rest₂.length = d.fields.length := by simp only [DataConInfo.arity] at hlen; omega
  rw [extendSub_var] at hs₂
  obtain ⟨hf, rfl⟩ := SpineTy.fields d.fields rest₂ s hs₂ hes
  refine ⟨ts, ss, rest₂.toList, ?_, ⟨by simpa using hts, hss, ?_, ?_, hf⟩, ?_⟩
  · simp only [conArgList, Tms.ofList_toList]
  · intro a x κ hx hκ; simpa [extendSub_var] using hkts a x κ hx hκ
  · intro j x κ hx hκ; simpa [extendSub_var] using hkss j x κ hx hκ
  · exact d.result_subst (by simpa using hts) hss

theorem HasType.conApp (hS : WfSig S) {Γ : Ctx} {K : Name} {d : DataConInfo} {ts ss es : List Tm}
    (hd : S.datacon K = some d) (h : ConArgs S Γ d ts ss es) :
    HasType S Γ (Tms.apps (.con K) (conArgList ts ss es)) (.tyConApp (.alg d.tycon) (Tms.ofList ts)) := by
  apply SpineTy.apps hS ?_ (fun Γ' _ => HasType.con (by simp [hd]))
  rw [Sig.dataConRepType_eq hd, ← Tm.subst_var (Tm.forAllTys _ _), ← extendSub_nil Tm.var]
  apply SpineTy.ofForAllTys d.univs _ [] Tm.var ts _ _ h.univs_length
  · intro a x κ hx hκ; simpa [extendSub_var] using h.univs a x κ hx hκ
  · simp only [List.nil_append]
    apply SpineTy.ofForAllTys d.exs _ ts Tm.var ss _ _ h.exs_length
    · intro j x κ hx hκ; simpa [extendSub_var] using h.exs j x κ hx hκ
    · rw [extendSub_var, ← d.result_subst h.univs_length h.exs_length]
      exact SpineTy.ofFields h.fields

/-! ## Instantiating a telescope of entries -/

theorem substOfList_shift_take {vs : List Tm} {i j : Nat} (h : j + i + 1 = vs.length) :
    (fun k => substOfList vs (k + (i + 1))) = substOfList (vs.take j) := by
  funext k
  rcases Nat.lt_or_ge k j with hk | hk
  · rw [substOfList_lt (by omega), substOfList_lt (by simp; omega)]
    simp only [List.getElem_take]
    congr 1; simp; omega
  · rw [substOfList_ge (by omega), substOfList_ge (by simp; omega)]
    congr 1; simp; omega

theorem Entry.shift_subst_take (e : Entry) {vs : List Tm} {i j : Nat} (h : j + i + 1 = vs.length) :
    (e.shift (i + 1)).subst (substOfList vs) = e.subst (substOfList (vs.take j)) := by
  have := substOfList_shift_take h
  cases e <;> simp only [Entry.shift_def, Entry.subst, Tm.shift, Tm.subst_ren, Function.comp_def,
    this]

theorem Ctx.varEntry_lt : ∀ (Γ : Ctx) (i : Nat) (h : i < Γ.length),
    Γ.varEntry i = some (Γ[i].shift (i + 1))
  | [], _, h => absurd h (by simp)
  | e :: Γ, 0, _ => rfl
  | e :: Γ, i + 1, h => by
    rw [Ctx.varEntry_cons_succ, Ctx.varEntry_lt Γ i (by simp at h; omega)]
    simp [Entry.shift_shift]

theorem Entry.shift_subst_substOfList (e : Entry) (vs : List Tm) :
    (e.shift vs.length).subst (substOfList vs) = e := by
  have : (fun i => substOfList vs (i + vs.length)) = Tm.var := by
    funext i; rw [substOfList_ge (by omega)]; congr 1; omega
  cases e <;> simp only [Entry.shift_def, Entry.subst, Tm.shift, Tm.subst_ren, Function.comp_def,
    this, Tm.subst_var]

theorem Tm.shift_subst_substOfList (t : Tm) (vs : List Tm) :
    (t.shift vs.length).subst (substOfList vs) = t := by
  have : (fun i => substOfList vs (i + vs.length)) = Tm.var := by
    funext i; rw [substOfList_ge (by omega)]; congr 1; omega
  simp only [Tm.shift, Tm.subst_ren, Function.comp_def, this, Tm.subst_var]

/-- Substituting values for a telescope of entries: each value must be
well-typed for its entry, instantiated with the preceding values. -/
theorem SubstOk.telescope {Γ : Ctx} (Δ : List Entry) (vs : List Tm) (hlen : vs.length = Δ.length)
    (h : ∀ (j : Nat) (e : Entry) (v : Tm), Δ[j]? = some e → vs[j]? = some v → ∀ Θ : Ctx,
      EntryOk S (Θ ++ Γ) (v.shift Θ.length) ((e.subst (substOfList (vs.take j))).shift Θ.length)) :
    SubstOk S Γ (substOfList vs) (Δ.reverse ++ Γ) := by
  intro i e' he' Θ
  rcases Nat.lt_or_ge i Δ.length with hi | hi
  · rw [Ctx.varEntry_append_lt _ _ (by simpa using hi), Ctx.varEntry_lt _ _ (by simpa using hi)]
      at he'
    simp only [Option.some.injEq, List.getElem_reverse] at he'
    subst he'
    have hj : Δ.length - 1 - i < Δ.length := by omega
    rw [substOfList_lt (by omega), Entry.shift_subst_take _ (j := Δ.length - 1 - i) (by omega)]
    exact h _ _ _ (List.getElem?_eq_getElem hj) (by rw [List.getElem?_eq_getElem (by omega)]; congr 2; omega) Θ
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + Δ.length := ⟨i - Δ.length, by omega⟩
    rw [show Δ.length = Δ.reverse.length by simp, Ctx.varEntry_append_ge] at he'
    obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.1 he'
    rw [List.length_reverse, ← hlen, Entry.shift_subst_substOfList, substOfList_ge (by omega)]
    simp only [Nat.add_sub_cancel]
    apply EntryOk.var
    show (Θ ++ Γ).varEntry (k + Θ.length) = _
    rw [Ctx.varEntry_append_ge, he₀]; rfl

end DependentCore.FC
