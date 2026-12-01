import DependentCore.FC.Meta.DataCon

/-!
# GHC Core: typing of matched alternatives

The alternatives of a `case` for a constructor, literal or default, and the
typing of the reduct of `S_MatchData`.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

/-! ## Finding alternatives -/

theorem AltsTy.findData {Γ : Ctx} {s t u : Tm} {K : Name} {n : Nat} :
    ∀ {alts : Alts}, AltsTy S Γ s alts t → alts.findData? K = some (n, u) →
      ∃ d ss, S.datacon K = some d ∧ s = .tyConApp (.alg d.tycon) ss ∧
        ss.length = d.univs.length ∧ n = d.arity ∧
        HasType S (Γ.extend (d.altEntries ss.toList)) u (t.shift n)
  | _, .nil, h => nomatch h
  | _, .dflt _ hs, h => hs.findData (by simpa [Alts.findData?] using h)
  | _, .lit _ _ hs, h => hs.findData (by simpa [Alts.findData?] using h)
  | _, .data (K := K') hd hs hlen _ hn he has, h => by
    simp only [Alts.findData?] at h
    split at h
    · rename_i hK
      subst hK
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, hd, hs, hlen, hn, he⟩
    · exact has.findData h

theorem AltsTy.findLit {Γ : Ctx} {s t u : Tm} {l : Lit} :
    ∀ {alts : Alts}, AltsTy S Γ s alts t → alts.findLit? l = some u →
      s = S.litType l ∧ HasType S Γ u t
  | _, .nil, h => nomatch h
  | _, .dflt _ hs, h => hs.findLit (by simpa [Alts.findLit?] using h)
  | _, .data _ _ _ _ _ _ hs, h => hs.findLit (by simpa [Alts.findLit?] using h)
  | _, .lit (l := l') hl he hs, h => by
    simp only [Alts.findLit?] at h
    split at h
    · rename_i hl'
      subst hl'
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hl, he⟩
    · exact hs.findLit h

theorem AltsTy.findDefault {Γ : Ctx} {s t u : Tm} :
    ∀ {alts : Alts}, AltsTy S Γ s alts t → alts.findDefault? = some u → HasType S Γ u t
  | _, .nil, h => nomatch h
  | _, .dflt he _, h => by simp only [Alts.findDefault?, Option.some.injEq] at h; subst h; exact he
  | _, .lit _ _ hs, h => hs.findDefault (by simpa [Alts.findDefault?] using h)
  | _, .data _ _ _ _ _ _ hs, h => hs.findDefault (by simpa [Alts.findDefault?] using h)

/-! ## Closedness computations -/

theorem Tm.shift_subst_append (t : Tm) (L M : List Tm) :
    (t.shift M.length).subst (substOfList (L ++ M)) = t.subst (substOfList L) := by
  simp only [Tm.shift, Tm.subst_ren]
  congr 1; funext k
  simp only [Function.comp]
  rcases Nat.lt_or_ge k L.length with hk | hk
  · rw [substOfList_lt (by simp; omega), substOfList_lt hk, List.getElem_append_left (by simp; omega)]
    congr 1; simp; omega
  · rw [substOfList_ge (by simp; omega), substOfList_ge hk]; congr 1; simp; omega

theorem Tm.ClosedUnder.inst_shifted {κ e : Tm} {ts xs : List Tm}
    (h : κ.ClosedUnder (ts.length + xs.length)) :
    (κ.subst (upSubN xs.length (substOfList (ts.map (·.shift 1))))).subst (substOfList (e :: xs)) =
      κ.subst (substOfList (ts ++ xs)) := by
  rw [Tm.subst_subst]
  apply h.subst_congr
  intro i hi
  simp only [Function.comp]
  rcases Nat.lt_or_ge i xs.length with hx | hx
  · rw [upSubN_lt _ hx]
    simp only [Tm.subst]
    rw [substOfList_lt (by simp; omega), substOfList_lt (by simp; omega),
      List.getElem_append_right (by simp; omega)]
    simp only [List.length_cons]
    rw [List.getElem_cons]
    split
    · exfalso; omega
    · congr 1; simp only [List.length_append]; omega
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + xs.length := ⟨i - xs.length, by omega⟩
    rw [upSubN_add, substOfList_lt (by simp; omega), List.getElem_map, Tm.shift_shift,
      show 1 + xs.length = (e :: xs).length by simp; omega, Tm.shift_subst_substOfList,
      substOfList_lt (by simp; omega), List.getElem_append_left (by simp; omega)]
    congr 1; simp; omega

/-! ## Typing of the reduct of `S_MatchData` -/

theorem HasType.weakenReset (hS : WfSig S) {Γ : Ctx} {e t : Tm} (h : HasType S (Ctx.reset Γ) e t)
    (Θ : Ctx) : ∀ Γ', Ctx.reset Γ' = Ctx.reset (Θ ++ Γ) →
      HasType S Γ' (e.shift Θ.length) (t.shift Θ.length) := by
  intro Γ' hΓ'
  have := h.weaken hS (Ctx.reset Θ)
  rw [Ctx.length_reset, ← Ctx.reset_append] at this
  exact this.relabel hS (by rw [hΓ'])

theorem TyK.weakenReset (hS : WfSig S) {Γ : Ctx} {t κ : Tm} (h : TyK S (Ctx.reset Γ) t κ)
    (Θ : Ctx) : TyK S (Θ ++ Γ) (t.shift Θ.length) (κ.shift Θ.length) :=
  (h.sameTy hS (Ctx.sameTy_of_reset (by simp))).weaken hS Θ

theorem CoTy.weakenReset (hS : WfSig S) {Γ : Ctx} {m : Mode} {γ t₁ κ₁ κ₂ t₂ : Tm} {R : Role}
    (h : CoTy S (Ctx.reset Γ) m γ t₁ κ₁ R κ₂ t₂) (Θ : Ctx) :
    CoTy S (Θ ++ Γ) m (γ.shift Θ.length) (t₁.shift Θ.length) (κ₁.shift Θ.length) R
      (κ₂.shift Θ.length) (t₂.shift Θ.length) :=
  (h.sameTy hS (Ctx.sameTy_of_reset (by simp))).weaken hS Θ

/-- The value substituted for the binder of a field: a coercion field binds the
coercion itself. -/
def fieldVal : Field → Tm → Tm
  | .co _, e => e.argOf
  | .tm _ _, e => e

/-- A field argument. -/
def FieldOk (S : Sig) (Γ : Ctx) (θ : Nat → Tm) : Field → Tm → Prop
  | .tm _ t, e => HasType S (Ctx.reset Γ) e (t.subst θ)
  | .co φ, e => ∃ g t₁ κ₁ R κ₂ t₂, e = .coercion g ∧
      (φ.subst θ).coParts? = some (t₁, κ₁, R, κ₂, t₂) ∧ CoTy S Γ .rel g t₁ κ₁ R κ₂ t₂

theorem FieldsOk.get {Γ : Ctx} {θ : Nat → Tm} : ∀ {fs : List Field} {es : List Tm},
    FieldsOk S Γ θ fs es → ∀ {c : Nat} {f : Field}, fs[c]? = some f →
      ∃ x, es[c]? = some x ∧ FieldOk S Γ θ f x
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .tm he hs, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, he⟩
  | _, _, .co hφ hg hs, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    exact ⟨_, rfl, _, _, _, _, _, _, rfl, hφ, hg⟩
  | _, _, .tm _ hs, c + 1, _, h => by simpa using hs.get (by simpa using h)
  | _, _, .co _ _ hs, c + 1, _, h => by simpa using hs.get (by simpa using h)

theorem fieldVals_get {fs : List Field} {es : List Tm} {c : Nat} {f : Field} {x : Tm}
    (hf : fs[c]? = some f) (hx : es[c]? = some x) :
    ((fs.zip es).map fun p => fieldVal p.1 p.2)[c]? = some (fieldVal f x) := by
  simp [List.getElem?_zip_eq_some, hf, hx]
  exact ⟨f, x, ⟨rfl, rfl⟩, rfl⟩

theorem Tms.shift_ofList (ts : List Tm) (n : Nat) :
    (Tms.ofList ts).ren (· + n) = Tms.ofList (ts.map (·.shift n)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Tms.ofList, Tms.ren, ih, Tm.shift]

theorem Tms.toList_ofList : ∀ ts : List Tm, (Tms.ofList ts).toList = ts
  | [] => rfl
  | t :: ts => by simp [Tms.ofList, Tms.toList, Tms.toList_ofList ts]

theorem Tms.ofList_injective : ∀ {ts ts' : List Tm}, Tms.ofList ts = Tms.ofList ts' → ts = ts'
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | t :: ts, t' :: ts', h => by
    simp only [Tms.ofList, Tms.cons.injEq] at h
    rw [h.1, Tms.ofList_injective h.2]

/-- The reduct of `S_MatchData` is well-typed. -/
theorem match_data (hS : WfSig S) {Γ : Ctx} {e s t u : Tm} {alts : Alts} {K : Name} {n : Nat}
    {d : DataConInfo} {ts ss es : List Tm} (hd : S.datacon K = some d)
    (hargs : ConArgs S (Ctx.reset Γ) d ts ss es) (hs : s = .tyConApp (.alg d.tycon) (Tms.ofList ts))
    (he : HasType S (Ctx.reset Γ) e s)
    (halts : AltsTy S (.id s :: Γ) (s.shift 1) alts (t.shift 1)) (hf : alts.findData? K = some (n, u)) :
    HasType S Γ (u.subst (substOfList (e :: (ss ++ (d.fields.zip es).map fun p => fieldVal p.1 p.2))))
      t := by
  obtain ⟨d', ss', hd', hs', hlen', hn, hu⟩ := halts.findData hf
  rw [hd] at hd'; cases hd'
  have hdc := hS.datacon_closed _ _ hd
  have hts := hargs.univs_length
  have hss := hargs.exs_length
  have hes := hargs.fields.length
  have hss' : ss'.toList = ts.map (·.shift 1) := by
    rw [hs] at hs'
    simp only [Tm.shift, Tm.ren, Tm.tyConApp.injEq] at hs'
    rw [← hs'.2, Tms.shift_ofList, Tms.toList_ofList]
  rw [hss'] at hu
  -- the telescope of the case binder and the binders of the alternative
  let fvs := (d.fields.zip es).map fun p => fieldVal p.1 p.2
  have hfvs : fvs.length = d.fields.length := by simp [fvs, hes]
  let Δ := Entry.id s :: d.altEntries (ts.map (·.shift 1))
  have hctx : Ctx.extend (.id s :: Γ) (d.altEntries (ts.map (·.shift 1))) = Δ.reverse ++ Γ := by
    simp [Δ, Ctx.extend_eq]
  rw [hctx] at hu
  have hσ : SubstOk S Γ (substOfList (e :: (ss ++ fvs))) (Δ.reverse ++ Γ) := by
    apply SubstOk.telescope
    · simp [Δ, fvs, hes, hss, DataConInfo.arity]
    intro j x v hx hv Θ
    rcases j with _ | j
    · simp only [Δ, List.getElem?_cons_zero, Option.some.injEq] at hx hv
      subst hx hv
      intro Γ' hΓ'
      have e₀ : (substOfList ([] : List Tm)) = Tm.var := by funext i; simp [substOfList]
      simp only [List.take_zero, e₀, Entry.subst, Tm.subst_var, Entry.shift_def]
      exact he.weakenReset hS Θ Γ' hΓ'
    · simp only [Δ, List.getElem?_cons_succ, List.take_succ_cons] at hx hv ⊢
      rcases Nat.lt_or_ge j d.exs.length with hj | hj
      · -- an existential type variable
        rw [DataConInfo.altEntries, List.getElem?_append_left (by simpa using hj),
          List.getElem?_imap] at hx
        rw [List.getElem?_append_left (by omega)] at hv
        obtain ⟨κ, hκ, rfl⟩ := Option.map_eq_some_iff.1 hx
        rw [List.take_append_of_le_length (by omega)]
        have hlj : (ss.take j).length = j := by simp; omega
        have hc : κ.ClosedUnder (ts.length + (ss.take j).length) := by
          rw [hts, hlj]; exact hdc.exs j κ hκ
        simp only [Entry.subst, Entry.shift_def]
        have := hc.inst_shifted (e := e)
        rw [hlj] at this
        rw [this]
        exact (hargs.exs j v κ hv hκ).weakenReset hS Θ
      · -- a field
        obtain ⟨c, rfl⟩ : ∃ c, j = d.exs.length + c := ⟨j - d.exs.length, by omega⟩
        rw [DataConInfo.altEntries, List.getElem?_append_right (by simp), List.getElem?_imap]
          at hx
        simp only [List.length_imap, Nat.add_sub_cancel_left] at hx
        rw [List.getElem?_append_right (by omega)] at hv
        simp only [hss, Nat.add_sub_cancel_left] at hv
        obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 hx
        obtain ⟨x', hx', hok⟩ := hargs.fields.get hf
        rw [fieldVals_get hf hx', Option.some.injEq] at hv
        subst hv
        have hcl : c < fvs.length := by
          rw [hfvs, ← hes]; exact (List.getElem?_eq_some_iff.1 hx').1
        have htake : (ss ++ fvs).take (d.exs.length + c) = ss ++ fvs.take c := by
          rw [← hss, List.take_append]; simp
          exact List.take_of_length_le (by omega)
        rw [htake, ← List.cons_append]
        have hlc : (fvs.take c).length = c := by simp; omega
        have hfc := hdc.fields f (List.mem_of_getElem? hf)
        cases f with
        | tm l ft =>
          have hc : ft.ClosedUnder (ts.length + ss.length) := by rw [hts, hss]; exact hfc.2
          intro Γ' hΓ'
          have h₁ := Tm.shift_subst_append (ft.subst (upSubN d.exs.length
            (substOfList (ts.map (·.shift 1))))) (e :: ss) (fvs.take c)
          rw [hlc] at h₁
          rw [h₁, ← hss, hc.inst_shifted, ← Tm.shift_eq_ren]
          simp only [FieldOk, Ctx.reset_reset] at hok
          exact hok.weakenReset hS Θ Γ' hΓ'
        | co φ =>
          have hc : φ.ClosedUnder (ts.length + ss.length) := by rw [hts, hss]; exact hfc
          obtain ⟨g, t₁, κ₁, R, κ₂, t₂, rfl, hφ, hg⟩ := hok
          intro t₁' κ₁' R' κ₂' t₂' hφ'
          have h₁ := Tm.shift_subst_append (φ.subst (upSubN d.exs.length
            (substOfList (ts.map (·.shift 1))))) (e :: ss) (fvs.take c)
          rw [hlc] at h₁
          rw [h₁, ← hss, hc.inst_shifted] at hφ'
          rw [← Tm.shift_eq_ren, Tm.coParts?_shift _ hφ] at hφ'
          simp only [Option.some.injEq, Prod.mk.injEq] at hφ'
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hφ'
          exact hg.weakenReset hS Θ
  have := hu.substGen hS [] rfl hσ
  simp only [Ctx.substN, List.nil_append, List.length_nil, upSubN] at this
  rw [Tm.shift_shift, hn,
    show 1 + d.arity = (e :: (ss ++ fvs)).length by simp [DataConInfo.arity, hss, hfvs]; omega,
    Tm.shift_subst_substOfList] at this
  exact this

end DependentCore.FC
