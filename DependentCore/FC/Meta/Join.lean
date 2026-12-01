import DependentCore.FC.Meta.Push

/-!
# GHC Core: typing of the reducts of join points

A jump instantiates the right-hand side of its join point with its arguments,
and labels that can no longer be jumped to may be replaced by anything.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

/-! ## Instantiating the parameters of a join point -/

theorem HasType.argOf_eq {Γ : Ctx} {e t : Tm} (h : HasType S Γ e t) : e.argOf = e := by
  cases e <;> first | rfl | cases h

theorem Tm.shift1_subst_extendSub (t x : Tm) (τs : List Tm) (σ : Nat → Tm) :
    (t.shift 1).subst (extendSub (τs ++ [x]) σ) = t.subst (extendSub τs σ) := by
  rw [← sub1_upSub_extendSub, ← Tm.subst_subst, show upSub (extendSub τs σ) =
    upSubN 1 (extendSub τs σ) from rfl, Tm.shift_subst_upSubN, ← Tm.subst1_eq, Tm.subst1_shift]

/-- The arguments of a jump against the first `I` binders of the label type:
they instantiate the telescope of parameters, and the result type is the
instantiated remainder. -/
theorem SpineTy.split_inst (hS : WfSig S) {Γ : Ctx} : ∀ (I : Nat) (σ : Tm) (τs : List Tm)
    (Δ : List Entry) (ρ : Tm) (es : Tms) (t : Tm),
    split I σ = some (Δ, ρ) → es.length = I → SpineTy S Γ (σ.subst (extendSub τs Tm.var)) es t →
    (∀ (j : Nat) (e : Entry) (v : Tm), Δ[j]? = some e → (es.toList.map Tm.argOf)[j]? = some v →
      ∀ Θ : Ctx, EntryOk S (Θ ++ Γ) (v.shift Θ.length)
        ((e.subst (extendSub (τs ++ (es.toList.map Tm.argOf).take j) Tm.var)).shift Θ.length)) ∧
    t = ρ.subst (extendSub (τs ++ es.toList.map Tm.argOf) Tm.var)
  | 0, σ, τs, Δ, ρ, es, t, h, hlen, hs => by
    simp only [split, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases es with
    | cons _ _ => exact absurd hlen (Nat.succ_ne_zero _)
    | nil =>
      refine ⟨fun j e v he => by simp at he, ?_⟩
      simpa [Tms.toList] using (hs.inv_nil rfl).symm
  | n + 1, σ, τs, Δ, ρ, es, t, h, hlen, hs => by
    have hne : es ≠ .nil := by intro e; subst e; exact absurd hlen (Nat.succ_ne_zero _).symm
    rw [split.eq_def] at h
    split at h
    · exfalso; omega
    · rename_i m s κ b hm
      obtain ⟨rfl⟩ : n = m := by simpa using hm
      obtain ⟨⟨Δ', ρ'⟩, h', he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      cases s with
      | ty =>
        obtain ⟨x, es', rfl, hx, hs'⟩ := SpineTy.inv_forAllTy (S := S) hs hne
        rw [Tm.subst1_eq, Tm.subst_subst, sub1_upSub_extendSub] at hs'
        obtain ⟨ih₁, ih₂⟩ := SpineTy.split_inst hS n b (τs ++ [x]) Δ' _ es' t h'
          (Nat.succ.inj hlen) hs'
        refine ⟨?_, by simpa [Tms.toList, Tm.argOf] using ih₂⟩
        intro j e v he hv
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Tms.toList, List.map_cons,
            Tm.argOf] at he hv
          subst he hv
          simpa [Entry.ofBinder, Entry.subst] using EntryOk.ofTy hS hx
        | succ j =>
          simp only [List.getElem?_cons_succ, Tms.toList, List.map_cons, Tm.argOf] at he hv
          simpa [Tms.toList, Tm.argOf] using ih₁ j e v he hv
      | co =>
        obtain ⟨g, es', t₁, κ₁, R, κ₂, t₂, rfl, hφ, hg, hs'⟩ := SpineTy.inv_forAllTyCo (S := S) hs hne
        rw [Tm.subst1_eq, Tm.subst_subst, sub1_upSub_extendSub] at hs'
        obtain ⟨ih₁, ih₂⟩ := SpineTy.split_inst hS n b (τs ++ [g]) Δ' _ es' t h'
          (Nat.succ.inj hlen) hs'
        refine ⟨?_, by simpa [Tms.toList, Tm.argOf] using ih₂⟩
        intro j e v he hv
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Tms.toList, List.map_cons,
            Tm.argOf] at he hv
          subst he hv
          simpa [Entry.ofBinder, Entry.subst] using EntryOk.ofCo (av := true) hS hφ hg
        | succ j =>
          simp only [List.getElem?_cons_succ, Tms.toList, List.map_cons, Tm.argOf] at he hv
          simpa [Tms.toList, Tm.argOf] using ih₁ j e v he hv
      | id => cases hs; exact absurd rfl hne
    · rename_i m l₁ l₂ a b hm
      obtain ⟨rfl⟩ : n = m := by simpa using hm
      obtain ⟨⟨Δ', ρ'⟩, h', he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨x, es', rfl, hx, hs'⟩ := SpineTy.inv_arrow (S := S) (l₁ := l₁.subst _)
        (l₂ := l₂.subst _) hs hne
      have hxa := hx.argOf_eq
      rw [← Tm.shift1_subst_extendSub b x] at hs'
      obtain ⟨ih₁, ih₂⟩ := SpineTy.split_inst hS n (b.shift 1) (τs ++ [x]) Δ' _ es' t h'
        (Nat.succ.inj hlen) hs'
      refine ⟨?_, by simpa [Tms.toList, hxa] using ih₂⟩
      intro j e v he hv
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Tms.toList, List.map_cons,
          hxa] at he hv
        subst he hv
        simpa [Entry.subst] using EntryOk.ofId hS hx
      | succ j =>
        simp only [List.getElem?_cons_succ, Tms.toList, List.map_cons, hxa] at he hv
        rw [show List.take (j + 1) (List.map Tm.argOf (Tms.cons x es').toList) =
          x.argOf :: List.take j (List.map Tm.argOf es'.toList) from rfl, hxa]
        simpa using ih₁ j e v he hv
    · cases h

theorem HasType.jump_inst (hS : WfSig S) {Γ : Ctx} {I : Nat} {σ u t t' : Tm} {Δ : List Entry}
    {es : Tms} (hsp : split I σ = some (Δ, t.shift I)) (hu : HasType S (Γ.extend Δ) u (t.shift I))
    (hs : SpineTy S Γ σ es t') (hlen : es.length = I) :
    HasType S Γ (u.subst (substOfList (es.toList.map Tm.argOf))) t' := by
  have hΔ := split_length I σ hsp
  obtain ⟨h₁, h₂⟩ := SpineTy.split_inst hS I σ [] Δ _ es t' hsp hlen
    (by rwa [extendSub_nil, Tm.subst_var])
  simp only [List.nil_append, extendSub_var] at h₁ h₂
  have hvl : (es.toList.map Tm.argOf).length = Δ.length := by
    simp [hΔ, ← hlen, Tms.length_toList]
  have hσ := SubstOk.telescope (S := S) (Γ := Γ) Δ _ hvl h₁
  have := hu.subst0 hS (by rw [Ctx.extend_eq]; exact hσ)
  have hI : I = (es.toList.map Tm.argOf).length := by rw [hvl, hΔ]
  rw [h₂, hI, Tm.shift_subst_substOfList]
  rwa [hI, Tm.shift_subst_substOfList] at this

/-! ## Labels that can no longer be jumped to -/

theorem SubstOk.killLabels {Γ : Ctx} (L : List Entry) (xs : List Tm) (hlen : xs.length = L.length)
    (hL : ∀ e ∈ L, ∃ I σ, e = .label I σ false) : SubstOk S Γ (substOfList xs) (L.reverse ++ Γ) :=
  SubstOk.telescope L xs hlen fun _ e _ he _ _ => by
    obtain ⟨I, σ, rfl⟩ := hL e (List.mem_of_getElem? he)
    exact EntryOk.ofLabelFalse

theorem Ctx.reset_extend_reset (Γ : Ctx) (L : List Entry) :
    Ctx.reset (Γ.extend (L.map Entry.reset)) = Ctx.reset (Γ.extend L) := by
  simp [Ctx.extend_eq, Ctx.reset, List.map_reverse, List.map_map, Function.comp_def]

theorem JBinds.entries_label (bs : JBinds) :
    ∀ e ∈ bs.entries, ∃ I σ, e = .label I σ true := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  simp only [JBinds.entries, List.getElem_imap]
  exact ⟨_, _, rfl⟩

theorem JBinds.entries_reset_label (bs : JBinds) :
    ∀ e ∈ bs.entries.map Entry.reset, ∃ I σ, e = .label I σ false := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
  obtain ⟨I, σ, rfl⟩ := bs.entries_label e₀ he₀
  exact ⟨I, σ, rfl⟩

theorem Ctx.varEntry_append_ge_eq (Θ Θ' Γ : Ctx) (hl : Θ.length = Θ'.length) {i : Nat}
    (hi : Θ.length ≤ i) : (Θ ++ Γ).varEntry i = (Θ' ++ Γ).varEntry i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + Θ.length := ⟨i - Θ.length, by omega⟩
  rw [Ctx.varEntry_append_ge, hl, Ctx.varEntry_append_ge]

/-! ## Non-recursive join points -/

theorem HasType.joinJump (hS : WfSig S) {Γ : Ctx} {I : Nat} {σ u t : Tm} {es : Tms}
    (h : HasType S Γ (.joinNonRec I σ u (.jump 0 es)) t) (hlen : es.length = I) :
    HasType S Γ (u.subst (substOfList (jumpArgs [lamsOf I σ u] es))) t := by
  cases h with
  | joinNonRec hl hsp hu he =>
    cases he with
    | jump hv hlen' hs =>
      simp only [Ctx.varEntry_cons_zero, Entry.shift_def, Option.some.injEq, Entry.label.injEq]
        at hv
      obtain ⟨rfl, rfl, -⟩ := hv
      have hs' := hs.sameTy hS (Γ' := .label I σ false :: Γ) rfl
      have hs'' := hs'.subst0 hS (SubstOk.sub1 (x := lamsOf I σ u) fun _ => EntryOk.ofLabelFalse)
      rw [← Tm.subst1_eq, ← Tm.subst1_eq, Tm.subst1_shift, Tm.subst1_shift] at hs''
      have e1 : substOfList [lamsOf I σ u] = sub1 (lamsOf I σ u) := by
        funext i; cases i <;> simp [substOfList, sub1]
      unfold jumpArgs; rw [e1]
      exact HasType.jump_inst hS hsp hu hs'' (by simpa using hlen)
    | jumpVar hv _ => simp [Ctx.varEntry_cons_zero, Entry.shift_def] at hv

theorem HasType.labelFalse_of_drop (hS : WfSig S) {Γ : Ctx} {I : Nat} {σ e t : Tm}
    (h : HasType S (.label I σ true :: Γ) e t) (hd : Value e ∨ ∃ l es, e = .jump (l + 1) es) :
    HasType S (.label I σ false :: Γ) e t := by
  rcases hd with hv | ⟨l, es, rfl⟩
  · exact h.relabel_value hS hv rfl
  · cases h with
    | jump hv hlen hs => exact .jump hv hlen (hs.sameTy hS rfl)
    | jumpVar hv hs => exact .jumpVar hv (hs.sameTy hS rfl)

theorem HasType.joinDrop (hS : WfSig S) {Γ : Ctx} {I : Nat} {σ u e t : Tm}
    (h : HasType S Γ (.joinNonRec I σ u e) t) (hd : Value e ∨ ∃ l es, e = .jump (l + 1) es) :
    HasType S Γ (e.subst1 (lamsOf I σ u)) t := by
  cases h with
  | joinNonRec hl hsp hu he =>
    have := (he.labelFalse_of_drop hS hd).subst1_label hS (x := lamsOf I σ u)
    rwa [Tm.subst1_shift] at this

/-! ## Recursive join points -/

theorem JBindsTy.get {Γ : Ctx} {G : JBinds} {t : Tm} : ∀ {bs : JBinds}, JBindsTy S Γ G t bs →
    ∀ {k I : Nat} {σ u : Tm}, bs.toList[k]? = some (I, σ, u) →
    ∃ Δ, LabelOk S Γ I σ t ∧ split I σ = some (Δ, t.shift I) ∧
      HasType S ((Γ.extend Δ).extend (G.ren (· + I) G.length).entries) u (t.shift (I + G.length))
  | _, .nil, _, _, _, _, h => by simp [JBinds.toList] at h
  | _, .cons hl hsp hu _, 0, _, _, _, h => by
    simp only [JBinds.toList, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, hl, hsp, hu⟩
  | _, .cons _ _ _ hs, k + 1, _, _, _, h => by
    simp only [JBinds.toList, List.getElem?_cons_succ] at h
    exact hs.get h

theorem WfCtx.extend_jlabels (hS : WfSig S) {Γ : Ctx} (hΓ : WfCtx S Γ) :
    ∀ (n : Nat) (xs : List (Nat × Tm × Tm)), xs.length = n →
      (∀ (k I : Nat) (σ u : Tm), xs[k]? = some (I, σ, u) → ∃ l, TyK S Γ σ (Tm.typeOf l)) →
      WfCtx S (Γ.extend (xs.imap fun i (I, σ, _) => Entry.label I (σ.shift i) true)) := by
  intro n
  induction n with
  | zero =>
    intro xs hn _
    cases xs with
    | nil => simpa [Ctx.extend_eq] using hΓ
    | cons _ _ => exact absurd hn (Nat.succ_ne_zero _)
  | succ n ih =>
    intro xs hn h
    rcases List.eq_nil_or_concat xs with rfl | ⟨xs, x, rfl⟩
    · exact absurd hn (Nat.succ_ne_zero _).symm
    obtain ⟨I, σ, u⟩ := x
    simp only [List.concat_eq_append] at hn h ⊢
    rw [List.imap_concat, Ctx.extend_eq, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    have ih' := ih xs (by
      simp only [List.length_append, List.length_singleton] at hn; exact Nat.succ.inj hn) fun k I σ u hk => h k I σ u (by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1]; exact hk)
    obtain ⟨l, hl⟩ := h xs.length I σ u (by simp)
    rw [Ctx.extend_eq] at ih'
    have := hl.weaken hS (xs.imap fun i (I, σ, _) => Entry.label I (σ.shift i) true).reverse
    simp only [List.length_reverse, List.length_imap, Tm.typeOf_shift] at this
    exact .label ih' this

theorem WfCtx.extend_jbinds (hS : WfSig S) {Γ : Ctx} {G : JBinds} {t : Tm} {bs : JBinds}
    (hΓ : WfCtx S Γ) (h : JBindsTy S Γ G t bs) : WfCtx S (Γ.extend bs.entries) :=
  hΓ.extend_jlabels hS _ bs.toList rfl fun _ _ _ _ hk =>
    let ⟨_, hl, _⟩ := h.get hk
    hl.1

theorem JBinds.length_unfold (bs : JBinds) : bs.unfold.length = bs.length := by
  simp [JBinds.unfold, JBinds.length_toList]

theorem HasType.joinRecDrop (hS : WfSig S) {Γ : Ctx} {bs : JBinds} {e t : Tm}
    (h : HasType S Γ (.joinRec bs e) t) (hd : Value e ∨ ∃ l es, e = .jump l es ∧ bs.length ≤ l) :
    HasType S Γ (e.subst (substOfList bs.unfold)) t := by
  cases h with
  | joinRec hbs he ht =>
    have hr := Ctx.reset_extend_reset Γ bs.entries
    have he' : HasType S (Γ.extend (bs.entries.map Entry.reset)) e (t.shift bs.length) := by
      rcases hd with hv | ⟨l, es, rfl, hl⟩
      · exact he.relabel_value hS hv hr
      · have hve : (Γ.extend bs.entries).varEntry l =
            (Γ.extend (bs.entries.map Entry.reset)).varEntry l := by
          simp only [Ctx.extend_eq]
          exact Ctx.varEntry_append_ge_eq _ _ _ (by simp) (by simpa using hl)
        cases he with
        | jump hv hlen hs => exact .jump (hve ▸ hv) hlen (hs.sameTy hS hr.symm)
        | jumpVar hv hs => exact .jumpVar (hve ▸ hv) (hs.sameTy hS hr.symm)
    have hσ := SubstOk.killLabels (S := S) (Γ := Γ) (bs.entries.map Entry.reset) bs.unfold
      (by simp [JBinds.length_unfold]) bs.entries_reset_label
    have := he'.subst0 hS (by rw [Ctx.extend_eq]; exact hσ)
    rwa [← JBinds.length_unfold, Tm.shift_subst_substOfList] at this

theorem JBinds.entries_ren_subst_cancel (G : JBinds) (I n : Nat) (vs : List Tm)
    (hI : vs.length = I) : ((G.ren (· + I) n).subst (substOfList vs) n).entries = G.entries := by
  apply List.ext_getElem (by simp [JBinds.entries, JBinds.toList_subst, JBinds.toList_ren])
  intro i h₁ h₂
  simp only [JBinds.entries, JBinds.toList_subst, JBinds.toList_ren, List.getElem_imap,
    List.getElem_map, List.length_map]
  congr 2
  rw [← Tm.shift_eq_ren]
  subst hI
  exact Tm.shift_subst_substOfList _ _

theorem JBinds.varEntry_extend (Γ : Ctx) {bs : JBinds} {l I : Nat} {σ u : Tm}
    (hb : bs.toList.reverse[l]? = some (I, σ, u)) :
    (Γ.extend bs.entries).varEntry l = some (.label I (σ.shift bs.length) true) := by
  have hl : l < bs.toList.length := by
    have := (List.getElem?_eq_some_iff.1 hb).1; simpa using this
  rw [List.getElem?_reverse hl] at hb
  have hn := JBinds.length_toList bs
  have hl' : l < bs.entries.reverse.length := by simp; omega
  rw [Ctx.extend_eq, Ctx.varEntry_append_lt _ _ hl', Ctx.varEntry_lt _ _ hl']
  obtain ⟨hk, hx⟩ := List.getElem?_eq_some_iff.1 hb
  simp only [List.getElem_reverse, JBinds.entries, List.getElem_imap, List.length_imap]
  simp only [hx, Entry.shift_def, Tm.shift_shift]
  congr 3; omega

theorem HasType.joinRecJump (hS : WfSig S) {Γ : Ctx} {bs : JBinds} {l I : Nat} {σ u t : Tm}
    {es : Tms} (h : HasType S Γ (.joinRec bs (.jump l es)) t)
    (hb : bs.toList.reverse[l]? = some (I, σ, u)) (hlen : es.length = I) :
    HasType S Γ (.joinRec bs (u.subst (upSubN bs.length (substOfList (jumpArgs bs.unfold es))))) t := by
  cases h with
  | joinRec hbs he ht =>
    have hl : l < bs.toList.length := by
      have := (List.getElem?_eq_some_iff.1 hb).1; simpa using this
    have hb' := hb
    rw [List.getElem?_reverse hl] at hb
    obtain ⟨Δ, _, hsp, hu⟩ := hbs.get hb
    have hve := JBinds.varEntry_extend Γ hb'
    cases he with
    | jumpVar hv _ => rw [hve] at hv; cases hv
    | jump hv hlen' hs =>
      rw [hve] at hv; cases hv
      have hr := Ctx.reset_extend_reset Γ bs.entries
      have hs' := hs.sameTy hS hr.symm
      have hσ := SubstOk.killLabels (S := S) (Γ := Γ) (bs.entries.map Entry.reset) bs.unfold
        (by simp [JBinds.length_unfold]) bs.entries_reset_label
      rw [Ctx.extend_eq] at hs'
      have hs'' := hs'.subst0 hS hσ
      rw [← JBinds.length_unfold, Tm.shift_subst_substOfList, Tm.shift_subst_substOfList] at hs''
      have hlen'' : (es.subst (substOfList bs.unfold)).length = I := by simpa using hlen
      obtain ⟨h₁, h₂⟩ := SpineTy.split_inst hS I σ [] Δ _ _ t hsp hlen''
        (by rwa [extendSub_nil, Tm.subst_var])
      simp only [List.nil_append, extendSub_var] at h₁ h₂
      have hΔ := split_length I σ hsp
      have hvl : ((es.subst (substOfList bs.unfold)).toList.map Tm.argOf).length = Δ.length := by
        simp [hΔ, ← hlen'', Tms.length_toList]
      have hτ := SubstOk.telescope (S := S) (Γ := Γ) Δ _ hvl h₁
      have := hu.substGen hS ((bs.ren (· + I) bs.length).entries.reverse)
        (by rw [Ctx.extend_eq, Ctx.extend_eq]) hτ
      rw [JBinds.entries_subst _ bs.length, List.length_reverse, JBinds.length_entries,
        JBinds.length_ren, JBinds.entries_ren_subst_cancel _ I _ _ (by rw [hvl, hΔ])] at this
      rw [← Tm.shift_shift, Tm.shift_subst_upSubN, show I = _ from (hvl.trans hΔ).symm,
        Tm.shift_subst_substOfList] at this
      exact .joinRec hbs (by rw [Ctx.extend_eq]; exact this) ht

end DependentCore.FC
