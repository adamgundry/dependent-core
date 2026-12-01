import DependentCore.FC.Meta.Join

/-!
# GHC Core: subject reduction

Reduction (`DependentCore.FC.Step`) preserves types, in any well-formed
context.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

/-! ## `S_MatchData` -/

/-- The values substituted for the binders of a data alternative are the
existential types and the field values. -/
theorem matchData_args (d : DataConInfo) (ts ss es : List Tm) (hts : ts.length = d.univs.length)
    (hss : ss.length = d.exs.length) (hes : es.length = d.fields.length) :
    ((conArgList ts ss es).toList.drop d.univs.length).imap
        (fun j a => a.argFor ((d.binderAt (d.univs.length + j)).getD .id)) =
      ss ++ (d.fields.zip es).map fun p => fieldVal p.1 p.2 := by
  simp only [conArgList, Tms.toList_append, Tms.toList_ofList]
  rw [List.drop_left' (by simp [hts])]
  apply List.ext_getElem (by simp [hes])
  intro j h₁ h₂
  rw [List.getElem_imap]
  by_cases hj : j < ss.length
  · rw [List.getElem_append_left (by simpa using hj), List.getElem_append_left hj]
    simp only [List.getElem_map, DataConInfo.binderAt, if_pos (show d.univs.length + j <
      d.univs.length + d.exs.length by omega), Option.getD_some, Tm.argFor, Tm.argOf]
  · rw [List.getElem_append_right (by simpa using hj), List.getElem_append_right (by omega)]
    simp only [List.length_map, List.getElem_map, List.getElem_zip]
    have hk : j - ss.length < d.fields.length := by
      simp at h₂; omega
    have hb : d.binderAt (d.univs.length + j) = some (d.fields[j - ss.length]).sort := by
      simp only [DataConInfo.binderAt, if_neg (show ¬ d.univs.length + j <
        d.univs.length + d.exs.length by omega)]
      rw [show d.univs.length + j - (d.univs.length + d.exs.length) = j - ss.length by omega,
        List.getElem?_eq_getElem hk]
      cases d.fields[j - ss.length] <;> rfl
    rw [hb]
    cases d.fields[j - ss.length] <;> rfl

/-! ## `S_LetRec` -/

theorem BindsTy.get {Γ Γ' : Ctx} {n : Nat} : ∀ {bs : Binds}, BindsTy S Γ Γ' n bs →
    ∀ {k : Nat} {σ u : Tm}, bs.types[k]? = some σ → bs.rhss[k]? = some u →
    ∃ κ, TyK S Γ σ κ ∧ (κ = Tm.star ∨ κ = Tm.hash) ∧ HasType S (Ctx.reset Γ') u (σ.shift n)
  | _, .nil, _, _, _, h, _ => by simp [Binds.types] at h
  | _, .cons hk hκ hu _, 0, _, _, h₁, h₂ => by
    simp only [Binds.types, Binds.rhss, List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
    subst h₁ h₂; exact ⟨_, hk, hκ, hu⟩
  | _, .cons _ _ _ hs, _ + 1, _, _, h₁, h₂ =>
    hs.get (by simpa [Binds.types] using h₁) (by simpa [Binds.rhss] using h₂)

theorem BindsTy.transport (hS : WfSig S) {Γ₁ Γ₁' Γ₂ Γ₂' : Ctx} {n : Nat}
    (h₁ : Γ₁.SameTy Γ₂) (h₂ : Ctx.reset Γ₁' = Ctx.reset Γ₂') :
    ∀ {bs : Binds}, BindsTy S Γ₁ Γ₁' n bs → BindsTy S Γ₂ Γ₂' n bs
  | _, .nil => .nil
  | _, .cons hk hκ hu hs => .cons (hk.sameTy hS h₁) hκ (h₂ ▸ hu) (BindsTy.transport hS h₁ h₂ hs)

theorem Binds.length_rhss : ∀ bs : Binds, bs.rhss.length = bs.length
  | .nil => rfl
  | .cons _ _ bs => by simp [Binds.rhss, Binds.length, Binds.length_rhss bs]

theorem Binds.length_unfold (bs : Binds) : bs.unfold.length = bs.length := by
  simp [Binds.unfold, Binds.length_rhss]

theorem Binds.reset_entries (bs : Binds) : bs.entries.map Entry.reset = bs.entries := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp [Binds.entries, Entry.reset]

theorem Ctx.reset_extend_binds (Γ : Ctx) (bs : Binds) :
    Ctx.reset (Γ.extend bs.entries) = (Ctx.reset Γ).extend bs.entries := by
  simp only [Ctx.extend_eq, Ctx.reset_append]
  congr 1
  show (bs.entries.reverse).map Entry.reset = _
  rw [List.map_reverse, bs.reset_entries]

theorem HasType.letRecUnfold (hS : WfSig S) {Γ : Ctx} {bs : Binds} {e t : Tm}
    (h : HasType S Γ (.letRec bs e) t) : HasType S Γ (e.subst (substOfList bs.unfold)) t := by
  cases h with
  | letRec hbs he ht =>
    have hR := Ctx.reset_extend_binds Γ bs
    have hun : ∀ (k : Nat) (σ u : Tm), bs.types[k]? = some σ → bs.rhss[k]? = some u →
        HasType S (Ctx.reset Γ) (.letRec bs u) σ := by
      intro k σ u h₁ h₂
      obtain ⟨κ, hk, hκ, hu⟩ := hbs.get h₁ h₂
      have hk' := hk.sameTy hS (Ctx.sameTy_reset_right Γ)
      have hbs' : BindsTy S (Ctx.reset Γ) ((Ctx.reset Γ).extend bs.entries) bs.length bs :=
        BindsTy.transport hS (Ctx.sameTy_reset_right Γ)
          (by rw [hR, Ctx.reset_extend_binds, Ctx.reset_reset]) hbs
      have hu' : HasType S ((Ctx.reset Γ).extend bs.entries) u (σ.shift bs.length) :=
        hu.relabel hS (by rw [Ctx.reset_extend_binds, Ctx.reset_reset, hR])
      rcases hκ with rfl | rfl
      · exact .letRec (r := Tm.lifted) hbs' hu' hk'
      · exact .letRec (r := Tm.unlifted) hbs' hu' hk'
    have hσ : SubstOk S Γ (substOfList bs.unfold) (bs.entries.reverse ++ Γ) := by
      refine SubstOk.telescope bs.entries bs.unfold (by simp [Binds.length_unfold]) ?_
      intro j x v hx hv Θ
      obtain ⟨hj, hx⟩ := List.getElem?_eq_some_iff.1 hx
      simp only [Binds.entries, List.getElem_imap] at hx
      subst hx
      have hjr : j < bs.rhss.length := by simp [Binds.length_rhss]; simpa using hj
      have hv' : v = .letRec bs bs.rhss[j] := by
        simp only [Binds.unfold, List.getElem?_map, List.getElem?_eq_getElem hjr,
          Option.map_some, Option.some.injEq] at hv
        exact hv.symm
      subst hv'
      have htk : (bs.unfold.take j).length = j := by
        rw [List.length_take, Binds.length_unfold]; simp at hj; omega
      have hsh := Tm.shift_subst_substOfList (bs.types[j]'(by simp [Binds.length_types]; simpa using hj))
        (bs.unfold.take j)
      rw [htk] at hsh
      simp only [Entry.subst, hsh]
      exact EntryOk.ofId hS (hun j _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem hjr)) Θ
    have := he.subst0 hS (by rw [Ctx.extend_eq]; exact hσ)
    rwa [← Binds.length_unfold, Tm.shift_subst_substOfList] at this

/-! ## Subject reduction -/

theorem Step.preserve (hS : WfSig S) {e e' : Tm} (hst : Step S e e') :
    ∀ {Γ : Ctx} {t : Tm}, WfCtx S Γ → HasType S Γ e t → HasType S Γ e' t := by
  induction hst with
  | app _ ih =>
    intro Γ t hΓ h
    cases h with
    | appTy h₁ hk => exact .appTy (ih (hΓ.reset hS) h₁) hk
    | appCo h₁ hφ hγ => exact .appCo (ih (hΓ.reset hS) h₁) hφ hγ
    | app h₁ h₂ => exact .app (ih (hΓ.reset hS) h₁) h₂
  | @beta s κ e a =>
    intro Γ t hΓ h
    cases s with
    | id =>
      cases h with
      | app h₁ h₂ =>
        cases h₁ with
        | lamId _ _ _ hb =>
          have := hb.subst1_id hS (x := a) (by simpa using h₂)
          rw [Tm.subst1_shift] at this
          exact (by simpa using this : HasType S (Ctx.reset Γ) _ _).unreset hS
      | appTy h₁ _ => cases h₁
      | appCo h₁ _ _ => cases h₁
    | ty =>
      cases h with
      | appTy h₁ hk =>
        cases h₁ with
        | lamTy _ hb _ _ =>
          have := hb.subst1_ty hS (hk.sameTy hS (Ctx.sameTy_of_reset (by simp)))
          exact (by simpa using this : HasType S (Ctx.reset Γ) _ _).unreset hS
      | app h₁ _ => cases h₁
      | appCo h₁ _ _ => cases h₁
    | co =>
      cases h with
      | appCo h₁ hφ hγ =>
        cases h₁ with
        | lamCo _ _ hb _ _ =>
          have := hb.subst1_co (av := true) hS hφ (hγ.sameTy hS (Ctx.sameTy_of_reset (by simp)))
          exact (by simpa using this : HasType S (Ctx.reset Γ) _ _).unreset hS
      | app h₁ _ => cases h₁
      | appTy h₁ _ => cases h₁
  | push hv harg => intro Γ t hΓ h; exact h.push hS hΓ hv harg
  | copush hv => intro Γ t hΓ h; exact h.copush hS hΓ hv
  | tpush hv => intro Γ t hΓ h; exact h.tpush hS hΓ hv
  | trans => intro Γ t hΓ h; exact h.castTrans hS hΓ
  | cast _ _ ih =>
    intro Γ t hΓ h
    cases h with
    | cast h₁ hγ => exact .cast (ih (hΓ.reset hS) h₁) hγ
  | tick =>
    intro Γ t hΓ h
    cases h with
    | tick h₁ => exact h₁.unreset hS
  | case _ ih =>
    intro Γ t hΓ h
    cases h with
    | case h₁ hk hκ ht halts hex => exact .case (ih (hΓ.reset hS) h₁) hk hκ ht halts hex
  | matchData he hd hlen hf =>
    intro Γ t hΓ h
    cases h with
    | case h₁ _ _ _ halts _ =>
      subst he
      obtain ⟨ts, ss, es, rfl, hargs, hs⟩ := h₁.inv_conApp hS hd hlen
      have := match_data hS hd hargs hs h₁ halts hf
      rwa [matchData_args _ ts ss es hargs.univs_length hargs.exs_length hargs.fields.length]
  | matchLit _ hf =>
    intro Γ t hΓ h
    cases h with
    | case h₁ _ _ _ halts _ =>
      obtain ⟨_, hu⟩ := halts.findLit hf
      have := hu.subst1_id hS h₁
      rwa [Tm.subst1_shift] at this
  | matchDefault _ _ hf =>
    intro Γ t hΓ h
    cases h with
    | case h₁ _ _ _ halts _ =>
      have := (halts.findDefault hf).subst1_id hS h₁
      rwa [Tm.subst1_shift] at this
  | @casePush s t γ alts K args ts' d hd hlen hfind hs =>
    intro Γ T hΓ h
    cases h with
    | case h₁ hk hκ ht halts hex =>
      obtain ⟨⟨n, u⟩, hf⟩ := Option.isSome_iff_exists.1 hfind
      obtain ⟨d', ss, hd', hs', hss, _, _⟩ := halts.findData hf
      rw [hd] at hd'; cases hd'
      have hts' : ts'.toList.length = d.univs.length := by
        rw [hs] at hs'
        simp only [Tm.shift, Tm.ren, Tm.tyConApp.injEq] at hs'
        rw [Tms.length_toList, ← hss, ← hs'.2, Tms.length_ren]
      have := case_push hS (hΓ.reset hS) hd hlen (by rw [hs, Tms.ofList_toList]) hts' h₁
      exact .case this hk hκ ht halts hex
  | @letNonRec s κ u e =>
    intro Γ t hΓ h
    cases h with
    | letTy _ _ hb => exact hb
    | letId hu _ _ hb _ =>
      have := hb.subst1_id hS hu
      rwa [Tm.subst1_shift] at this
  | letRec => intro Γ t hΓ h; exact h.letRecUnfold hS
  | join _ ih =>
    intro Γ t hΓ h
    cases h with
    | joinNonRec hl hsp hu he =>
      obtain ⟨⟨l, hσ⟩, _⟩ := id hl
      exact .joinNonRec hl hsp hu (ih (hΓ.label hσ) he)
  | jump hlen => intro Γ t hΓ h; exact h.joinJump hS hlen
  | joinDrop hd => intro Γ t hΓ h; exact h.joinDrop hS hd
  | joinRecBody _ ih =>
    intro Γ t hΓ h
    cases h with
    | joinRec hbs he ht => exact .joinRec hbs (ih (hΓ.extend_jbinds hS hbs) he) ht
  | joinRecJump hb hlen => intro Γ t hΓ h; exact h.joinRecJump hS hb hlen
  | joinRecDrop hd => intro Γ t hΓ h; exact h.joinRecDrop hS hd

/-- Subject reduction: reduction preserves types. -/
theorem subject_reduction (hS : WfSig S) {Γ : Ctx} {e e' t : Tm} (hΓ : WfCtx S Γ)
    (h : HasType S Γ e t) (hst : Step S e e') : HasType S Γ e' t :=
  hst.preserve hS hΓ h

theorem subject_reduction_steps (hS : WfSig S) {Γ : Ctx} {e e' t : Tm} (hΓ : WfCtx S Γ)
    (h : HasType S Γ e t) (hst : Steps S e e') : HasType S Γ e' t := by
  induction hst with
  | refl => exact h
  | step h₁ _ ih => exact ih (h₁.preserve hS hΓ h)

end DependentCore.FC
