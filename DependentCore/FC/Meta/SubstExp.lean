import DependentCore.FC.Meta.SubstPre

/-!
# GHC Core: substitution for expressions

The substitution lemma for the expression judgments.  As for kinding and
coercion typing (`DependentCore.FC.Meta.SubstTy`), the substitution is lifted
over an arbitrary extension `Θ`, and weakening is a special case.  Premises
checked with no labels available (`Γ.reset`) use the substitution restricted
to the context without labels (`SubstOk.reset`).
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

theorem split_length : ∀ (n : Nat) (t : Tm) {Δ : List Entry} {r : Tm},
    split n t = some (Δ, r) → Δ.length = n
  | 0, t, Δ, r, h => by
    simp only [split, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, t, Δ, r, h => by
    rw [split.eq_def] at h
    split at h
    · omega
    · rename_i n' s κ t' heq
      obtain rfl : n = n' := by omega
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨Δ', r'⟩, h', he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp [split_length n t' h']
    · rename_i n' l₁ l₂ a b heq
      obtain rfl : n = n' := by omega
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨Δ', r'⟩, h', he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp [split_length n _ h']
    · simp at h

@[simp] theorem DataConInfo.length_altEntries (d : DataConInfo) (ss : List Tm) :
    (d.altEntries ss).length = d.arity := by
  simp [DataConInfo.altEntries, DataConInfo.arity]

theorem reset_target (σ : Nat → Tm) (Θ Δ₀ : Ctx) :
    Ctx.substN σ (Ctx.reset Θ) ++ Ctx.reset Δ₀ = Ctx.reset (Ctx.substN σ Θ ++ Δ₀) := by
  rw [Ctx.reset_append, Ctx.substN_reset]

theorem Tm.jumpOf_nonvar {x : Tm} (h : x.isVar? = none) (es : Tms) : Tm.jumpOf x es = es.apps x := by
  simp [Tm.jumpOf, h]

theorem Tm.shift_eq_shift_iff {s s' : Tm} {k : Nat} : s.shift k = s'.shift k ↔ s = s' := by
  constructor
  · intro h
    have := congrArg (fun t => t.subst (fun i => .var (i - k))) h
    simp only [Tm.shift, Tm.subst_ren] at this
    have hid : ((fun i => Tm.var (i - k)) ∘ fun x => x + k) = Tm.var := by
      funext i; simp [Function.comp]
    rwa [hid, Tm.subst_var, Tm.subst_var] at this
  · rintro rfl; rfl

section

variable {S : Sig} {σ : Nat → Tm}

mutual

theorem HasType.substGen (hS : WfSig S) {Γ : Ctx} {e t : Tm} :
    HasType S Γ e t → ∀ {Δ₀ Γ₀ : Ctx} (Θ : Ctx), Γ = Θ ++ Γ₀ → SubstOk S Δ₀ σ Γ₀ →
      HasType S (Ctx.substN σ Θ ++ Δ₀) (e.subst (upSubN Θ.length σ))
        (t.subst (upSubN Θ.length σ))
  | .var (t := t) h, Δ₀, Γ₀, Θ, e, hσ => by
    have := lookup_subst (Θ := Θ) (e := .id t) hσ (e ▸ h)
    exact this _ rfl
  | .lit, _, _, Θ, _, _ => by rw [(hS.litType_closed _).subst_closed]; exact .lit
  | .con h, _, _, Θ, _, _ => by rw [(hS.dataConRepType_closed h).subst_closed]; exact .con h
  | .cast h₁ h₂, Δ₀, Γ₀, Θ, e, hσ => by
    have ih := h₁.substGen hS (Ctx.reset Θ) (by rw [e, Ctx.reset_append]) (hσ.reset hS)
    rw [reset_target, Ctx.length_reset] at ih
    exact .cast ih (h₂.substGen hS hσ.toTy Θ e)
  | .tick h, Δ₀, Γ₀, Θ, e, hσ => by
    have ih := h.substGen hS (Ctx.reset Θ) (by rw [e, Ctx.reset_append]) (hσ.reset hS)
    rw [reset_target, Ctx.length_reset] at ih
    exact .tick ih
  | .letTy hκ hs h, Δ₀, Γ₀, Θ, e, hσ => by
    have ih := h.substGen hS Θ e hσ
    rw [Tm.subst1_subst] at ih
    exact .letTy (hκ.substGen hS hσ.toTy Θ e) (hs.substGen hS hσ.toTy Θ e) ih
  | .letId (s := s) (t := t) h₁ h₂ hk h₃ h₄, Δ₀, Γ₀, Θ, e, hσ => by
    have ih₁ := h₁.substGen hS (Ctx.reset Θ) (by rw [e, Ctx.reset_append]) (hσ.reset hS)
    rw [reset_target, Ctx.length_reset] at ih₁
    have ih₃ := h₃.substGen hS (.id s :: Θ) (by rw [e]; rfl) hσ
    simp only [List.length_cons] at ih₃
    rw [Tm.shift_subst_shift t Θ.length 1 σ] at ih₃
    exact .letId ih₁ (h₂.substGen hS hσ.toTy Θ e) (by rcases hk with rfl | rfl <;> simp) ih₃
      (h₄.substGen hS hσ.toTy Θ e)
  | .letRec (bs := bs) (t := t) hbs h ht, Δ₀, Γ₀, Θ, e, hσ => by
    have hΓ : Ctx.extend Γ bs.entries = (bs.entries.reverse ++ Θ) ++ Γ₀ := by
      rw [Ctx.extend_eq, e, List.append_assoc]
    have ih := h.substGen hS (bs.entries.reverse ++ Θ) hΓ hσ
    have ihb := hbs.substGen hS Θ (bs.entries.reverse ++ Θ) e hΓ (by simp) hσ
    rw [Ctx.substN_append, List.length_append, List.length_reverse, Binds.length_entries,
      Binds.entries_subst _ (upSubN bs.length (upSubN Θ.length σ)), List.append_assoc,
      ← upSubN_upSubN_add, Tm.shift_subst_upSubN] at ih
    rw [Ctx.substN_append, Binds.entries_subst _ (upSubN bs.length (upSubN Θ.length σ)),
      List.append_assoc] at ihb
    have hl : (bs.subst (upSubN Θ.length σ) (upSubN bs.length (upSubN Θ.length σ))).length =
      bs.length := by simp
    refine .letRec ?_ ?_ (ht.substGen hS hσ.toTy Θ e)
    · rw [hl, Ctx.extend_eq]; exact ihb
    · rw [hl, Ctx.extend_eq]; exact ih
  | .joinNonRec (I := I) (σ := s) (t := t) (Δ := Δ) hl hsp hu he, Δ₀, Γ₀, Θ, e, hσ => by
    have hΔ := split_length I s hsp
    have hΓ : Ctx.extend Γ Δ = (Δ.reverse ++ Θ) ++ Γ₀ := by
      rw [Ctx.extend_eq, e, List.append_assoc]
    have ihu := hu.substGen hS (Δ.reverse ++ Θ) hΓ hσ
    rw [Ctx.substN_append, List.length_append, List.length_reverse, hΔ, Ctx.substN_reverse,
      List.append_assoc, ← upSubN_upSubN_add, Tm.shift_subst_upSubN] at ihu
    have ihe := he.substGen hS (.label I s true :: Θ) (by rw [e]; rfl) hσ
    simp only [List.length_cons] at ihe
    rw [Tm.shift_subst_shift t Θ.length 1 σ] at ihe
    have hsp' := split_subst I s (upSubN Θ.length σ) hsp
    rw [Tm.shift_subst_upSubN] at hsp'
    exact .joinNonRec (hl.substGen hS hσ.toTy e) hsp' (by rw [Ctx.extend_eq]; exact ihu) ihe
  | .joinRec (bs := bs) (t := t) hbs h ht, Δ₀, Γ₀, Θ, e, hσ => by
    have hΓ : Ctx.extend Γ bs.entries = (bs.entries.reverse ++ Θ) ++ Γ₀ := by
      rw [Ctx.extend_eq, e, List.append_assoc]
    have ih := h.substGen hS (bs.entries.reverse ++ Θ) hΓ hσ
    have ihb := hbs.substGen hS Θ e hσ
    rw [Ctx.substN_append, List.length_append, List.length_reverse, JBinds.length_entries,
      JBinds.entries_subst _ bs.length, List.append_assoc,
      ← upSubN_upSubN_add, Tm.shift_subst_upSubN] at ih
    have hl : (bs.subst (upSubN Θ.length σ) bs.length).length = bs.length := by simp
    refine .joinRec ?_ ?_ (ht.substGen hS hσ.toTy Θ e)
    · exact ihb
    · rw [hl, Ctx.extend_eq]; exact ih
  | .appTy h hs, Δ₀, Γ₀, Θ, e, hσ => by
    have ih := h.substGen hS (Ctx.reset Θ) (by rw [e, Ctx.reset_append]) (hσ.reset hS)
    rw [reset_target, Ctx.length_reset] at ih
    rw [Tm.subst1_subst]
    exact .appTy ih (hs.substGen hS hσ.toTy Θ e)
  | .appCo h hφ hγ, Δ₀, Γ₀, Θ, e, hσ => by
    have ih := h.substGen hS (Ctx.reset Θ) (by rw [e, Ctx.reset_append]) (hσ.reset hS)
    rw [reset_target, Ctx.length_reset] at ih
    rw [Tm.subst1_subst]
    exact .appCo ih (Tm.coParts?_subst _ hφ) (hγ.substGen hS hσ.toTy Θ e)
  | .app h₁ h₂, Δ₀, Γ₀, Θ, e, hσ => by
    have ih₁ := h₁.substGen hS (Ctx.reset Θ) (by rw [e, Ctx.reset_append]) (hσ.reset hS)
    have ih₂ := h₂.substGen hS (Ctx.reset Θ) (by rw [e, Ctx.reset_append]) (hσ.reset hS)
    rw [reset_target, Ctx.length_reset] at ih₁ ih₂
    exact .app ih₁ ih₂
  | .jump (l := l) (I := I) (σ := s) hl hlen hsp, Δ₀, Γ₀, Θ, e, hσ => by
    have ihs := hsp.substGen hS Θ e hσ
    have hok := lookup_subst (Θ := Θ) (e := .label I s true) hσ (e ▸ hl) rfl
    show HasType S _ (Tm.jumpOf (upSubN Θ.length σ l) _) _
    rcases hok with ⟨j, hj, hjl | hjl⟩ | ⟨hx, hf⟩
    · rw [hj]
      exact .jump hjl (by simp [hlen]) ihs
    · rw [hj]
      exact .jumpVar hjl ihs
    · rw [Tm.jumpOf_nonvar hx]
      exact ihs.apps hS hf
  | .jumpVar (l := l) (σ := s) hl hsp, Δ₀, Γ₀, Θ, e, hσ => by
    have ihs := hsp.substGen hS Θ e hσ
    have hok := lookup_subst (Θ := Θ) (e := .id s) hσ (e ▸ hl)
    show HasType S _ (Tm.jumpOf (upSubN Θ.length σ l) _) _
    cases hx : (upSubN Θ.length σ l).isVar? with
    | some j =>
      have hj := Tm.isVar?_eq_some hx
      rw [hj]
      have := hok _ rfl
      rw [hj] at this
      cases this with
      | var hv => exact .jumpVar hv ihs
    | none =>
      rw [Tm.jumpOf_nonvar hx]
      exact ihs.apps hS hok
  | .lamId (t := t) (s := s) h₁ hl h₂ h₃, Δ₀, Γ₀, Θ, e, hσ => by
    have ih₃ := h₃.substGen hS (.id t :: Ctx.reset Θ) (by rw [e, Ctx.reset_append]; rfl)
      (hσ.reset hS)
    simp only [List.length_cons, Ctx.length_reset] at ih₃
    rw [Tm.shift_subst_shift s Θ.length 1 σ] at ih₃
    have : Ctx.substN σ (Entry.id t :: Ctx.reset Θ) ++ Ctx.reset Δ₀ =
        Entry.id (t.subst (upSubN Θ.length σ)) :: Ctx.reset (Ctx.substN σ Θ ++ Δ₀) := by
      rw [← reset_target]; simp [Ctx.substN, Entry.subst]
    rw [this] at ih₃
    exact .lamId (h₁.substGen hS hσ.toTy Θ e) (by rcases hl with rfl | rfl <;> simp)
      (h₂.substGen hS hσ.toTy Θ e) ih₃
  | .lamTy (κ := κ) (r := r) hκ h₁ h₂ h₃, Δ₀, Γ₀, Θ, e, hσ => by
    have ih₁ := h₁.substGen hS (.ty κ :: Ctx.reset Θ) (by rw [e, Ctx.reset_append]; rfl)
      (hσ.reset hS)
    simp only [List.length_cons, Ctx.length_reset] at ih₁
    have : Ctx.substN σ (Entry.ty κ :: Ctx.reset Θ) ++ Ctx.reset Δ₀ =
        Entry.ty (κ.subst (upSubN Θ.length σ)) :: Ctx.reset (Ctx.substN σ Θ ++ Δ₀) := by
      rw [← reset_target]; simp [Ctx.substN, Entry.subst]
    rw [this] at ih₁
    have ih₂ := h₂.substGen hS hσ.toTy (.ty κ :: Θ) (by rw [e]; rfl)
    simp only [List.length_cons, Tm.typeOf_subst] at ih₂
    rw [Tm.shift_subst_shift r Θ.length 1 σ] at ih₂
    exact .lamTy (hκ.substGen hS hσ.toTy Θ e) ih₁ ih₂ (h₃.substGen hS hσ.toTy Θ e)
  | .lamCo (φ := φ) (r := r) hφ hκ h₁ h₂ h₃, Δ₀, Γ₀, Θ, e, hσ => by
    have ih₁ := h₁.substGen hS (.co φ true :: Ctx.reset Θ) (by rw [e, Ctx.reset_append]; rfl)
      (hσ.reset hS)
    simp only [List.length_cons, Ctx.length_reset] at ih₁
    have : Ctx.substN σ (Entry.co φ true :: Ctx.reset Θ) ++ Ctx.reset Δ₀ =
        Entry.co (φ.subst (upSubN Θ.length σ)) true :: Ctx.reset (Ctx.substN σ Θ ++ Δ₀) := by
      rw [← reset_target]; simp [Ctx.substN, Entry.subst]
    rw [this] at ih₁
    have ih₂ := h₂.substGen hS hσ.toTy (.co φ false :: Θ) (by rw [e]; rfl)
    simp only [List.length_cons, Tm.typeOf_subst] at ih₂
    rw [Tm.shift_subst_shift r Θ.length 1 σ] at ih₂
    exact .lamCo (by rw [hφ]; rfl) (hκ.substGen hS hσ.toTy Θ e) ih₁ ih₂
      (h₃.substGen hS hσ.toTy Θ e)
  | .case (s := s) (t := t) h₁ h₂ hk h₃ halts hex, Δ₀, Γ₀, Θ, e, hσ => by
    have ih₁ := h₁.substGen hS (Ctx.reset Θ) (by rw [e, Ctx.reset_append]) (hσ.reset hS)
    rw [reset_target, Ctx.length_reset] at ih₁
    have iha := halts.substGen hS (.id s :: Θ) (by rw [e]; rfl) hσ
    simp only [List.length_cons] at iha
    rw [Tm.shift_subst_shift s Θ.length 1 σ, Tm.shift_subst_shift t Θ.length 1 σ] at iha
    exact .case ih₁ (h₂.substGen hS hσ.toTy Θ e) (by rcases hk with rfl | rfl <;> simp)
      (h₃.substGen hS hσ.toTy Θ e) iha (hex.subst _ _)

theorem SpineTy.substGen (hS : WfSig S) {Γ : Ctx} {s t : Tm} {es : Tms} :
    SpineTy S Γ s es t → ∀ {Δ₀ Γ₀ : Ctx} (Θ : Ctx), Γ = Θ ++ Γ₀ → SubstOk S Δ₀ σ Γ₀ →
      SpineTy S (Ctx.substN σ Θ ++ Δ₀) (s.subst (upSubN Θ.length σ))
        (es.subst (upSubN Θ.length σ)) (t.subst (upSubN Θ.length σ))
  | .nil, _, _, _, _, _ => .nil
  | .ty hk hs, Δ₀, Γ₀, Θ, e, hσ => by
    have ih := hs.substGen hS Θ e hσ
    rw [Tm.subst1_subst] at ih
    exact .ty (hk.substGen hS hσ.toTy Θ e) ih
  | .co hφ hγ hs, Δ₀, Γ₀, Θ, e, hσ => by
    have ih := hs.substGen hS Θ e hσ
    rw [Tm.subst1_subst] at ih
    exact .co (Tm.coParts?_subst _ hφ) (hγ.substGen hS hσ.toTy Θ e) ih
  | .tm he hs, Δ₀, Γ₀, Θ, e, hσ => by
    have ih := he.substGen hS (Ctx.reset Θ) (by rw [e, Ctx.reset_append]) (hσ.reset hS)
    rw [reset_target, Ctx.length_reset] at ih
    exact .tm ih (hs.substGen hS Θ e hσ)

theorem BindsTy.substGen (hS : WfSig S) {Γ Γ' : Ctx} {n : Nat} {bs : Binds} :
    BindsTy S Γ Γ' n bs → ∀ {Δ₀ Γ₀ : Ctx} (Θ Θ' : Ctx), Γ = Θ ++ Γ₀ → Γ' = Θ' ++ Γ₀ →
      Θ'.length = n + Θ.length → SubstOk S Δ₀ σ Γ₀ →
      BindsTy S (Ctx.substN σ Θ ++ Δ₀) (Ctx.substN σ Θ' ++ Δ₀) n
        (bs.subst (upSubN Θ.length σ) (upSubN n (upSubN Θ.length σ)))
  | .nil, _, _, _, _, _, _, _, _ => .nil
  | .cons (σ := s) h₁ hk h₂ hs, Δ₀, Γ₀, Θ, Θ', e, e', hl, hσ => by
    have ih := h₂.substGen hS (Ctx.reset Θ') (by rw [e', Ctx.reset_append]) (hσ.reset hS)
    rw [reset_target, Ctx.length_reset, hl, ← upSubN_upSubN_add, Tm.shift_subst_upSubN] at ih
    exact .cons (h₁.substGen hS hσ.toTy Θ e) (by rcases hk with rfl | rfl <;> simp) ih
      (hs.substGen hS Θ Θ' e e' hl hσ)

theorem JBinds.entries_ren_subst (G : JBinds) (I n : Nat) (σ : Nat → Tm) :
    ((G.ren (· + I) n).subst (upSubN I σ) n).entries = ((G.subst σ n).ren (· + I) n).entries := by
  apply List.ext_getElem (by simp [JBinds.entries, JBinds.toList_subst, JBinds.toList_ren])
  intro i h₁ h₂
  simp only [JBinds.entries, JBinds.toList_subst, JBinds.toList_ren, List.getElem_imap,
    List.getElem_map, List.length_map]
  congr 2
  rw [← Tm.shift_eq_ren, ← Tm.shift_eq_ren, Tm.shift_subst_upSubN]

theorem JBindsTy.substGen (hS : WfSig S) {Γ : Ctx} {G : JBinds} {t : Tm} {bs : JBinds} :
    JBindsTy S Γ G t bs → ∀ {Δ₀ Γ₀ : Ctx} (Θ : Ctx), Γ = Θ ++ Γ₀ → SubstOk S Δ₀ σ Γ₀ →
      JBindsTy S (Ctx.substN σ Θ ++ Δ₀) (G.subst (upSubN Θ.length σ) G.length)
        (t.subst (upSubN Θ.length σ)) (bs.subst (upSubN Θ.length σ) G.length)
  | .nil, _, _, _, _, _ => .nil
  | .cons (I := I) (σ := s) (u := u) (Δ := Δ) hl hsp hu hs, Δ₀, Γ₀, Θ, e, hσ => by
    have hΔ := split_length I _ hsp
    have hΓ : Ctx.extend (Ctx.extend Γ Δ) (G.ren (· + I) G.length).entries =
        ((G.ren (· + I) G.length).entries.reverse ++ (Δ.reverse ++ Θ)) ++ Γ₀ := by
      rw [Ctx.extend_eq, Ctx.extend_eq, e, List.append_assoc, List.append_assoc]
    have ihu := hu.substGen hS _ hΓ hσ
    rw [Ctx.substN_append, Ctx.substN_append, List.length_append, List.length_append,
      List.length_reverse, List.length_reverse, hΔ, JBinds.length_entries, JBinds.length_ren,
      JBinds.entries_subst _ G.length, Ctx.substN_reverse] at ihu
    have hsp' := split_subst I s (upSubN Θ.length σ) hsp
    rw [Tm.shift_subst_upSubN] at hsp'
    refine .cons (hl.substGen hS hσ.toTy e) hsp' ?_ (hs.substGen hS Θ e hσ)
    simp only [JBinds.length_subst, Ctx.extend_eq, List.append_assoc]
    rw [List.length_append, List.length_reverse, hΔ, ← upSubN_upSubN_add G.length (I + Θ.length),
      ← upSubN_upSubN_add I Θ.length, JBinds.entries_ren_subst, List.append_assoc,
      List.append_assoc] at ihu
    have hty : (t.shift (I + G.length)).subst (upSubN G.length (upSubN I (upSubN Θ.length σ))) =
        (t.subst (upSubN Θ.length σ)).shift (I + G.length) := by
      rw [upSubN_upSubN_add, Nat.add_comm G.length I, Tm.shift_subst_upSubN]
    rw [hty] at ihu
    exact ihu

theorem AltsTy.substGen (hS : WfSig S) {Γ : Ctx} {s t : Tm} {alts : Alts} :
    AltsTy S Γ s alts t → ∀ {Δ₀ Γ₀ : Ctx} (Θ : Ctx), Γ = Θ ++ Γ₀ → SubstOk S Δ₀ σ Γ₀ →
      AltsTy S (Ctx.substN σ Θ ++ Δ₀) (s.subst (upSubN Θ.length σ))
        (alts.subst (upSubN Θ.length σ)) (t.subst (upSubN Θ.length σ))
  | .nil, _, _, _, _, _ => .nil
  | .dflt h hs, Δ₀, Γ₀, Θ, e, hσ => .dflt (h.substGen hS Θ e hσ) (hs.substGen hS Θ e hσ)
  | .lit hl h hs, Δ₀, Γ₀, Θ, e, hσ => by
    refine .lit ?_ (h.substGen hS Θ e hσ) (hs.substGen hS Θ e hσ)
    rw [hl, (hS.litType_closed _).subst_closed]
  | .data (d := d) (ss := ss) (n := n) (t := t) hd hs hlen hnew hn h has, Δ₀, Γ₀, Θ, e, hσ => by
    have hdc := hS.datacon_closed _ _ hd
    have hss : ss.toList.length = d.univs.length := by rw [Tms.length_toList, hlen]
    have hΓ : Ctx.extend Γ (d.altEntries ss.toList) =
        ((d.altEntries ss.toList).reverse ++ Θ) ++ Γ₀ := by
      rw [Ctx.extend_eq, e, List.append_assoc]
    have ih := h.substGen hS _ hΓ hσ
    rw [Ctx.substN_append, List.length_append, List.length_reverse,
      DataConInfo.length_altEntries, DataConInfo.altEntries_subst hdc hss, List.append_assoc,
      ← upSubN_upSubN_add, ← hn, Tm.shift_subst_upSubN, ← Tms.toList_subst] at ih
    refine .data hd (by rw [hs]; rfl) (by simp [hlen]) hnew hn ?_ (has.substGen hS Θ e hσ)
    rw [Ctx.extend_eq]; exact ih

end

end

end DependentCore.FC
