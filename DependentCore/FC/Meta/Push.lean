import DependentCore.FC.Meta.Beta

/-!
# GHC Core: typing of the reducts of the push rules

The type of a function value is a function type of the matching sort, and
pushing a cast through an application preserves the type.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

/-! ## Types of function values -/

/-- `T` is the type of a function taking an argument of sort `s`. -/
def Tm.FunTyOf : VarSort → Tm → Prop
  | .id, T => ∃ l₁ l₂ a b, T = Tm.arrow l₁ l₂ a b
  | .ty, T => ∃ κ b, T = .forAllTy .ty κ b
  | .co, T => ∃ κ b, T = .forAllTy .co κ b

theorem SpineTy.forAllTys_partial {Γ : Ctx} : ∀ (κs : List Tm) (b : Tm) (τs : List Tm)
    (σ : Nat → Tm) (es : Tms) (r : Tm),
    SpineTy S Γ ((Tm.forAllTys κs b).subst (extendSub τs σ)) es r → es.length < κs.length →
    Tm.FunTyOf .ty r
  | [], _, _, _, _, _, _, h => by simp at h
  | κ :: κs, b, τs, σ, es, r, h, hlen => by
    rw [Tm.forAllTys_cons_subst] at h
    by_cases he : es = .nil
    · subst he; exact ⟨_, _, (h.inv_nil rfl).symm⟩
    obtain ⟨x, es', rfl, _, hs⟩ := h.inv_forAllTy he
    rw [Tm.subst1_eq, Tm.subst_subst, sub1_upSub_extendSub] at hs
    exact SpineTy.forAllTys_partial κs b (τs ++ [x]) σ es' r hs
      (by simp [Tms.length] at hlen; omega)

/-- The sort of the binder of a field. -/
def Field.sort : Field → VarSort
  | .tm _ _ => .id
  | .co _ => .co

theorem SpineTy.fields_partial {Γ : Ctx} {θ : Nat → Tm} {l r : Tm} :
    ∀ (fs : List Field) (es : Tms) (t : Tm) (f : Field),
    SpineTy S Γ ((fieldsTy fs 0 l r).subst θ) es t → fs[es.length]? = some f →
    Tm.FunTyOf f.sort t
  | [], _, _, _, _, hf => by simp at hf
  | .tm lf ft :: fs, es, t, f, h, hf => by
    rw [fieldsTy_tm_subst] at h
    by_cases he : es = .nil
    · subst he
      simp [Tms.length] at hf; subst hf
      exact ⟨_, _, _, _, (h.inv_nil rfl).symm⟩
    obtain ⟨e, es', rfl, _, hs⟩ := h.inv_arrow he
    exact SpineTy.fields_partial fs es' t f hs (by simpa [Tms.length] using hf)
  | .co φ :: fs, es, t, f, h, hf => by
    rw [fieldsTy_co_subst] at h
    by_cases he : es = .nil
    · subst he
      simp [Tms.length] at hf; subst hf
      exact ⟨_, _, (h.inv_nil rfl).symm⟩
    obtain ⟨g, es', _, _, _, _, _, rfl, _, _, hs⟩ := h.inv_forAllTyCo he
    rw [Tm.subst1_shift] at hs
    exact SpineTy.fields_partial fs es' t f hs (by simpa [Tms.length] using hf)

theorem HasType.funTyOf (hS : WfSig S) {Γ : Ctx} {s : VarSort} {v T : Tm} (h : HasType S Γ v T)
    (hv : FunValue S s v) : Tm.FunTyOf s T := by
  rcases hv with ⟨κ, e, rfl⟩ | ⟨K, args, d, rfl, hd, hb⟩
  · cases h with
    | lamId => exact ⟨_, _, _, _, rfl⟩
    | lamTy => exact ⟨_, _, rfl⟩
    | lamCo => exact ⟨_, _, rfl⟩
  obtain ⟨σ, h₁, h₂, hsp⟩ := h.inv_apps hS
  have hσ : σ = S.dataConRepType K := by
    by_cases he : args = .nil
    · exact (h₁ he).inv_con.2
    · exact (h₂ he).inv_con.2
  subst hσ
  rw [Sig.dataConRepType_eq hd, ← Tm.subst_var (Tm.forAllTys _ _)] at hsp
  simp only [DataConInfo.binderAt] at hb
  by_cases hu : args.length < d.univs.length
  · rw [if_pos (by omega)] at hb; cases hb
    exact SpineTy.forAllTys_partial d.univs _ [] Tm.var args T (by rwa [extendSub_nil]) hu
  obtain ⟨ts, rest₁, rfl, hts, _, hs₁⟩ :=
    SpineTy.forAllTys (S := S) d.univs _ [] Tm.var args T (by rwa [extendSub_nil]) (by omega)
  rw [Tms.length_append, Tms.length_ofList, List.length_map, hts] at hb hu
  by_cases he : rest₁.length < d.exs.length
  · rw [if_pos (by omega)] at hb; cases hb
    exact SpineTy.forAllTys_partial d.exs _ ts Tm.var rest₁ T (by simpa using hs₁) he
  rw [if_neg (by omega)] at hb
  obtain ⟨ss, rest₂, rfl, hss, _, hs₂⟩ :=
    SpineTy.forAllTys (S := S) d.exs _ ts Tm.var rest₁ T (by simpa using hs₁) (by omega)
  rw [extendSub_var] at hs₂
  rw [Tms.length_append, Tms.length_ofList, List.length_map, hss] at hb
  have hk : d.univs.length + (d.exs.length + rest₂.length) - (d.univs.length + d.exs.length) =
    rest₂.length := by omega
  rw [hk] at hb
  split at hb
  · rename_i lf ft hf; cases hb
    exact SpineTy.fields_partial d.fields rest₂ T (.tm lf ft) hs₂ hf
  · rename_i φ hf; cases hb
    exact SpineTy.fields_partial d.fields rest₂ T (.co φ) hs₂ hf
  · cases hb

/-! ## Push rules -/

theorem Ctx.sameTy_reset_left (Γ : Ctx) : (Ctx.reset Γ).SameTy Γ :=
  Ctx.sameTy_of_reset (by simp)

theorem Ctx.sameTy_reset_right (Γ : Ctx) : Γ.SameTy (Ctx.reset Γ) :=
  Ctx.sameTy_of_reset (by simp)

theorem HasType.push (hS : WfSig S) {Γ : Ctx} {v γ e₂ T : Tm} (hΓ : WfCtx S Γ)
    (hv : FunValue S .id v) (harg : e₂.IsTermArg) (h : HasType S Γ (.app (.cast v γ) e₂) T) :
    HasType S Γ (.cast (.app v (.cast e₂ (.sym (.nth .rep 2 γ)))) (.nth .rep 3 γ)) T := by
  have hR := hΓ.reset hS
  cases h with
  | appTy => exact absurd rfl (harg.1 _)
  | appCo => exact absurd rfl (harg.2 _)
  | app h₁ h₂ =>
    cases h₁ with
    | cast hv' hγ =>
      obtain ⟨l₁', l₂', a, b, rfl⟩ := hv'.funTyOf hS hv
      obtain ⟨hs, ht, _, _⟩ := hγ.regular hS hR
      obtain ⟨_, _, _, ha, hb⟩ := TyK.inv_arrow hs
      obtain ⟨_, _, _, ha', hb'⟩ := TyK.inv_arrow ht
      have h2 := CoTy.nthTyCon (i := 2) (R' := .rep) hγ (by decide) rfl rfl rfl ha ha' rfl
      have h3 := CoTy.nthTyCon (i := 3) (R' := .rep) hγ (by decide) rfl rfl rfl hb hb' rfl
      have hin : HasType S (Ctx.reset Γ) (.cast e₂ (.sym (.nth .rep 2 γ))) a :=
        .cast (by simpa using h₂) (.sym h2)
      exact .cast (.app (by simpa using hv') (by simpa using hin))
        (h3.sameTy hS (Ctx.sameTy_reset_left Γ))

theorem HasType.copush (hS : WfSig S) {Γ : Ctx} {v γ γ' T : Tm} (hΓ : WfCtx S Γ)
    (hv : FunValue S .co v) (h : HasType S Γ (.app (.cast v γ) (.coercion γ')) T) :
    HasType S Γ
      (.cast (.app v (.coercion (.trans (.trans (.nth .nom 2 (.nth .nom 0 γ)) γ')
          (.sym (.nth .nom 3 (.nth .nom 0 γ))))))
        (.inst γ (.univCo .proofIrrel .nom
          (.coTy (.trans (.trans (.nth .nom 2 (.nth .nom 0 γ)) γ') (.sym (.nth .nom 3 (.nth .nom 0 γ)))))
          (.coTy γ') (.nth .nom 0 γ)))) T := by
  have hR := hΓ.reset hS
  cases h with
  | app _ h₂ => cases h₂
  | appCo h₁ hφ hγ' =>
    cases h₁ with
    | cast hv' hγ =>
      obtain ⟨φ', t', rfl⟩ := hv'.funTyOf hS hv
      obtain ⟨hs, ht, _, _⟩ := hγ.regular hS hR
      obtain ⟨_, a', b', c', d', _, rfl, hφ', _, _⟩ := TyK.inv_forAllTyCo hs
      obtain ⟨_, a, b, c, d, _, rfl, hφk, _, _⟩ := TyK.inv_forAllTyCo ht
      simp only [Tm.eqTy, Tm.coParts?, Option.some.injEq, Prod.mk.injEq] at hφ
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hφ
      obtain ⟨_, ha', hb', hc', hd'⟩ := TyK.inv_eqTy hφ'
      obtain ⟨_, ha, hb, hc, hd⟩ := TyK.inv_eqTy hφk
      have η := CoTy.nthForAll (s := .co) hγ (by decide) rfl hφ' hφk
      have h2 := CoTy.nthTyCon (i := 2) (R' := .nom) η (by decide) rfl rfl rfl hc' hc rfl
      have h3 := CoTy.nthTyCon (i := 3) (R' := .nom) η (by decide) rfl rfl rfl hd' hd rfl
      have hγr := hγ'.sameTy hS (Ctx.sameTy_reset_right Γ)
      have hg := CoTy.trans (CoTy.trans h2 hγr) (CoTy.sym h3)
      have hinst := CoTy.inst (s := .co) hγ
        (.univIrrel η (TyK.coTy hg.toIrr ha' hb') (TyK.coTy hγr.toIrr ha hb))
        (fun _ => ⟨⟨_, rfl⟩, _, rfl⟩)
      exact .cast (.appCo (by simpa using hv') rfl hg) (hinst.sameTy hS (Ctx.sameTy_reset_left Γ))

theorem HasType.tpush (hS : WfSig S) {Γ : Ctx} {v γ t T : Tm} (hΓ : WfCtx S Γ)
    (hv : FunValue S .ty v) (h : HasType S Γ (.app (.cast v γ) (.type t)) T) :
    HasType S Γ (.cast (.app v (.type (.castTy t (.sym (.nth .nom 0 γ)))))
      (.inst γ (.sym (.greflCo .nom t (.sym (.nth .nom 0 γ)))))) T := by
  have hR := hΓ.reset hS
  cases h with
  | app _ h₂ => cases h₂
  | appTy h₁ hk =>
    cases h₁ with
    | cast hv' hγ =>
      obtain ⟨κ', t', rfl⟩ := hv'.funTyOf hS hv
      obtain ⟨hs, ht, _, _⟩ := hγ.regular hS hR
      obtain ⟨_, _, hκ', _, _⟩ := TyK.inv_forAllTy hs
      obtain ⟨_, _, hκ, _, _⟩ := TyK.inv_forAllTy ht
      have η := CoTy.nthForAll (s := .ty) hγ (by decide) rfl hκ' hκ
      have hkr := hk.sameTy hS (Ctx.sameTy_reset_right Γ)
      have hc := TyK.castTy hkr (CoTy.sym η).toIrr
      have hinst := CoTy.inst (s := .ty) hγ (CoTy.sym (CoTy.greflCo (R := .nom) hkr (CoTy.sym η)))
        (fun h => by cases h)
      exact .cast (.appTy (by simpa using hv') hc) (hinst.sameTy hS (Ctx.sameTy_reset_left Γ))

theorem HasType.castTrans (hS : WfSig S) {Γ : Ctx} {e γ₁ γ₂ T : Tm} (hΓ : WfCtx S Γ)
    (h : HasType S Γ (.cast (.cast e γ₁) γ₂) T) : HasType S Γ (.cast e (.trans γ₁ γ₂)) T := by
  cases h with
  | cast h₁ hγ₂ =>
    cases h₁ with
    | cast he hγ₁ =>
      have hγ₁' := hγ₁.sameTy hS (Ctx.sameTy_reset_left Γ)
      obtain ⟨_, hs₁, _, _⟩ := hγ₁'.regular hS hΓ
      obtain ⟨hs₂, _, _, _⟩ := hγ₂.regular hS hΓ
      have := hs₁.unique hs₂
      subst this
      exact .cast (by simpa using he) (.trans hγ₁' hγ₂)

end DependentCore.FC
