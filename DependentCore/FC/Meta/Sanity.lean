import DependentCore.FC.Meta.Regularity

/-!
# GHC Core: types of expressions are well-kinded

The type of a well-typed expression has kind `TYPE l` for some levity `l`.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

/-- A type of kind `TYPE l` for some levity `l`. -/
def TyOk (S : Sig) (Γ : Ctx) (t : Tm) : Prop := ∃ l, TyK S Γ t (Tm.typeOf l)

theorem TyOk.sameTy (hS : WfSig S) {Γ Γ' : Ctx} {κ : Tm} (h : TyOk S Γ κ) (hΓ : Γ.SameTy Γ') :
    TyOk S Γ' κ := by
  obtain ⟨l, h⟩ := h; exact ⟨l, h.sameTy hS hΓ⟩

theorem TyOk.unreset (hS : WfSig S) {Γ : Ctx} {κ : Tm} (h : TyOk S (Ctx.reset Γ) κ) :
    TyOk S Γ κ := h.sameTy hS (Ctx.sameTy_of_reset (by simp))

theorem SpineTy.sanity (hS : WfSig S) {Γ : Ctx} {σ r : Tm} {es : Tms} :
    SpineTy S Γ σ es r → TyOk S Γ σ → TyOk S Γ r
  | .nil, h => h
  | .ty hk hs, ⟨_, h⟩ => by
    obtain ⟨r', -, -, hb, -⟩ := h.inv_forAllTy
    have := TyK.subst1_ty hS hb hk
    rw [Tm.typeOf_shift_subst1] at this
    exact hs.sanity hS ⟨_, this⟩
  | .co hφ hγ hs, ⟨_, h⟩ => by
    obtain ⟨r', a, b, c, d, -, rfl, -, hb, -⟩ := h.inv_forAllTyCo
    simp only [Tm.eqTy, Tm.coParts?, Option.some.injEq, Prod.mk.injEq] at hφ
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hφ
    have := TyK.subst1_co hS hb rfl hγ.toIrr
    rw [Tm.typeOf_shift_subst1] at this
    exact hs.sanity hS ⟨_, this⟩
  | .tm _ hs, ⟨_, h⟩ => hs.sanity hS ⟨_, h.inv_arrow.2.2.2.2⟩

/-- The type of an expression is well-kinded. -/
theorem HasType.sanity (hS : WfSig S) {Γ : Ctx} {e t : Tm} :
    HasType S Γ e t → WfCtx S Γ → TyOk S Γ t
  | .var h, hΓ => hΓ.lookup hS h
  | .lit, _ => by
    obtain ⟨l, h⟩ := hS.litType_kind _
    have := h.weaken hS Γ
    rw [(hS.litType_closed _).shift_closed, List.append_nil, Tm.typeOf_shift] at this
    exact ⟨_, this⟩
  | .con h, _ => by
    obtain ⟨l, hl⟩ := hS.datacon_kind _ h
    have := hl.weaken hS Γ
    rw [(hS.dataConRepType_closed h).shift_closed, List.append_nil, Tm.typeOf_shift] at this
    exact ⟨_, this⟩
  | .cast _ hγ, hΓ => ⟨_, (hγ.regular hS hΓ).2.1⟩
  | .tick h, hΓ => (h.sanity hS (hΓ.reset hS)).unreset hS
  | .letTy _ _ h, hΓ => h.sanity hS hΓ
  | .letId _ _ _ _ ht, _ => ⟨_, ht⟩
  | .letRec _ _ ht, _ => ⟨_, ht⟩
  | .joinNonRec hl _ _ _, _ => hl.2.2.1
  | .joinRec _ _ ht, _ => ⟨_, ht⟩
  | .appTy h hs, hΓ => by
    obtain ⟨_, hk⟩ := (h.sanity hS (hΓ.reset hS)).unreset hS
    obtain ⟨r, -, -, hb, -⟩ := hk.inv_forAllTy
    have := TyK.subst1_ty hS hb hs
    rw [Tm.typeOf_shift_subst1] at this
    exact ⟨_, this⟩
  | .appCo h hφ hγ, hΓ => by
    obtain ⟨_, hk⟩ := (h.sanity hS (hΓ.reset hS)).unreset hS
    obtain ⟨r, a, b, c, d, -, rfl, -, hb, -⟩ := hk.inv_forAllTyCo
    simp only [Tm.eqTy, Tm.coParts?, Option.some.injEq, Prod.mk.injEq] at hφ
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hφ
    have := TyK.subst1_co hS hb rfl hγ.toIrr
    rw [Tm.typeOf_shift_subst1] at this
    exact ⟨_, this⟩
  | .app h₁ _, hΓ => by
    obtain ⟨_, hk⟩ := (h₁.sanity hS (hΓ.reset hS)).unreset hS
    exact ⟨_, hk.inv_arrow.2.2.2.2⟩
  | .jump h _ hs, hΓ => hs.sanity hS (hΓ.lookup hS h)
  | .jumpVar h hs, hΓ => hs.sanity hS (hΓ.lookup hS h)
  | .lamId h₁ hl h₂ _, hΓ => by
    obtain ⟨_, k₂⟩ := h₂.regular hS hΓ
    refine ⟨_, TyK.arrow ?_ k₂.inv_typeOf.2 h₁ h₂⟩
    rcases hl with rfl | rfl
    · exact TyK.lifted hS Γ
    · exact TyK.unlifted hS Γ
  | .lamTy hκ _ hb hr, _ => ⟨_, .forAllTy hκ hb hr⟩
  | .lamCo hφ hκ _ hb hr, _ => ⟨_, .forAllTyCo hφ hκ hb hr⟩
  | .case _ _ _ ht _ _, _ => ⟨_, ht⟩

end DependentCore.FC
