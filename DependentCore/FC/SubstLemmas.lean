import DependentCore.FC.Subst

/-!
# GHC Core: renaming and substitution lemmas

The usual σ-calculus equations for parallel renaming and substitution on the
mutually defined syntax (the case analysis is generated mechanically).
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

/-! ### Lifting -/

theorem upRen_comp (ρ ρ' : Nat → Nat) : upRen ρ' ∘ upRen ρ = upRen (ρ' ∘ ρ) := by
  funext i; cases i <;> rfl

theorem upRenN_comp (n : Nat) (ρ ρ' : Nat → Nat) :
    upRenN n ρ' ∘ upRenN n ρ = upRenN n (ρ' ∘ ρ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upRenN]; rw [upRen_comp, ih]

theorem upSub_upRen (ρ : Nat → Nat) (σ : Nat → Tm) : upSub σ ∘ upRen ρ = upSub (σ ∘ ρ) := by
  funext i; cases i <;> rfl

theorem upSubN_upRenN (n : Nat) (ρ : Nat → Nat) (σ : Nat → Tm) :
    upSubN n σ ∘ upRenN n ρ = upSubN n (σ ∘ ρ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upRenN, upSubN]; rw [upSub_upRen, ih]

theorem upSub_var : upSub Tm.var = Tm.var := by
  funext i; cases i <;> rfl

theorem upSubN_var (n : Nat) : upSubN n Tm.var = Tm.var := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upSubN, ih, upSub_var]

theorem upSub_varRen (ρ : Nat → Nat) : upSub (Tm.var ∘ ρ) = Tm.var ∘ upRen ρ := by
  funext i; cases i <;> rfl

theorem upSubN_varRen (n : Nat) (ρ : Nat → Nat) : upSubN n (Tm.var ∘ ρ) = Tm.var ∘ upRenN n ρ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upSubN, upRenN, ih, upSub_varRen]

/-! ### Lengths -/

@[simp] theorem Tms.length_ren (ρ : Nat → Nat) : ∀ ts : Tms, (ts.ren ρ).length = ts.length
  | .nil => rfl
  | .cons _ ts => by simp only [Tms.ren, Tms.length, Tms.length_ren ρ ts]

@[simp] theorem Tms.length_subst (σ : Nat → Tm) : ∀ ts : Tms, (ts.subst σ).length = ts.length
  | .nil => rfl
  | .cons _ ts => by simp only [Tms.subst, Tms.length, Tms.length_subst σ ts]

@[simp] theorem Binds.length_ren (ρ ρ' : Nat → Nat) : ∀ bs : Binds, (bs.ren ρ ρ').length = bs.length
  | .nil => rfl
  | .cons _ _ bs => by simp only [Binds.ren, Binds.length, Binds.length_ren ρ ρ' bs]

@[simp] theorem Binds.length_subst (σ σ' : Nat → Tm) : ∀ bs : Binds, (bs.subst σ σ').length = bs.length
  | .nil => rfl
  | .cons _ _ bs => by simp only [Binds.subst, Binds.length, Binds.length_subst σ σ' bs]

@[simp] theorem JBinds.length_ren (ρ : Nat → Nat) (n : Nat) : ∀ bs : JBinds, (bs.ren ρ n).length = bs.length
  | .nil => rfl
  | .cons _ _ _ bs => by simp only [JBinds.ren, JBinds.length, JBinds.length_ren ρ n bs]

@[simp] theorem JBinds.length_subst (σ : Nat → Tm) (n : Nat) : ∀ bs : JBinds, (bs.subst σ n).length = bs.length
  | .nil => rfl
  | .cons _ _ _ bs => by simp only [JBinds.subst, JBinds.length, JBinds.length_subst σ n bs]

/-! ### Jumps -/

theorem Tm.isVar?_eq_some {f : Tm} {j : Nat} (h : f.isVar? = some j) : f = .var j := by
  cases f <;> simp_all [Tm.isVar?]

theorem Tm.isVar?_ren_none {f : Tm} (ρ : Nat → Nat) (h : f.isVar? = none) :
    (f.ren ρ).isVar? = none := by
  cases f <;> simp_all [Tm.isVar?, Tm.ren]

theorem Tms.apps_isVar? : ∀ (es : Tms) {f : Tm}, f.isVar? = none → (es.apps f).isVar? = none
  | .nil, _, h => h
  | .cons _ es, _, _ => Tms.apps_isVar? es rfl

theorem Tm.isVar?_jumpOf (f : Tm) (es : Tms) : (Tm.jumpOf f es).isVar? = none := by
  unfold Tm.jumpOf
  cases h : f.isVar? with
  | some j => rfl
  | none => exact Tms.apps_isVar? es h

theorem Tm.isVar?_subst_none {f : Tm} (σ : Nat → Tm) (h : f.isVar? = none) :
    (f.subst σ).isVar? = none := by
  cases f with
  | var => simp [Tm.isVar?] at h
  | jump l es => exact Tm.isVar?_jumpOf _ _
  | _ => rfl

theorem Tms.apps_ren : ∀ (es : Tms) (f : Tm) (ρ : Nat → Nat),
    (es.apps f).ren ρ = (es.ren ρ).apps (f.ren ρ)
  | .nil, _, _ => rfl
  | .cons _ es, f, ρ => by simp only [Tms.apps, Tms.ren]; rw [Tms.apps_ren es]; rfl

theorem Tms.apps_subst : ∀ (es : Tms) (f : Tm) (σ : Nat → Tm),
    (es.apps f).subst σ = (es.subst σ).apps (f.subst σ)
  | .nil, _, _ => rfl
  | .cons _ es, f, σ => by simp only [Tms.apps, Tms.subst]; rw [Tms.apps_subst es]; rfl

@[simp] theorem Tm.jumpOf_var (l : Nat) (es : Tms) : Tm.jumpOf (.var l) es = .jump l es := rfl

theorem Tm.jumpOf_ren (f : Tm) (es : Tms) (ρ : Nat → Nat) :
    (Tm.jumpOf f es).ren ρ = Tm.jumpOf (f.ren ρ) (es.ren ρ) := by
  cases h : f.isVar? with
  | some j => cases Tm.isVar?_eq_some h; rfl
  | none =>
    simp only [Tm.jumpOf, h, Tm.isVar?_ren_none ρ h]
    exact Tms.apps_ren es f ρ

theorem Tm.jumpOf_subst (f : Tm) (es : Tms) (σ : Nat → Tm) :
    (Tm.jumpOf f es).subst σ = Tm.jumpOf (f.subst σ) (es.subst σ) := by
  cases h : f.isVar? with
  | some j => cases Tm.isVar?_eq_some h; rfl
  | none =>
    simp only [Tm.jumpOf, h, Tm.isVar?_subst_none σ h]
    exact Tms.apps_subst es f σ

/-! ### Renaming after renaming -/

mutual
theorem Tm.ren_ren : ∀ (x : Tm) (ρ ρ' : Nat → Nat), (x.ren ρ).ren ρ' = x.ren (ρ' ∘ ρ)
  | .var _, _, _ => rfl
  | .lit _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp]
  | .appTy x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1]
  | .tyConApp _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tms.ren_ren x1]
  | .funTy x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1]
  | .forAllTy _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x1, Tm.ren_ren x2]
  | .castTy x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1]
  | .coTy x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0]
  | .refl x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0]
  | .grefl _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x1]
  | .greflCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x1, Tm.ren_ren x2]
  | .tyConAppCo _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tms.ren_ren x2]
  | .funCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x1, Tm.ren_ren x2]
  | .appCo x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1]
  | .forAllCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x1, Tm.ren_ren x2]
  | .axiomInstCo _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tms.ren_ren x2]
  | .univCo _ _ x2 x3 x4, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x2, Tm.ren_ren x3, Tm.ren_ren x4]
  | .sym x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0]
  | .trans x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1]
  | .axiomRuleCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tms.ren_ren x1, Tms.ren_ren x2]
  | .nth _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x2]
  | .lr _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x1]
  | .inst x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1]
  | .kind x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0]
  | .sub x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0]
  | .con _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp]
  | .app x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1]
  | .jump _ x1, _, _ => by simp only [Tm.ren, Tms.ren_ren x1, Function.comp_apply]
  | .lam _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x1, Tm.ren_ren x2]
  | .letNonRec _ x1 x2 x3, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x1, Tm.ren_ren x2, Tm.ren_ren x3]
  | .letRec x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Binds.ren_ren x0, Tm.ren_ren x1]
  | .joinNonRec _ x1 x2 x3, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x1, Tm.ren_ren x2, Tm.ren_ren x3]
  | .joinRec x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, JBinds.ren_ren x0, Tm.ren_ren x1]
  | .case x0 x1 x2 x3, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1, Tm.ren_ren x2, Alts.ren_ren x3]
  | .cast x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1]
  | .tick x0 _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0]
  | .type x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0]
  | .coercion x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0]
theorem Tms.ren_ren : ∀ (x : Tms) (ρ ρ' : Nat → Nat), (x.ren ρ).ren ρ' = x.ren (ρ' ∘ ρ)
  | .nil, _, _ => rfl
  | .cons x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tms.ren_ren x1]
theorem Binds.ren_ren : ∀ (x : Binds) (ρ₁ ρ₁' ρ₂ ρ₂' : Nat → Nat), (x.ren ρ₁ ρ₁').ren ρ₂ ρ₂' = x.ren (ρ₂ ∘ ρ₁) (ρ₂' ∘ ρ₁')
  | .nil, _, _, _, _ => rfl
  | .cons x0 x1 x2, _, _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0, Tm.ren_ren x1, Binds.ren_ren x2]
theorem JBinds.ren_ren : ∀ (x : JBinds) (ρ ρ' : Nat → Nat) (n : Nat), (x.ren ρ n).ren ρ' n = x.ren (ρ' ∘ ρ) n
  | .nil, _, _, _ => rfl
  | .cons _ x1 x2 x3, _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x1, Tm.ren_ren x2, JBinds.ren_ren x3]
theorem Alt.ren_ren : ∀ (x : Alt) (ρ ρ' : Nat → Nat), (x.ren ρ).ren ρ' = x.ren (ρ' ∘ ρ)
  | .dflt x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x0]
  | .litAlt _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x1]
  | .dataAlt _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Tm.ren_ren x2]
theorem Alts.ren_ren : ∀ (x : Alts) (ρ ρ' : Nat → Nat), (x.ren ρ).ren ρ' = x.ren (ρ' ∘ ρ)
  | .nil, _, _ => rfl
  | .cons x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_comp, upRenN_comp, Alt.ren_ren x0, Alts.ren_ren x1]
end


/-! ### Substitution after renaming -/

mutual
theorem Tm.subst_ren : ∀ (x : Tm) (ρ : Nat → Nat) (σ : Nat → Tm), (x.ren ρ).subst σ = x.subst (σ ∘ ρ)
  | .var _, _, _ => rfl
  | .lit _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN]
  | .appTy x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1]
  | .tyConApp _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tms.subst_ren x1]
  | .funTy x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1]
  | .forAllTy _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1, Tm.subst_ren x2]
  | .castTy x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1]
  | .coTy x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0]
  | .refl x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0]
  | .grefl _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1]
  | .greflCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1, Tm.subst_ren x2]
  | .tyConAppCo _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tms.subst_ren x2]
  | .funCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1, Tm.subst_ren x2]
  | .appCo x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1]
  | .forAllCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1, Tm.subst_ren x2]
  | .axiomInstCo _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tms.subst_ren x2]
  | .univCo _ _ x2 x3 x4, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x2, Tm.subst_ren x3, Tm.subst_ren x4]
  | .sym x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0]
  | .trans x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1]
  | .axiomRuleCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tms.subst_ren x1, Tms.subst_ren x2]
  | .nth _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x2]
  | .lr _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1]
  | .inst x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1]
  | .kind x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0]
  | .sub x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0]
  | .con _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN]
  | .app x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1]
  | .jump _ x1, _, _ => by simp only [Tm.ren, Tm.subst, Tms.subst_ren x1, Function.comp_apply]
  | .lam _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1, Tm.subst_ren x2]
  | .letNonRec _ x1 x2 x3, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1, Tm.subst_ren x2, Tm.subst_ren x3]
  | .letRec x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Binds.subst_ren x0, Tm.subst_ren x1]
  | .joinNonRec _ x1 x2 x3, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1, Tm.subst_ren x2, Tm.subst_ren x3]
  | .joinRec x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, JBinds.subst_ren x0, Tm.subst_ren x1]
  | .case x0 x1 x2 x3, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1, Tm.subst_ren x2, Alts.subst_ren x3]
  | .cast x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1]
  | .tick x0 _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0]
  | .type x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0]
  | .coercion x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0]
theorem Tms.subst_ren : ∀ (x : Tms) (ρ : Nat → Nat) (σ : Nat → Tm), (x.ren ρ).subst σ = x.subst (σ ∘ ρ)
  | .nil, _, _ => rfl
  | .cons x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tms.subst_ren x1]
theorem Binds.subst_ren : ∀ (x : Binds) (ρ ρ' : Nat → Nat) (σ σ' : Nat → Tm), (x.ren ρ ρ').subst σ σ' = x.subst (σ ∘ ρ) (σ' ∘ ρ')
  | .nil, _, _, _, _ => rfl
  | .cons x0 x1 x2, _, _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0, Tm.subst_ren x1, Binds.subst_ren x2]
theorem JBinds.subst_ren : ∀ (x : JBinds) (ρ : Nat → Nat) (σ : Nat → Tm) (n : Nat), (x.ren ρ n).subst σ n = x.subst (σ ∘ ρ) n
  | .nil, _, _, _ => rfl
  | .cons _ x1 x2 x3, _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1, Tm.subst_ren x2, JBinds.subst_ren x3]
theorem Alt.subst_ren : ∀ (x : Alt) (ρ : Nat → Nat) (σ : Nat → Tm), (x.ren ρ).subst σ = x.subst (σ ∘ ρ)
  | .dflt x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x0]
  | .litAlt _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x1]
  | .dataAlt _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Tm.subst_ren x2]
theorem Alts.subst_ren : ∀ (x : Alts) (ρ : Nat → Nat) (σ : Nat → Tm), (x.ren ρ).subst σ = x.subst (σ ∘ ρ)
  | .nil, _, _ => rfl
  | .cons x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upRen, upSubN_upRenN, Alt.subst_ren x0, Alts.subst_ren x1]
end


theorem upRen_upSub (σ : Nat → Tm) (ρ : Nat → Nat) :
    Tm.ren (upRen ρ) ∘ upSub σ = upSub (Tm.ren ρ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Function.comp, upSub, Tm.shift, Tm.ren_ren]
    congr 1

theorem upRenN_upSubN (n : Nat) (σ : Nat → Tm) (ρ : Nat → Nat) :
    Tm.ren (upRenN n ρ) ∘ upSubN n σ = upSubN n (Tm.ren ρ ∘ σ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upRenN, upSubN]; rw [upRen_upSub, ih]

/-! ### Renaming after substitution -/

mutual
theorem Tm.ren_subst : ∀ (x : Tm) (σ : Nat → Tm) (ρ : Nat → Nat), (x.subst σ).ren ρ = x.subst (Tm.ren ρ ∘ σ)
  | .var _, _, _ => rfl
  | .lit _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN]
  | .appTy x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1]
  | .tyConApp _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tms.ren_subst x1]
  | .funTy x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1]
  | .forAllTy _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1, Tm.ren_subst x2]
  | .castTy x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1]
  | .coTy x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0]
  | .refl x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0]
  | .grefl _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1]
  | .greflCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1, Tm.ren_subst x2]
  | .tyConAppCo _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tms.ren_subst x2]
  | .funCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1, Tm.ren_subst x2]
  | .appCo x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1]
  | .forAllCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1, Tm.ren_subst x2]
  | .axiomInstCo _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tms.ren_subst x2]
  | .univCo _ _ x2 x3 x4, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x2, Tm.ren_subst x3, Tm.ren_subst x4]
  | .sym x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0]
  | .trans x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1]
  | .axiomRuleCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tms.ren_subst x1, Tms.ren_subst x2]
  | .nth _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x2]
  | .lr _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1]
  | .inst x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1]
  | .kind x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0]
  | .sub x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0]
  | .con _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN]
  | .app x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1]
  | .jump _ x1, _, _ => by simp only [Tm.subst, Tm.jumpOf_ren, Tms.ren_subst x1, Function.comp_apply]
  | .lam _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1, Tm.ren_subst x2]
  | .letNonRec _ x1 x2 x3, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1, Tm.ren_subst x2, Tm.ren_subst x3]
  | .letRec x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Binds.ren_subst x0, Tm.ren_subst x1]
  | .joinNonRec _ x1 x2 x3, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1, Tm.ren_subst x2, Tm.ren_subst x3]
  | .joinRec x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, JBinds.ren_subst x0, Tm.ren_subst x1]
  | .case x0 x1 x2 x3, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1, Tm.ren_subst x2, Alts.ren_subst x3]
  | .cast x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1]
  | .tick x0 _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0]
  | .type x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0]
  | .coercion x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0]
theorem Tms.ren_subst : ∀ (x : Tms) (σ : Nat → Tm) (ρ : Nat → Nat), (x.subst σ).ren ρ = x.subst (Tm.ren ρ ∘ σ)
  | .nil, _, _ => rfl
  | .cons x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tms.ren_subst x1]
theorem Binds.ren_subst : ∀ (x : Binds) (σ σ' : Nat → Tm) (ρ ρ' : Nat → Nat), (x.subst σ σ').ren ρ ρ' = x.subst (Tm.ren ρ ∘ σ) (Tm.ren ρ' ∘ σ')
  | .nil, _, _, _, _ => rfl
  | .cons x0 x1 x2, _, _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0, Tm.ren_subst x1, Binds.ren_subst x2]
theorem JBinds.ren_subst : ∀ (x : JBinds) (σ : Nat → Tm) (ρ : Nat → Nat) (n : Nat), (x.subst σ n).ren ρ n = x.subst (Tm.ren ρ ∘ σ) n
  | .nil, _, _, _ => rfl
  | .cons _ x1 x2 x3, _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1, Tm.ren_subst x2, JBinds.ren_subst x3]
theorem Alt.ren_subst : ∀ (x : Alt) (σ : Nat → Tm) (ρ : Nat → Nat), (x.subst σ).ren ρ = x.subst (Tm.ren ρ ∘ σ)
  | .dflt x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x0]
  | .litAlt _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x1]
  | .dataAlt _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Tm.ren_subst x2]
theorem Alts.ren_subst : ∀ (x : Alts) (σ : Nat → Tm) (ρ : Nat → Nat), (x.subst σ).ren ρ = x.subst (Tm.ren ρ ∘ σ)
  | .nil, _, _ => rfl
  | .cons x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upRen_upSub, upRenN_upSubN, Alt.ren_subst x0, Alts.ren_subst x1]
end


theorem upSub_upSub (σ τ : Nat → Tm) :
    Tm.subst (upSub τ) ∘ upSub σ = upSub (Tm.subst τ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Function.comp, upSub, Tm.shift, Tm.subst_ren, Tm.ren_subst]
    congr 1

theorem upSubN_upSubN (n : Nat) (σ τ : Nat → Tm) :
    Tm.subst (upSubN n τ) ∘ upSubN n σ = upSubN n (Tm.subst τ ∘ σ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upSubN]; rw [upSub_upSub, ih]

/-! ### Substitution after substitution -/

mutual
theorem Tm.subst_subst : ∀ (x : Tm) (σ τ : Nat → Tm), (x.subst σ).subst τ = x.subst (Tm.subst τ ∘ σ)
  | .var _, _, _ => rfl
  | .lit _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN]
  | .appTy x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1]
  | .tyConApp _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tms.subst_subst x1]
  | .funTy x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1]
  | .forAllTy _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1, Tm.subst_subst x2]
  | .castTy x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1]
  | .coTy x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0]
  | .refl x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0]
  | .grefl _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1]
  | .greflCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1, Tm.subst_subst x2]
  | .tyConAppCo _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tms.subst_subst x2]
  | .funCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1, Tm.subst_subst x2]
  | .appCo x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1]
  | .forAllCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1, Tm.subst_subst x2]
  | .axiomInstCo _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tms.subst_subst x2]
  | .univCo _ _ x2 x3 x4, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x2, Tm.subst_subst x3, Tm.subst_subst x4]
  | .sym x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0]
  | .trans x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1]
  | .axiomRuleCo _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tms.subst_subst x1, Tms.subst_subst x2]
  | .nth _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x2]
  | .lr _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1]
  | .inst x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1]
  | .kind x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0]
  | .sub x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0]
  | .con _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN]
  | .app x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1]
  | .jump _ x1, _, _ => by simp only [Tm.subst, Tm.jumpOf_subst, Tms.subst_subst x1, Function.comp_apply]
  | .lam _ x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1, Tm.subst_subst x2]
  | .letNonRec _ x1 x2 x3, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1, Tm.subst_subst x2, Tm.subst_subst x3]
  | .letRec x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Binds.subst_subst x0, Tm.subst_subst x1]
  | .joinNonRec _ x1 x2 x3, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1, Tm.subst_subst x2, Tm.subst_subst x3]
  | .joinRec x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, JBinds.subst_subst x0, Tm.subst_subst x1]
  | .case x0 x1 x2 x3, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1, Tm.subst_subst x2, Alts.subst_subst x3]
  | .cast x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1]
  | .tick x0 _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0]
  | .type x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0]
  | .coercion x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0]
theorem Tms.subst_subst : ∀ (x : Tms) (σ τ : Nat → Tm), (x.subst σ).subst τ = x.subst (Tm.subst τ ∘ σ)
  | .nil, _, _ => rfl
  | .cons x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tms.subst_subst x1]
theorem Binds.subst_subst : ∀ (x : Binds) (σ σ' τ τ' : Nat → Tm), (x.subst σ σ').subst τ τ' = x.subst (Tm.subst τ ∘ σ) (Tm.subst τ' ∘ σ')
  | .nil, _, _, _, _ => rfl
  | .cons x0 x1 x2, _, _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0, Tm.subst_subst x1, Binds.subst_subst x2]
theorem JBinds.subst_subst : ∀ (x : JBinds) (σ τ : Nat → Tm) (n : Nat), (x.subst σ n).subst τ n = x.subst (Tm.subst τ ∘ σ) n
  | .nil, _, _, _ => rfl
  | .cons _ x1 x2 x3, _, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1, Tm.subst_subst x2, JBinds.subst_subst x3]
theorem Alt.subst_subst : ∀ (x : Alt) (σ τ : Nat → Tm), (x.subst σ).subst τ = x.subst (Tm.subst τ ∘ σ)
  | .dflt x0, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x0]
  | .litAlt _ x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x1]
  | .dataAlt _ _ x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Tm.subst_subst x2]
theorem Alts.subst_subst : ∀ (x : Alts) (σ τ : Nat → Tm), (x.subst σ).subst τ = x.subst (Tm.subst τ ∘ σ)
  | .nil, _, _ => rfl
  | .cons x0 x1, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_upSub, upSubN_upSubN, Alt.subst_subst x0, Alts.subst_subst x1]
end


/-! ### The identity substitution -/

mutual
theorem Tm.subst_var : ∀ (x : Tm), x.subst Tm.var = x
  | .var _ => rfl
  | .lit _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var]
  | .appTy x0 x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1]
  | .tyConApp _ x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tms.subst_var x1]
  | .funTy x0 x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1]
  | .forAllTy _ x1 x2 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x1, Tm.subst_var x2]
  | .castTy x0 x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1]
  | .coTy x0 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0]
  | .refl x0 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0]
  | .grefl _ x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x1]
  | .greflCo _ x1 x2 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x1, Tm.subst_var x2]
  | .tyConAppCo _ _ x2 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tms.subst_var x2]
  | .funCo _ x1 x2 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x1, Tm.subst_var x2]
  | .appCo x0 x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1]
  | .forAllCo _ x1 x2 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x1, Tm.subst_var x2]
  | .axiomInstCo _ _ x2 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tms.subst_var x2]
  | .univCo _ _ x2 x3 x4 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x2, Tm.subst_var x3, Tm.subst_var x4]
  | .sym x0 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0]
  | .trans x0 x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1]
  | .axiomRuleCo _ x1 x2 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tms.subst_var x1, Tms.subst_var x2]
  | .nth _ _ x2 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x2]
  | .lr _ x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x1]
  | .inst x0 x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1]
  | .kind x0 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0]
  | .sub x0 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0]
  | .con _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var]
  | .app x0 x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1]
  | .jump _ x1 => by simp only [Tm.subst, Tms.subst_var x1, Tm.jumpOf_var]
  | .lam _ x1 x2 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x1, Tm.subst_var x2]
  | .letNonRec _ x1 x2 x3 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x1, Tm.subst_var x2, Tm.subst_var x3]
  | .letRec x0 x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Binds.subst_var x0, Tm.subst_var x1]
  | .joinNonRec _ x1 x2 x3 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x1, Tm.subst_var x2, Tm.subst_var x3]
  | .joinRec x0 x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, JBinds.subst_var x0, Tm.subst_var x1]
  | .case x0 x1 x2 x3 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1, Tm.subst_var x2, Alts.subst_var x3]
  | .cast x0 x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1]
  | .tick x0 _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0]
  | .type x0 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0]
  | .coercion x0 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0]
theorem Tms.subst_var : ∀ (x : Tms), x.subst Tm.var = x
  | .nil => rfl
  | .cons x0 x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0, Tms.subst_var x1]
theorem Binds.subst_var : ∀ (x : Binds), x.subst Tm.var Tm.var = x
  | .nil => rfl
  | .cons x0 x1 x2 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0, Tm.subst_var x1, Binds.subst_var x2]
theorem JBinds.subst_var : ∀ (x : JBinds) (n : Nat), x.subst Tm.var n = x
  | .nil, _ => rfl
  | .cons _ x1 x2 x3, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x1, Tm.subst_var x2, JBinds.subst_var x3]
theorem Alt.subst_var : ∀ (x : Alt), x.subst Tm.var = x
  | .dflt x0 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x0]
  | .litAlt _ x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x1]
  | .dataAlt _ _ x2 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Tm.subst_var x2]
theorem Alts.subst_var : ∀ (x : Alts), x.subst Tm.var = x
  | .nil => rfl
  | .cons x0 x1 => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_var, upSubN_var, Alt.subst_var x0, Alts.subst_var x1]
end


/-! ### Renaming is substitution -/

mutual
theorem Tm.ren_eq_subst : ∀ (x : Tm) (ρ : Nat → Nat), x.ren ρ = x.subst (Tm.var ∘ ρ)
  | .var _, _ => rfl
  | .lit _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen]
  | .appTy x0 x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1]
  | .tyConApp _ x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tms.ren_eq_subst x1]
  | .funTy x0 x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1]
  | .forAllTy _ x1 x2, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2]
  | .castTy x0 x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1]
  | .coTy x0, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0]
  | .refl x0, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0]
  | .grefl _ x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1]
  | .greflCo _ x1 x2, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2]
  | .tyConAppCo _ _ x2, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tms.ren_eq_subst x2]
  | .funCo _ x1 x2, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2]
  | .appCo x0 x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1]
  | .forAllCo _ x1 x2, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2]
  | .axiomInstCo _ _ x2, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tms.ren_eq_subst x2]
  | .univCo _ _ x2 x3 x4, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x2, Tm.ren_eq_subst x3, Tm.ren_eq_subst x4]
  | .sym x0, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0]
  | .trans x0 x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1]
  | .axiomRuleCo _ x1 x2, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tms.ren_eq_subst x1, Tms.ren_eq_subst x2]
  | .nth _ _ x2, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x2]
  | .lr _ x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1]
  | .inst x0 x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1]
  | .kind x0, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0]
  | .sub x0, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0]
  | .con _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen]
  | .app x0 x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1]
  | .jump _ x1, _ => by simp only [Tm.ren, Tm.subst, Tms.ren_eq_subst x1, Function.comp_apply, Tm.jumpOf_var]
  | .lam _ x1 x2, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2]
  | .letNonRec _ x1 x2 x3, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2, Tm.ren_eq_subst x3]
  | .letRec x0 x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Binds.ren_eq_subst x0, Tm.ren_eq_subst x1]
  | .joinNonRec _ x1 x2 x3, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2, Tm.ren_eq_subst x3]
  | .joinRec x0 x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, JBinds.ren_eq_subst x0, Tm.ren_eq_subst x1]
  | .case x0 x1 x2 x3, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2, Alts.ren_eq_subst x3]
  | .cast x0 x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1]
  | .tick x0 _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0]
  | .type x0, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0]
  | .coercion x0, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0]
theorem Tms.ren_eq_subst : ∀ (x : Tms) (ρ : Nat → Nat), x.ren ρ = x.subst (Tm.var ∘ ρ)
  | .nil, _ => rfl
  | .cons x0 x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tms.ren_eq_subst x1]
theorem Binds.ren_eq_subst : ∀ (x : Binds) (ρ ρ' : Nat → Nat), x.ren ρ ρ' = x.subst (Tm.var ∘ ρ) (Tm.var ∘ ρ')
  | .nil, _, _ => rfl
  | .cons x0 x1 x2, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0, Tm.ren_eq_subst x1, Binds.ren_eq_subst x2]
theorem JBinds.ren_eq_subst : ∀ (x : JBinds) (ρ : Nat → Nat) (n : Nat), x.ren ρ n = x.subst (Tm.var ∘ ρ) n
  | .nil, _, _ => rfl
  | .cons _ x1 x2 x3, _, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1, Tm.ren_eq_subst x2, JBinds.ren_eq_subst x3]
theorem Alt.ren_eq_subst : ∀ (x : Alt) (ρ : Nat → Nat), x.ren ρ = x.subst (Tm.var ∘ ρ)
  | .dflt x0, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x0]
  | .litAlt _ x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x1]
  | .dataAlt _ _ x2, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Tm.ren_eq_subst x2]
theorem Alts.ren_eq_subst : ∀ (x : Alts) (ρ : Nat → Nat), x.ren ρ = x.subst (Tm.var ∘ ρ)
  | .nil, _ => rfl
  | .cons x0 x1, _ => by simp only [Tm.ren, Tms.ren, Binds.ren, JBinds.ren, Alt.ren, Alts.ren, Tm.subst, Tms.subst, Binds.subst, JBinds.subst, Alt.subst, Alts.subst, Binds.length_ren, JBinds.length_ren, Binds.length_subst, JBinds.length_subst, Function.comp_apply, upSub_varRen, upSubN_varRen, Alt.ren_eq_subst x0, Alts.ren_eq_subst x1]
end

theorem Tm.ren_id (t : Tm) : t.ren id = t := by
  rw [Tm.ren_eq_subst]; exact Tm.subst_var t

end DependentCore.FC
