import DependentCore.Evidence.Typing

/-!
# The evidence language: sanity checks

Small results and examples exercising the definitions:

* the `ev_extra_*` rules of `inch.ott` (typing of coercion variables,
  applications and abstractions at phase `prf`) are instances of the general
  typing rules;
* a signature for natural numbers is valid;
* promotion: `Suc Zero` is well-typed both as a runtime term and as a type;
* reflexivity `⟨Nat⟩ : Nat ~ Nat`;
* a case expression reduces.
-/

namespace DependentCore.Evidence

/-! ## The `ev_extra` rules are admissible -/

section EvExtra

variable {S : Sig} {Γ : Tele}

theorem ev_extra_var {i : Nat} {φ : Tm} (hΓ : WfCtx S Γ) (h : Lookup Γ i .prf φ) :
    HasType S Γ .prf (.var i) φ :=
  .var hΓ h (.refl _)

theorem ev_extra_app_nonprf {p : Phase} {γ κ φ τ : Tm}
    (hγ : HasType S Γ .prf γ (.quant p κ φ)) (hτ : HasType S Γ .all τ κ) (hp : p ≠ .prf) :
    HasType S Γ .prf (.app γ p τ) (φ.subst1 τ) := by
  have : p.rel .prf = .all := by cases p <;> simp_all [Phase.rel]
  exact .app hγ (this ▸ hτ)

theorem ev_extra_app_prf {γ η φ φ' : Tm}
    (hγ : HasType S Γ .prf γ (.quant .prf φ' φ)) (hη : HasType S Γ .prf η φ') :
    HasType S Γ .prf (.app γ .prf η) (φ.subst1 η) :=
  .app hγ hη

theorem ev_extra_abs {p : Phase} {κ γ τ : Tm} (h : HasType S (.snoc Γ p κ) .prf γ τ) :
    HasType S Γ .prf (.lam p κ γ) (.quant p κ τ) :=
  .lam trivial h

end EvExtra

/-! ## Natural numbers -/

namespace NatExample

def Nat' : Tm := .rigid (.tycon "Nat")
def zero : Tm := .rigid (.con "Zero")
def suc : Tm := .rigid (.con "Suc")

/-- `∀ Nat : *`, `Π Zero : Nat`, `Π Suc : (dyn x : Nat) ⊳ Nat`.  The constructors
are declared at phase `Π` so that they may be promoted to types. -/
def S₀ : Sig := [.tycon "Nat" .nil]
def S₁ : Sig := .con .pi "Zero" "Nat" .nil .nil :: S₀
def S : Sig := .con .pi "Suc" "Nat" .nil (.snoc .nil .dyn Nat') :: S₁

theorem S₀_ok : WfSig S₀ :=
  .tycon .empty (by simp [Sig.Fresh]) trivial (.empty .empty)

theorem nat_kind {S' : Sig} {Γ : Tele} (h : .tycon "Nat" .nil ∈ S') (hΓ : WfCtx S' Γ) :
    HasType S' Γ .all Nat' .star :=
  .tycon hΓ h

theorem S₁_ok : WfSig S₁ :=
  .con S₀_ok (by simp [Sig.Fresh, SigEnt.decl, S₀]) (by simp) trivial (by simp [S₀])
    (nat_kind (by simp [S₀]) (.empty S₀_ok))

theorem S_ok : WfSig S :=
  .con S₁_ok (by simp [Sig.Fresh, SigEnt.decl, S₁, S₀]) (by simp) trivial (by simp [S₁, S₀])
    (nat_kind (by simp [S₁, S₀])
      (.ty (nat_kind (by simp [S₁, S₀]) (.empty S₁_ok)) (by simp)))

theorem nil_ok : WfCtx S .nil := .empty S_ok

theorem zero_ty {q : Phase} (hq : PhaseIn .pi q) : HasType S .nil q zero Nat' :=
  .con (p := .pi) (D := "Nat") (params := .nil) (fields := .nil) nil_ok (by simp [S, S₁]) hq

theorem suc_ty {q : Phase} (hq : PhaseIn .pi q) :
    HasType S .nil q suc (.quant .dyn Nat' Nat') :=
  .con (p := .pi) (D := "Nat") (params := .nil) (fields := .snoc .nil .dyn Nat') nil_ok
    (by simp [S]) hq

/-- `Suc Zero` is a runtime term of type `Nat`. -/
theorem suc_zero_dyn : HasType S .nil .dyn (.app suc .dyn zero) Nat' :=
  .app (suc_ty .pi_dyn) (zero_ty .pi_dyn)

/-- Promotion: `Suc Zero` is also a type expression of kind `Nat`, since
`dyn ⊘ ∀ = ∀` and `Π ↪ ∀`. -/
theorem suc_zero_all : HasType S .nil .all (.app suc .dyn zero) Nat' :=
  .app (suc_ty .pi_all) (zero_ty .pi_all)

/-- Reflexivity `⟨Nat⟩ = resp nil nil Nat : Nat ~ Nat`. -/
theorem refl_nat : HasType S .nil .prf (Tm.refl Nat') (Tm.eqTy .star .star Nat' Nat') :=
  .resp (.nil nil_ok) (nat_kind (by simp [S, S₁, S₀]) nil_ok)

/-- `case Suc Zero of { Zero → Zero ; Suc (dyn x : Nat) → x }` reduces to `Zero`. -/
theorem case_step :
    Step S .nil
      (.case .case (.app suc .dyn zero)
        (.cons (.mk "Zero" .nil zero) (.cons (.mk "Suc" (.snoc .nil .dyn Nat') (.var 0)) .nil)))
      zero :=
  .case (K := "Suc") (Δ := .snoc .nil .dyn Nat') (b := .var 0) (tys := []) (args := [(.dyn, zero)])
    rfl rfl

/-- `case Suc Zero of { Zero → Zero ; Suc (dyn x : Nat) → x } : Nat`. -/
theorem case_ty :
    HasType S .nil .dyn
      (.case .case (.app suc .dyn zero)
        (.cons (.mk "Zero" .nil zero) (.cons (.mk "Suc" (.snoc .nil .dyn Nat') (.var 0)) .nil)))
      Nat' := by
  refine .case suc_zero_dyn (by simp) (by simp) ?_
  intro a ha
  simp only [Alts.toList, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact .alt (p := .pi) (params := .nil) (fields := .nil) (υs := .nil) (by simp [S, S₁]) rfl
      (zero_ty .pi_dyn) (nat_kind (by simp [S, S₁, S₀]) nil_ok) .pi_dyn
  · refine .alt (p := .pi) (params := .nil) (fields := .snoc .nil .dyn Nat') (υs := .nil)
      (by simp [S]) rfl ?_ (nat_kind (by simp [S, S₁, S₀]) nil_ok) .pi_dyn
    exact .var (.ty (nat_kind (by simp [S, S₁, S₀]) nil_ok) (by simp)) .here (.refl _)

/-- The equation `Zero ~ Zero` is a well-formed proposition. -/
theorem eq_zero_ty : HasType S .nil .all (Tm.eqTy Nat' Nat' zero zero) .star :=
  .app (.app (.app (.app (.eq nil_ok) (nat_kind (by simp [S, S₁, S₀]) nil_ok))
    (nat_kind (by simp [S, S₁, S₀]) nil_ok)) (zero_ty .pi_all)) (zero_ty .pi_all)

/-- A dependent case: `dcase Zero of { Zero (prf c : Zero ~ Zero) → Zero } : Nat`. -/
theorem dcase_ty :
    HasType S .nil .dyn
      (.case .dcase zero (.cons (.mk "Zero" (daltTele "Zero" "Nat" .nil .nil zero) zero) .nil))
      Nat' := by
  refine .dcase (zero_ty (.refl _)) (by simp) (by simp) ?_
  intro a ha
  simp only [Alts.toList, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  refine .dalt (p := .pi) (params := .nil) (fields := .nil) (υs := .nil) (by simp [S, S₁]) rfl
    ?_ (nat_kind (by simp [S, S₁, S₀]) nil_ok) (.refl _)
  have hctx : WfCtx S (.snoc .nil .prf (Tm.eqTy Nat' Nat' zero zero)) :=
    .prf eq_zero_ty (.eq _ _ _ _)
  exact .con (p := .pi) (D := "Nat") (params := .nil) (fields := .nil) hctx (by simp [S, S₁])
    .pi_dyn

end NatExample

end DependentCore.Evidence
