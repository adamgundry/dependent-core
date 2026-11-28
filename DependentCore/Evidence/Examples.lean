import DependentCore.Evidence.Meta.Derived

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
    (hγ : HasType S Γ .prf γ (.quant p κ φ)) (hτ : HasType S Γ .all τ κ) (hp : ¬ p.IsPrf) :
    HasType S Γ .prf (.app γ p τ) (φ.subst1 τ) := by
  have : p.rel .prf = .all := by cases p <;> simp_all [Phase.rel, Phase.IsPrf]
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

/-- `∀ Nat : *` with constructors `Π Zero : Nat` and `Π Suc : (dyn x : Nat) ⊳ Nat`.
The constructors are declared at phase `Π` so that they may be promoted to
types. -/
def S₀ : Sig := [.tycon "Nat" .nil ["Zero", "Suc"]]
def S₁ : Sig := .con .pi "Zero" "Nat" .nil .nil :: S₀
def S : Sig := .con .pi "Suc" "Nat" .nil (.snoc .nil .dyn Nat') :: S₁

theorem S₀_ok : WfSig S₀ :=
  .tycon .empty (by simp [Sig.Fresh]) trivial (.empty .empty)

theorem nat_kind {S' : Sig} {Γ : Tele} (h : .tycon "Nat" .nil ["Zero", "Suc"] ∈ S')
    (hΓ : WfCtx S' Γ) : HasType S' Γ .all Nat' .star :=
  .tycon hΓ h

theorem S₁_ok : WfSig S₁ :=
  .con (Ks := ["Zero", "Suc"]) S₀_ok (by simp [Sig.Fresh, SigEnt.decl, S₀]) (by first | decide | simp) trivial
    (by simp [S₀]) (by first | decide | simp)
    (nat_kind (by simp [S₀]) (.empty S₀_ok))

theorem S_ok : WfSig S :=
  .con (Ks := ["Zero", "Suc"]) S₁_ok (by simp [Sig.Fresh, SigEnt.decl, S₁, S₀]) (by first | decide | simp) trivial
    (by simp [S₁, S₀])
    (by first | decide | simp) (nat_kind (by simp [S₁, S₀])
      (.ty (nat_kind (by simp [S₁, S₀]) (.empty S₁_ok)) (by first | decide | simp)))

theorem nat_mem : SigEnt.tycon "Nat" .nil ["Zero", "Suc"] ∈ S := by simp [S, S₁, S₀]

theorem nil_ok : WfCtx S .nil := .empty S_ok

theorem zero_ty {Γ : Tele} {q : Phase} (hΓ : WfCtx S Γ) (hq : PhaseIn .pi q) :
    HasType S Γ q zero Nat' :=
  .con (p := .pi) (D := "Nat") (params := .nil) (fields := .nil) hΓ (by simp [S, S₁]) hq

theorem suc_ty {Γ : Tele} {q : Phase} (hΓ : WfCtx S Γ) (hq : PhaseIn .pi q) :
    HasType S Γ q suc (.quant .dyn Nat' Nat') :=
  .con (p := .pi) (D := "Nat") (params := .nil) (fields := .snoc .nil .dyn Nat') hΓ
    (by simp [S]) hq

/-- `Suc Zero` is a runtime term of type `Nat`. -/
theorem suc_zero_dyn : HasType S .nil .dyn (.app suc .dyn zero) Nat' :=
  .app (suc_ty nil_ok .pi_dyn) (zero_ty nil_ok .pi_dyn)

/-- Promotion: `Suc Zero` is also a type expression of kind `Nat`, since
`dyn ⊘ ∀ = ∀` and `Π ↪ ∀`. -/
theorem suc_zero_all : HasType S .nil .all (.app suc .dyn zero) Nat' :=
  .app (suc_ty nil_ok .pi_all) (zero_ty nil_ok .pi_all)

/-- Reflexivity `⟨Nat⟩ = resp nil nil Nat : Nat ~ Nat`. -/
theorem refl_nat : HasType S .nil .prf (Tm.refl Nat') (Tm.eqTy .star .star Nat' Nat') :=
  .resp Phase.isPrf_prf (.nil nil_ok) (nat_kind nat_mem nil_ok)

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
  refine .case (D := "Nat") (υs := []) suc_zero_dyn (by first | decide | simp) (by first | decide | simp) nat_mem ?_ ?_
  · intro K hK
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl <;> exact ⟨_, _, rfl⟩
  intro a ha
  simp only [Alts.toList, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact .alt (p := .pi) (params := .nil) (fields := .nil) (υs := .nil) (by simp [S, S₁]) rfl
      (zero_ty nil_ok .pi_dyn) (nat_kind nat_mem nil_ok) .pi_dyn
  · refine .alt (p := .pi) (params := .nil) (fields := .snoc .nil .dyn Nat') (υs := .nil)
      (by simp [S]) rfl ?_ (nat_kind nat_mem nil_ok) .pi_dyn
    exact .var (.ty (nat_kind nat_mem nil_ok) (by first | decide | simp)) .here (.refl _)

/-- The equation `Zero ~ Zero` is a well-formed proposition. -/
theorem eq_zero_ty : HasType S .nil .all (Tm.eqTy Nat' Nat' zero zero) .star :=
  HasType.eqTy (nat_kind nat_mem nil_ok) (nat_kind nat_mem nil_ok) (zero_ty nil_ok .pi_all)
    (zero_ty nil_ok .pi_all)

/-- A dependent case:
`dcase Zero of { Zero (prf c : Zero ~ Zero) → Zero ;
                 Suc (Π x : Nat, prf c : Zero ~ Suc x) → Zero } : Nat`. -/
theorem dcase_ty :
    HasType S .nil .dyn
      (.case .dcase zero (.cons (.mk "Zero" (daltTele "Zero" "Nat" .nil .nil zero) zero)
        (.cons (.mk "Suc" (daltTele "Suc" "Nat" (.snoc .nil .dyn Nat') .nil zero) zero) .nil)))
      Nat' := by
  refine .dcase (D := "Nat") (υs := []) (zero_ty nil_ok (.refl _)) (by first | decide | simp) (by first | decide | simp) nat_mem
    ?_ ?_
  · intro K hK
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl <;> exact ⟨_, _, rfl⟩
  intro a ha
  simp only [Alts.toList, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · refine .dalt (p := .pi) (params := .nil) (fields := .nil) (υs := .nil) (by simp [S, S₁]) rfl
      ?_ (nat_kind nat_mem nil_ok) (.refl _)
    have hctx : WfCtx S (.snoc .nil .prf (Tm.eqTy Nat' Nat' zero zero)) :=
      .prf eq_zero_ty (.eq _ _ _ _)
    exact zero_ty hctx .pi_dyn
  · refine .dalt (p := .pi) (params := .nil) (fields := .snoc .nil .dyn Nat') (υs := .nil)
      (by simp [S]) rfl ?_ (nat_kind nat_mem nil_ok) (.refl _)
    have h₁ : WfCtx S (.snoc .nil .pi Nat') := .ty (nat_kind nat_mem nil_ok) (by first | decide | simp)
    have hx : HasType S (.snoc .nil .pi Nat') .all (.var 0) Nat' := .var h₁ .here .pi_all
    have hsx : HasType S (.snoc .nil .pi Nat') .all (.app suc .dyn (.var 0)) Nat' :=
      .app (suc_ty h₁ .pi_all) hx
    have hctx : WfCtx S (.snoc (.snoc .nil .pi Nat') .prf
        (Tm.eqTy Nat' Nat' zero (.app suc .dyn (.var 0)))) :=
      .prf (HasType.eqTy (nat_kind nat_mem h₁) (nat_kind nat_mem h₁) (zero_ty h₁ .pi_all) hsx)
        (.eq _ _ _ _)
    exact zero_ty hctx .pi_dyn

end NatExample

end DependentCore.Evidence
