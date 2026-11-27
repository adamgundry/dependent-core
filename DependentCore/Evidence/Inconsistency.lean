import DependentCore.Evidence.Meta.Progress
import DependentCore.Evidence.Thesis

/-!
# Coercions are inconsistent

The thesis claims (Theorem "Consistency") that, for a good signature, closed
coercions only relate value types with the same head.  This fails, for the
repaired rules and for those of the thesis alike: general recursion at the
type level lets a proposition `φ` be equivalent to `φ ⇒ A ~ B`, and the rules
`quant_prf` and `inst_prf` then prove `A ~ B` by Curry's paradox.

Concretely, take type constructors `A` and `B`, and static functions with
mutually recursive definitions

```
F : * = prf c : φ . A
G : * = prf c : φ . B
```

where `φ = F() ~ G()`.  Then:

1. Under an assumption `c : φ`, the steps `F() ~ (prf c : φ . A)` and
   `G() ~ (prf c : φ . B)` give `(prf c : φ . A) ~ (prf c : φ . B)`, and
   instantiating both sides with `c` gives `A ~ B`.
2. Discharging the assumption with `quant_prf` gives a closed coercion
   `(prf c : φ . A) ~ (prf c : φ . B)`, so by the steps a closed proof of `φ`.
3. Repeating step 1 with this closed proof in place of `c` gives a closed
   coercion `A ~ B`.

The signature has no axioms and defines every function it declares.  Its
function definitions are also good in the sense of the thesis (Definition
"Good declaration and signature"): as `F` and `G` take no arguments, this asks
that `prf c : φ . A` and `prf c : φ . B` be compatible with themselves at every
step index, which holds by induction on the index.

The thesis's proof breaks down in the Basic Lemma.  The compatibility relation
at index `k` asks that the bodies of `prf c : φ . A` and `prf c : φ . B` be
compatible for proofs of `φ` that are compatible at some lower index `l < k`.
Under the binder, the proof of `A ~ B` instantiates a quantified equation
derived from `c`, and the `inst` cases of the Basic Lemma need that equation
at index `l + 1`, which is not available.

This file proves:

* `Paradox.not_consistent`: `Consistent S` fails for this signature, which is
  valid (`Paradox.S_ok`), complete (`Paradox.S_complete`) and has no axioms
  (`Paradox.S_no_axioms`);
* `Paradox.not_progress`: the failure breaks progress, since the closed runtime
  expression `case (a ▷ γ) of { b → a }`, where `γ : A ~ B` is the coercion
  above, is well-typed (`Paradox.stuck_ty`) but stuck;
* `ThesisParadox.absurd_closed`: the same signature is valid under the rules
  of the thesis (`DependentCore.Evidence.Thesis`), which also derive a closed
  coercion `A ~ B`.
-/

namespace DependentCore.Evidence

namespace Paradox

/-! ## The signature -/

def A : Tm := .rigid (.tycon "A")
def B : Tm := .rigid (.tycon "B")
def a : Tm := .rigid (.con "a")
def b : Tm := .rigid (.con "b")
def FF : Tm := .fn "F" .nil
def GG : Tm := .fn "G" .nil

/-- `φ = F() ~ G()`. -/
def φ : Tm := Tm.eqTy .star .star FF GG

/-- The body of `F`, `prf c : φ . A`. -/
def bodyF : Tm := .quant .prf φ A

/-- The body of `G`, `prf c : φ . B`. -/
def bodyG : Tm := .quant .prf φ B

def S₀ : Sig := [.tycon "A" .nil ["a"]]
def S₁ : Sig := .con .pi "a" "A" .nil .nil :: S₀
def S₂ : Sig := .tycon "B" .nil ["b"] :: S₁
def S₃ : Sig := .con .pi "b" "B" .nil .nil :: S₂
def S₄ : Sig := .fn .all "F" .nil .star :: S₃
def S₅ : Sig := .fn .all "G" .nil .star :: S₄
def S₆ : Sig := .fndef .all "F" .nil .star bodyF :: S₅
def S : Sig := .fndef .all "G" .nil .star bodyG :: S₆

/-! ## Typing, in any signature extending `S₅` -/

section Typing

variable {S' : Sig} (hsub : ∀ e ∈ S₅, e ∈ S') {Γ : Tele} (hΓ : WfCtx S' Γ)

include hsub hΓ

theorem A_ty : HasType S' Γ .all A .star :=
  .tycon (params := .nil) (Ks := ["a"]) hΓ (hsub _ (by simp [S₅, S₄, S₃, S₂, S₁, S₀]))

theorem B_ty : HasType S' Γ .all B .star :=
  .tycon (params := .nil) (Ks := ["b"]) hΓ (hsub _ (by simp [S₅, S₄, S₃, S₂]))

theorem FF_ty : HasType S' Γ .all FF .star :=
  .fn (p := .all) (Δ := .nil) (κ := .star) (hsub _ (by simp [S₅, S₄])) (.nil hΓ) (.refl _)

theorem GG_ty : HasType S' Γ .all GG .star :=
  .fn (p := .all) (Δ := .nil) (κ := .star) (hsub _ (by simp [S₅])) (.nil hΓ) (.refl _)

theorem φ_ty : HasType S' Γ .all φ .star :=
  HasType.eqTy (.star hΓ) (.star hΓ) (FF_ty hsub hΓ) (GG_ty hsub hΓ)

theorem ctx_φ : WfCtx S' (.snoc Γ .prf φ) := .prf (φ_ty hsub hΓ) (.eq _ _ _ _)

theorem bodyF_ty : HasType S' Γ .all bodyF .star :=
  .quant (φ_ty hsub hΓ) (A_ty hsub (ctx_φ hsub hΓ))

theorem bodyG_ty : HasType S' Γ .all bodyG .star :=
  .quant (φ_ty hsub hΓ) (B_ty hsub (ctx_φ hsub hΓ))

end Typing

theorem S₅_ok : WfSig S₅ := by
  have h₀ : WfSig S₀ := .tycon .empty (by simp [Sig.Fresh]) trivial (.empty .empty)
  have h₁ : WfSig S₁ :=
    .con (Ks := ["a"]) h₀ (by simp [Sig.Fresh, SigEnt.decl, S₀]) (by simp) trivial
      (by simp [S₀]) (by simp)
      (.tycon (D := "A") (params := .nil) (Ks := ["a"]) (.empty h₀) (by simp [S₀]))
  have h₂ : WfSig S₂ := .tycon h₁ (by simp [Sig.Fresh, SigEnt.decl, S₁, S₀]) trivial (.empty h₁)
  have h₃ : WfSig S₃ :=
    .con (Ks := ["b"]) h₂ (by simp [Sig.Fresh, SigEnt.decl, S₂, S₁, S₀]) (by simp) trivial
      (by simp [S₂]) (by simp)
      (.tycon (D := "B") (params := .nil) (Ks := ["b"]) (.empty h₂) (by simp [S₂]))
  have h₄ : WfSig S₄ :=
    .fn (by simp [Sig.Fresh, SigEnt.decl, S₃, S₂, S₁, S₀]) (by simp) h₃ (.star (.empty h₃))
  exact .fn (by simp [Sig.Fresh, SigEnt.decl, S₄, S₃, S₂, S₁, S₀]) (by simp) h₄
    (.star (.empty h₄))

theorem S₆_ok : WfSig S₆ :=
  .fndef (by simp [S₅, S₄]) (by simp [S₅, S₄, S₃, S₂, S₁, S₀]) S₅_ok
    (bodyF_ty (fun _ h => h) (.empty S₅_ok))

theorem S_ok : WfSig S :=
  .fndef (by simp [S₆, S₅]) (by simp [S₆, S₅, S₄, S₃, S₂, S₁, S₀]) S₆_ok
    (bodyG_ty (fun _ h => by simp [S₆, h]) (.empty S₆_ok))

/-- Every declared function is defined. -/
theorem S_complete : Complete S := by
  intro p F Δ κ h
  simp [S, S₆, S₅, S₄, S₃, S₂, S₁, S₀] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨bodyG, by simp [S]⟩
  · exact ⟨bodyF, by simp [S, S₆]⟩

/-- The signature contains no axioms. -/
theorem S_no_axioms : ∀ C φ', SigEnt.ax C φ' ∉ S := by
  simp [S, S₆, S₅, S₄, S₃, S₂, S₁, S₀]

/-! ## The paradox -/

theorem sub : ∀ e ∈ S₅, e ∈ S := fun _ h => by simp [S, S₆, h]

section Derivation

variable {Γ : Tele} (hΓ : WfCtx S Γ)

include hΓ

/-- `F() ~ (prf c : φ . A)`. -/
theorem stepF : HasType S Γ .prf (.step FF) (Tm.eqTy .star .star FF bodyF) :=
  .step (FF_ty sub hΓ) (bodyF_ty sub hΓ)
    (.on (.defn (p := .all) (Δ := .nil) (κ := .star) (t := bodyF) (by simp [S, S₆]) rfl))

/-- `G() ~ (prf c : φ . B)`. -/
theorem stepG : HasType S Γ .prf (.step GG) (Tm.eqTy .star .star GG bodyG) :=
  .step (GG_ty sub hΓ) (bodyG_ty sub hΓ)
    (.on (.defn (p := .all) (Δ := .nil) (κ := .star) (t := bodyG) (by simp [S]) rfl))

/-- From a proof of `φ`, a coercion `(prf c : φ . A) ~ (prf c : φ . B)`. -/
def quantEq (c : Tm) : Tm :=
  Tm.trans .star bodyF .star GG .star bodyG
    (Tm.trans .star bodyF .star FF .star GG
      (Tm.sym .star .star FF bodyF (.step FF)) c)
    (.step GG)

theorem quantEq_ty {c : Tm} (hc : HasType S Γ .prf c φ) :
    HasType S Γ .prf (quantEq c) (Tm.eqTy .star .star bodyF bodyG) := by
  have hs := HasType.star hΓ
  have h₁ := HasType.sym' (stepF hΓ) hs hs (FF_ty sub hΓ) (bodyF_ty sub hΓ)
  have h₂ := HasType.trans' h₁ hc hs hs hs (bodyF_ty sub hΓ) (FF_ty sub hΓ) (GG_ty sub hΓ)
  exact HasType.trans' h₂ (stepG hΓ) hs hs hs (bodyF_ty sub hΓ) (GG_ty sub hΓ) (bodyG_ty sub hΓ)

/-- From a proof `c` of `φ`, a coercion `A ~ B`: instantiate both sides of
`quantEq c` with `c`. -/
def absurd (c : Tm) : Tm := .instPrf (quantEq c) c c

theorem absurd_ty {c : Tm} (hc : HasType S Γ .prf c φ) :
    HasType S Γ .prf (absurd c) (Tm.eqTy .star .star A B) :=
  .inst_prf (quantEq_ty hΓ hc) hc hc

/-- Discharging the assumption: `(prf c : φ . A) ~ (prf c : φ . B)`. -/
def quantCong : Tm :=
  .congQuant .prf (Tm.refl φ) (.lam .prf φ (.lam .prf φ (absurd (.var 1))))

theorem quantCong_ty :
    HasType S Γ .prf quantCong (Tm.eqTy .star .star bodyF bodyG) := by
  have h₁ := ctx_φ sub hΓ
  have h₂ := ctx_φ sub h₁
  have hc : HasType S (.snoc (.snoc Γ .prf φ) .prf φ) .prf (.var 1) φ :=
    .var h₂ (.there .here) (.refl _)
  have hb := absurd_ty h₂ hc
  exact .quant_prf (A_ty sub h₁) (B_ty sub h₁) (HasType.refl' (φ_ty sub hΓ))
    (.lam trivial (.lam trivial hb))

/-- A closed proof of `φ = F() ~ G()`. -/
def proofφ : Tm :=
  Tm.trans .star FF .star bodyG .star GG
    (Tm.trans .star FF .star bodyF .star bodyG (.step FF) quantCong)
    (Tm.sym .star .star GG bodyG (.step GG))

theorem proofφ_ty : HasType S Γ .prf proofφ φ := by
  have hs := HasType.star hΓ
  have h₁ := HasType.trans' (stepF hΓ) (quantCong_ty hΓ) hs hs hs (FF_ty sub hΓ)
    (bodyF_ty sub hΓ) (bodyG_ty sub hΓ)
  have h₂ := HasType.sym' (stepG hΓ) hs hs (GG_ty sub hΓ) (bodyG_ty sub hΓ)
  exact HasType.trans' h₁ h₂ hs hs hs (FF_ty sub hΓ) (bodyG_ty sub hΓ) (GG_ty sub hΓ)

end Derivation

/-- A closed coercion `A ~ B` between distinct type constructors. -/
theorem absurd_closed : HasType S .nil .prf (absurd proofφ) (Tm.eqTy .star .star A B) :=
  absurd_ty (.empty S_ok) (proofφ_ty (.empty S_ok))

theorem not_sameHead : ¬ SameHead A B := by
  rintro (⟨_, _, _, _, _, h, _⟩ | ⟨h, l, l', e, e'⟩)
  · cases h
  · have e₁ : Tm.apps (.rigid (.tycon "A")) [] = Tm.apps (.rigid h) l := e
    have e₂ : Tm.apps (.rigid (.tycon "B")) [] = Tm.apps (.rigid h) l' := e'
    have := (Tm.apps_rigid_inj e₁).1.trans (Tm.apps_rigid_inj e₂).1.symm
    simp at this

/-- **Consistency fails**: there is a valid, complete, axiom-free signature
with a closed coercion between value types with different heads. -/
theorem not_consistent : ¬ Consistent S := fun h =>
  not_sameHead (h _ A B absurd_closed (.rigid _ []) (.rigid _ []))

/-! ## Progress fails -/

/-- The coercion `γ : A ~ B`. -/
def γ : Tm := absurd proofφ

/-- `case (a ▷ γ) of { b → a }`: a runtime expression of type `A`. -/
def stuck : Tm := .case .case (.cast a γ) (.cons (.mk "b" .nil a) .nil)

theorem a_ty : HasType S .nil .dyn a A :=
  .con (p := .pi) (D := "A") (params := .nil) (fields := .nil) (.empty S_ok)
    (by simp [S, S₆, S₅, S₄, S₃, S₂, S₁]) .pi_dyn

theorem stuck_ty : HasType S .nil .dyn stuck A := by
  refine .case (D := "B") (υs := []) (params := .nil) (Ks := ["b"])
    (.cast a_ty absurd_closed (by simp)) (by simp) (by simp)
    (by simp [S, S₆, S₅, S₄, S₃, S₂]) ?_ ?_
  · intro K hK
    simp only [List.mem_singleton] at hK
    subst hK
    exact ⟨_, _, rfl⟩
  intro alt halt
  simp only [Alts.toList, List.mem_singleton] at halt
  subst halt
  exact .alt (p := .pi) (K := "b") (D := "B") (params := .nil) (fields := .nil) (υs := .nil)
    (by simp [S, S₆, S₅, S₄, S₃]) rfl a_ty (A_ty sub (.empty S_ok)) .pi_dyn

theorem rigid_no_step {h : Head} {t' : Tm} : ¬ Step S .nil (.rigid h) t' := by
  intro hs
  generalize e : Tm.rigid h = x at hs
  cases hs <;> cases e

theorem apps_ne_cast {h : Head} {l : List (Phase × Tm)} {v η : Tm} :
    Tm.apps (.rigid h) l ≠ .cast v η := by
  intro e
  have := congrArg (fun t => t.headArgs.1) e
  simp [Tm.headArgs_apps, Tm.headArgs] at this

theorem apps_ne_case {h : Head} {l : List (Phase × Tm)} {d : CaseKind} {s : Tm} {as : Alts} :
    Tm.apps (.rigid h) l ≠ .case d s as := by
  intro e
  have := congrArg (fun t => t.headArgs.1) e
  simp [Tm.headArgs_apps, Tm.headArgs] at this

/-- The scrutinee `a ▷ γ` cannot take a step: `kpush` does not apply, since
`γ` does not relate two instances of `A`. -/
theorem scrutinee_no_kstep {t' : Tm} : ¬ KStep S .nil (.cast a γ) t' := by
  intro hs
  generalize e : Tm.cast a γ = x at hs
  cases hs with
  | kpush hγ hK _ _ _ =>
    simp only [Tm.cast.injEq] at e
    obtain ⟨e₁, rfl⟩ := e
    obtain ⟨hK', hl⟩ := Tm.apps_rigid_inj (l := []) e₁
    simp only [Head.con.injEq] at hK'
    subst hK'
    have hl' := hl.symm
    simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at hl'
    obtain ⟨rfl, rfl⟩ := hl'
    simp [S, S₆, S₅, S₄, S₃, S₂, S₁, S₀] at hK
    obtain ⟨-, rfl, rfl, rfl⟩ := hK
    have := HasType.unique S_ok absurd_closed hγ
    obtain ⟨-, -, -, h⟩ := Tm.eqTy_inj this
    have := (Tm.apps_rigid_inj (l := []) h).1
    simp at this
  | on hs =>
    subst e
    generalize e : Tm.cast a γ = x at hs
    cases hs with
    | cx_cast hs =>
      simp only [Tm.cast.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact rigid_no_step hs
    | coe => simp only [Tm.cast.injEq] at e; cases e.1
    | _ => cases e

/-- **Progress fails**: `stuck` is a closed, well-typed runtime expression
that is neither a value nor a coerced value, and cannot take a step. -/
theorem not_progress : ¬ Progresses S stuck := by
  rintro (hv | ⟨v, η, e, -⟩ | ⟨t', hs⟩)
  · generalize e : stuck = x at hv
    cases hv with
    | con => exact apps_ne_case e.symm
    | _ => cases e
  · cases e
  · generalize e : stuck = x at hs
    cases hs with
    | cx_case hk =>
      simp only [stuck, Tm.case.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      exact scrutinee_no_kstep hk
    | case =>
      simp only [stuck, Tm.case.injEq] at e
      exact apps_ne_cast e.2.1.symm
    | dcase => simp [stuck] at e
    | _ => cases e

end Paradox

/-! ## The rules of the thesis

The same signature is valid under the rules of the thesis
(`DependentCore.Evidence.Thesis`), and the same argument gives a closed
coercion `A ~ B`.  The derivation below uses `resp` and `cast` directly rather
than the derived `sym` and `;`. -/

namespace ThesisParadox

open Paradox

section Typing

variable {S' : Sig} (hsub : ∀ e ∈ S₅, e ∈ S') {Γ : Tele} (hΓ : Thesis.WfCtx S' Γ)

include hΓ in
theorem eqTy_ty {κ₁ κ₂ τ₁ τ₂ : Tm}
    (hκ₁ : Thesis.HasType S' Γ .all κ₁ .star) (hκ₂ : Thesis.HasType S' Γ .all κ₂ .star)
    (hτ₁ : Thesis.HasType S' Γ .all τ₁ κ₁) (hτ₂ : Thesis.HasType S' Γ .all τ₂ κ₂) :
    Thesis.HasType S' Γ .all (Tm.eqTy κ₁ κ₂ τ₁ τ₂) .star := by
  have h₀ := Thesis.HasType.eq hΓ
  have h₁ := Thesis.HasType.app (p := .all) (κ₁ := .star) (κ₂ := .quant .all .star
    (.quant .dyn (.var 1) (.quant .dyn (.var 1) .star))) h₀ hκ₁
  have e₁ : (Tm.quant .all .star (.quant .dyn (.var 1) (.quant .dyn (.var 1) .star))).subst1 κ₁ =
      .quant .all .star (.quant .dyn (κ₁.shift 1) (.quant .dyn (.var 1) .star)) := rfl
  rw [e₁] at h₁
  have h₂ := Thesis.HasType.app h₁ hκ₂
  have e₂ : (Tm.quant .dyn (κ₁.shift 1) (.quant .dyn (.var 1) .star)).subst1 κ₂ =
      .quant .dyn κ₁ (.quant .dyn (κ₂.shift 1) .star) := by
    simp only [Tm.subst1, Tm.subst, Tm.shift1_subst_single] <;> rfl
  rw [e₂] at h₂
  have h₃ := Thesis.HasType.app h₂ (by simpa [Phase.rel] using hτ₁)
  have e₃ : (Tm.quant .dyn (κ₂.shift 1) .star).subst1 τ₁ = .quant .dyn κ₂ .star := by
    simp only [Tm.subst1, Tm.subst, Tm.shift1_subst_single] <;> rfl
  rw [e₃] at h₃
  exact Thesis.HasType.app h₃ (by simpa [Phase.rel] using hτ₂)

include hsub hΓ

theorem A_ty : Thesis.HasType S' Γ .all A .star :=
  .tycon (params := .nil) (Ks := ["a"]) hΓ (hsub _ (by simp [S₅, S₄, S₃, S₂, S₁, S₀]))

theorem B_ty : Thesis.HasType S' Γ .all B .star :=
  .tycon (params := .nil) (Ks := ["b"]) hΓ (hsub _ (by simp [S₅, S₄, S₃, S₂]))

theorem FF_ty : Thesis.HasType S' Γ .all FF .star :=
  .fn (p := .all) (Δ := .nil) (κ := .star) (hsub _ (by simp [S₅, S₄])) (.nil hΓ) (.refl _)

theorem GG_ty : Thesis.HasType S' Γ .all GG .star :=
  .fn (p := .all) (Δ := .nil) (κ := .star) (hsub _ (by simp [S₅])) (.nil hΓ) (.refl _)

theorem φ_ty : Thesis.HasType S' Γ .all φ .star :=
  eqTy_ty hΓ (.star hΓ) (.star hΓ) (FF_ty hsub hΓ) (GG_ty hsub hΓ)

theorem ctx_φ : Thesis.WfCtx S' (.snoc Γ .prf φ) := .prf (φ_ty hsub hΓ) (.eq _ _ _ _)

theorem bodyF_ty : Thesis.HasType S' Γ .all bodyF .star :=
  .quant (φ_ty hsub hΓ) (A_ty hsub (ctx_φ hsub hΓ))

theorem bodyG_ty : Thesis.HasType S' Γ .all bodyG .star :=
  .quant (φ_ty hsub hΓ) (B_ty hsub (ctx_φ hsub hΓ))

end Typing

/-- The telescope `∀ x : *, ∀ y : *`. -/
def Δ₂ : Tele := .snoc (.snoc .nil .all .star) .all .star


theorem S₅_ok : Thesis.WfSig S₅ := by
  have h₀ : Thesis.WfSig S₀ := .tycon .empty (by simp [Sig.Fresh]) trivial (.empty .empty)
  have h₁ : Thesis.WfSig S₁ :=
    .con h₀ (by simp [Sig.Fresh, SigEnt.decl, S₀]) (by simp) trivial
      (.tycon (D := "A") (params := .nil) (Ks := ["a"]) (.empty h₀) (by simp [S₀]))
  have h₂ : Thesis.WfSig S₂ :=
    .tycon h₁ (by simp [Sig.Fresh, SigEnt.decl, S₁, S₀]) trivial (.empty h₁)
  have h₃ : Thesis.WfSig S₃ :=
    .con h₂ (by simp [Sig.Fresh, SigEnt.decl, S₂, S₁, S₀]) (by simp) trivial
      (.tycon (D := "B") (params := .nil) (Ks := ["b"]) (.empty h₂) (by simp [S₂]))
  have h₄ : Thesis.WfSig S₄ :=
    .fn (by simp [Sig.Fresh, SigEnt.decl, S₃, S₂, S₁, S₀]) (by simp) h₃ (.star (.empty h₃))
  exact .fn (by simp [Sig.Fresh, SigEnt.decl, S₄, S₃, S₂, S₁, S₀]) (by simp) h₄
    (.star (.empty h₄))

theorem S₆_ok : Thesis.WfSig S₆ :=
  .fndef (by simp [S₅, S₄]) S₅_ok (bodyF_ty (fun _ h => h) (.empty S₅_ok))

theorem S_ok : Thesis.WfSig S :=
  .fndef (by simp [S₆, S₅]) S₆_ok (bodyG_ty (fun _ h => by simp [S₆, h]) (.empty S₆_ok))

section Derivation

variable {Γ : Tele} (hΓ : Thesis.WfCtx S Γ)

include hΓ

theorem stepF : Thesis.HasType S Γ .prf (.step FF) (Tm.eqTy .star .star FF bodyF) :=
  .step (FF_ty sub hΓ) (bodyF_ty sub hΓ)
    (.on (.defn (p := .all) (Δ := .nil) (κ := .star) (t := bodyF) (by simp [S, S₆]) rfl))

theorem stepG : Thesis.HasType S Γ .prf (.step GG) (Tm.eqTy .star .star GG bodyG) :=
  .step (GG_ty sub hΓ) (bodyG_ty sub hΓ)
    (.on (.defn (p := .all) (Δ := .nil) (κ := .star) (t := bodyG) (by simp [S]) rfl))

theorem refl_φ : Thesis.HasType S Γ .prf (Tm.refl φ) (Tm.eqTy .star .star φ φ) :=
  .resp (.nil hΓ) (φ_ty sub hΓ)

/-- The telescoped coercion `(F(), prf c : φ . A, step F()), (G(), prf c : φ . B, step G())`. -/
def ω : Telco := .snocTy (.snocTy .nil FF bodyF (.step FF)) GG bodyG (.step GG)

theorem ω_ty : Thesis.TelcoTy S Γ ω Δ₂ :=
  .ty (.ty (.nil hΓ) trivial (stepF hΓ) (FF_ty sub hΓ) (bodyF_ty sub hΓ)) trivial
    (stepG hΓ) (GG_ty sub hΓ) (bodyG_ty sub hΓ)

theorem ctx₂ : Thesis.WfCtx S (Γ.append Δ₂) := by
  have h₁ : Thesis.WfCtx S (.snoc Γ .all .star) := .ty (.star hΓ) (by simp)
  exact .ty (.star h₁) (by simp)

/-- `(F() ~ G()) ~ ((prf c : φ . A) ~ (prf c : φ . B))`, by `resp` over `x ~ y`. -/
def unfoldφ : Tm := .resp ω Δ₂ (Tm.eqTy .star .star (.var 1) (.var 0))

theorem unfoldφ_ty :
    Thesis.HasType S Γ .prf unfoldφ
      (Tm.eqTy .star .star φ (Tm.eqTy .star .star bodyF bodyG)) := by
  have h := ctx₂ hΓ
  exact .resp (ω_ty hΓ) (eqTy_ty h (.star h) (.star h)
    (.var h (.there .here) (.refl _)) (.var h .here (.refl _)))

/-- `((prf c : φ . A) ~ (prf c : φ . B)) ~ (F() ~ G())`, by `resp` over
`(x ~ y) ~ φ` applied to `⟨φ⟩`. -/
def foldφ : Tm :=
  .cast (Tm.refl φ)
    (.resp ω Δ₂ (Tm.eqTy .star .star (Tm.eqTy .star .star (.var 1) (.var 0)) φ))

theorem foldφ_ty :
    Thesis.HasType S Γ .prf foldφ
      (Tm.eqTy .star .star (Tm.eqTy .star .star bodyF bodyG) φ) := by
  have h := ctx₂ hΓ
  have hb : Thesis.HasType S (Γ.append Δ₂) .all
      (Tm.eqTy .star .star (Tm.eqTy .star .star (.var 1) (.var 0)) φ) .star :=
    eqTy_ty h (.star h) (.star h)
      (eqTy_ty h (.star h) (.star h) (.var h (.there .here) (.refl _)) (.var h .here (.refl _)))
      (φ_ty sub h)
  exact .cast_prf (refl_φ hΓ) (.resp (ω_ty hΓ) hb) (.eq _ _ _ _)

/-- From a proof `c` of `φ`, a coercion `A ~ B`. -/
def absurd (c : Tm) : Tm := .instPrf (.cast c unfoldφ) c c

theorem absurd_ty {c : Tm} (hc : Thesis.HasType S Γ .prf c φ) :
    Thesis.HasType S Γ .prf (absurd c) (Tm.eqTy .star .star A B) :=
  .inst_prf (.cast_prf hc (unfoldφ_ty hΓ) (.eq _ _ _ _)) hc hc

/-- `(prf c : φ . A) ~ (prf c : φ . B)`. -/
def quantCong : Tm :=
  .congQuant .prf (Tm.refl φ) (.lam .prf φ (.lam .prf φ (absurd (.var 1))))

theorem quantCong_ty :
    Thesis.HasType S Γ .prf quantCong (Tm.eqTy .star .star bodyF bodyG) := by
  have h₁ := ctx_φ sub hΓ
  have h₂ := ctx_φ sub h₁
  have hc : Thesis.HasType S (.snoc (.snoc Γ .prf φ) .prf φ) .prf (.var 1) φ :=
    .var h₂ (.there .here) (.refl _)
  exact .quant_prf (A_ty sub h₁) (B_ty sub h₁) (refl_φ hΓ)
    (.lam trivial (.lam trivial (absurd_ty h₂ hc)))

/-- A closed proof of `φ`. -/
def proofφ : Tm := .cast quantCong foldφ

theorem proofφ_ty : Thesis.HasType S Γ .prf proofφ φ :=
  .cast_prf (quantCong_ty hΓ) (foldφ_ty hΓ) (.eq _ _ _ _)

end Derivation

/-- Under the rules of the thesis, a valid signature with no axioms has a
closed coercion `A ~ B` between distinct type constructors. -/
theorem absurd_closed :
    Thesis.HasType S .nil .prf (absurd proofφ) (Tm.eqTy .star .star A B) :=
  absurd_ty (.empty S_ok) (proofφ_ty (.empty S_ok))

end ThesisParadox

end DependentCore.Evidence
