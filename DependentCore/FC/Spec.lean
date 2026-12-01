import DependentCore.FC.Step

/-!
# GHC Core: the specification as written

The judgments of `CoreLint.ott` and the reduction rules of `OpSem.ott` (in
GHC's `docs/core-spec`), transcribed as written, with de Bruijn indices.  The
repaired rules, for which the metatheory holds, are in `DependentCore.FC.Typing`
and `DependentCore.FC.Step`; their differences from these are listed there.
`DependentCore.FC.Counterexample` shows that subject reduction fails for these
rules, and `DependentCore.FC.Inconsistency` that they are inconsistent even
without axioms or unsafe coercions.

Conventions of the transcription:

* Variables are de Bruijn indices into the context.  Coercion variables are
  bound as coercion entries (always available: the specification has no
  notion of availability) and term variables as term entries.  The label
  context `Δ` of an expression judgment is represented by the labels of the
  context; `Γ; ∅` is `Γ.reset`.
* A judgment whose kinds the specification writes under a binder (for instance
  the kinds `k₃`, `k₄` of the body of `ForAllCo_Tv`) requires them not to
  mention the bound variable.  Side conditions `α ∉ fv(s)` and `x ∈ fv(t)` are
  stated with `Tm.shift`.
* Function types are `FunTy` (`Tm.funTy`); the kinds of the built-in type
  constructors are written with `FunTy` accordingly (`Spec.tyConKind`).
* `coercionKind γ` in `S_CasePush` is the coercion's type in the empty
  context, since reduction is of closed programs.
-/

namespace DependentCore.FC.Spec

open DependentCore.FC

variable (S : Sig)

/-! ## Auxiliary definitions -/

/-- `tyConKind T`, with function kinds written with `FunTy`. -/
def tyConKind : TyCon → Tm
  | .fn =>
    .forAllTy .ty Tm.levity <| .forAllTy .ty Tm.levity <|
      .funTy (Tm.typeOf (.var 1)) (.funTy (Tm.typeOf (.var 0)) Tm.star)
  | .eq | .eqRep =>
    .forAllTy .ty Tm.star <| .forAllTy .ty Tm.star <| .funTy (.var 1) (.funTy (.var 0) Tm.star)
  | .type => .funTy Tm.levity Tm.star
  | .coKind => Tm.star
  | .alg N => (S.tycon N).elim (.var 0) TyConInfo.kind
  | .promoted K => S.dataConRepType K

/-- `classifiesTypeWithValues k`: `k` is `TYPE r`. -/
def classifiesTypeWithValues (k : Tm) : Prop := ∃ r, k = Tm.typeOf r

/-- `t is_a_coercion_type`. -/
def IsCoercionType (t : Tm) : Prop := ∃ a b c d, t = Tm.eqTy a b c d ∨ t = Tm.eqRepTy a b c d

/-- `t is_a_coercion`: a coercion used as a type. -/
def IsCoercion (t : Tm) : Prop := ∃ γ, t = .coTy γ

/-- `e is_a_type`. -/
def IsType (e : Tm) : Prop := ∃ t, e = .type t

/-- The variable `0` does not occur in `t`. -/
def NotFree0 (t : Tm) : Prop := ∃ t' : Tm, t = t'.shift 1

/-- `R₁ ≤ R₂` (judgment `ltRole`). -/
inductive RoleLe : Role → Role → Prop where
  | nominal (R : Role) : RoleLe .nom R
  | phantom (R : Role) : RoleLe R .ph
  | refl (R : Role) : RoleLe R R

/-- `coercionRole x_φ`: the role of the coercion type `φ`. -/
def coercionRole (φ : Tm) : Role :=
  match φ.coParts? with
  | some (_, _, R, _, _) => R
  | none => .nom

/-- `downgradeRole R h`, for a nominal coercion `h`. -/
def downgradeRole (R : Role) (h : Tm) : Tm := downgrade .nom R h

/-- The substitution `[x ↦ h₁ ; x ; sym h₂]` of `ForAllCo_Cv`. -/
def coSub (h₁ h₂ : Tm) : Nat → Tm
  | 0 => .trans (.trans (h₁.shift 1) (.var 0)) (.sym (h₂.shift 1))
  | i + 1 => .var (i + 1)

/-- `split_I t`: the first `I` binders of `t` (types of `∀`s and arguments of
`FunTy`s) and the rest. -/
def split : Nat → Tm → Option (List Tm × Tm)
  | 0, t => some ([], t)
  | n + 1, .forAllTy _ κ t => (split n t).map fun (ss, r) => (κ :: ss, r)
  | n + 1, .funTy a b => (split n b).map fun (ss, r) => (a :: ss, r)
  | _ + 1, _ => none

/-- The coercion `g` with the kind coercions of its `GRefl`s removed (used to
state `almostDevoid`). -/
def dropGReflCo : Tm → Tm
  | .greflCo R t _ => .grefl R t
  | .sym g => .sym (dropGReflCo g)
  | .trans g₁ g₂ => .trans (dropGReflCo g₁) (dropGReflCo g₂)
  | .funCo R g₁ g₂ => .funCo R (dropGReflCo g₁) (dropGReflCo g₂)
  | .appCo g₁ g₂ => .appCo (dropGReflCo g₁) (dropGReflCo g₂)
  | .forAllCo s h g => .forAllCo s (dropGReflCo h) (dropGReflCo g)
  | .nth R i g => .nth R i (dropGReflCo g)
  | .lr d g => .lr d (dropGReflCo g)
  | .inst g h => .inst (dropGReflCo g) (dropGReflCo h)
  | .kind g => .kind (dropGReflCo g)
  | .sub g => .sub (dropGReflCo g)
  | .univCo p R t₁ t₂ h => .univCo p R t₁ t₂ (dropGReflCo h)
  | g => g

/-- `almostDevoid x g`: the coercion variable `0` occurs in `g` only in the
kind coercions of `GRefl`s (and in types). -/
def AlmostDevoid (g : Tm) : Prop := NotFree0 (dropGReflCo g)

/-- `G ⊢→ k₁ → k₂ : k` (judgment `lintArrow`). -/
inductive ArrowK : Tm → Tm → Tm → Prop where
  | kind {k₁ k₂ s : Tm} : (k₁ = Tm.star ∨ k₁ = Tm.hash) → k₂ = Tm.typeOf s → ArrowK k₁ k₂ Tm.star

/-- `G ⊢app (tᵢ : kᵢ)ᵢ : k ↝ k'` (judgment `lint_app`). -/
inductive AppK : List (Tm × Tm) → Tm → Tm → Prop where
  | empty {k : Tm} : AppK [] k k
  | funTy {t k₁ k₂ k' : Tm} {ts : List (Tm × Tm)} :
      AppK ts k₂ k' → AppK ((t, k₁) :: ts) (.funTy k₁ k₂) k'
  | forAllTy {t k₁ k₂ k' : Tm} {ts : List (Tm × Tm)} :
      AppK ts (k₂.subst1 t) k' → AppK ((t, k₁) :: ts) (.forAllTy .ty k₁ k₂) k'

/-! ## Kinding and coercion typing -/

mutual

/-- `G ⊢ty t : k` (judgment `lintType`). -/
inductive TyK : Ctx → Tm → Tm → Prop where
  | tyVarTy {Γ : Ctx} {i : Nat} {k : Tm} : Γ.varEntry i = some (.ty k) → TyK Γ (.var i) k
  | appTy {Γ : Ctx} {t₁ t₂ k₁ k₂ k : Tm} :
      TyK Γ t₁ k₁ → TyK Γ t₂ k₂ → AppK [(t₂, k₂)] k₁ k → TyK Γ (.appTy t₁ t₂) k
  | funTy {Γ : Ctx} {t₁ t₂ k₁ k₂ k : Tm} :
      TyK Γ t₁ k₁ → TyK Γ t₂ k₂ → ArrowK k₁ k₂ k → TyK Γ (.funTy t₁ t₂) k
  | tyConApp {Γ : Ctx} {T : TyCon} {ts : Tms} {ks : List Tm} {k : Tm} :
      (¬ S.isUnLiftedTyCon T ∨ ts.length = S.tyConArity T) → TysK Γ ts ks →
      AppK (ts.toList.zip ks) (tyConKind S T) k → TyK Γ (.tyConApp T ts) k
  | forAllTyTv {Γ : Ctx} {k₁ t s : Tm} :
      KiOk Γ k₁ → TyK (.ty k₁ :: Γ) t (Tm.typeOf (s.shift 1)) →
      TyK Γ (.forAllTy .ty k₁ t) (Tm.typeOf s)
  | forAllTyCv {Γ : Ctx} {φ t s s₁ s₂ k₁ k₂ : Tm} :
      φ = Tm.eqTy k₁ k₂ s₁ s₂ → KiOk Γ φ → TyK (.co φ true :: Γ) t (Tm.typeOf s) →
      ¬ NotFree0 t → TyK Γ (.forAllTy .co φ t) Tm.star
  | litTy {Γ : Ctx} {l : Lit} : TyK Γ (.lit l) (S.litKind l)
  | castTy {Γ : Ctx} {t g k₁ k₂ : Tm} :
      TyK Γ t k₁ → CoTy Γ g k₁ Tm.star .nom Tm.star k₂ → TyK Γ (.castTy t g) k₂
  | coercionTyNom {Γ : Ctx} {g t₁ k₁ k₂ t₂ : Tm} :
      CoTy Γ g t₁ k₁ .nom k₂ t₂ → TyK Γ (.coTy g) (Tm.eqTy k₁ k₂ t₁ t₂)
  | coercionTyRepr {Γ : Ctx} {g t₁ k₁ k₂ t₂ : Tm} :
      CoTy Γ g t₁ k₁ .rep k₂ t₂ → TyK Γ (.coTy g) (Tm.eqRepTy k₁ k₂ t₁ t₂)

/-- Kinding of a list of types. -/
inductive TysK : Ctx → Tms → List Tm → Prop where
  | nil {Γ : Ctx} : TysK Γ .nil []
  | cons {Γ : Ctx} {t : Tm} {ts : Tms} {k : Tm} {ks : List Tm} :
      TyK Γ t k → TysK Γ ts ks → TysK Γ (.cons t ts) (k :: ks)

/-- `G ⊢k k ok` (judgment `lintKind`). -/
inductive KiOk : Ctx → Tm → Prop where
  | star {Γ : Ctx} {k : Tm} : TyK Γ k Tm.star → KiOk Γ k
  | hash {Γ : Ctx} {k : Tm} : TyK Γ k Tm.hash → KiOk Γ k

/-- `G ⊢co g : t₁ ^k₁~R^k₂ t₂` (judgment `lintCoercion`). -/
inductive CoTy : Ctx → Tm → Tm → Tm → Role → Tm → Tm → Prop where
  | refl {Γ : Ctx} {t k : Tm} : TyK Γ t k → CoTy Γ (.refl t) t k .nom k t
  | greflMRefl {Γ : Ctx} {R : Role} {t k : Tm} : TyK Γ t k → CoTy Γ (.grefl R t) t k R k t
  | greflMCo {Γ : Ctx} {R : Role} {t g k₁ k₂ : Tm} :
      TyK Γ t k₁ → CoTy Γ g k₁ Tm.star .nom Tm.star k₂ →
      CoTy Γ (.greflCo R t g) t k₁ R k₂ (.castTy t g)
  | funCo {Γ : Ctx} {R : Role} {g₁ g₂ s₁ s₂ t₁ t₂ k₁ k₂ k₁' k₂' k k' : Tm} :
      CoTy Γ g₁ s₁ k₁ R k₁' t₁ → CoTy Γ g₂ s₂ k₂ R k₂' t₂ →
      ArrowK k₁ k₂ k → ArrowK k₁' k₂' k' →
      CoTy Γ (.funCo R g₁ g₂) (.funTy s₁ s₂) k R k' (.funTy t₁ t₂)
  | tyConAppCo {Γ : Ctx} {R : Role} {T : TyCon} {gs ss ts : Tms} {ks' ks : List Tm} {k' k : Tm} :
      T ≠ .fn → CosTy Γ gs ss ks' (S.tyConRolesX R T gs.length) ks ts →
      AppK (ss.toList.zip ks') (tyConKind S T) k' → AppK (ts.toList.zip ks) (tyConKind S T) k →
      CoTy Γ (.tyConAppCo R T gs) (.tyConApp T ss) k' R k (.tyConApp T ts)
  | appCo {Γ : Ctx} {R : Role} {g₁ g₂ s₁ s₂ t₁ t₂ k₁ k₂ k₁' k₂' k₃ k₄ : Tm} :
      CoTy Γ g₁ s₁ k₁ R k₂ s₂ → CoTy Γ g₂ t₁ k₁' .nom k₂' t₂ →
      AppK [(t₁, k₁')] k₁ k₃ → AppK [(t₂, k₂')] k₂ k₄ →
      CoTy Γ (.appCo g₁ g₂) (.appTy s₁ t₁) k₃ R k₄ (.appTy s₂ t₂)
  | appCoPhantom {Γ : Ctx} {g₁ g₂ s₁ s₂ t₁ t₂ k₁ k₂ k₁' k₂' k₃ k₄ : Tm} :
      CoTy Γ g₁ s₁ k₁ .ph k₂ s₂ → CoTy Γ g₂ t₁ k₁' .ph k₂' t₂ →
      AppK [(t₁, k₁')] k₁ k₃ → AppK [(t₂, k₂')] k₂ k₄ →
      CoTy Γ (.appCo g₁ g₂) (.appTy s₁ t₁) k₃ .ph k₄ (.appTy s₂ t₂)
  | forAllCoTv {Γ : Ctx} {R : Role} {h g k₁ k₂ t₁ t₂ k₃ k₄ : Tm} :
      CoTy Γ h k₁ Tm.star .nom Tm.star k₂ →
      CoTy (.ty k₁ :: Γ) g t₁ (k₃.shift 1) R (k₄.shift 1) t₂ →
      CoTy Γ (.forAllCo .ty h g) (.forAllTy .ty k₁ t₁) k₃ R k₄
        (.forAllTy .ty k₂ (t₂.subst (castSub h)))
  | forAllCoCv {Γ : Ctx} {R : Role} {h g k₁ k₂ t₁ t₂ s₁ s₂ : Tm} :
      CoTy Γ h k₁ Tm.star .nom Tm.star k₂ →
      CoTy (.co k₁ true :: Γ) g t₁ (Tm.typeOf s₁) R (Tm.typeOf s₂) t₂ → AlmostDevoid g →
      CoTy Γ (.forAllCo .co h g) (.forAllTy .co k₁ t₁) Tm.star R Tm.star
        (.forAllTy .co k₂ (t₂.subst (coSub
          (.nth (coercionRole k₁) 2 (downgradeRole (coercionRole k₁) h))
          (.nth (coercionRole k₁) 3 (downgradeRole (coercionRole k₁) h)))))
  | coVarCoNom {Γ : Ctx} {i : Nat} {φ t₁ k₁ k₂ t₂ : Tm} :
      Γ.varEntry i = some (.co φ true) → φ = Tm.eqTy k₁ k₂ t₁ t₂ →
      CoTy Γ (.var i) t₁ k₁ .nom k₂ t₂
  | coVarCoRepr {Γ : Ctx} {i : Nat} {φ t₁ k₁ k₂ t₂ : Tm} :
      Γ.varEntry i = some (.co φ true) → φ = Tm.eqRepTy k₁ k₂ t₁ t₂ →
      CoTy Γ (.var i) t₁ k₁ .rep k₂ t₂
  | univCoUnsafe {Γ : Ctx} {R : Role} {h t₁ t₂ k₁ k₂ : Tm} :
      CoTy Γ h k₁ Tm.star .nom Tm.star k₂ → TyK Γ t₁ k₁ → TyK Γ t₂ k₂ →
      ((RoleLe R .ph ∨ ¬ classifiesTypeWithValues k₁) ∨
        (¬ classifiesTypeWithValues k₂ ∨ S.compatibleUnBoxedTys t₁ t₂)) →
      CoTy Γ (.univCo .unsafeCoerce R t₁ t₂ h) t₁ k₁ R k₂ t₂
  | univCoPhantom {Γ : Ctx} {h t₁ t₂ k₁ k₂ : Tm} :
      CoTy Γ h k₁ Tm.star .nom Tm.star k₂ → TyK Γ t₁ k₁ → TyK Γ t₂ k₂ →
      CoTy Γ (.univCo .phantom .ph t₁ t₂ h) t₁ k₁ .ph k₂ t₂
  | univCoProofIrrel {Γ : Ctx} {R : Role} {h g₁ g₂ φ₁ φ₂ : Tm} :
      CoTy Γ h φ₁ Tm.star .nom Tm.star φ₂ → TyK Γ g₁ φ₁ → TyK Γ g₂ φ₂ →
      CoTy Γ (.univCo .proofIrrel R g₁ g₂ h) g₁ φ₁ R φ₂ g₂
  | symCo {Γ : Ctx} {R : Role} {g t₁ k₁ k₂ t₂ : Tm} :
      CoTy Γ g t₁ k₁ R k₂ t₂ → CoTy Γ (.sym g) t₂ k₂ R k₁ t₁
  | transCo {Γ : Ctx} {R : Role} {g₁ g₂ t₁ t₂ t₃ k₁ k₂ k₃ : Tm} :
      CoTy Γ g₁ t₁ k₁ R k₂ t₂ → CoTy Γ g₂ t₂ k₂ R k₃ t₃ → CoTy Γ (.trans g₁ g₂) t₁ k₁ R k₃ t₃
  | nthCoTyCon {Γ : Ctx} {R R' : Role} {T : TyCon} {g : Tm} {ss ts : Tms} {i : Nat}
      {k₁ k₁' sᵢ tᵢ k₂ k₂' : Tm} :
      CoTy Γ g (.tyConApp T ss) k₁ R k₁' (.tyConApp T ts) → ss.length = ts.length →
      ss.get? i = some sᵢ → ts.get? i = some tᵢ → TyK Γ sᵢ k₂ → TyK Γ tᵢ k₂' →
      ¬ IsCoercion sᵢ → ¬ IsCoercion tᵢ → R' = S.roleAt R T i →
      CoTy Γ (.nth R' i g) sᵢ k₂ R' k₂' tᵢ
  | nthCoForAll {Γ : Ctx} {R : Role} {s₁ s₂ : VarSort} {g k₁ k₂ t₁ t₂ k₃ k₄ : Tm} :
      CoTy Γ g (.forAllTy s₁ k₁ t₁) k₃ R k₄ (.forAllTy s₂ k₂ t₂) →
      CoTy Γ (.nth .nom 0 g) k₁ Tm.star .nom Tm.star k₂
  | lrCoLeft {Γ : Ctx} {g s₁ s₂ t₁ t₂ k k' k₁ k₁' : Tm} :
      CoTy Γ g (.appTy s₁ s₂) k .nom k' (.appTy t₁ t₂) → TyK Γ s₁ k₁ → TyK Γ t₁ k₁' →
      CoTy Γ (.lr .left g) s₁ k₁ .nom k₁' t₁
  | lrCoRight {Γ : Ctx} {g s₁ s₂ t₁ t₂ k k' k₂ k₂' : Tm} :
      CoTy Γ g (.appTy s₁ s₂) k .nom k' (.appTy t₁ t₂) → TyK Γ s₂ k₂ → TyK Γ t₂ k₂' →
      ¬ IsCoercion s₂ → ¬ IsCoercion t₂ →
      CoTy Γ (.lr .right g) s₂ k₂ .nom k₂' t₂
  | instCo {Γ : Ctx} {R : Role} {s₁' s₂' : VarSort} {g h k₁ k₂ t₁ t₂ k₃ k₄ s₁ s₂ : Tm} :
      CoTy Γ g (.forAllTy s₁' k₁ t₁) k₃ R k₄ (.forAllTy s₂' k₂ t₂) →
      CoTy Γ h s₁ k₁ .nom k₂ s₂ →
      CoTy Γ (.inst g h) (t₁.subst1 s₁) k₃ R k₄ (t₂.subst1 s₂)
  | axiomInstCo {Γ : Ctx} {C : Name} {ind : Nat} {gs : Tms} {ax : CoAxiom} {b : AxBranch}
      {l r : List Tm} {k k' : Tm} :
      S.coAxiom C = some ax → ax.branches[ind]? = some b → AxArgs Γ [] [] b.binders gs l r →
      NoConflict S ax (b.lhs.map (·.subst (substOfList l))) ind →
      TyK Γ (.tyConApp ax.tycon (Tms.ofList (b.lhs.map (·.subst (substOfList l))))) k →
      TyK Γ (b.rhs.subst (substOfList r)) k' →
      CoTy Γ (.axiomInstCo C ind gs) (.tyConApp ax.tycon (Tms.ofList (b.lhs.map (·.subst (substOfList l)))))
        k ax.role k' (b.rhs.subst (substOfList r))
  | kindCo {Γ : Ctx} {R : Role} {g t₁ k₁ k₂ t₂ : Tm} :
      CoTy Γ g t₁ k₁ R k₂ t₂ → CoTy Γ (.kind g) k₁ Tm.star .nom Tm.star k₂
  | subCo {Γ : Ctx} {g s k' k t : Tm} :
      CoTy Γ g s k' .nom k t → CoTy Γ (.sub g) s k' .rep k t
  | axiomRuleCo {Γ : Ctx} {M : Name} {μ : AxRule} {ts gs ss ss' : Tms} {ks ks₁ ks₂ : List Tm}
      {t₁' t₂' k₀ k₀' : Tm} :
      S.axRule M = some μ → TysK Γ ts ks → CosTy Γ gs ss ks₁ μ.roles ks₂ ss' →
      S.coaxrProves M ts.toList (ss.toList.zip ss'.toList) = some (t₁', t₂') →
      TyK Γ t₁' k₀ → TyK Γ t₂' k₀' →
      CoTy Γ (.axiomRuleCo M ts gs) t₁' k₀ μ.role k₀' t₂'

/-- Typing of a list of coercions, with their roles. -/
inductive CosTy : Ctx → Tms → Tms → List Tm → List Role → List Tm → Tms → Prop where
  | nil {Γ : Ctx} : CosTy Γ .nil .nil [] [] [] .nil
  | cons {Γ : Ctx} {g s k' k t : Tm} {R : Role} {gs ss ts : Tms} {ks' ks : List Tm}
      {Rs : List Role} :
      CoTy Γ g s k' R k t → CosTy Γ gs ss ks' Rs ks ts →
      CosTy Γ (.cons g gs) (.cons s ss) (k' :: ks') (R :: Rs) (k :: ks) (.cons t ts)

/-- `G ⊢axk [n̄_ρ̄ ↦ ḡ] ↝ (subst₁, subst₂)` (judgment `check_ki`). -/
inductive AxArgs : Ctx → List Tm → List Tm → List (Role × Tm) → Tms → List Tm → List Tm → Prop where
  | empty {Γ : Ctx} {l r : List Tm} : AxArgs Γ l r [] .nil l r
  | arg {Γ : Ctx} {l r l' r' : List Tm} {R : Role} {k g t₁ t₂ : Tm} {bs : List (Role × Tm)}
      {gs : Tms} :
      CoTy Γ g t₁ (k.subst (substOfList l)) R (k.subst (substOfList r)) t₂ →
      AxArgs Γ (l ++ [t₁]) (r ++ [t₂]) bs gs l' r' → AxArgs Γ l r ((R, k) :: bs) (.cons g gs) l' r'

end

/-! ## Expression typing -/

/-- `G ⊢n n ok` (judgment `lintSingleBinding#lintBinder`), for a term
variable of type `t`. -/
def NameOk (Γ : Ctx) (t : Tm) : Prop := ∃ k, TyK S Γ t k ∧ (k = Tm.star ∨ k = Tm.hash)

/-- `G ⊢label p/I_t ok` (judgment `lintSingleBinding#lintBinder_join`). -/
def LabelOk (Γ : Ctx) (I : Nat) (t : Tm) : Prop :=
  ∃ k ss t' k', TyK S Γ t k ∧ (k = Tm.star ∨ k = Tm.hash) ∧ split I t = some (ss, t') ∧
    TyK S Γ t' k' ∧ (k' = Tm.star ∨ k' = Tm.hash)

/-- `t{s̄}` (judgment `applyTys`). -/
def applyTys : Tm → List Tm → Option Tm
  | t, [] => some t
  | .forAllTy _ _ t, s :: ss => applyTys (t.subst1 s) ss
  | _, _ :: _ => none

/-- The binders `n̄` bound by `G ⊢altbnd n̄ : t₁ ↝ t₂` (judgment
`lintAltBinders`): the types of the existentials (substituted into the rest) and
of the coercion and term fields. -/
inductive AltBinders : Ctx → List Entry → Tm → Tm → Prop where
  | empty {Γ : Ctx} {t : Tm} : AltBinders Γ [] t t
  | tyVar {Γ : Ctx} {k k' t s : Tm} {ns : List Entry} :
      TyK S Γ (.var 0) (k'.shift 1) → AltBinders Γ ns (t.subst1 (.var 0)) s →
      AltBinders Γ (.ty k :: ns) (.forAllTy .ty k' t) s
  | idCoercion {Γ : Ctx} {φ t s : Tm} {ns : List Entry} :
      AltBinders Γ ns (t.subst1 (.var 0)) s → AltBinders Γ (.co φ true :: ns) (.forAllTy .co φ t) s
  | idTerm {Γ : Ctx} {t₁ t₂ s : Tm} {ns : List Entry} :
      AltBinders Γ ns t₂ s → AltBinders Γ (.id t₁ :: ns) (.funTy t₁ t₂) s

mutual

/-- `G; D ⊢tm e : t` (judgment `lintCoreExpr`). -/
inductive HasType : Ctx → Tm → Tm → Prop where
  | var {Γ : Ctx} {i : Nat} {t : Tm} :
      Γ.varEntry i = some (.id t) → ¬ IsCoercionType t → HasType Γ (.var i) t
  | lit {Γ : Ctx} {l : Lit} : HasType Γ (.lit l) (S.litType l)
  | con {Γ : Ctx} {K : Name} : (S.datacon K).isSome → HasType Γ (.con K) (S.dataConRepType K)
  | cast {Γ : Ctx} {e g s t k₁ k₂ : Tm} :
      HasType Γ.reset e s → CoTy S Γ g s k₁ .rep k₂ t → (k₂ = Tm.star ∨ k₂ = Tm.hash) →
      HasType Γ (.cast e g) t
  | tick {Γ : Ctx} {e t : Tm} {tk : Tick} : HasType Γ.reset e t → HasType Γ (.tick e tk) t
  | letTyKi {Γ : Ctx} {k s e t : Tm} :
      KiOk S Γ k → TyK S Γ s k → HasType Γ (e.subst1 s) t →
      HasType Γ (.letNonRec .ty k (.type s) e) t
  | letNonRec {Γ : Ctx} {s u e t k : Tm} :
      HasType Γ.reset u s → NameOk S Γ s → TyK S Γ s k → (k = Tm.star ∨ k = Tm.hash) →
      HasType (.id s :: Γ) e (t.shift 1) → HasType Γ (.letNonRec .id s u e) t
  | letRec {Γ : Ctx} {bs : Binds} {e t : Tm} :
      (∀ (i : Nat) (σ : Tm), bs.types[i]? = some σ → ∃ k,
        TyK S (Γ.extend (bs.entries.take i)) (σ.shift i) k ∧ (k = Tm.star ∨ k = Tm.hash)) →
      (∀ (i : Nat) (σ : Tm), bs.types[i]? = some σ → NameOk S (Γ.extend bs.entries) (σ.shift bs.length)) →
      (∀ (i : Nat) (σ u : Tm), bs.types[i]? = some σ → bs.rhss[i]? = some u →
        HasType (Γ.extend bs.entries).reset u (σ.shift bs.length)) →
      HasType (Γ.extend bs.entries) e (t.shift bs.length) → HasType Γ (.letRec bs e) t
  | joinNonRec {Γ : Ctx} {I : Nat} {σ u e t : Tm} {ss : List Tm} :
      LabelOk S Γ I σ → split I σ = some (ss, t.shift I) →
      HasType (Γ.extend (ss.map Entry.id)) u (t.shift I) →
      HasType (.label I σ true :: Γ) e (t.shift 1) → HasType Γ (.joinNonRec I σ u e) t
  | joinRec {Γ : Ctx} {bs : JBinds} {e t : Tm} :
      JBindsTy Γ bs t bs → HasType (Γ.extend bs.entries) e (t.shift bs.length) →
      HasType Γ (.joinRec bs e) t
  | appType {Γ : Ctx} {e k t s : Tm} :
      HasType Γ.reset e (.forAllTy .ty k t) → TyK S Γ s k → HasType Γ (.app e (.type s)) (t.subst1 s)
  | appExpr {Γ : Ctx} {e₁ e₂ t₁ t₂ : Tm} :
      ¬ IsType e₂ → HasType Γ.reset e₁ (.funTy t₁ t₂) → HasType Γ.reset e₂ t₁ →
      HasType Γ (.app e₁ e₂) t₂
  | jump {Γ : Ctx} {l I : Nat} {σ t : Tm} {es : Tms} {ss : List Tm} :
      Γ.varEntry l = some (.label I σ true) → split I σ = some (ss, t) → es.length = ss.length →
      (∀ j e s, es.get? j = some e → ss[j]? = some s → HasType Γ.reset e s) →
      HasType Γ (.jump l es) t
  | lamId {Γ : Ctx} {t e s k : Tm} :
      ¬ IsCoercionType k → TyK S Γ t k → HasType (.id t :: Γ.reset) e (s.shift 1) →
      HasType Γ (.lam .id t e) (.funTy t s)
  | lamTy {Γ : Ctx} {k e t : Tm} :
      KiOk S Γ k → HasType (.ty k :: Γ.reset) e t → HasType Γ (.lam .ty k e) (.forAllTy .ty k t)
  | lamCo {Γ : Ctx} {φ e t s₁ s₂ k₁ k₂ : Tm} :
      φ = Tm.eqTy k₁ k₂ s₁ s₂ → KiOk S Γ φ → HasType (.co φ true :: Γ.reset) e t →
      HasType Γ (.lam .co φ e) (.forAllTy .co φ t)
  | case {Γ : Ctx} {e s t s₂ : Tm} {alts : Alts} :
      HasType Γ.reset e s → (s = Tm.star ∨ s = Tm.hash) → TyK S Γ t (Tm.typeOf s₂) →
      AltsTy (.id s :: Γ) (s.shift 1) alts (t.shift 1) → HasType Γ (.case e s t alts) t
  | coercion {Γ : Ctx} {g t₁ k₁ k₂ t₂ : Tm} :
      CoTy S Γ g t₁ k₁ .nom k₂ t₂ → HasType Γ (.coercion g) (Tm.eqTy k₁ k₂ t₁ t₂)
  | coercionRep {Γ : Ctx} {g t₁ k₁ k₂ t₂ : Tm} :
      CoTy S Γ g t₁ k₁ .rep k₂ t₂ → HasType Γ (.coercion g) (Tm.eqRepTy k₁ k₂ t₁ t₂)

/-- The bindings of a recursive join group `G` returning `t` (judgment
`lintSingleBinding_joins`): each right-hand side is checked under its
parameters (the types given by `split`, as written) and the labels. -/
inductive JBindsTy : Ctx → JBinds → Tm → JBinds → Prop where
  | nil {Γ : Ctx} {G : JBinds} {t : Tm} : JBindsTy Γ G t .nil
  | cons {Γ : Ctx} {G : JBinds} {I : Nat} {σ u t : Tm} {ss : List Tm} {bs : JBinds} :
      LabelOk S Γ I σ → split I σ = some (ss, t.shift I) →
      HasType ((Γ.extend (ss.map Entry.id)).extend (G.ren (· + I) G.length).entries) u
        (t.shift (I + G.length)) →
      JBindsTy Γ G t bs → JBindsTy Γ G t (.cons I σ u bs)

/-- `G; D; s ⊢alt alt : t` for each alternative (judgment `lintCoreAlt`). -/
inductive AltsTy : Ctx → Tm → Alts → Tm → Prop where
  | nil {Γ : Ctx} {s t : Tm} : AltsTy Γ s .nil t
  | default {Γ : Ctx} {s e t : Tm} {as : Alts} :
      HasType Γ e t → AltsTy Γ s as t → AltsTy Γ s (.cons (.dflt e) as) t
  | litAlt {Γ : Ctx} {s e t : Tm} {l : Lit} {as : Alts} :
      s = S.litType l → HasType Γ e t → AltsTy Γ s as t → AltsTy Γ s (.cons (.litAlt l e) as) t
  | dataAlt {Γ : Ctx} {e t t₂ : Tm} {K : Name} {d : DataConInfo} {ss : List Tm} {ns : List Entry}
      {as : Alts} :
      S.datacon K = some d → ¬ S.isNewTyCon (.alg d.tycon) →
      applyTys (S.dataConRepType K) ss = some t₂ →
      AltBinders S (Γ.extend ns) ns t₂ ((Tm.tyConApp (.alg d.tycon) (Tms.ofList ss)).shift ns.length) →
      HasType (Γ.extend ns) e (t.shift ns.length) →
      AltsTy Γ (.tyConApp (.alg d.tycon) (Tms.ofList ss)) as t →
      AltsTy Γ (.tyConApp (.alg d.tycon) (Tms.ofList ss)) (.cons (.dataAlt K ns.length e) as) t

end

/-! ## Reduction -/

/-- "No other case matches" in `S_MatchDefault`. -/
def NoOtherMatch (e : Tm) (alts : Alts) : Prop :=
  (∀ K args, e = Tms.apps (.con K) args → alts.findData? K = none) ∧
  (∀ l, e = .lit l → alts.findLit? l = none)

/-- `e ⟶ e'` (judgment `step`). -/
inductive Step : Tm → Tm → Prop where
  | app {e₁ e₁' e₂ : Tm} : Step e₁ e₁' → Step (.app e₁ e₂) (.app e₁' e₂)
  | beta {s : VarSort} {κ e₁ e₂ : Tm} : Step (.app (.lam s κ e₁) e₂) (e₁.subst1 e₂.argOf)
  | push {s : VarSort} {κ e₁ g e₂ : Tm} :
      ¬ IsType e₂ → (∀ γ, e₂ ≠ .coercion γ) →
      Step (.app (.cast (.lam s κ e₁) g) e₂)
        (.app (.lam s κ (.cast e₁ ((Tm.nth .rep 3 g).shift 1))) (.cast e₂ (.sym (.nth .rep 2 g))))
  | tPush {s : VarSort} {κ e g t : Tm} :
      Step (.app (.cast (.lam s κ e) g) (.type t))
        (.cast (.app (.lam s κ e) (.type (.castTy t (.sym (.nth .nom 0 g)))))
          (.inst g (.sym (.greflCo .nom t (.sym (.nth .nom 0 g))))))
  | cPush {s : VarSort} {κ e g g' t₁ k₁ k₂ t₂ : Tm} {R : Role} :
      R = coercionRole (Tm.coType t₁ k₁ R k₂ t₂) →
      Step (.app (.cast (.lam s κ e) g) (.coercion g'))
        (.app (.lam s κ (.cast e ((Tm.nth .rep 3 g).shift 1)))
          (.coercion (.trans (.trans (.nth R 2 (.nth .rep 2 g)) g') (.sym (.nth R 3 (.nth .rep 2 g))))))
  | trans {e g₁ g₂ : Tm} : Step (.cast (.cast e g₁) g₂) (.cast e (.trans g₁ g₂))
  | cast {e e' g : Tm} : Step e e' → Step (.cast e g) (.cast e' g)
  | tick {e e' : Tm} {tk : Tick} : Step e e' → Step (.tick e tk) (.tick e' tk)
  | case {e e' s t : Tm} {alts : Alts} : Step e e' → Step (.case e s t alts) (.case e' s t alts)
  | matchData {e s t u : Tm} {alts : Alts} {K : Name} {args : Tms} {d : DataConInfo} {n : Nat} :
      e = Tms.apps (.con K) args → S.datacon K = some d → alts.findData? K = some (n, u) →
      Step (.case e s t alts)
        (u.subst (substOfList (e :: (args.toList.drop d.univs.length).map Tm.argOf)))
  | matchLit {s t u : Tm} {alts : Alts} {l : Lit} :
      alts.findLit? l = some u → Step (.case (.lit l) s t alts) (u.subst1 (.lit l))
  | matchDefault {e s t u : Tm} {alts : Alts} :
      alts.findDefault? = some u → NoOtherMatch e alts → Step (.case e s t alts) (u.subst1 e)
  | casePush {s t g k k' : Tm} {alts : Alts} {K : Name} {d : DataConInfo} {ts ts' ss es : List Tm} :
      S.datacon K = some d → ts.length = d.univs.length → ss.length = d.exs.length →
      CoTy S [] g (.tyConApp (.alg d.tycon) (Tms.ofList ts)) k .rep k'
        (.tyConApp (.alg d.tycon) (Tms.ofList ts')) →
      Step (.case (.cast (Tms.apps (.con K) (Tms.ofList (ts.map .type ++ ss.map .type ++ es))) g) s t alts)
        (.case (Tms.apps (.con K) (Tms.ofList (ts'.map .type ++ ss.map .type ++
          (d.fields.zip es).map fun (f, e) =>
            match f with
            | .tm _ t₁ =>
              .cast e (lift S (List.replicate ss.length .nom ++ (univRoles S d))
                ((ss.map .refl).reverse ++ (List.range ts.length).reverse.map fun a =>
                  Tm.nth (S.roleAt .rep (.alg d.tycon) a) a g)
                (substOfList (ts ++ ss)) (substOfList (ts' ++ ss)) .rep t₁)
            | .co _ => e))) s t alts)
  | letNonRec {s : VarSort} {κ e₁ e₂ : Tm} : Step (.letNonRec s κ e₁ e₂) (e₂.subst1 e₁.argOf)
  | letRec {bs : Binds} {u : Tm} : Step (.letRec bs u) (u.subst (substOfList bs.unfold))

end DependentCore.FC.Spec
