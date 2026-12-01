import DependentCore.FC.Defs

/-!
# GHC Core: the repaired typing rules

The judgments of `CoreLint.ott`, repaired so that subject reduction,
progress and consistency hold.  The rules as written in the specification are
in `DependentCore.FC.Spec`.

Conventions: de Bruijn indices, contexts as in `DependentCore.FC.Defs`.  A
judgment that the specification writes with a label context `Δ` uses the
availability flags of the label entries of the context; `Γ.reset` is the
context with no labels available (`Γ; ∅`).

## Differences from the specification

1. **Function types.**  `FunTy` and its typing rule are replaced by
   applications `(->) l₁ l₂ t₁ t₂` of the arrow type constructor (`Tm.arrow`),
   whose kind is `∀ l₁ l₂. TYPE l₁ → TYPE l₂ → *`.  The specification notes
   that the metatheory is unchanged by this, and its rule `S_Push` depends on
   it: it projects the argument and result coercions with `nth 2` and `nth 3`,
   which `Co_NthCoTyCon` only allows for type constructor applications.  This
   also makes the kinds of the argument and result determined by the type
   (through the levities `l₁`, `l₂`).  `FunCo` relates such applications.
2. **Relevance of coercions.**  The coercion judgment has a mode
   (`Mode.rel` or `Mode.irr`).  Coercions inside types are checked at `irr`;
   coercions used as evidence (casts and coercion arguments of expressions) at
   `rel`.  A coercion variable bound by `ForAllCo` over a coercion variable is
   *unavailable*: it may be used only at `irr`.  This replaces the syntactic
   check `almostDevoid`, which allows the variable in the kind coercion of a
   `GRefl`, from where `KindCo` can extract it as evidence.
3. **Phantom coercions.**  `TyConAppCo`, `NthCo` and `ForAllCo` projections are
   not allowed at role `P`, and `AppCoPhantom` is dropped: a phantom coercion
   relates types whose kinds need not be related, and decomposing it (or
   building it from phantom arguments of dependent positions) lets `KindCo`
   derive a coercion between unrelated kinds (see
   `DependentCore.FC.Inconsistency`).  Phantom coercions are built with
   `UnivCo` instead.
4. **Kinds.**  Kind validity `⊢ κ ok` requires `κ : *` (rule `K_Hash` is
   dropped).  Coercion types have their own kind `CoKind` (in GHC,
   `TYPE (TupleRep '[])`; the specification gives them kind `*`), so that no
   type variable of kind `*` stands for a coercion type, and expressions of
   coercion type are exactly `Coercion`s, which are typed only as arguments (as
   `Type`s are; rules `Tm_Coercion` and `Tm_CoercionRep` are dropped).  `KindCo`, `NthCoForAll` and kind casts keep the specification's
   requirement that the kinds have kind `*`.  A coercion abstraction
   `∀ c:φ. t` has the kind `TYPE r` of its body (as a type abstraction does),
   rather than `*`, and the kinds of the bodies of `ForAllCo` and `InstCo` are
   recorded accordingly.  `ForAllCo` requires the kinds of the bodies to be
   `TYPE`s (as `ForAllTy` does), and `ForAllCo` over a coercion variable
   requires the kind coercion to relate coercion types.
5. **Projections.**  `LRCo` applies only to applications with a rigid spine
   (`RigidSpine`): the kinds of the functions of two arbitrary applications
   need not be related.  `InstCo` requires binders of the same sort.  The
   premises of `NthCoTyCon` and `LRCoRight` that the projected types are not
   coercions are dropped (they are not preserved by substitution, since a type
   variable may stand for a coercion).
6. **Regularity.**  Several rules gain premises that make the related types
   well-kinded: `TyConAppCo` checks saturation of unlifted type constructors
   (as `Ty_TyConApp` does); `CoercionTy` and `Tm_Coercion` check that the kinds
   have kind `*`; the abstraction rules check that the type of the body is
   well-kinded, with a kind not mentioning a bound type variable; `Tm_LamId`
   checks that the binder is lifted or unlifted (it checks the kind of the
   binder's type in the specification, apparently by mistake).
7. **Coercion variables.**  Coercion variables are distinguished from term
   variables by their binders (`VarSort.co`), rather than by having a coercion
   type, which is not preserved by substitution of types.  Coercion arguments
   (`Coercion` expressions) are passed only to coercion abstractions
   `∀ c:φ. t`, and data constructors bind their coercion fields with such
   abstractions; a term variable may have a coercion type.
8. **Missing rules.**  Application of a coercion abstraction `∀ c:φ. t` to a
   coercion is added (`HasType.appCo`; the specification only has
   `Tm_AppType` for type arguments).
9. **Casts.**  `Tm_Cast` allows any target kind `TYPE r` (rather than `*` or
   `#`), since pushing a cast through an application may give a
   levity-polymorphic result type.
10. **Case.**  `Tm_Case` requires the *kind* of the scrutinee type to be `*`
    or `#` (the specification requires the type itself to be, apparently by
    mistake), and the alternatives to be exhaustive (`Exhaustive`; the
    specification states this invariant without checking it).
11. **Unsafe coercions.**  The side condition of `Co_UnivCoUnsafe`
    (`classifiesTypeWithValues`, `compatibleUnBoxedTys`) is dropped, since it
    is not preserved by substitution (a kind variable may be instantiated to a
    kind that classifies values).  Instead, unsafe coercions may be used only
    if the signature allows them (`Sig.unsafeCoerceOk`), so that programs
    without `unsafeCoerce` are those of signatures that do not.  Unsafe
    coercions are inconsistent; the consistency theorem excludes them.
12. **Join points.**  The arguments of a jump are checked against the
    parameters instantiated by the preceding arguments (as for applications),
    and the label's parameters must be types, coercion variables bound by
    `∀`, or lifted or unlifted term variables.  The right-hand side of a
    join point is checked under its parameters (with `Entry.ofBinder`, rather
    than as term variables).  A jump to a term variable is allowed and typed
    as an application (`HasType.jumpVar`), so that substituting a variable for
    a label preserves typing.
-/

namespace DependentCore.FC

/-- The relevance of a coercion: `rel` for evidence, `irr` for coercions inside
types, which may use unavailable coercion variables. -/
inductive Mode where
  | rel
  | irr
  deriving DecidableEq, Repr, Inhabited

/-- Substitution `[α ↦ α ▷ sym η]` used by `ForAllCo` over a type variable. -/
def castSub (η : Tm) : Nat → Tm
  | 0 => .castTy (.var 0) (.sym (η.shift 1))
  | i + 1 => .var (i + 1)

/-- Substitution `[x ↦ η₁ ; x ; sym η₂]` used by `ForAllCo` over a coercion
variable, where `η₁ = nth 2 η` and `η₂ = nth 3 η`. -/
def coSub (η : Tm) : Nat → Tm
  | 0 => .trans (.trans (.nth .nom 2 (η.shift 1)) (.var 0)) (.sym (.nth .nom 3 (η.shift 1)))
  | i + 1 => .var (i + 1)

/-- The kind of the kinds of variables of sort `s` bound by `∀`: `*` for type
variables and the kind of coercion types for coercion variables. -/
def binderKind : VarSort → Tm
  | .co => Tm.coKind
  | _ => Tm.star

/-- The term substituted for a variable of sort `s` bound by a `∀`, when
instantiated with the type `u`: the coercion inside a `CoercionTy` for a
coercion variable. -/
def instArg : VarSort → Tm → Tm
  | .co, .coTy γ => γ
  | _, u => u

/-- `G ⊢app (tᵢ:κᵢ)ᵢ : κ ↝ κ'` (judgment `lint_app`). -/
inductive AppK : Tms → List Tm → Tm → Tm → Prop where
  | nil {κ : Tm} : AppK .nil [] κ κ
  | arrow {t : Tm} {ts : Tms} {κ : Tm} {κs : List Tm} {l₁ l₂ κ₂ κ' : Tm} :
      AppK ts κs κ₂ κ' → AppK (.cons t ts) (κ :: κs) (Tm.arrow l₁ l₂ κ κ₂) κ'
  | forAll {t : Tm} {ts : Tms} {κ : Tm} {κs : List Tm} {κ₂ κ' : Tm} :
      AppK ts κs (κ₂.subst1 t) κ' → AppK (.cons t ts) (κ :: κs) (.forAllTy .ty κ κ₂) κ'

/-- No earlier branch of an axiom conflicts with branch `ind` instantiated at
`ss` (judgment `no_conflict`). -/
def NoConflict (S : Sig) (ax : CoAxiom) (ss : List Tm) (ind : Nat) : Prop :=
  ∀ j b b', j < ind → ax.branches[ind]? = some b → ax.branches[j]? = some b' →
    S.apart ss b'.lhs ∨ S.apart b.lhs b'.lhs ∨
    ∃ θ, S.unify b.lhs b'.lhs = some θ ∧ b.rhs.subst θ = b'.rhs.subst θ

mutual

/-- `Γ ⊢ty t : κ` (judgment `lintType`). -/
inductive TyK (S : Sig) : Ctx → Tm → Tm → Prop where
  | var {Γ : Ctx} {i : Nat} {κ : Tm} :
      Γ.varEntry i = some (.ty κ) → TyK S Γ (.var i) κ
  | appTy {Γ : Ctx} {t₁ t₂ κ₁ κ₂ κ : Tm} :
      TyK S Γ t₁ κ₁ → TyK S Γ t₂ κ₂ → AppK (.cons t₂ .nil) [κ₂] κ₁ κ →
      TyK S Γ (.appTy t₁ t₂) κ
  | tyConApp {Γ : Ctx} {T : TyCon} {ts : Tms} {κs : List Tm} {κ : Tm} :
      S.ValidTyCon T → (¬ S.isUnLiftedTyCon T ∨ ts.length = S.tyConArity T) →
      TysK S Γ ts κs → AppK ts κs (S.tyConKind T) κ → TyK S Γ (.tyConApp T ts) κ
  | forAllTy {Γ : Ctx} {κ t r : Tm} :
      TyK S Γ κ Tm.star → TyK S (.ty κ :: Γ) t (Tm.typeOf (r.shift 1)) →
      TyK S Γ r Tm.levity → TyK S Γ (.forAllTy .ty κ t) (Tm.typeOf r)
  | forAllTyCo {Γ : Ctx} {φ t r κ₁ κ₂ s₁ s₂ : Tm} :
      φ = Tm.eqTy κ₁ κ₂ s₁ s₂ → TyK S Γ φ Tm.coKind →
      TyK S (.co φ false :: Γ) t (Tm.typeOf (r.shift 1)) →
      TyK S Γ r Tm.levity → TyK S Γ (.forAllTy .co φ t) (Tm.typeOf r)
  | lit {Γ : Ctx} {l : Lit} : TyK S Γ (.lit l) (S.litKind l)
  | castTy {Γ : Ctx} {t γ κ₁ κ₂ : Tm} :
      TyK S Γ t κ₁ → CoTy S Γ .irr γ κ₁ Tm.star .nom Tm.star κ₂ → TyK S Γ (.castTy t γ) κ₂
  | coTy {Γ : Ctx} {γ t₁ κ₁ κ₂ t₂ : Tm} :
      CoTy S Γ .irr γ t₁ κ₁ .nom κ₂ t₂ → TyK S Γ κ₁ Tm.star → TyK S Γ κ₂ Tm.star →
      TyK S Γ (.coTy γ) (Tm.eqTy κ₁ κ₂ t₁ t₂)
  | coTyRep {Γ : Ctx} {γ t₁ κ₁ κ₂ t₂ : Tm} :
      CoTy S Γ .irr γ t₁ κ₁ .rep κ₂ t₂ → TyK S Γ κ₁ Tm.star → TyK S Γ κ₂ Tm.star →
      TyK S Γ (.coTy γ) (Tm.eqRepTy κ₁ κ₂ t₁ t₂)

/-- Kinding of a list of types. -/
inductive TysK (S : Sig) : Ctx → Tms → List Tm → Prop where
  | nil {Γ : Ctx} : TysK S Γ .nil []
  | cons {Γ : Ctx} {t : Tm} {ts : Tms} {κ : Tm} {κs : List Tm} :
      TyK S Γ t κ → TysK S Γ ts κs → TysK S Γ (.cons t ts) (κ :: κs)

/-- `Γ ⊢co γ : t₁ ^κ₁~ρ^κ₂ t₂` (judgment `lintCoercion`), at mode `m`. -/
inductive CoTy (S : Sig) : Ctx → Mode → Tm → Tm → Tm → Role → Tm → Tm → Prop where
  | refl {Γ : Ctx} {m : Mode} {t κ : Tm} :
      TyK S Γ t κ → CoTy S Γ m (.refl t) t κ .nom κ t
  | grefl {Γ : Ctx} {m : Mode} {R : Role} {t κ : Tm} :
      TyK S Γ t κ → CoTy S Γ m (.grefl R t) t κ R κ t
  | greflCo {Γ : Ctx} {m : Mode} {R : Role} {t γ κ₁ κ₂ : Tm} :
      TyK S Γ t κ₁ → CoTy S Γ m γ κ₁ Tm.star .nom Tm.star κ₂ →
      CoTy S Γ m (.greflCo R t γ) t κ₁ R κ₂ (.castTy t γ)
  | funCo {Γ : Ctx} {m : Mode} {R : Role} {γ₁ γ₂ s₁ s₂ t₁ t₂ l₁ l₁' l₂ l₂' : Tm} :
      CoTy S Γ m γ₁ s₁ (Tm.typeOf l₁) R (Tm.typeOf l₁') t₁ →
      CoTy S Γ m γ₂ s₂ (Tm.typeOf l₂) R (Tm.typeOf l₂') t₂ →
      CoTy S Γ m (.funCo R γ₁ γ₂) (Tm.arrow l₁ l₂ s₁ s₂) Tm.star R Tm.star (Tm.arrow l₁' l₂' t₁ t₂)
  | tyConAppCo {Γ : Ctx} {m : Mode} {R : Role} {T : TyCon} {γs ss ts : Tms}
      {κs' κs : List Tm} {κ' κ : Tm} :
      R ≠ .ph → S.ValidTyCon T → (¬ S.isUnLiftedTyCon T ∨ γs.length = S.tyConArity T) →
      CosTy S Γ m γs ss κs' (S.tyConRolesX R T γs.length) κs ts →
      AppK ss κs' (S.tyConKind T) κ' → AppK ts κs (S.tyConKind T) κ →
      CoTy S Γ m (.tyConAppCo R T γs) (.tyConApp T ss) κ' R κ (.tyConApp T ts)
  | appCo {Γ : Ctx} {m : Mode} {R : Role} {γ₁ γ₂ s₁ s₂ t₁ t₂ κ₁ κ₂ κ₁' κ₂' κ₃ κ₄ : Tm} :
      CoTy S Γ m γ₁ s₁ κ₁ R κ₂ s₂ → CoTy S Γ m γ₂ t₁ κ₁' .nom κ₂' t₂ →
      AppK (.cons t₁ .nil) [κ₁'] κ₁ κ₃ → AppK (.cons t₂ .nil) [κ₂'] κ₂ κ₄ →
      CoTy S Γ m (.appCo γ₁ γ₂) (.appTy s₁ t₁) κ₃ R κ₄ (.appTy s₂ t₂)
  | forAllCoTy {Γ : Ctx} {m : Mode} {R : Role} {η γ κ₁ κ₂ t₁ t₂ r₁ r₂ : Tm} :
      CoTy S Γ m η κ₁ Tm.star .nom Tm.star κ₂ →
      CoTy S (.ty κ₁ :: Γ) m γ t₁ (Tm.typeOf (r₁.shift 1)) R (Tm.typeOf (r₂.shift 1)) t₂ →
      TyK S Γ r₁ Tm.levity → TyK S Γ r₂ Tm.levity →
      CoTy S Γ m (.forAllCo .ty η γ) (.forAllTy .ty κ₁ t₁) (Tm.typeOf r₁) R (Tm.typeOf r₂)
        (.forAllTy .ty κ₂ (t₂.subst (castSub η)))
  | forAllCoCo {Γ : Ctx} {m : Mode} {R : Role} {η γ κ₁ κ₂ t₁ t₂ r₁ r₂ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Tm} :
      κ₁ = Tm.eqTy a₁ b₁ c₁ d₁ → κ₂ = Tm.eqTy a₂ b₂ c₂ d₂ →
      CoTy S Γ m η κ₁ Tm.coKind .nom Tm.coKind κ₂ →
      CoTy S (.co κ₁ false :: Γ) m γ t₁ (Tm.typeOf (r₁.shift 1)) R (Tm.typeOf (r₂.shift 1)) t₂ →
      TyK S Γ r₁ Tm.levity → TyK S Γ r₂ Tm.levity →
      CoTy S Γ m (.forAllCo .co η γ) (.forAllTy .co κ₁ t₁) (Tm.typeOf r₁) R (Tm.typeOf r₂)
        (.forAllTy .co κ₂ (t₂.subst (coSub η)))
  | covar {Γ : Ctx} {m : Mode} {i : Nat} {φ : Tm} {av : Bool} {t₁ κ₁ κ₂ t₂ : Tm} {R : Role} :
      Γ.varEntry i = some (.co φ av) → (m = .rel → av = true) →
      φ.coParts? = some (t₁, κ₁, R, κ₂, t₂) → CoTy S Γ m (.var i) t₁ κ₁ R κ₂ t₂
  | univUnsafe {Γ : Ctx} {m : Mode} {R : Role} {η t₁ t₂ κ₁ κ₂ : Tm} :
      S.unsafeCoerceOk →
      CoTy S Γ m η κ₁ Tm.star .nom Tm.star κ₂ → TyK S Γ t₁ κ₁ → TyK S Γ t₂ κ₂ →
      CoTy S Γ m (.univCo .unsafeCoerce R t₁ t₂ η) t₁ κ₁ R κ₂ t₂
  | univPhantom {Γ : Ctx} {m : Mode} {η t₁ t₂ κ₁ κ₂ : Tm} :
      CoTy S Γ m η κ₁ Tm.star .nom Tm.star κ₂ → TyK S Γ t₁ κ₁ → TyK S Γ t₂ κ₂ →
      CoTy S Γ m (.univCo .phantom .ph t₁ t₂ η) t₁ κ₁ .ph κ₂ t₂
  | univIrrel {Γ : Ctx} {m : Mode} {R : Role} {η γ₁ γ₂ φ₁ φ₂ : Tm} :
      CoTy S Γ m η φ₁ Tm.coKind .nom Tm.coKind φ₂ → TyK S Γ (.coTy γ₁) φ₁ → TyK S Γ (.coTy γ₂) φ₂ →
      CoTy S Γ m (.univCo .proofIrrel R (.coTy γ₁) (.coTy γ₂) η) (.coTy γ₁) φ₁ R φ₂ (.coTy γ₂)
  | sym {Γ : Ctx} {m : Mode} {R : Role} {γ t₁ κ₁ κ₂ t₂ : Tm} :
      CoTy S Γ m γ t₁ κ₁ R κ₂ t₂ → CoTy S Γ m (.sym γ) t₂ κ₂ R κ₁ t₁
  | trans {Γ : Ctx} {m : Mode} {R : Role} {γ₁ γ₂ t₁ t₂ t₃ κ₁ κ₂ κ₃ : Tm} :
      CoTy S Γ m γ₁ t₁ κ₁ R κ₂ t₂ → CoTy S Γ m γ₂ t₂ κ₂ R κ₃ t₃ →
      CoTy S Γ m (.trans γ₁ γ₂) t₁ κ₁ R κ₃ t₃
  | nthTyCon {Γ : Ctx} {m : Mode} {R R' : Role} {T : TyCon} {γ : Tm} {ss ts : Tms} {i : Nat}
      {κ κ' sᵢ tᵢ κ₂ κ₂' : Tm} :
      CoTy S Γ m γ (.tyConApp T ss) κ R κ' (.tyConApp T ts) → R ≠ .ph →
      ss.length = ts.length → ss.get? i = some sᵢ → ts.get? i = some tᵢ →
      TyK S Γ sᵢ κ₂ → TyK S Γ tᵢ κ₂' → R' = S.roleAt R T i →
      CoTy S Γ m (.nth R' i γ) sᵢ κ₂ R' κ₂' tᵢ
  | nthForAll {Γ : Ctx} {m : Mode} {R : Role} {s : VarSort} {γ κ₁ κ₂ t₁ t₂ κ₃ κ₄ K : Tm} :
      CoTy S Γ m γ (.forAllTy s κ₁ t₁) κ₃ R κ₄ (.forAllTy s κ₂ t₂) → R ≠ .ph →
      K = binderKind s → TyK S Γ κ₁ K → TyK S Γ κ₂ K →
      CoTy S Γ m (.nth .nom 0 γ) κ₁ K .nom K κ₂
  | left {Γ : Ctx} {m : Mode} {γ s₁ s₂ t₁ t₂ κ κ' κ₁ κ₁' : Tm} :
      CoTy S Γ m γ (.appTy s₁ s₂) κ .nom κ' (.appTy t₁ t₂) →
      RigidSpine s₁ → RigidSpine t₁ → TyK S Γ s₁ κ₁ → TyK S Γ t₁ κ₁' →
      CoTy S Γ m (.lr .left γ) s₁ κ₁ .nom κ₁' t₁
  | right {Γ : Ctx} {m : Mode} {γ s₁ s₂ t₁ t₂ κ κ' κ₂ κ₂' : Tm} :
      CoTy S Γ m γ (.appTy s₁ s₂) κ .nom κ' (.appTy t₁ t₂) →
      RigidSpine s₁ → RigidSpine t₁ → TyK S Γ s₂ κ₂ → TyK S Γ t₂ κ₂' →
      CoTy S Γ m (.lr .right γ) s₂ κ₂ .nom κ₂' t₂
  | inst {Γ : Ctx} {m : Mode} {R : Role} {s : VarSort} {γ η κ₁ κ₂ t₁ t₂ κ₃ κ₄ u₁ u₂ : Tm} :
      CoTy S Γ m γ (.forAllTy s κ₁ t₁) κ₃ R κ₄ (.forAllTy s κ₂ t₂) →
      CoTy S Γ m η u₁ κ₁ .nom κ₂ u₂ →
      (s = .co → (∃ g, u₁ = .coTy g) ∧ ∃ g, u₂ = .coTy g) →
      CoTy S Γ m (.inst γ η) (t₁.subst1 (instArg s u₁)) κ₃ R κ₄ (t₂.subst1 (instArg s u₂))
  | axiomInstCo {Γ : Ctx} {m : Mode} {C : Name} {ind : Nat} {γs : Tms} {ax : CoAxiom}
      {b : AxBranch} {l r : List Tm} {κ κ' : Tm} :
      S.coAxiom C = some ax → ax.branches[ind]? = some b →
      AxArgs S Γ m [] [] b.binders γs l r →
      NoConflict S ax (b.lhs.map (·.subst (substOfList l))) ind →
      TyK S Γ (.tyConApp ax.tycon (Tms.ofList (b.lhs.map (·.subst (substOfList l))))) κ →
      TyK S Γ (b.rhs.subst (substOfList r)) κ' →
      CoTy S Γ m (.axiomInstCo C ind γs)
        (.tyConApp ax.tycon (Tms.ofList (b.lhs.map (·.subst (substOfList l))))) κ ax.role κ'
        (b.rhs.subst (substOfList r))
  | kind {Γ : Ctx} {m : Mode} {R : Role} {γ t₁ κ₁ κ₂ t₂ : Tm} :
      CoTy S Γ m γ t₁ κ₁ R κ₂ t₂ → TyK S Γ κ₁ Tm.star → TyK S Γ κ₂ Tm.star →
      CoTy S Γ m (.kind γ) κ₁ Tm.star .nom Tm.star κ₂
  | sub {Γ : Ctx} {m : Mode} {γ t₁ κ₁ κ₂ t₂ : Tm} :
      CoTy S Γ m γ t₁ κ₁ .nom κ₂ t₂ → CoTy S Γ m (.sub γ) t₁ κ₁ .rep κ₂ t₂
  | axiomRuleCo {Γ : Ctx} {m : Mode} {M : Name} {μ : AxRule} {ts γs ss ss' : Tms}
      {κs κs₁ κs₂ : List Tm} {t₁' t₂' κ₀ κ₀' : Tm} :
      S.axRule M = some μ → TysK S Γ ts κs → ts.length = μ.arity →
      CosTy S Γ m γs ss κs₁ μ.roles κs₂ ss' →
      S.coaxrProves M ts.toList (ss.toList.zip ss'.toList) = some (t₁', t₂') →
      TyK S Γ t₁' κ₀ → TyK S Γ t₂' κ₀' →
      CoTy S Γ m (.axiomRuleCo M ts γs) t₁' κ₀ μ.role κ₀' t₂'

/-- Typing of a list of coercions, with their roles. -/
inductive CosTy (S : Sig) : Ctx → Mode → Tms → Tms → List Tm → List Role → List Tm → Tms → Prop where
  | nil {Γ : Ctx} {m : Mode} : CosTy S Γ m .nil .nil [] [] [] .nil
  | cons {Γ : Ctx} {m : Mode} {γ s κ' κ t : Tm} {R : Role} {γs ss ts : Tms}
      {κs' κs : List Tm} {Rs : List Role} :
      CoTy S Γ m γ s κ' R κ t → CosTy S Γ m γs ss κs' Rs κs ts →
      CosTy S Γ m (.cons γ γs) (.cons s ss) (κ' :: κs') (R :: Rs) (κ :: κs) (.cons t ts)

/-- `Γ ⊢axk [n̄_ρ̄ ↦ γ̄] ↝ (subst₁, subst₂)` (judgment `check_ki`), with the
substitutions as lists of types.  `l` and `r` accumulate the types for the
binders already processed. -/
inductive AxArgs (S : Sig) : Ctx → Mode → List Tm → List Tm → List (Role × Tm) → Tms →
    List Tm → List Tm → Prop where
  | nil {Γ : Ctx} {m : Mode} {l r : List Tm} : AxArgs S Γ m l r [] .nil l r
  | cons {Γ : Ctx} {m : Mode} {l r l' r' : List Tm} {R : Role} {κ γ t₁ t₂ : Tm}
      {bs : List (Role × Tm)} {γs : Tms} :
      CoTy S Γ m γ t₁ (κ.subst (substOfList l)) R (κ.subst (substOfList r)) t₂ →
      AxArgs S Γ m (l ++ [t₁]) (r ++ [t₂]) bs γs l' r' →
      AxArgs S Γ m l r ((R, κ) :: bs) (.cons γ γs) l' r'

end

/-- `Γ ⊢k κ ok` (judgment `lintKind`), repaired to require `κ : *`. -/
def KiOk (S : Sig) (Γ : Ctx) (κ : Tm) : Prop := TyK S Γ κ Tm.star

/-- The parameters of a join point with type `σ` and arity `I` are types,
coercion variables bound by `∀`, or term variables bound by arrows. -/
def JoinParamsOk : Nat → Tm → Prop
  | 0, _ => True
  | n + 1, .forAllTy .ty _ t => JoinParamsOk n t
  | n + 1, .forAllTy .co φ t => (∃ κ₁ κ₂ s₁ s₂, φ = Tm.eqTy κ₁ κ₂ s₁ s₂) ∧ JoinParamsOk n t
  | n + 1, .tyConApp .fn (.cons l₁ (.cons _ (.cons _ (.cons b .nil)))) =>
    (l₁ = Tm.lifted ∨ l₁ = Tm.unlifted) ∧ JoinParamsOk n (b.shift 1)
  | _ + 1, _ => False

/-- `Γ ⊢label p/I_σ ok` (judgment `lintSingleBinding_lintBinder_join`), for a
join point returning `t`: the type `σ` splits into `I` parameters and the
result `t`, which does not mention the parameters (the polymorphism rule of
join points). -/
def LabelOk (S : Sig) (Γ : Ctx) (I : Nat) (σ t : Tm) : Prop :=
  (∃ l, TyK S Γ σ (Tm.typeOf l)) ∧ (∃ Δ, split I σ = some (Δ, t.shift I)) ∧
  (∃ l, TyK S Γ t (Tm.typeOf l)) ∧ JoinParamsOk I σ

/-- The context entries of a recursive group of bindings. -/
def Binds.entries (bs : Binds) : List Entry :=
  bs.types.imap fun i σ => .id (σ.shift i)

/-- The context entries of the labels of a recursive group of join bindings. -/
def JBinds.entries (bs : JBinds) : List Entry :=
  bs.toList.imap fun i (I, σ, _) => .label I (σ.shift i) true

mutual

/-- `Γ; Δ ⊢tm e : t` (judgment `lintCoreExpr`). -/
inductive HasType (S : Sig) : Ctx → Tm → Tm → Prop where
  | var {Γ : Ctx} {i : Nat} {t : Tm} :
      Γ.varEntry i = some (.id t) → HasType S Γ (.var i) t
  | lit {Γ : Ctx} {l : Lit} : HasType S Γ (.lit l) (S.litType l)
  | con {Γ : Ctx} {K : Name} :
      (S.datacon K).isSome → HasType S Γ (.con K) (S.dataConRepType K)
  | cast {Γ : Ctx} {e γ s t κ l : Tm} :
      HasType S Γ.reset e s → CoTy S Γ .rel γ s κ .rep (Tm.typeOf l) t →
      HasType S Γ (.cast e γ) t
  | tick {Γ : Ctx} {e t : Tm} {tk : Tick} :
      HasType S Γ.reset e t → HasType S Γ (.tick e tk) t
  | letTy {Γ : Ctx} {κ s e t : Tm} :
      KiOk S Γ κ → TyK S Γ s κ → HasType S Γ (e.subst1 s) t →
      HasType S Γ (.letNonRec .ty κ (.type s) e) t
  | letId {Γ : Ctx} {s u e t κ r : Tm} :
      HasType S Γ.reset u s → TyK S Γ s κ → (κ = Tm.star ∨ κ = Tm.hash) →
      HasType S (.id s :: Γ) e (t.shift 1) → TyK S Γ t (Tm.typeOf r) →
      HasType S Γ (.letNonRec .id s u e) t
  | letRec {Γ : Ctx} {bs : Binds} {e t r : Tm} :
      BindsTy S Γ (Γ.extend bs.entries) bs.length bs →
      HasType S (Γ.extend bs.entries) e (t.shift bs.length) → TyK S Γ t (Tm.typeOf r) →
      HasType S Γ (.letRec bs e) t
  | joinNonRec {Γ : Ctx} {I : Nat} {σ u e t : Tm} {Δ : List Entry} :
      LabelOk S Γ I σ t → split I σ = some (Δ, t.shift I) →
      HasType S (Γ.extend Δ) u (t.shift I) →
      HasType S (.label I σ true :: Γ) e (t.shift 1) → HasType S Γ (.joinNonRec I σ u e) t
  | joinRec {Γ : Ctx} {bs : JBinds} {e t r : Tm} :
      JBindsTy S Γ bs t bs →
      HasType S (Γ.extend bs.entries) e (t.shift bs.length) → TyK S Γ t (Tm.typeOf r) →
      HasType S Γ (.joinRec bs e) t
  | appTy {Γ : Ctx} {e κ t s : Tm} :
      HasType S Γ.reset e (.forAllTy .ty κ t) → TyK S Γ s κ →
      HasType S Γ (.app e (.type s)) (t.subst1 s)
  | appCo {Γ : Ctx} {e φ t γ t₁ κ₁ κ₂ t₂ : Tm} {R : Role} :
      HasType S Γ.reset e (.forAllTy .co φ t) → φ.coParts? = some (t₁, κ₁, R, κ₂, t₂) →
      CoTy S Γ .rel γ t₁ κ₁ R κ₂ t₂ → HasType S Γ (.app e (.coercion γ)) (t.subst1 γ)
  | app {Γ : Ctx} {e₁ e₂ l₁ l₂ t₁ t₂ : Tm} :
      HasType S Γ.reset e₁ (Tm.arrow l₁ l₂ t₁ t₂) →
      HasType S Γ.reset e₂ t₁ → HasType S Γ (.app e₁ e₂) t₂
  | jump {Γ : Ctx} {l I : Nat} {σ : Tm} {es : Tms} {t : Tm} :
      Γ.varEntry l = some (.label I σ true) → es.length = I → SpineTy S Γ σ es t →
      HasType S Γ (.jump l es) t
  /-- A jump to a term variable is an application. -/
  | jumpVar {Γ : Ctx} {l : Nat} {σ : Tm} {es : Tms} {t : Tm} :
      Γ.varEntry l = some (.id σ) → SpineTy S Γ σ es t → HasType S Γ (.jump l es) t
  | lamId {Γ : Ctx} {t s e l r : Tm} :
      TyK S Γ t (Tm.typeOf l) → (l = Tm.lifted ∨ l = Tm.unlifted) →
      TyK S Γ s (Tm.typeOf r) → HasType S (.id t :: Γ.reset) e (s.shift 1) →
      HasType S Γ (.lam .id t e) (Tm.arrow l r t s)
  | lamTy {Γ : Ctx} {κ e t r : Tm} :
      KiOk S Γ κ → HasType S (.ty κ :: Γ.reset) e t →
      TyK S (.ty κ :: Γ) t (Tm.typeOf (r.shift 1)) → TyK S Γ r Tm.levity →
      HasType S Γ (.lam .ty κ e) (.forAllTy .ty κ t)
  | lamCo {Γ : Ctx} {φ e t r κ₁ κ₂ s₁ s₂ : Tm} :
      φ = Tm.eqTy κ₁ κ₂ s₁ s₂ → TyK S Γ φ Tm.coKind → HasType S (.co φ true :: Γ.reset) e t →
      TyK S (.co φ false :: Γ) t (Tm.typeOf (r.shift 1)) → TyK S Γ r Tm.levity →
      HasType S Γ (.lam .co φ e) (.forAllTy .co φ t)
  | case {Γ : Ctx} {e s t κ r : Tm} {alts : Alts} :
      HasType S Γ.reset e s → TyK S Γ s κ → (κ = Tm.star ∨ κ = Tm.hash) →
      TyK S Γ t (Tm.typeOf r) → AltsTy S (.id s :: Γ) (s.shift 1) alts (t.shift 1) →
      Exhaustive S s alts → HasType S Γ (.case e s t alts) t

/-- Arguments of a jump, against the type of the label (instantiating its
binders as for applications). -/
inductive SpineTy (S : Sig) : Ctx → Tm → Tms → Tm → Prop where
  | nil {Γ : Ctx} {t : Tm} : SpineTy S Γ t .nil t
  | ty {Γ : Ctx} {κ t s r : Tm} {es : Tms} :
      TyK S Γ s κ → SpineTy S Γ (t.subst1 s) es r →
      SpineTy S Γ (.forAllTy .ty κ t) (.cons (.type s) es) r
  | co {Γ : Ctx} {φ t γ r t₁ κ₁ κ₂ t₂ : Tm} {R : Role} {es : Tms} :
      φ.coParts? = some (t₁, κ₁, R, κ₂, t₂) → CoTy S Γ .rel γ t₁ κ₁ R κ₂ t₂ →
      SpineTy S Γ (t.subst1 γ) es r →
      SpineTy S Γ (.forAllTy .co φ t) (.cons (.coercion γ) es) r
  | tm {Γ : Ctx} {l₁ l₂ a b e r : Tm} {es : Tms} :
      HasType S Γ.reset e a → SpineTy S Γ b es r →
      SpineTy S Γ (Tm.arrow l₁ l₂ a b) (.cons e es) r

/-- The bindings of a recursive group: `Γ` is the context outside the group,
`Γ'` the context inside it, and `n` the size of the group (judgments
`lintSingleBinding` for each binding of `Tm_LetRec`). -/
inductive BindsTy (S : Sig) : Ctx → Ctx → Nat → Binds → Prop where
  | nil {Γ Γ' : Ctx} {n : Nat} : BindsTy S Γ Γ' n .nil
  | cons {Γ Γ' : Ctx} {n : Nat} {σ u : Tm} {bs : Binds} {κ : Tm} :
      TyK S Γ σ κ → (κ = Tm.star ∨ κ = Tm.hash) →
      HasType S Γ'.reset u (σ.shift n) → BindsTy S Γ Γ' n bs →
      BindsTy S Γ Γ' n (.cons σ u bs)

/-- The bindings of a recursive join group `G` returning `t` (judgment
`lintSingleBinding_joins` for each binding of `Tm_JoinRec`).  Each right-hand
side is checked under its parameters and then the labels of the group. -/
inductive JBindsTy (S : Sig) : Ctx → JBinds → Tm → JBinds → Prop where
  | nil {Γ : Ctx} {G : JBinds} {t : Tm} : JBindsTy S Γ G t .nil
  | cons {Γ : Ctx} {G : JBinds} {I : Nat} {t σ u : Tm} {bs : JBinds} {Δ : List Entry} :
      LabelOk S Γ I σ t → split I σ = some (Δ, t.shift I) →
      HasType S ((Γ.extend Δ).extend (G.ren (· + I) G.length).entries) u
        (t.shift (I + G.length)) →
      JBindsTy S Γ G t bs → JBindsTy S Γ G t (.cons I σ u bs)

/-- `Γ; Δ; σ ⊢alt alt : t` for each alternative (judgment `lintCoreAlt`).  The
context includes the case binder. -/
inductive AltsTy (S : Sig) : Ctx → Tm → Alts → Tm → Prop where
  | nil {Γ : Ctx} {s t : Tm} : AltsTy S Γ s .nil t
  | dflt {Γ : Ctx} {s e t : Tm} {as : Alts} :
      HasType S Γ e t → AltsTy S Γ s as t → AltsTy S Γ s (.cons (.dflt e) as) t
  | lit {Γ : Ctx} {s e t : Tm} {l : Lit} {as : Alts} :
      s = S.litType l → HasType S Γ e t → AltsTy S Γ s as t →
      AltsTy S Γ s (.cons (.litAlt l e) as) t
  | data {Γ : Ctx} {s e t : Tm} {K : Name} {n : Nat} {d : DataConInfo} {ss : Tms} {as : Alts} :
      S.datacon K = some d → s = .tyConApp (.alg d.tycon) ss → ss.length = d.univs.length →
      ¬ S.isNewTyCon (.alg d.tycon) → n = d.arity →
      HasType S (Γ.extend (d.altEntries ss.toList)) e (t.shift n) → AltsTy S Γ s as t →
      AltsTy S Γ s (.cons (.dataAlt K n e) as) t

end

end DependentCore.FC
