/-!
# GHC Core (System FC): syntax

Formalisation of the syntax of System FC as implemented in GHC, following the
specification in `ghc/docs/core-spec` (grammar in `CoreSyn.ott`).

Variables are de Bruijn indices; index `0` refers to the most recently bound
variable.  A single syntactic category `Tm` contains types (`t`, `κ`, `σ`, `φ`),
coercions (`γ`, `η`) and expressions (`e`, `u`): each production of the three
grammars is a separate constructor, and the judgments determine which
category a term belongs to.  Type variables, term variables, coercion variables
and join-point labels share one namespace of indices, so a single substitution
operation replaces each by a type, an expression, a coercion or (for a label) an
expression to jump to.

Binder annotations that are determined by other data are not stored:

* the variables bound by a case alternative `K n̄ → e` are the existential type
  variables and fields of `K`, whose kinds and types are determined by `K` and
  the scrutinee type, so only their number is recorded;
* the parameters `n̄` of a join point `p/I_σ n̄ = u` are determined by the
  label's type `σ` and join arity `I` (`split_I σ`).

Literals and ticks are left abstract (natural numbers), as in the
specification.
-/

/-- `List.mapIdx`, by structural recursion (so that its properties can be
proved without classical reasoning). -/
def List.imap {α β : Type} (f : Nat → α → β) : List α → List β
  | [] => []
  | a :: l => f 0 a :: List.imap (fun i => f (i + 1)) l

namespace DependentCore.FC

/-- Names of global symbols: type constructors `N`, data constructors `K`,
axioms `C` and axiom rules `M`. -/
abbrev Name := String

/-- Literals `lit` (left abstract). -/
abbrev Lit := Nat

/-- Internal notes `tick` (left abstract). -/
abbrev Tick := Nat

/-- Roles `ρ` (`Role` in `CoreSyn.ott`). -/
inductive Role where
  | nom
  | rep
  | ph
  deriving DecidableEq, Repr, Inhabited

/-- The sub-role relation `ρ₁ ≤ ρ₂` (judgment `ltRole`): `N ≤ ρ`, `ρ ≤ P`,
`ρ ≤ ρ`. -/
def Role.le : Role → Role → Prop
  | .nom, _ => True
  | _, .ph => True
  | .rep, .rep => True
  | _, _ => False

instance : LE Role := ⟨Role.le⟩

instance (r₁ r₂ : Role) : Decidable (r₁ ≤ r₂) := by
  cases r₁ <;> cases r₂ <;> simp only [LE.le, Role.le] <;> infer_instance

/-- Left or right projection (`LeftOrRight`). -/
inductive LeftOrRight where
  | left
  | right
  deriving DecidableEq, Repr, Inhabited

/-- Provenance of a universal coercion (`UnivCoProvenance`). -/
inductive Prov where
  /-- from `unsafeCoerce#` -/
  | unsafeCoerce
  /-- from the need for a phantom coercion -/
  | phantom
  /-- from proof irrelevance -/
  | proofIrrel
  deriving DecidableEq, Repr, Inhabited

/-- The sort of a bound variable `z`: a type variable `α`, an `Id` `x` (a term
variable), or a coercion variable `c`.  The specification represents coercion
variables as `Id`s whose type is a coercion type; the repaired rules
distinguish them by their binders, as GHC does (`CoVar`), since whether a type
is a coercion type is not preserved by substitution. -/
inductive VarSort where
  | ty
  | id
  | co
  deriving DecidableEq, Repr, Inhabited

/-- Type constructors `T` (`TyCon`).  The arrow `(->)`, the equality type
constructors `(~#)` and `(~Rep#)` and `TYPE` are built in; all other type
constructors (algebraic data types, newtypes, families, and the remaining
primitive type constructors such as `Int#` and `Levity`) are named and declared
in the signature.  The specification's `*` and `#` are synonyms for
`TYPE 'Lifted` and `TYPE 'Unlifted` (`Tm.star`, `Tm.hash`); its `Constraint`
is identified with `*`, and `OpenKind` is obsolete, so neither is included. -/
inductive TyCon where
  /-- `(->)` -/
  | fn
  /-- `(~#)`, unboxed (nominal) equality -/
  | eq
  /-- `(~Rep#)`, unboxed representational equality -/
  | eqRep
  /-- `TYPE` -/
  | type
  /-- the kind of coercion types (`TYPE (TupleRep '[])` in GHC, which the
  specification does not describe) -/
  | coKind
  /-- `N_κ`: a type constructor declared in the signature -/
  | alg (N : Name)
  /-- `'K`: a promoted data constructor -/
  | promoted (K : Name)
  deriving DecidableEq, Repr, Inhabited

mutual

/-- Types, coercions and expressions.  Binding constructors are annotated with
what they bind. -/
inductive Tm where
  /-- variable `n`: `TyVarTy` in types, `CoVarCo` in coercions, `Var` in
  expressions -/
  | var (i : Nat)
  /-- literal: `LitTy` in types, `Lit` in expressions -/
  | lit (l : Lit)
  -- Types (`Type`)
  /-- `AppTy`: `t₁ t₂` -/
  | appTy (t₁ t₂ : Tm)
  /-- `TyConApp`: `T t̄` -/
  | tyConApp (T : TyCon) (ts : Tms)
  /-- `FunTy`: `t₁ → t₂` -/
  | funTy (t₁ t₂ : Tm)
  /-- `ForAllTy`: `∀ n:κ. t`; binds one variable in `t` -/
  | forAllTy (s : VarSort) (κ t : Tm)
  /-- `CastTy`: `t ▷ γ` -/
  | castTy (t γ : Tm)
  /-- `CoercionTy`: a coercion used as a type -/
  | coTy (γ : Tm)
  -- Coercions (`Coercion`)
  /-- `Refl`: `⟨t⟩` -/
  | refl (t : Tm)
  /-- `GRefl` with `MRefl`: `⟨t⟩_ρ` -/
  | grefl (R : Role) (t : Tm)
  /-- `GRefl` with `MCo γ`: `⟨t⟩_ρ^γ` -/
  | greflCo (R : Role) (t γ : Tm)
  /-- `TyConAppCo`: `T_ρ γ̄` -/
  | tyConAppCo (R : Role) (T : TyCon) (γs : Tms)
  /-- `FunCo`: `γ₁ →_ρ γ₂` -/
  | funCo (R : Role) (γ₁ γ₂ : Tm)
  /-- `AppCo`: `γ₁ γ₂` -/
  | appCo (γ₁ γ₂ : Tm)
  /-- `ForAllCo`: `∀ z:η. γ`; binds one variable in `γ` -/
  | forAllCo (s : VarSort) (η γ : Tm)
  /-- `AxiomInstCo`: `C ind γ̄` -/
  | axiomInstCo (C : Name) (ind : Nat) (γs : Tms)
  /-- `UnivCo`: `prov⟨t₁, t₂⟩_ρ^η` -/
  | univCo (prov : Prov) (R : Role) (t₁ t₂ η : Tm)
  /-- `SymCo`: `sym γ` -/
  | sym (γ : Tm)
  /-- `TransCo`: `γ₁ ; γ₂` -/
  | trans (γ₁ γ₂ : Tm)
  /-- `AxiomRuleCo`: `μ t̄ γ̄` -/
  | axiomRuleCo (M : Name) (ts γs : Tms)
  /-- `NthCo`: `nth^i_ρ γ` (0-indexed) -/
  | nth (R : Role) (i : Nat) (γ : Tm)
  /-- `LRCo`: `left γ` or `right γ` -/
  | lr (d : LeftOrRight) (γ : Tm)
  /-- `InstCo`: `γ @ η` -/
  | inst (γ η : Tm)
  /-- `KindCo`: `kind γ` -/
  | kind (γ : Tm)
  /-- `SubCo`: `sub γ` -/
  | sub (γ : Tm)
  -- Expressions (`Expr`)
  /-- a data constructor `K` (a `Var` in GHC) -/
  | con (K : Name)
  /-- `App`: `e₁ e₂` -/
  | app (e₁ e₂ : Tm)
  /-- `jump l ū`: the label `l` is a variable -/
  | jump (l : Nat) (es : Tms)
  /-- `Lam`: `λn:κ. e`; binds one variable in `e` -/
  | lam (s : VarSort) (κ e : Tm)
  /-- `Let` with `NonRec`: `let n:κ = u in e`; binds one variable in `e` -/
  | letNonRec (s : VarSort) (κ u e : Tm)
  /-- `Let` with `Rec`: `let rec n̄ = ū in e`; binds the group in each `u` and
  in `e` -/
  | letRec (bs : Binds) (e : Tm)
  /-- `Let` with a non-recursive join binding: `join p/I_σ n̄ = u in e`; binds
  `I` parameters in `u` and the label in `e` -/
  | joinNonRec (I : Nat) (σ u e : Tm)
  /-- `Let` with a recursive join binding: `join rec l̄ n̄ = ū in e`; binds the
  labels of the group in each `u` (then its parameters) and in `e` -/
  | joinRec (bs : JBinds) (e : Tm)
  /-- `Case`: `case e as n:σ return t of alts`; binds the case binder in the
  alternatives -/
  | case (e σ t : Tm) (alts : Alts)
  /-- `Cast`: `e ▷ γ` -/
  | cast (e γ : Tm)
  /-- `Tick`: `e{tick}` -/
  | tick (e : Tm) (tk : Tick)
  /-- `Type`: a type used as an expression -/
  | type (t : Tm)
  /-- `Coercion`: a coercion used as an expression -/
  | coercion (γ : Tm)

/-- Lists of terms, leftmost first. -/
inductive Tms where
  | nil
  | cons (t : Tm) (ts : Tms)

/-- Recursive bindings `n̄:σ̄ = ū`.  The types `σ` live outside the group; the
right-hand sides `u` live under the whole group, the first binding being the
outermost. -/
inductive Binds where
  | nil
  | cons (σ u : Tm) (bs : Binds)

/-- Recursive join bindings `p̄/Ī_σ̄ n̄ = ū`.  The types `σ` live outside the
group; each right-hand side lives under the labels of the whole group, then
its `I` parameters. -/
inductive JBinds where
  | nil
  | cons (I : Nat) (σ u : Tm) (bs : JBinds)

/-- Case alternatives `𝕂 n̄ → e` (`Alt`).  All live under the case binder. -/
inductive Alt where
  /-- `_ → e` (`DEFAULT`) -/
  | dflt (e : Tm)
  /-- `lit → e` (`LitAlt`) -/
  | litAlt (l : Lit) (e : Tm)
  /-- `K n̄ → e` (`DataAlt`), binding `n` variables (the existential type
  variables and the fields of `K`) in `e` -/
  | dataAlt (K : Name) (n : Nat) (e : Tm)

/-- Lists of alternatives. -/
inductive Alts where
  | nil
  | cons (a : Alt) (as : Alts)

end

instance : Inhabited Tm := ⟨.var 0⟩

/-! ## Basic operations on the auxiliary syntactic categories -/

namespace Tms

def length : Tms → Nat
  | nil => 0
  | cons _ ts => ts.length + 1

def toList : Tms → List Tm
  | nil => []
  | cons t ts => t :: ts.toList

def ofList : List Tm → Tms
  | [] => nil
  | t :: ts => cons t (ofList ts)

def append : Tms → Tms → Tms
  | nil, ts' => ts'
  | cons t ts, ts' => cons t (ts.append ts')

/-- The `i`th element (0-indexed). -/
def get? : Tms → Nat → Option Tm
  | nil, _ => none
  | cons t _, 0 => some t
  | cons _ ts, i + 1 => ts.get? i

/-- Application of `f` to the arguments, leftmost first: `f ē`. -/
def apps (f : Tm) : Tms → Tm
  | nil => f
  | cons e es => apps (.app f e) es

end Tms

namespace Binds

def length : Binds → Nat
  | nil => 0
  | cons _ _ bs => bs.length + 1

def types : Binds → List Tm
  | nil => []
  | cons σ _ bs => σ :: bs.types

def rhss : Binds → List Tm
  | nil => []
  | cons _ u bs => u :: bs.rhss

end Binds

namespace JBinds

def length : JBinds → Nat
  | nil => 0
  | cons _ _ _ bs => bs.length + 1

def toList : JBinds → List (Nat × Tm × Tm)
  | nil => []
  | cons I σ u bs => (I, σ, u) :: bs.toList

end JBinds

namespace Alts

def toList : Alts → List Alt
  | nil => []
  | cons a as => a :: as.toList

end Alts

/-! ## Derived forms -/

/-- The data type `Levity` and its constructors. -/
def levityName : Name := "Levity"
def liftedName : Name := "Lifted"
def unliftedName : Name := "Unlifted"

namespace Tm

/-- `TYPE s`. -/
def typeOf (s : Tm) : Tm := tyConApp .type (.cons s .nil)

/-- The kind of coercion types. -/
def coKind : Tm := tyConApp .coKind .nil

/-- `'Lifted`. -/
def lifted : Tm := tyConApp (.promoted liftedName) .nil

/-- `'Unlifted`. -/
def unlifted : Tm := tyConApp (.promoted unliftedName) .nil

/-- `Levity`. -/
def levity : Tm := tyConApp (.alg levityName) .nil

/-- `*`, the kind of lifted types: `TYPE 'Lifted`. -/
def star : Tm := typeOf lifted

/-- `#`, the kind of unlifted types: `TYPE 'Unlifted`. -/
def hash : Tm := typeOf unlifted

/-- `t₁ ^κ₁~#^κ₂ t₂`, i.e. `(~#) κ₁ κ₂ t₁ t₂`. -/
def eqTy (κ₁ κ₂ t₁ t₂ : Tm) : Tm :=
  tyConApp .eq (.cons κ₁ (.cons κ₂ (.cons t₁ (.cons t₂ .nil))))

/-- `t₁ ^κ₁~R#^κ₂ t₂`, i.e. `(~Rep#) κ₁ κ₂ t₁ t₂`. -/
def eqRepTy (κ₁ κ₂ t₁ t₂ : Tm) : Tm :=
  tyConApp .eqRep (.cons κ₁ (.cons κ₂ (.cons t₁ (.cons t₂ .nil))))

/-- Nested polymorphism over type variables `∀ n̄:κ̄. t`, outermost first
(each kind lives under the preceding binders). -/
def forAllTys : List Tm → Tm → Tm
  | [], t => t
  | κ :: κs, t => forAllTy .ty κ (forAllTys κs t)

/-- Nested arrows `t̄ → t'` (`FunTy`). -/
def funTys : List Tm → Tm → Tm
  | [], t => t
  | σ :: σs, t => funTy σ (funTys σs t)

/-- The saturated application `(->) l₁ l₂ t₁ t₂` of the arrow type constructor,
where `t₁ : TYPE l₁` and `t₂ : TYPE l₂`.  The specification notes that `FunTy`
could be replaced by such applications without changing the metatheory, and its
rule `S_Push` relies on this reading (it projects the arguments of a coercion
between function types with `nth 2` and `nth 3`).  The repaired rules use this
form for function types. -/
def arrow (l₁ l₂ t₁ t₂ : Tm) : Tm :=
  tyConApp .fn (.cons l₁ (.cons l₂ (.cons t₁ (.cons t₂ .nil))))


/-- The variables `n-1, …, 1, 0` of the `n` most recent binders, outermost
first, shifted by `k`. -/
def boundVars (n k : Nat) : List Tm :=
  (List.range n).reverse.map fun i => var (i + k)

end Tm

/-! ## Signatures

The specification leaves the information carried by type and data constructors
abstract, using functions such as `tyConKind`, `tyConRoles`, `dataConRepType`.
A signature provides this information, together with the abstract functions
and predicates of the specification (`literalType`, `lintTyLit`,
`coaxrProves`, `apart`, `unify`, `compatibleUnBoxedTys`). -/

/-- The flavour of a named type constructor (`isNewTyCon`,
`isOpenTypeFamilyTyCon`, ...). -/
inductive TyConFlavour where
  /-- algebraic data type (also primitive types such as `Int#`) -/
  | data
  | newtype
  | openFamily
  | closedFamily
  | dataFamily
  deriving DecidableEq, Repr, Inhabited

/-- Information about a named type constructor. -/
structure TyConInfo where
  /-- `tyConKind T` (closed) -/
  kind : Tm
  /-- `tyConRoles T` -/
  roles : List Role
  /-- `tyConArity T` -/
  arity : Nat
  /-- `tyConDataCons T` -/
  dataCons : List Name
  flavour : TyConFlavour
  /-- `isUnLiftedTyCon T` -/
  unlifted : Bool

/-- Fields of a data constructor: a term field of type `t : TYPE l`, or a
coercion field `c : φ` (a GADT equality). -/
inductive Field where
  | tm (l t : Tm)
  | co (φ : Tm)

/-- Information about a data constructor `K`, whose type
`dataConRepType K = ∀ ā:κ̄. ∀ b̄:κ̄'. t̄ → T ā` is given by its universally
quantified type variables, existentially quantified type variables and field
types.  Each list is a telescope: an entry lives under the preceding binders
(the existentials under the universals; the fields under both). -/
structure DataConInfo where
  /-- `dataConTyCon K` -/
  tycon : Name
  univs : List Tm
  exs : List Tm
  /-- the fields, whose types live under the universals and existentials -/
  fields : List Field
  /-- the levity of `T ā` (living under the universals) -/
  resLev : Tm

/-- Axiom branches `∀ n̄_ρ̄:κ̄. (t̄ ↝ σ)` (`CoAxBranch`).  The binders form a
telescope; the left-hand sides and right-hand side live under all of them. -/
structure AxBranch where
  binders : List (Role × Tm)
  lhs : List Tm
  rhs : Tm

/-- Axioms `T_ρ b̄` (`CoAxiom`). -/
structure CoAxiom where
  tycon : TyCon
  role : Role
  branches : List AxBranch

/-- Axiom rules `M_(i, ρ̄, ρ')` (`CoAxiomRule`): the number of type arguments,
the roles of the coercion arguments and the role of the result. -/
structure AxRule where
  arity : Nat
  roles : List Role
  role : Role

/-- Signatures. -/
structure Sig where
  tycon : Name → Option TyConInfo
  datacon : Name → Option DataConInfo
  coAxiom : Name → Option CoAxiom
  axRule : Name → Option AxRule
  /-- `literalType lit` -/
  litType : Lit → Tm
  /-- the kind of a type-level literal (`lintTyLit`) -/
  litKind : Lit → Tm
  /-- `coaxrProves μ t̄ ((s, s'))̄` -/
  coaxrProves : Name → List Tm → List (Tm × Tm) → Option (Tm × Tm)
  /-- `apart(t̄, s̄)` -/
  apart : List Tm → List Tm → Prop
  /-- `unify(t̄, s̄)`: a substitution for the variables of the patterns -/
  unify : List Tm → List Tm → Option (Nat → Tm)
  /-- `compatibleUnBoxedTys t₁ t₂` -/
  compatibleUnBoxedTys : Tm → Tm → Prop
  /-- Whether `UnsafeCoerceProv` may be used (the program may contain
  `unsafeCoerce`). -/
  unsafeCoerceOk : Prop


end DependentCore.FC
