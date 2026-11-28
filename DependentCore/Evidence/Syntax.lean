/-!
# The evidence language: syntax

Formalisation of the syntax of the "evidence" language from Chapter 6 of
Adam Gundry's PhD thesis (`thesis/evidence.lhs`, grammar in `thesis/inch.ott`).

Variables are represented by de Bruijn indices (as in the thesis's own partial
Agda development, `thesis/Agda/Evidence.agda`).  Index `0` refers to the most
recently bound variable.  Contexts and telescopes are snoc-lists, matching the
thesis's notation `Γ, φ a : κ`.

The single syntactic category `Tm` corresponds to the ott nonterminal `thing`
(ρ in the thesis): types, coercions, runtime terms and shared terms are all
subgrammars of it, distinguished by the phase at which they are typed.
-/

namespace DependentCore.Evidence

/-- Names of global symbols (type constructors `D`, data constructors `K`,
functions `F` and axioms `C`). -/
abbrev Name := String

/-- Phases (ott nonterminal `phase`). -/
inductive Phase where
  /-- `∀`: static phase (universal quantification, types) -/
  | all
  /-- `Π`: shared phase (dependent product) -/
  | pi
  /-- `prf`: proof phase (coercion quantification) -/
  | prf
  /-- `dyn`: runtime phase (function space) -/
  | dyn
  /-- `irr`: irrelevant proofs.  Not in the thesis: proofs whose content
  cannot matter for the consistency of coercions, such as those inside types.
  A coercion assumption bound at `irr` is unavailable as evidence: it may only
  be used inside such proofs. -/
  | irr
  deriving DecidableEq, Repr, Inhabited

namespace Phase

/-- Type phases `typhase ::= ∀ | Π`. -/
def IsTy : Phase → Prop
  | all | pi => True
  | prf | dyn | irr => False

/-- Non-type phases `nontyphase ::= prf | dyn` (and `irr`). -/
def IsNonTy : Phase → Prop
  | all | pi => False
  | prf | dyn | irr => True

/-- Proof phases: `prf` (relevant proofs) and `irr` (irrelevant proofs). -/
def IsPrf : Phase → Prop
  | prf | irr => True
  | all | pi | dyn => False

/-- Relativisation `φ ⊘ ψ`, pronounced "`φ` for `ψ`" (written `phase oo altphase`
in ott).  `rel φ ψ` is the phase at which an argument of a `φ`-quantifier is
checked when the application is checked at phase `ψ`.  This is the table in
Subsection "Promoted data constructors" (rows `φ`, columns `ψ`), except that
proof arguments of types are irrelevant (`irr`); the thesis's table is
`DependentCore.Evidence.Thesis.prel`. -/
def rel : Phase → Phase → Phase
  | prf, all => irr
  | prf, irr => irr
  | prf, _   => prf
  | irr, _   => irr
  | all, _   => all
  | pi,  prf => all
  | pi,  all => all
  | pi,  pi  => pi
  | pi,  dyn => pi
  | pi,  irr => all
  | dyn, prf => all
  | dyn, all => all
  | dyn, pi  => pi
  | dyn, dyn => dyn
  | dyn, irr => all

/-- The phase of the coercion in a cast `ρ ▷ γ` checked at phase `ψ`: casts in
types (`∀`) are irrelevant, while casts in runtime and shared expressions are
relevant, since they may block evaluation. -/
def coe : Phase → Phase
  | all => irr
  | _ => prf

end Phase

/-- Rigid constructors other than data/type constructors' names
(ott nonterminal `H`). -/
inductive Head where
  /-- type constructor `D` -/
  | tycon (D : Name)
  /-- data constructor `K` -/
  | con (K : Name)
  /-- the kind of types `*` -/
  | star
  /-- heterogeneous equality `(~)` -/
  | eq
  deriving DecidableEq, Repr, Inhabited

/-- `case` (non-dependent) or `dcase` (dependent) case analysis. -/
inductive CaseKind where
  | case
  | dcase
  deriving DecidableEq, Repr, Inhabited

mutual

/-- Expressions `ρ` (ott nonterminal `thing`), including coercion evidence `q`
(ott nonterminal `evi`).  Binding constructors are annotated with what they
bind. -/
inductive Tm where
  /-- variable (de Bruijn index) -/
  | var (i : Nat)
  /-- application at a phase: `ρ ^φ ρ'` -/
  | app (f : Tm) (p : Phase) (s : Tm)
  /-- quantification `φ a : κ . τ`; binds one variable in `τ` -/
  | quant (p : Phase) (κ : Tm) (τ : Tm)
  /-- rigid constructor `H` -/
  | rigid (h : Head)
  /-- saturated function application `F(δ)` -/
  | fn (F : Name) (args : Vec)
  /-- cast `ρ ▷ γ` -/
  | cast (t : Tm) (γ : Tm)
  /-- abstraction `Λ a :φ κ . ρ`; binds one variable in the body -/
  | lam (p : Phase) (κ : Tm) (body : Tm)
  /-- `case` / `dcase` expression -/
  | case (d : CaseKind) (scrut : Tm) (alts : Alts)
  -- Coercion evidence `q`
  /-- axiom `C` -/
  | ax (C : Name)
  /-- congruence `resp ω Δ τ`; `Δ` binds its variables in `τ` -/
  | resp (ω : Telco) (Δ : Tele) (τ : Tm)
  /-- left injectivity `left γ` -/
  | left (γ : Tm)
  /-- right injectivity `right γ` -/
  | right (γ : Tm)
  /-- congruence of type-phase application `conga^φ γ η` -/
  | congApp (p : Phase) (γ η : Tm)
  /-- congruence of proof application `conga^prf γ (η₁, η₂)` -/
  | congAppPrf (γ η₁ η₂ : Tm)
  /-- congruence of quantification `cong^φ η γ` -/
  | congQuant (p : Phase) (η γ : Tm)
  /-- congruence of case analysis `cong^(d)case γ η̄`.  The branches of the two
  case expressions being related are recorded (they are only implicit in the
  thesis, where they are determined by the types of the `η̄` up to the names of
  the constructors). -/
  | congCase (d : CaseKind) (γ : Tm) (as as' : Alts) (ηs : Vec)
  /-- congruence of type-phase instantiation `γ @ η` -/
  | inst (γ η : Tm)
  /-- congruence of proof instantiation `γ @ (η₁, η₂)` -/
  | instPrf (γ η₁ η₂ : Tm)
  /-- coherence `coh γ η` -/
  | coh (γ η : Tm)
  /-- equality of kinds `kind γ` -/
  | kind (γ : Tm)
  /-- computation step `step τ` -/
  | step (τ : Tm)

/-- Vectors `δ` of expressions (snoc-lists; the last element is substituted
for the most recently bound variable of a telescope). -/
inductive Vec where
  | nil
  | snoc (v : Vec) (t : Tm)

/-- Contexts and telescopes `Γ`, `Δ`.  Each entry `φ a : κ` binds one variable;
`κ` may refer to the variables bound earlier in the telescope. -/
inductive Tele where
  | nil
  | snoc (Δ : Tele) (p : Phase) (κ : Tm)

/-- Telescoped coercions `ω`.  Entries are triples `(τ, υ, γ)` for type-phase
bindings and pairs `(ρ, ρ')` for proof bindings.  In the thesis, runtime
bindings have pairs `(e, e')` of runtime terms; the repaired rules
(`DependentCore.Evidence.Typing`) instead use `snocDyn`, which carries no terms,
since runtime variables cannot occur in types. -/
inductive Telco where
  | nil
  | snocTy (ω : Telco) (τ υ γ : Tm)
  | snocNon (ω : Telco) (t t' : Tm)
  | snocDyn (ω : Telco)

/-- Case branches `K Δ → ρ`; `Δ` binds its variables in `ρ`. -/
inductive Alt where
  | mk (K : Name) (Δ : Tele) (body : Tm)

/-- Lists of case branches. -/
inductive Alts where
  | nil
  | cons (a : Alt) (as : Alts)

end

instance : Inhabited Tm := ⟨.var 0⟩

/-! ## Basic operations on the auxiliary syntactic categories -/

namespace Vec

def length : Vec → Nat
  | nil => 0
  | snoc v _ => v.length + 1

/-- Elements, oldest (leftmost) first. -/
def toList : Vec → List Tm
  | nil => []
  | snoc v t => v.toList ++ [t]

/-- Build a vector from a list given leftmost-first. -/
def ofList (l : List Tm) : Vec := l.foldl snoc nil

end Vec

namespace Tele

def length : Tele → Nat
  | nil => 0
  | snoc Δ _ _ => Δ.length + 1

/-- Telescope concatenation `Γ, Δ`, where `Δ` is relative to `Γ`. -/
def append (Γ : Tele) : Tele → Tele
  | nil => Γ
  | snoc Δ p κ => snoc (Γ.append Δ) p κ

/-- Discharge `Δ ⊳ τ` (`Tel [> tau` in ott): quantify `τ` (which lives under
`Δ`) over the telescope `Δ`. -/
def discharge : Tele → Tm → Tm
  | nil, τ => τ
  | snoc Δ p κ, τ => Δ.discharge (.quant p κ τ)

/-- Relativisation of a telescope `Δ ⊘ ψ` (`Tel oo altphase` in ott). -/
def rel : Tele → Phase → Tele
  | nil, _ => nil
  | snoc Δ p κ, q => snoc (Δ.rel q) (p.rel q) κ

/-- Every binding in the telescope is at phase `p`. -/
def AllAt (p : Phase) : Tele → Prop
  | nil => True
  | snoc Δ p' _ => AllAt p Δ ∧ p' = p

/-- The variables bound by `Δ`, oldest first and paired with their phases, as
seen from a context that extends `Δ` by `k` further bindings.  Used for the
application `ρ {Δ}` of an expression to the variables of a telescope. -/
def vars : Tele → Nat → List (Phase × Tm)
  | nil, _ => []
  | snoc Δ p _, k => Δ.vars (k + 1) ++ [(p, .var k)]

end Tele

namespace Telco

def length : Telco → Nat
  | nil => 0
  | snocTy ω _ _ _ => ω.length + 1
  | snocNon ω _ _ => ω.length + 1
  | snocDyn ω => ω.length + 1

def append (ω : Telco) : Telco → Telco
  | nil => ω
  | snocTy ω' τ υ γ => snocTy (ω.append ω') τ υ γ
  | snocNon ω' t t' => snocNon (ω.append ω') t t'
  | snocDyn ω' => snocDyn (ω.append ω')

/-- `lefts ω` (an over-left-arrow in the thesis).  An entry `snocDyn` contributes
the placeholder `*`: the substitution `[lefts ω/Δ]` needs some term for each
variable of `Δ`, but runtime variables do not occur in the types it is applied
to, so the choice does not matter. -/
def lefts : Telco → Vec
  | nil => .nil
  | snocTy ω τ _ _ => .snoc ω.lefts τ
  | snocNon ω t _ => .snoc ω.lefts t
  | snocDyn ω => .snoc ω.lefts (.rigid .star)

/-- `rights ω` (an over-right-arrow in the thesis), with the same placeholder as
`lefts` for `snocDyn` entries. -/
def rights : Telco → Vec
  | nil => .nil
  | snocTy ω _ υ _ => .snoc ω.rights υ
  | snocNon ω _ t' => .snoc ω.rights t'
  | snocDyn ω => .snoc ω.rights (.rigid .star)

/-- Build a telescoped coercion of type-phase triples, leftmost first. -/
def ofTriples (l : List (Tm × Tm × Tm)) : Telco :=
  l.foldl (fun ω (τ, υ, γ) => snocTy ω τ υ γ) nil

end Telco

namespace Alts

def toList : Alts → List Alt
  | nil => []
  | cons a as => a :: as.toList

def map (f : Alt → Alt) : Alts → Alts
  | nil => nil
  | cons a as => cons (f a) (as.map f)

/-- The first branch for constructor `K`. -/
def find? (K : Name) : Alts → Option (Tele × Tm)
  | nil => none
  | cons (.mk K' Δ b) as => if K' = K then some (Δ, b) else as.find? K

end Alts

/-! ## Derived syntactic forms (figure "Syntactic sugar") -/

namespace Tm

/-- The kind of types `*`. -/
abbrev star : Tm := rigid .star

/-- Application of an expression to a list of phase-annotated arguments,
leftmost first (`ρ δ` in the thesis). -/
def apps (f : Tm) (args : List (Phase × Tm)) : Tm :=
  args.foldl (fun f (p, a) => app f p a) f

/-- Heterogeneous equality `(τ₁ : κ₁) ~ (τ₂ : κ₂)`, i.e. `(~) κ₁ κ₂ τ₁ τ₂`.
The kinds are applied at phase `∀` and the types at phase `dyn` because
`(~) : ∀ a : * . ∀ b : * . a → b → *`. -/
def eqTy (κ₁ κ₂ τ₁ τ₂ : Tm) : Tm :=
  app (app (app (app (rigid .eq) .all κ₁) .all κ₂) .dyn τ₁) .dyn τ₂

/-- Recognise a heterogeneous equality `(τ₁ : κ₁) ~ (τ₂ : κ₂)`. -/
def asEq? : Tm → Option (Tm × Tm × Tm × Tm)
  | app (app (app (app (rigid .eq) .all κ₁) .all κ₂) .dyn τ₁) .dyn τ₂ => some (κ₁, κ₂, τ₁, τ₂)
  | _ => none

/-- The type of `(~)`: `∀ a : * . ∀ b : * . a → b → *`. -/
def eqKind : Tm :=
  quant .all star (quant .all star (quant .dyn (var 1) (quant .dyn (var 1) star)))

end Tm

/-- Propositions `φ` (quantified equations): the syntactic class of types that
coercion variables and axioms may have. -/
inductive IsProp : Tm → Prop where
  | eq (κ₁ κ₂ τ₁ τ₂ : Tm) : IsProp (Tm.eqTy κ₁ κ₂ τ₁ τ₂)
  | quant (p : Phase) (κ φ : Tm) : IsProp φ → IsProp (.quant p κ φ)

/-- Rigid spines `H δ`: a rigid constructor applied to arguments, with no casts
in the spine.  The injectivity coercions `left` and `right` of the repaired
rules apply only to applications whose head is rigid. -/
inductive RigidSpine : Tm → Prop where
  | rigid (h : Head) : RigidSpine (.rigid h)
  | app {f : Tm} (p : Phase) (s : Tm) : RigidSpine f → RigidSpine (.app f p s)

/-- Values `v` (Section "Operational semantics"). -/
inductive IsVal : Tm → Prop where
  /-- a rigid constructor applied to arguments, `H δ` -/
  | con (h : Head) (args : List (Phase × Tm)) : IsVal (Tm.apps (.rigid h) args)
  | quant (p : Phase) (κ τ : Tm) : IsVal (.quant p κ τ)
  | lam (p : Phase) (κ e : Tm) : IsVal (.lam p κ e)

/-! ## Signatures -/

/-- Signature entries.  Rather than recording the type of a data constructor
directly, we record its structure `∀ ā : κ̄, Δ ⊳ D ā` as in rule `sig_datacon`,
since case branches need access to the parameter and field telescopes. -/
inductive SigEnt where
  /-- `∀ D : (∀ ā : κ̄) ⊳ *`, together with the names of its constructors (used
  to check exhaustiveness of case analysis in the repaired rules) -/
  | tycon (D : Name) (params : Tele) (ctors : List Name)
  /-- `φ K : (∀ ā : κ̄, Δ) ⊳ D ā` -/
  | con (p : Phase) (K : Name) (D : Name) (params fields : Tele)
  /-- function declaration `φ F Δ : κ` (κ lives under Δ) -/
  | fn (p : Phase) (F : Name) (args : Tele) (res : Tm)
  /-- function definition `φ F Δ : κ = ρ` (κ and ρ live under Δ) -/
  | fndef (p : Phase) (F : Name) (args : Tele) (res : Tm) (body : Tm)
  /-- axiom `prf C : φ` -/
  | ax (C : Name) (φ : Tm)

/-- The different namespaces of global symbols. -/
inductive NameSort where
  | tycon | con | fn | ax
  deriving DecidableEq

/-- The name declared by an entry (function definitions declare nothing). -/
def SigEnt.decl : SigEnt → Option (NameSort × Name)
  | tycon D _ _ => some (.tycon, D)
  | con _ K _ _ _ => some (.con, K)
  | fn _ F _ _ => some (.fn, F)
  | fndef .. => none
  | ax C _ => some (.ax, C)

/-- Signatures `Σ`.  The head of the list is the most recent entry, so
`Σ, e` is `e :: Σ`. -/
abbrev Sig := List SigEnt

/-- Freshness `n # Σ`. -/
def Sig.Fresh (S : Sig) (s : NameSort) (n : Name) : Prop :=
  ∀ e ∈ S, e.decl ≠ some (s, n)

/-- The type `(∀ ā : κ̄, Δ) ⊳ D ā` of a data constructor. -/
def conType (D : Name) (params fields : Tele) : Tm :=
  (params.append fields).discharge
    (Tm.apps (.rigid (.tycon D)) (params.vars fields.length))

/-- The kind `(∀ ā : κ̄) ⊳ *` of a type constructor. -/
def tyconKind (params : Tele) : Tm := params.discharge .star

end DependentCore.Evidence
