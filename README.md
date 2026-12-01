# dependent-core

Lean 4 formalisations of two dependently typed core languages:

* the "evidence" language from Chapter 6 of Adam Gundry's PhD thesis, *Type
  Inference, Haskell and Dependent Types* (2013).  It extends System FC (the
  core language of GHC) with Π-types, using a single typing judgment annotated
  by a *phase* (`∀`, `Π`, `prf`, `dyn`) to distinguish types, shared terms,
  coercion proofs and runtime terms;
* GHC's Core language, System FC with kind equalities, roles and join points,
  as specified in `docs/core-spec` of the GHC repository (`CoreSyn.ott`,
  `CoreLint.ott`, `OpSem.ott`).

For each language the formalisation contains:

* the syntax, typing rules and operational semantics exactly as stated in the
  source;
* a machine-checked counterexample showing that subject reduction fails for
  those rules;
* a machine-checked counterexample showing that consistency of coercions fails
  for those rules;
* a repaired version of the rules, with full proofs of subject reduction,
  consistency (for signatures without axioms, and for Core without unsafe
  coercions), progress and type safety.

## Building

The project uses Lean `v4.24.0` (see `lean-toolchain`) and has no
dependencies.

```
lake build
```

The build has no `sorry`s, and the development is constructive: no result
depends on `Classical.choice`.  (For Core, the indexed map `List.imap`
replaces the library's `List.mapIdx`, whose lemmas are proved classically.)  Subject reduction, consistency and type safety
depend only on `propext` and `Quot.sound` (the latter via function
extensionality).

## Layout

### `thesis/`

The sources of the thesis: literate Haskell/LaTeX chapters (`*.lhs`), the
[Ott](https://github.com/ott-lang/ott) definitions of the calculi (`*.ott`),
a build `Makefile`, and a PDF (`thesis-2013-12-03.pdf`).  The evidence
language is described in `evidence.lhs`, and its grammar and rules are in
`inch.ott`.  Also included:

* `thesis/Code/inch-evidence/`: a Haskell type-checker for the evidence
  language;
* `thesis/Code/type-inference/`: Haskell implementations of the unification
  and type inference algorithms from earlier chapters;
* `thesis/Agda/`: partial Agda developments, including a fragment of the
  evidence language (`Evidence.agda`) and a model of phases.

### `DependentCore/Evidence/`

| File | Contents |
|------|----------|
| `Syntax.lean` | Syntax: phases, expressions (including coercion evidence), vectors, telescopes, telescoped coercions, case branches and signatures.  Variables are de Bruijn indices. |
| `Subst.lean` | Renaming and substitution, instantiation of telescopes, the derivable coercions (`⟨τ⟩`, `sym`, `;`, `nth`), telescoped coercion extension, merging of telescopes. |
| `SubstLemmas.lean` | The σ-calculus equations for renaming and substitution. |
| `Thesis.lean` | The typing rules and operational semantics exactly as in the thesis. |
| `Counterexample.lean` | A well-typed type-level `case` expression whose reduct is ill-typed under the thesis rules. |
| `Typing.lean` | The repaired rules: signature and context validity, typing of expressions and coercions, case branches, vectors, telescoped coercions, and the reduction relations.  Its header documents the conventions and every difference from the thesis. |
| `Inconsistency.lean` | A valid, axiom-free signature with a closed coercion between distinct type constructors under the rules of the thesis (a type-level Curry paradox); the same signature is consistent under the repaired rules. |
| `Examples.lean` | Sanity checks: a natural number signature, promotion of `Suc Zero` to a type, typing of `case`/`dcase`, a reduction step. |

### `DependentCore/Evidence/Meta/`

Metatheory of the repaired rules:

| File | Contents |
|------|----------|
| `Basic.lean` | Facts about shifting, telescopes, vectors, application spines, context lookup and phases. |
| `Wf.lean` | Every judgment has a valid context; a valid context implies a valid signature. |
| `Occ.lean`, `Scope.lean` | Free variables; scoping, including the phase distinction (runtime variables do not occur in types or proofs). |
| `Sig.lean` | Signature weakening, conditions on signature entries, uniqueness and closedness of declarations. |
| `Commute.lean` | Substitution commutes with the derived constructions used by the rules. |
| `Substitution.lean` | A single substitution lemma for all judgments, generalised over phases. |
| `Weakening.lean` | Weakening, phase inclusion and instantiation of telescopes. |
| `Unique.lean` | Uniqueness of types and determinism of reduction. |
| `Derived.lean` | Inversion lemmas and typing of the derivable coercions. |
| `Sanity.lean` | Types of well-typed expressions are well-kinded. |
| `Spine.lean`, `Inversion.lean` | Typing of application spines, and further inversion lemmas. |
| `KPush.lean`, `Reducts.lean` | Typing of telescoped coercion extension and of the reducts of `case`, `dcase` and the push rules. |
| `SubjectReduction.lean` | `subject_reduction`, `subject_reduction_kpush` and `subject_reduction_steps`. |
| `Progress.lean` | Canonical forms, `progress` and `type_safety` for runtime expressions, assuming `Consistent S` (closed coercions between value types relate types with the same head) and `Complete S` (every declared function is defined). |
| `Erase.lean` | Erasure of proofs and casts from expressions. |
| `ParRed.lean` | Parallel reduction of erased expressions, its confluence (by complete developments) and joinability. |
| `EraseScope.lean` | Proof variables do not occur in the erasures of types. |
| `Simulation.lean` | Reduction of types is simulated by joinability of their erasures. |
| `Model.lean` | The model: propositions as statements about joinability of erased types, and its properties. |
| `Consistency.lean` | Soundness of the model, `consistent` and `type_safety_of_no_axioms`. |

### `DependentCore/FC/`

GHC Core.  Types, coercions and expressions share one syntax, with de Bruijn
indices for type, coercion and term variables and for join point labels.

| File | Contents |
|------|----------|
| `Syntax.lean` | Syntax: roles, type constructors, types, coercions and expressions, bindings and alternatives, and signatures (the specification's abstract functions, such as `tyConKind` and `coaxrProves`, are fields of a signature). |
| `Subst.lean`, `SubstLemmas.lean` | Renaming and substitution, and the σ-calculus equations. |
| `Defs.lean` | Contexts (with availability flags for labels and coercion variables), the functions on signatures, and the derived forms used by the rules. |
| `Spec.lean` | The typing rules (`CoreLint.ott`) and operational semantics (`OpSem.ott`) as written. |
| `Counterexample.lean` | In every signature, a well-typed `S_Push` redex whose reduct is ill-typed under the rules of the specification. |
| `Inconsistency.lean` | A signature without axioms or unsafe coercions in which the rules of the specification derive a closed coercion `Int ~N Bool`. |
| `Typing.lean` | The repaired typing rules.  Its header documents the conventions and every difference from the specification. |
| `Step.lean` | The repaired operational semantics, with lifting for `S_CasePush`.  Its header documents the differences from the specification. |

### `DependentCore/FC/Meta/`

Metatheory of the repaired rules:

| File | Contents |
|------|----------|
| `Basic.lean`, `Closed.lean` | Facts about shifting, substitution, context lookup and closed terms. |
| `Wf.lean` | Valid signatures (`WfSig`), and closedness of the declared types. |
| `SubstTy.lean`, `SubstPre.lean`, `SubstExp.lean` | A single substitution lemma for kinding, coercion typing and expression typing, over all extensions of the context. |
| `Weakening.lean` | Weakening, and relabelling of expressions typed with no labels available. |
| `Kinds.lean`, `Regularity.lean`, `Sanity.lean` | Kind inversion, context validity, regularity of kinding and coercion typing, and well-kindedness of the types of expressions. |
| `Inversion.lean`, `DataCon.lean`, `Match.lean` | Inversion of applications, typing of data constructor applications, and typing of the reduct of `S_MatchData`. |
| `Unique.lean` | Uniqueness of kinds and coercion types. |
| `Lift.lean`, `CasePush.lean` | Typing of lifting, and of the reduct of `S_CasePush`. |
| `Beta.lean`, `Push.lean`, `Join.lean` | Typing of the reducts of β-reduction, the push rules and join points. |
| `SubjectReduction.lean` | `subject_reduction` and `subject_reduction_steps`. |
| `Progress.lean` | Canonical forms, `progress` and `type_safety` for closed expressions, assuming `Consistent S` (coercions usable at runtime relate types with the same rigid head). |
| `Erase.lean` | Erasure of casts and coercion types, and representational equality of erased types. |
| `Consistency.lean` | Soundness of the erasure model, `consistent` and `type_safety_of_no_axioms`. |

## Differences from the thesis

The main repair concerns telescoped coercions.  In the thesis, an entry for a
type binding is checked at that binding's phase, and a runtime pair is checked
at phase `dyn`.  This lets `Π` and runtime variables occur inside types, and
substituting promoted arguments (checked only at `∀`) then breaks typing.  In
the repaired rules, type entries are checked at `∀` and runtime bindings
carry no terms (`Telco.snocDyn`).

Other changes:

* the reduction relations are indexed by a context;
* reduction is deterministic;
* data constructors share their type constructor's parameters;
* the case congruence coercion records its branches;
* case analysis must be exhaustive: type constructor declarations list their
  constructors, and the `case`/`dcase` rules require a branch for each (without
  this, progress fails);
* coercion assumptions bound under congruence binders are unavailable as
  evidence, `left`/`right` only apply to rigid heads, and `step` on a cast needs
  a relevant coercion (see below).

## Consistency

The thesis proves consistency (closed coercions relate only types with the
same head) for "good" signatures, using a step-indexed compatibility relation
on types.  For the rules of the thesis the theorem is false:
`Inconsistency.lean` gives a counterexample with no axioms.  Mutually recursive
static functions

```
F : * = prf c : (F() ~ G()) . A
G : * = prf c : (F() ~ G()) . B
```

make the proposition `φ = F() ~ G()` equivalent to `φ ⇒ A ~ B`, and the rules
for congruence and instantiation of coercion quantifiers (`quant_prf` and
`inst_prf`) then derive a closed coercion `A ~ B` by Curry's paradox.  With
it, `case (a ▷ γ) of { b → a }` would be a closed, well-typed term that is
stuck, so progress fails as well.

The repaired rules restore consistency by limiting the use of coercion
assumptions under binders, following Weirich et al.'s System D.  Proofs are
checked at one of two phases: `prf` for relevant proofs, whose types must hold,
and a new phase `irr` for irrelevant ones, such as the casts and proof
arguments inside types.  The assumptions bound by `quant_prf` (and the proof
fields merged by case congruence) are bound at `irr`, so they can be used inside
types but not as evidence.  Two further restrictions are needed for the proof:
`left` and `right` only take apart applications with a rigid head (so that the
kinds of the parts are related), and `step` on a cast requires the cast's
coercion to be relevant (pushing a coercion into a data constructor changes its
type arguments).

The proof (`Meta/Consistency.lean`) erases proofs and casts from types,
interprets each proposition as joinability of erased types under a confluent
parallel reduction, and shows that every relevant proof is sound for this
interpretation.  The result holds for valid signatures without axioms (more
generally, whose axioms hold in the model); with progress, it gives type
safety for complete signatures without axioms.  Progress is stated for runtime
expressions (phases `Π` and `dyn`; the thesis states it for `dyn`): types may
contain irrelevant casts, which need not be consistent.

Some conventions are also needed to state the rules precisely, such as making
explicit the kinds in equations.  Full details are in the header of
`DependentCore/Evidence/Typing.lean`.

## GHC Core: differences from the specification

The specification's operational semantics comes with a disclaimer that no
proofs have been attempted.  Subject reduction fails for the rules as written:
`S_Push` projects the argument and result coercions of a cast between function
types with `nth`, but function types are `FunTy`s, which `Co_NthCoTyCon` does
not decompose (`Counterexample.lean`).  Consistency fails too, even without
axioms or unsafe coercions (`Inconsistency.lean`): with
`Any :: ∀ (k : *). k`, a `TyConAppCo` at the phantom role relates `Any Int`
to `Any Bool`, and `KindCo` extracts `Int ~N Bool`.

The main repairs:

* function types are applications of the arrow type constructor
  `(->) l₁ l₂ t₁ t₂`, as in GHC;
* coercion typing has two modes.  Coercions used as evidence are checked as
  *relevant* and coercions inside types as *irrelevant*.  A coercion
  variable bound by `ForAllCo` over a coercion is unavailable as evidence, so
  it can be used only inside types.  This replaces the `almostDevoid` check;
* `TyConAppCo`, `NthCo` and `ForAllCo` projections are not allowed at the
  phantom role, and `LRCo` applies only to rigid spines;
* coercion types have their own kind, and coercions appear in expressions only
  as arguments;
* `case` must be exhaustive;
* join points have their own reduction rules.  Reading `join` as `let` and
  `jump` as application, as the specification suggests, does not preserve
  types: a join point's right-hand side may jump to an enclosing join point.
  Instead, the body of a join point is reduced in place, and a jump to the
  join point instantiates its right-hand side;
* the push rules apply to all function values, including partial applications
  of data constructors.  `S_CasePush` casts existential type arguments by the
  lifting of their kinds, and composes coercion fields with the lifting of
  their types.  Lifting is defined for types built from variables,
  applications, type constructor applications and literals.

Valid signatures (`WfSig`) also require some conditions that the specification
leaves implicit:

* declared types are closed and well-kinded;
* data constructors are listed by their type constructors;
* literals have algebraic types;
* the arguments that a type constructor's kind depends on have the nominal
  role.

Unsafe coercions are allowed only by signatures that say so
(`Sig.unsafeCoerceOk`).  Full details are in the headers of
`DependentCore/FC/Typing.lean` and `DependentCore/FC/Step.lean`.

## GHC Core: consistency

`Meta/Consistency.lean` proves that in a valid signature with no coercion
axioms, axiom rules or unsafe coercions, a relevant coercion in a context with
no available coercion assumptions relates types with the same rigid head.  The
proof interprets a coercion between `t₁ : κ₁` and `t₂ : κ₂` at role `ρ` as
follows:
* the erasures of `κ₁` and `κ₂` are equal (erasure drops casts and replaces
  coercion types by a constant);
* at the nominal role, the erasures of `t₁` and `t₂` are equal;
* at the representational role, they are equal up to phantom arguments of type
  constructors.

It then shows by induction that every relevant coercion satisfies this
interpretation.

Coercion variables bound under `ForAllCo` are unavailable, so the induction
never needs to assume an equation.  Coercion variables occur in types only
inside casts and coercion types, which erasure removes.  Kinds of related
types are related for two reasons: the arguments that a kind depends on are
nominal, and `LRCo` only takes apart rigid spines, whose kinds are determined
by their erasures.  With progress, this gives type safety for closed programs
(`type_safety_of_no_axioms`).
