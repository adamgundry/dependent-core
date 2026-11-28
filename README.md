# dependent-core

A Lean 4 formalisation of the "evidence" language from Chapter 6 of Adam
Gundry's PhD thesis, *Type Inference, Haskell and Dependent Types* (2013).  The
evidence language extends System FC (the core language of GHC) with Π-types,
using a single typing judgment annotated by a *phase* (`∀`, `Π`, `prf`,
`dyn`) to distinguish types, shared terms, coercion proofs and runtime terms.

The formalisation contains:

* the syntax, typing rules and operational semantics exactly as stated in the
  thesis;
* a machine-checked counterexample showing that subject reduction fails for
  those rules;
* a machine-checked counterexample showing that consistency of coercions fails
  for those rules;
* a repaired version of the rules, with full proofs of subject reduction,
  consistency (for signatures without axioms), progress and type safety.

## Building

The project uses Lean `v4.24.0` (see `lean-toolchain`) and has no
dependencies.

```
lake build
```

The build has no `sorry`s, and the development is constructive: no result
depends on `Classical.choice`.  Subject reduction, consistency and type safety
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
