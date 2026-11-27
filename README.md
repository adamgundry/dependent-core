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
* a repaired version of the rules, with a full proof of subject reduction, and
  a proof of progress and type safety assuming consistency of closed coercions;
* a machine-checked counterexample showing that consistency fails, for both
  versions of the rules, and hence that progress fails too.

## Building

The project uses Lean `v4.24.0` (see `lean-toolchain`) and has no
dependencies.

```
lake build
```

The build has no `sorry`s, and the development is constructive: no result
depends on `Classical.choice`.  Subject reduction depends only on `propext` and
`Quot.sound` (the latter via function extensionality).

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
| `Inconsistency.lean` | A valid, axiom-free signature with a closed coercion between distinct type constructors (a type-level Curry paradox), under both the repaired rules and those of the thesis, and a well-typed closed term that is stuck. |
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
| `Progress.lean` | Canonical forms, `progress` and `type_safety`, assuming `Consistent S` (closed coercions between value types relate types with the same head) and `Complete S` (every declared function is defined). |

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
  this, progress fails).

## Consistency

The thesis proves consistency (closed coercions relate only types with the
same head) for "good" signatures, using a step-indexed compatibility relation
on types.  The theorem is false: `Inconsistency.lean` gives a counterexample
with no axioms.  Mutually recursive static functions

```
F : * = prf c : (F() ~ G()) . A
G : * = prf c : (F() ~ G()) . B
```

make the proposition `φ = F() ~ G()` equivalent to `φ ⇒ A ~ B`, and the rules
for congruence and instantiation of coercion quantifiers (`quant_prf` and
`inst_prf`) then derive a closed coercion `A ~ B` by Curry's paradox.  Using
it, `case (a ▷ γ) of { b → a }` is a closed, well-typed term that is stuck,
so progress fails as well.

The progress theorem therefore keeps consistency as an explicit hypothesis.
Restoring consistency needs a change to the language, such as forbidding
recursion at the type level or restricting how coercion assumptions may be
used under binders.

Some conventions are also needed to state the rules precisely, such as making
explicit the kinds in equations.  Full details are in the header of
`DependentCore/Evidence/Typing.lean`.
