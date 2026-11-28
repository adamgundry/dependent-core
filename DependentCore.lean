import DependentCore.Evidence.Syntax
import DependentCore.Evidence.Subst
import DependentCore.Evidence.SubstLemmas
import DependentCore.Evidence.Typing
import DependentCore.Evidence.Examples
import DependentCore.Evidence.Thesis
import DependentCore.Evidence.Counterexample
import DependentCore.Evidence.Meta.Basic
import DependentCore.Evidence.Meta.Wf
import DependentCore.Evidence.Meta.Occ
import DependentCore.Evidence.Meta.Scope
import DependentCore.Evidence.Meta.Sig
import DependentCore.Evidence.Meta.Commute
import DependentCore.Evidence.Meta.Substitution
import DependentCore.Evidence.Meta.Weakening
import DependentCore.Evidence.Meta.Unique
import DependentCore.Evidence.Meta.Derived
import DependentCore.Evidence.Meta.Sanity
import DependentCore.Evidence.Meta.Spine
import DependentCore.Evidence.Meta.KPush
import DependentCore.Evidence.Meta.Inversion
import DependentCore.Evidence.Meta.Reducts
import DependentCore.Evidence.Meta.SubjectReduction
import DependentCore.Evidence.Meta.Progress
import DependentCore.Evidence.Meta.Erase
import DependentCore.Evidence.Meta.ParRed
import DependentCore.Evidence.Meta.EraseScope
import DependentCore.Evidence.Meta.Simulation
import DependentCore.Evidence.Meta.Model
import DependentCore.Evidence.Meta.Consistency
import DependentCore.Evidence.Inconsistency

/-!
# A formalisation of the evidence language

The "evidence" language of Chapter 6 of Adam Gundry's PhD thesis
(`thesis/evidence.lhs`, grammar and rules in `thesis/inch.ott`).

* `Evidence.Syntax`, `Evidence.Subst`: syntax (de Bruijn indices), renaming,
  substitution and the meta-level operations used by the rules.
* `Evidence.Thesis`: the typing rules and operational semantics exactly as in
  the thesis; `Evidence.Counterexample` shows that subject reduction fails for
  them.
* `Evidence.Typing`: the repaired rules (the differences are listed there).
* `Evidence.Meta.*`: metatheory of the repaired rules, culminating in
  `Evidence.Meta.SubjectReduction`.  Along the way: context validity, scoping
  (runtime variables do not occur in types), signature weakening, a single
  generalised substitution lemma (`Meta.Substitution`) with weakening, phase
  inclusion and instantiation as corollaries (`Meta.Weakening`), uniqueness of
  types and determinism of reduction (`Meta.Unique`), and the sanity conditions
  (`Meta.Sanity`).  `Evidence.Meta.Progress` proves progress and type safety,
  assuming consistency of closed coercions, and `Evidence.Meta.Consistency`
  proves consistency for signatures without axioms, using a model of
  propositions as joinability of erased types under parallel reduction
  (`Meta.Erase`, `Meta.ParRed`, `Meta.Simulation`, `Meta.Model`).
* `Evidence.Inconsistency`: consistency fails for the rules of the thesis, for
  a valid signature with no axioms (a type-level Curry paradox), which is
  consistent under the repaired rules.
-/
