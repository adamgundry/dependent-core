% -*- mode: Latex;-*-

\chapter{Conclusion}
\label{chap:conclusion}

The \inch\ language described in this thesis is an experiment in
re-imagining GHC Haskell.  It shows how insights from work on
dependent type theory can contribute to the development of Haskell's
type system, intermediate language and elaboration process.  It is not
intended as a finished product or a rival system; rather, I have
investigated some of the ways in which Haskell might develop.

Haskell as implemented in GHC is a moving target, with new language
extensions being introduced frequently.  The recent enrichment of the
kind system with polymorphism and datatype promotion paves the way for
the identification of kinds with types, a key aspect of the design of
\inch, and work to implement this is ongoing.
\citet{weirich2012:down-with-kinds} and the \evidence\ language of
Chapter~\ref{chap:evidence} show that this gives a reasonable core
language; the discussion of elaboration in
Chapter~\ref{chap:elaboration} gives some idea of how type inference
will continue to work.

The addition of $\Pi$-types to the language offers the possibility of
significantly simplifying Haskell programming with dependent types.
In particular, it avoids the need for singleton constructions that
result in many incompatible names for essentially the same object.  If
Haskell's type system is to become more dependent, the key requirement
is for the operational semantics of the term and type levels to be
aligned, breaking the strict distinction between functions and type
families.  The shared functions of this thesis offer a possible way
forward.  While not requiring the identification of kinds and types,
$\Pi$-types are much more useful if the identification is made, since
then indexed datatypes can be quantified over.

Another key aspect of Chapter~\ref{chap:elaboration} is the increased
flexibility it offers for which arguments are expected to be inferred
by the machine.  Milner's compromise, particularly the insistence that
type-level expressions be invisible in terms, is no longer tenable in
a world of advanced type-level features.  By providing the machine
with a small amount of help, we can gain significant expressive power.
The case for permitting explicit type application and quantification
grows ever stronger.  $\Pi$-types benefit from case-by-case decisions
on whether they should be explicit or implicit, and extending the same
mechanism to $\forall$-quantifiers seems natural.  In any case,
wherever an argument is supposed to be inferred by the machine, it
should be possible for the user to supply it.

Type inference and unification with nontrivial equational theories has
been a key theme of the first part of this thesis, including the
theory of abelian groups for units of measure in
Chapter~\ref{chap:units} and the theory of $\beta\eta$-conversion in
Chapter~\ref{chap:miller}.  A desirable feature for a system of
type-level numbers is automatically solving the constraints that
arise, and the abelian group structure of the integers provides a
starting point for this, though the presence of local hypotheses
complicates matters and more research is needed.  As I have outlined,
the careful management of variable scope (using dependency-ordered
contexts) can help make it clear how to solve constraints in a most
general fashion.

Elaboration of full-spectrum dependently-typed languages is another
topic in need of further work, as practical implementations are not
always theoretically well-understood.  I hope that the higher-order
unification algorithm in Chapter~\ref{chap:miller} may provide a
useful base for describing elaboration more precisely.
