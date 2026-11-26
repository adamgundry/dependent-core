% -*- mode: Latex;-*-

%include mylhs2TeX.lhs

\renewcommand{\ottaltcurrentprefix}{milner}

\chapter{A rationalised reconstruction of \hindleymilner\ type inference}
\label{chap:milner}
\setcounter{subsection}{0}

In this chapter I rebuild first-order unification and Hindley-Milner
type inference from the ground up.  A key theme of this thesis is the
proper understanding of scope, achieved by keeping variables
(especially \scare{unification variables} or \scare{metavariables}) in
contexts.  Applying the variables-in-contexts approach to a standard
type inference problem allows me to emphasise this theme, before
moving on to more advanced type systems.  This chapter is based on the
paper ``Type inference in context'' by \citet*{gundry2010}.
Appendix~\longref{apx:milner} contains a Haskell implementation of the
algorithm described here.

The \hindleymilner\ type system\footnote{The work of
  \citet{hindley1969} was in type inference for combinatory logic,
  unlike Milner's type system with let-polymorphism, but
  \scare{\hindleymilner} is the name that has stuck.}
\citep{milner1978} consists of the simply-typed $\lambda$-calculus
plus \scare{let-expressions} for polymorphic definitions.  For
example,
$$[[let x = \ y . y in x x]]$$
is well-typed: $[[x]]$ is given the polymorphic type
$[[all alpha . alpha -> alpha]]$, which is instantiated in two
different ways, first at type $[[(beta -> beta) -> (beta -> beta)]]$
and second at type $[[beta -> beta]]$.  In contrast, $\lambda$-bound
variables are monomorphic, so $[[\ x . x x]]$ is ill-typed.

The syntax of terms and types is
\shortgrammar{t,tau}
where $[[x]]$ and $[[y]]$ range over term variables, and $[[alpha]]$
and $[[beta]]$ range over type variables. For simplicity, the function
arrow $[[->]]$ is the only type constructor.

To handle let-polymorphism, the context assigns each term variable a
\define{type scheme} $[[sch]]$ rather than a monomorphic type.  A type
scheme is a type wrapped in one or more $\forall$-quantified
variables, with the syntax
\shortgrammar{sch}
Morally, one should distinguish between the \scare{universally
  quantified} variables in type schemes, and \scare{existentially
  quantified} variables (known as \scare{metavariables},
\scare{unification variables} or \scare{holes}) for which solutions
are found by unification during type inference.  However, for this
chapter I can conflate the two: variables are always bound in type
schemes, while metavariables are always free in the context.

Milner's typing rules, as presented by \citet{clement1986} adapted
into algorithmic form, appear in
Figure~\ref{fig:milner:milner-typing}.  The context $[[As]]$ is an
unordered set of type scheme bindings, with $[[As_x]]$ denoting
\scare{$[[As]]$ minus any $[[x]]$ binding}: such contexts do not
reflect lexical scope, so shadowing requires deletion and reinsertion.

\AlgorithmW\ is a well-known type inference algorithm for the
\hindleymilner\ system, due to \citet{damas1982}, and based on the
Unification Algorithm of \citet{robinson1965}.  Most presentations of
\AlgorithmW\ have treated the underlying unification algorithm as a
\scare{black box}, but by considering both together I will show that
the generalisation step (used when inferring the type of a
let-expression) becomes straightforward (Section
\ref{sec:milner:type-inference}).

Why revisit \AlgorithmW?  As a first step towards a larger goal:
explaining how to elaborate high-level \remph{dependently typed}
programs into fully explicit calculi, as in
Chapter~\ref{chap:elaboration}.  Just as \W\ specialises polymorphic
type schemes, elaboration involves inferring \remph{implicit
  arguments} by solving constraints, but with fewer algorithmic
guarantees.  Pragmatically, we need to account for stepwise progress
in problem solving from states of partial knowledge.  I seek local
correctness criteria for type inference that guarantee global
correctness.

\begin{figure}
\noimplicitbreaks{\milnerdefnmilnertyping{}}

\begin{center}
$[[sch >>= tau]]$ if $[[tau]]$ is a generic instance of $[[sch]]$
(specialising $[[sch]]$ yields $[[tau]]$)
\end{center}

$$[[gen(As, tau)]] = \begin{cases}
    [[all </ alphai // i IN 1..n /> . tau]]  &
        (FV([[tau]]) \setminus FV(A) = \{ \alpha_1, \ldots, \alpha_n \})  \\
    \tau &
        (FV([[tau]]) \setminus FV(A) = \emptyset)
\end{cases}$$
\caption{Milner's typing rules}
\label{fig:milner:milner-typing}
\end{figure}


\subsection{The occurs check}

Testing whether a variable occurs in a term is used by both Robinson
unification and \AlgorithmW.  In unification, the check is usually
necessary to ensure termination, let alone correctness: the equation
$[[alpha == alpha -> beta]]$ has no finite solution because the
right-hand side depends on the left, so it does not make a good
definition for $[[alpha]]$.\footnote{Of course, this assumes types are
  inductively defined: coinductive systems, which allow infinitary
  types as the solutions of such equations, are outside the scope of
  this thesis.}

In \AlgorithmW, the occurs check is used to discover type dependencies
just in time for generalisation.  When inferring the type of
$[[let x = t' in t]]$, the type of $[[t']]$ must first be inferred,
then \scare{generic} type variables, those occurring in $[[t']]$ but
not the enclosing bindings, must be quantified over.  The idea is
that type variables may be generalised over (and freely substituted)
if they are not recording a necessary coincidence.  For example, a
typing derivation for $[[\ y . let x = y in x]]$ might have
$[[{y : alpha} |- y : alpha]]$ for the definiens.  One is certainly
not free to generalise over $[[alpha]]$, as this would allow any type
to be assigned to $[[x]]$!  On the other hand, a derivation for
$[[let x = \ y . y in x x]]$ could include
$[[empty |- \ y . y : alpha -> alpha]]$, and $[[alpha]]$ must be
generalised over for the whole expression to be well-typed.

In both unification and type inference, the occurs check is used to
detect dependencies between variables.  The traditional approach of
leaving unification variables floating in space, without any
structure, works for the \hindleymilner\ system because there are no
scoping conditions on candidate solutions for variables.  This will
not always be the case, so it is better to expose the structure and
manage dependencies explicitly.

In further contrast to other presentations of unification and
\hindleymilner\ type inference, the algorithm I will describe is based
on contexts carrying variable \remph{definitions} as well as
\remph{declarations}.  This allows the context to record the entire
result of the algorithm.


\section{A framework for contextual problem solving}
\label{sec:milner:framework}

Let me begin by revisiting unification for type expressions with free
variables.  In order to address the problem of solving equations, I
must first explain which types are considered equal, raising the
question of which things a given context admits as types, and which
contexts make sense in the first place.

A context $[[MCx]]$ is a dependency-ordered list of unknown type
metavariables, definitions of metavariables and given term variables:
\shortgrammar{MCx}
It is divided into \scare{localities} by the $[[;]]$ marker, the role
of which will be explained in Subsection~\ref{subsec:milner:msubs}.
I write $[[XI]]$ for a context suffix containing only metavariables.

Contexts introduce named variables and ascribe properties to them, but
the properties should first make sense.  The rules in
Figure~\ref{fig:milner:context} define the judgment $[[MCx |- ctx]]$,
which checks that a context is \index{valid context}\demph{valid},
i.e. that every variable is distinct and each property is well-formed
for the preceding context.  Definitions $[[alpha : * := tau]]$ and
term variable bindings $[[x : sch]]$ make sense only if the type
$[[tau]]$ or scheme $[[sch]]$ is well-scoped, as verified by the
judgment $[[MCx |- sch : *]]$.

For example, the context
$[[alpha : *, beta : *, x : alpha -> beta]]$
is valid, while 
$[[x : alpha, alpha : *]]$
is not, because $[[alpha]]$ is not in scope for $[[x]]$.  This
dependency-ordering means that entries on the right are harder to
depend on, and correspondingly easier to generalise.

Variables must not be duplicated in a context.  In the rules,
$[[alpha # MCx]]$ means $[[alpha]]$ is fresh for (does not occur in)
$[[MCx]]$.  I will usually ignore freshness issues: in practice,
locally nameless representations \citep{mcbride2004:not-a-number} are
sufficient.

Metavariables definitions induce a nontrivial equational theory on
types, as given in Figure~\ref{fig:milner:context}. The definitions in
a context represent a substitution in \scare{triangular form}
\citep{baader2001}, that can be applied on demand to produce a type or
type scheme that contains only unknown metavariables.

Unification is the problem of finding definitions for metavariables in
order to make an equation hold.  Type inference involves solving
unification problems and finding a type that makes a typing judgment
hold.  Solutions to both problems should be \scare{most general} in
that they should make the least commitment necessary to solve the
equation or assign a type.  In the following subsections, I will make
this more precise by introducing a general notion of
\scare{statements} that can be judged in contexts, and defining the
permissible \scare{information increases} that move a context toward
making a statement hold.


\begin{figure}[p]
\ottshortgrammar
$$\begin{array}{lrcll}
\text{Term variables}     &\multicolumn{3}{l}{[[x]], [[y]]} \\
\text{Type metavariables} &\multicolumn{3}{l}{[[alpha]], [[beta]], [[mvar]]} \\
\text{Contexts}           &\milnerMCx          \\
\text{Suffixes}           &\milnerXI           \\
\text{Types}              &\milnertau          \\
\text{Type schemes}       &\milnersch          \\
\text{Terms}              &\milnert            \\
\text{Statements}         &\milnerstmt         \\
\end{array}$$
\caption{Syntax}
\label{fig:milner:syntax}
\end{figure}

\begin{figure}[p]
\forcebreaks{\milnerdefnctx{}}

\milnerdefntype{}

\noimplicitbreaks{\milnerdefneq{}}
\caption{Rules for context validity, well-formed schemes and type equality}
\label{fig:milner:context}
\end{figure}


\FloatBarrier
\subsection{Modelling statements-in-context}

Having introduced contexts, now I will give a general picture of
\scare{statements-in-context}, allowing unification and type inference
to be viewed in a uniform setting.  A \define{statement} is an
assertion that can be judged in a context, with grammar
\longgrammar{stmt}
The rules for valid contexts, well-formed type schemes and type
equality are given in Figure~\ref{fig:milner:context}.  The rules for well-typed
terms and generic instantiation of type schemes will be given in
Section~\ref{sec:milner:type-inference}
(Figures~\ref{fig:milner:typing} and \ref{fig:milner:geninst}).  The
conjunction statement has a single introduction rule
and admissible elimination rules:
\displayrule{\milnerdruleandXXintro{} \qquad\qquad
\milnerdruleandXXelimXXleft{} \qquad
\milnerdruleandXXelimXXright{}}

Each statement $[[stmt]]$ has a corresponding \define{sanity
  condition}, $[[San stmt]]$, whose truth is necessary for $[[stmt]]$
to make sense.  For example, the sanity condition for a typing
statement is that the type is well-formed.  Sanity conditions cannot
be presupposed when writing the rules; rather, care must be taken to
ensure them.  The sanity conditions are given by the following lemma.

\begin{lemma}[Sanity conditions]
\label{lem:milner:sanity}
If $[[MCx |- stmt]]$ then $[[MCx |- San stmt]]$, where
\milnerfundefnsanity{}
\end{lemma}

\begin{proof}
By structural induction on derivations.  The sanity condition for the
$[[ctx]]$ statement is uninformative, as it merely says that
$[[MCx |- ctx]]$ implies itself.
\end{proof}

Sanity conditions capture the requirements for a statement to be
\scare{meaningful}, before one can ask whether it is \scare{true}
\citep{martin-loef1996:meanings}.


\subsection{An information order for contexts}
\label{subsec:milner:msubs}

\begin{figure}
\noimplicitbreaks{
\milnerdefnmsubs{}
\milnerdefnmsubsequiv{}
}
\caption{Metasubstitutions}
\label{fig:milner:msubs}
\end{figure}

In order to describe algorithms that make incremental progress by
modifying the context (substituting for variables or turning unknowns
into definitions), I must specify what constitutes progress.  This
amounts to giving an \scare{information order} on contexts, so that
increasing in the order makes a context \scare{more informative},
i.e. more statements hold.

Let $[[MCx0]]$ and $[[MCx1]]$ be valid contexts.  An
\define{information increase} or \define{metasubstitution} \demph{from
  $[[MCx0]]$ to $[[MCx1]]$} is a finite map $[[theta]]$ from
metavariables in $[[MCx0]]$ to well-formed types in $[[MCx1]]$, that
respects the structure and dependency order of $[[MCx0]]$.
Figure~\ref{fig:milner:msubs} gives rules for the judgment
$[[theta : MCx0 [= MCx1]]$ that explains when $[[theta]]$ is a
metasubstitution.  This can be understood by looking at the form of
$[[MCx0]]$ in each rule.  If it is empty, then $[[MCx1]]$ may contain
metavariable declarations $[[XI]]$ but no fixed structure.  If the
last entry in $[[MCx0]]$ is a metavariable, then $[[theta]]$ must give
a well-formed type in $[[MCx1]]$ to substitute for the metavariable,
which should agree with the existing definition (if any).  If the last
entry is a term variable or $[[;]]$ marker, then $[[MCx1]]$ must have
the same structure.  Recall that a context suffix $[[XI]]$ contains
only metavariable declarations, not term variables or $[[;]]$ markers,
so it may always be added without changing the underlying structure.

Metasubstitutions act on types and statements in the obvious
way, extending the action on variables
$$[[theta alpha]] \;\mapsto\; [[tau]]
  \qquad \text{if} \qquad [[tau/alpha]] \in [[theta]]$$
homomorphically on syntax.  The identity metasubstitution
$[[id : MCx [= MCx']]$ where $[[MCx']]$ includes all the variables of
$[[MCx]]$, usually just written $[[MCx [= MCx']]$, replaces each
variable with itself.  A finite list of type-metavariable pairs, such
as $[[ [tau / alpha] ]]$, represents a metasubstitution that is the
identity except where specified.

Equivalence of metasubstitutions, written
$[[theta == theta' : MCx0 [= MCx1]]$ or simply $[[theta == theta']]$
when the contexts are obvious, means that the corresponding types are
equal, as shown in Figure~\ref{fig:milner:msubs}.


\subsubsection{Stable statements}

Intuitively, substituting a type $[[tau]]$ for a metavariable
$[[alpha]]$ should not be able to falsify any existing equations.
More generally, making contexts more informative should preserve
derivability of judgments.  What is it about the design of the
deduction system that ensures this?

A statement $[[stmt]]$ is \define{stable} if it is preserved by
metasubstitution, i.e., if
$$[[MCx0 |- stmt]]  \quad  \mathrm{and}  \quad  [[theta : MCx0 [= MCx1]]
    \quad \Rightarrow \quad  [[MCx1 |- theta stmt]].$$
That is, a simultaneous substitution on syntax extends to apply to
derivations of stable statements: information increase is really the
extension of simultaneous substitution from variables-and-terms to
declarations-and-derivations.

%% The definition of metasubstitution
%% ensures that this holds whenever $[[MCx0 :>: FAKE stmt]]$.

As context entries ascribe properties to variables, so statements
ascribe properties to expressions.  Each entry corresponds directly to
a statement: $[[alpha : *]]$ and $[[x : sch]]$ are both entries and
statements, while $[[alpha : * := tau]]$ corresponds to
$[[alpha == tau : *]]$.  A context entry causes the corresponding
judgment to hold, that is, the rule
\displayrule{\labelled{\milnerdrulelookup{}}}
is admissible.  Compare this to the variable rule of a type theory: as
variables embed in terms, so contextual properties of variables embed
in judgments.

There is a systematic technique to ensure the stability of statements
by construction of the deduction system: the only rules using
information from the context should correspond to \Lookup, asserting
that an entry in the context holds as a statement.  It is then enough
to check that recursive hypotheses occur in strictly positive
positions, so they are stable by induction.


\begin{lemma}[Stability]
\label{lem:milner:stability}
If $[[MCx0 |- stmt]]$ then $[[stmt]]$ is stable.
\end{lemma}

\begin{proof}
By structural induction on derivations.
\end{proof}


Stability means that information increases are closed under
composition, where $[[theta2 . theta1]]$ is defined by applying
$[[theta2]]$ to every type in $[[theta1]]$.

\begin{lemma}[Category of contexts]
\label{lem:milner:category}
Contexts form a category with information increases as morphisms.  
In particular,
$$[[theta1 : MCx0 [= MCx1]]  ~~\text{and}~~  [[theta2 : MCx1 [= MCx2]]
  \quad \Rightarrow \quad  [[theta2 . theta1 : MCx0 [= MCx2]].$$
\end{lemma}

\begin{proof}
It is straightforward to verify that composition is associative and
has identity $[[id]]$.  To show closure under composition, proceed by
induction on $[[MCx0]]$.

If $[[MCx0]]$ is empty, then $[[theta1]]$ is trivial, so
$[[theta2 . theta1]]$ is trivial.  Moreover $[[MCx1]]$ consists
only of metavariable declarations, so the same applies to $[[MCx2]]$.

If $[[MCx0 = MCx0', alpha : *]]$ then
$[[theta1 = theta1', tau/alpha]]$ where
$[[theta1' : MCx0' [= MCx1]]$ and $[[MCx1 |- tau : *]]$.  Now
induction gives $[[theta2 . theta1' : MCx0' [= MCx2]]$ and
$[[MCx2 |- theta2 tau : *]]$ by stability, so
$[[theta2 . theta1 : MCx0 [= MCx2]]$ since
$[[theta2 . (theta1, tau/alpha) = (theta2 . theta1), (theta2 tau)/alpha]]$.
The case where $[[MCx0]]$ ends with a defined metavariable is similar,
using stability of the equality statement.

If $[[MCx0 = MCx0', x : sch]]$ then
$[[MCx1 = MCx1', x : theta1 sch, XI1]]$
and $[[theta1 : MCx0' [= MCx1']]$.  Similarly
$[[MCx2 = MCx2', x : (theta2 . theta1) sch, XI2]]$ and
$[[theta2 : MCx1' [= MCx2']]$.  Now induction gives
$[[theta2 . theta1 : MCx0' [= MCx2']]$.
\end{proof}



\subsubsection{Preserving structure in the context: the $[[;]]$ separator}

The unification and type inference algorithms given later will exploit
the declaration order in the context, moving declarations left as
little as possible.  Thus the rightmost entries will be the
\scare{most local}.  Moving a declaration left (making it \scare{more
  global}) reduces the choice of solutions, but increases the
visibility of the variable, widening its scope.  The ordering
constraints will be particularly useful for implementing type
inference for the let-expressions, in order to generalise over
\scare{local} type variables but not \scare{global} variables.

A \define{locality} is a section of a context $[[MCx]]$ that contains
only metavariables, so term variables and the marker $[[;]]$ separate
localities.  The definition of metasubstitution
$[[theta : MCx0 [= MCx1]]$ makes the
localities of $[[MCx0]]$ and $[[MCx1]]$ correspond, so that
declarations in any prefix of $[[MCx0]]$ can be interpreted over the
corresponding prefix of $[[MCx1]]$.  Thus if
$[[theta : MCx0 ; MCx0' [= MCx]]$ then $[[MCx = MCx1 ; MCx1']]$ where
$[[theta|MCx0 : MCx0 [= MCx1]]$.  (Here $[[theta|MCx0]]$ is the
metasubstitution $[[theta]]$ restricted to the metavariables in
$[[MCx0]]$.)

As a consequence, moving a metavariable \scare{left of a $[[;]]$
  separator}, into a new locality, is an irrevocable commitment.  For
example, $[[MCx ; alpha : *, MCx' [= MCx, alpha : *; MCx']]$
holds but the converse direction does not.

The $[[;]]$ separators do not affect the statements that are provable
in a context, however: $[[MCx ; MCx' |- stmt]]$ if and only if
$[[MCx, MCx' |- stmt]]$.

Just as with $[[;]]$ separators, given variables in the context are
preserved by metasubstitution, and their type schemes must be updated
appropriately.  It would be possible for the definition of
$[[theta : MCx0 [= MCx1]]$ to require $[[MCx1]]$ to assign a term
variable $x$ all the types that $[[MCx0]]$ assigns it, but allow $x$
to become more polymorphic and acquire new types.  For example, the
identity \scare{information increase}
$$[[MCx, x : tau -> tau [= MCx, x : all alpha . alpha -> alpha]]$$
could be permitted.  This notion certainly retains stability: every
variable lookup can be simulated in the more general context.
However, it allows term variables to be assigned arbitrarily
generalised type schemes, which are incompatible with the known and
intended value of those variables. As \citet{wells2002} points out,
\hindleymilner\ type inference is not in this respect
compositional. He carefully distinguishes principal \emph{typings},
given the right to demand more polymorphism, from Milner's principal
\emph{type schemes} and analyses how the language of types must be
extended to express principal typings.



\subsection{Constraints: problems at ground mode}
\label{subsec:milner:constraints}

I have described the information-increasing steps that a
problem-solving algorithm can take, but how are problems themselves
represented?  Given any statement $[[stmt]]$ for which the
corresponding sanity conditions of Lemma~\ref{lem:milner:sanity} hold,
it is reasonable to ask for the least information increase needed to
make $[[stmt]]$ hold.

Formally, a \demph{constraint problem}\index{problem!constraint} is a
pair of a context $[[MCx0]]$ and a statement $[[stmt]]$, where
$[[MCx0 |- San stmt]]$.  A \define{solution} to such a problem is then
a context $[[MCx1]]$ and an information increase
$[[theta : MCx0 [= MCx1]]$ such that $[[MCx1 |- theta stmt]]$.
Such a solution is \define{minimal} if, for any other solution
$[[theta' : MCx0 [= MCx']]$, there exists a metasubstitution
$[[msubs : MCx' [= MCx1]]$ such that $[[theta' == msubs . theta]]$
(say $[[theta']]$ \define{factors through} $[[theta]]$ with
\define{cofactor} $[[msubs]]$).

In this setting, a \define{unification problem} is a constraint problem
where $[[stmt]]$ is an equation, that is, a pair of a context
$[[MCx0]]$ and an equation $[[tau == upsilon]]$, where
$[[MCx0 |- tau : *]]$ and $[[MCx0 |- upsilon : *]]$.  A
solution to the problem (a \define{unifier}) is given by a
context $[[MCx1]]$ and a metasubstitution $[[theta : MCx0 [= MCx1]]$
such that $[[MCx1 |- theta tau == theta upsilon : *]]$.  A minimal
solution is a most general unifier.

Information increase allows variables to become more informative
either by definition or by substitution.  The algorithms presented
here exploit only the former, always choosing solutions of the form
$[[MCx0 [= MCx1]]$.  However, I will show the solutions are minimal
with respect to arbitrary information increases: making progress by
definition alone is enough to capture all possible solutions.

Stability permits \emph{sound} sequential problem solving:
if $[[theta0 : MCx0 [= MCx1]]$ solves $[[stmt]]$ and
$[[theta1 : MCx1 [= MCx2]]$ solves $[[theta0 stmt']]$
then $[[theta1 . theta0 : MCx0 [= MCx2]]$ solves $[[stmt & stmt']]$.
Perhaps more surprisingly, composite problems acquire \emph{minimal}
solutions similarly.  This allows a \scare{greedy} minimal commitment
strategy for problem solving.\footnote{The \scare{optimistic
    optimisation} of \citet{mcbride1999}.}

\begin{lemma}[The Optimist's lemma]
\label{lem:milner:optimist}
If $[[theta0 : MCx0 [= MCx1]]$ is a minimal solution of $[[stmt]]$ 
and  $[[theta1 : MCx1 [= MCx2]]$ is a minimal solution of $[[theta0 stmt']]$
then $[[theta1 . theta0 : MCx0 [= MCx2]]$ is a minimal solution of
$[[stmt & stmt']]$.
\end{lemma}

\begin{proof}
Any solution $[[msubs : MCx0 [= MCx]]$ to $[[(MCx0, stmt & stmt')]]$
must solve $[[(MCx0, stmt)]]$, and hence factor through
$[[theta0 : MCx0 [= MCx1]]$.  But its cofactor solves
$[[(MCx1, theta0 stmt')]]$, and hence factors through
$[[theta1 : MCx1 [= MCx2]]$.
\end{proof}

I will use this lemma to prove that the unification algorithm delivers
most general unifiers.  It also expresses the underlying reason why
type inference gives principal solutions, although a more general
result is needed there, because statements have outputs and the second
statement may depend on the first.

This sequential approach to problem solving is not the only
decomposition justified by stability.  The account of unification by
\citet{mcadam1998} amounts to a concurrent, transactional
decomposition of problems.  One context is extended by multiple
substitutions, which are then unified to produce a single
substitution.

Another reassuring property of problem solving is that minimal
solutions are well-defined up to isomorphism. 
A metasubstitution $[[theta : MCx [= MCx']]$ is an
\define{isomorphism} if there exists $[[theta -1 : MCx' [= MCx]]$ such
that $[[theta -1 . theta == id]]$ and
$[[theta . theta -1 == id]]$.  The following lemma
allows the contexts $[[MCx0]]$ and $[[MCx1]]$ to be replaced with
the isomorphic $[[MCx]]$ and $[[MCx']]$, while retaining
minimality.

\begin{lemma}[Isomorphism lemma]
\label{lem:milner:isomorphism}
Suppose $[[MCx]]$, $[[MCx']]$, $[[MCx0]]$ and $[[MCx1]]$ are contexts,
$[[stmt]]$ is a well-formed statement in $[[MCx0]]$ and
$[[msubs : MCx [= MCx0]]$ and $[[msubs' : MCx1 [= MCx']]$ are
isomorphisms.  If $[[theta : MCx0 [= MCx1]]$ is a minimal solution
of $[[stmt]]$ then
$[[msubs' . theta . msubs : MCx [= MCx']]$ is a
minimal solution of $[[msubs-1 stmt]]$.
\end{lemma}

\begin{proof}
Composition gives that $[[msubs' . theta . msubs : MCx [= MCx']]$ is a
metasubstitution, and since $[[MCx1 |- theta stmt]]$ we have
$[[MCx' |- msubs' (theta stmt)]]$ by stability
(Lemma~\ref{lem:milner:stability}), so
$[[MCx' |- (msubs' . theta . msubs) (msubs-1 stmt)]]$.
Hence $[[msubs' . theta . msubs]]$ is a solution of $[[msubs-1 stmt]]$.

To see that it is minimal, suppose $[[theta'' : MCx [= MCx'']]$ is
such that $[[MCx'' |- theta'' (msubs-1 stmt)]]$.  Now 
$[[theta'' . msubs-1]]$ is a solution of $[[stmt]]$, so by minimality
of $[[theta]]$ there must be some $[[msubs'']]$ such that
$[[msubs'' : MCx1 [= MCx'']]$ and
$[[msubs'' . theta == theta'' . msubs-1]]$.
Hence $[[(msubs'' . msubs'-1) . (msubs' . theta . msubs) == theta'']]$
so the required cofactor is $[[msubs'' . msubs'-1 : MCx' [= MCx'']]$.
\end{proof}




\section{Unification for the syntactic equational theory}
\label{sec:milner:unification}

Having set the scene, I will now present the unification algorithm
itself.  The algorithm starts by structurally decomposing a constraint
into multiple constraints on variables, which can be solved
sequentially (by the Optimist's lemma).  Each remaining constraint is
either an equation between two variables (a flex-flex constraint) or
between a metavariable and another type (a flex-rigid constraint).
Either way, it is solved by moving through the context from right to
left (most local to most global), updating the constraint or context
appropriately.

For example, consider the context
$[[alpha : *, beta : *, alpha' : * := beta, mvar : *]]$
and problem $[[alpha -> beta == alpha' -> (mvar -> mvar)]]$.  This
equation decomposes into two constraints on variables,
$[[alpha == alpha']]$ and $[[beta == mvar -> mvar]]$.  The first is
solved thus:
\[\begin{array}{clllllll}
 &
  \hole{\alpha},& \hole{\beta},& \alpha' \defn \beta,& \hole{\gamma},&
     [\alpha\equiv\alpha'] \\
 &
  \hole{\alpha},& \hole{\beta},& \alpha' \defn \beta,&
     [\alpha\equiv\alpha'],& \hole{\gamma} \\
 &
  \hole{\alpha},& \hole{\beta},&
     [\alpha\equiv\beta],& \alpha' \defn \beta,& \hole{\gamma}
\smallskip \\
\transto~
  &\hole{\alpha},
    & \beta \defn \alpha,
    & \alpha' \defn \beta,
    & \hole{\gamma}
\end{array}\]

To solve $[[alpha == alpha']]$, the algorithm ignores $[[mvar]]$ since
it does not occur in the constraint, moves past $[[alpha']]$ by
updating the constraint to $[[alpha == beta]]$, then defines
$[[beta]]$.

Solving the flex-rigid constraint $[[beta == mvar -> mvar]]$ requires
$[[mvar]]$ to be moved back through the context, since it occurs in
the constraint but cannot be instantiated:
\[\begin{array}{clllllll}
 &
  \hole{\alpha},& \beta\defn\alpha,& \alpha' \defn \beta,& \hole{\gamma},&
     [\beta\equiv\gamma\arrow\gamma] \\
 &
  \hole{\alpha},& \beta\defn\alpha,& \alpha' \defn \beta,&
      \multicolumn{2}{l}{[\hole{\gamma} \mid \beta\equiv\gamma\arrow\gamma]} \\
 &
  \hole{\alpha},& \beta\defn\alpha,&
     [\hole{\gamma} \mid \beta\equiv\gamma\arrow\gamma], &
     \alpha' \defn \beta \\
 &
  \hole{\alpha},&
     [\hole{\gamma} \mid \alpha\equiv\gamma\arrow\gamma], &
     \beta\defn\alpha,& \alpha' \defn \beta
\smallskip \\
\transto~
  &\hole{\gamma},
  &\alpha \defn \gamma \arrow \gamma,&
 \beta \defn \alpha,& \alpha' \defn \beta  
\end{array}\]

Here the algorithm ignores $[[alpha']]$, moves past the definition of
$[[beta]]$ by updating the constraint to $[[alpha == mvar -> mvar]]$,
then defines $[[alpha]]$ after pasting in $[[mvar]]$.  In general,
when solving an \scare{flex-rigid} equation between a metavariable and
a type, the algorithm must accumulate the type's dependencies as it
finds them, performing the occurs check to ensure a solution exists.
This is how variables move outward through localities, acquiring a
more global relevance.

The unification algorithm is formally defined by the rules
in Figure~\ref{fig:milner:unify-rules}.  Each inference rule can be
read clockwise from the bottom-left: the inputs to the rule determine
the inputs to the first premise, then the outputs from the first
premise determine the inputs to the second premise, and so on, until
the outputs from all the premises determine the outputs of the
conclusion.

The \demph{unify} judgment $[[MCx0 ->> MCx1 |- tau == upsilon]]$ means
that given inputs $[[MCx0]]$, $[[tau]]$ and $[[upsilon]]$, unification
succeeds with solution $[[MCx0 [= MCx1]]$.  The inputs must satisfy
the sanity conditions $[[MCx0 |- tau : *]]$ and
$[[MCx0 |- upsilon : *]]$.  Symmetric variants of the
\UnifyInst\ and \UnifyDefine\ rules have been omitted.

The \demph{instantiate} judgment
$[[MCx0 | XI ->> MCx1 |- alpha == tau]]$
means that given inputs $[[MCx0]]$, $[[XI]]$, $[[alpha]]$ and
$[[tau]]$, instantiating $[[alpha]]$ with $[[tau]]$ succeeds, yielding
solution $[[MCx0 [= MCx1]]$. The idea is that the bar $(\mid)$
represents progress in examining context elements in order, and
$[[XI]]$ contains exactly those declarations on which $[[tau]]$
depends.  Formally, the inputs must satisfy the following conditions,
where the set $[[FMV(tau)]]$ records those metavariables occurring
free in type $[[tau]]$.

\begin{definition}
\label{def:milner:input-instantiate}
The quadruple $([[MCx0]], [[XI]], [[alpha]], [[tau]])$
\demph{satisfies the input conditions}\index{input conditions} if
\begin{itemize}
\item $[[MCx0 |- alpha : *]]$ where $[[alpha]]$ is a metavariable,
\item $[[MCx0, XI |- tau : *]]$ where $[[tau]]$ is not a metavariable, and
\item $[[XI]]$ contains only metavariable declarations
      $[[beta : *]]$ with $[[beta :<: FMV(tau)]]$.
\end{itemize}
\end{definition}

The main point of these conditions is to ensure that $[[XI]]$ contains
only genuine dependencies of $[[tau]]$, so moving $[[XI]]$ back in the
context will not sacrifice generality.

Observe that no rule applies to deduce
$$[[MCx0, alpha : * | XI ->> MCx1 |- alpha == tau]]
    \text{~with~} [[alpha :<: FMV(tau)]],$$
where the algorithm fails.  This is an occurs check failure:
$[[alpha]]$ and $[[tau]]$ cannot unify if $[[alpha]]$ occurs in
$[[tau]]$, and $[[tau]]$ is not a variable.  Given the single type
constructor symbol (the function arrow $[[->]]$), there are no
failures due to rigid-rigid mismatch, but adding these will not
significantly complicate matters.

The unification algorithm is implemented in
Appendix~\longref{sec:milner:apx:unify}.

\begin{figure}[p]
\labelled{\noimplicitbreaks{
\milnerdefnunify{}
\milnerdefninst{}
}}

\caption{Algorithmic rules for unification}
\label{fig:milner:unify-rules}
\end{figure}


\FloatBarrier
\subsection{Correctness of syntactic unification}

The contextual problem-solving discipline I have introduced allows
soundness to be linked with generality, showing that unification
produces minimal solutions.

\begin{restatable}[Soundness and generality of unification]{lemma}{lemMilnerUnifySound} ~\\[-2em]
\label{lem:milner:unify-sound}
\begin{enumerate}[(a)]
\item If $[[MCx0 ->> MCx1 |- tau == upsilon]]$ then
  $[[MCx0 [= MCx1]]$ is a minimal solution of $[[tau == upsilon]]$.
\item If $[[MCx0 | XI ->> MCx1 |- alpha == tau]]$ then
  $[[MCx0, XI [= MCx1]]$ is a minimal solution of $[[alpha == tau]]$.
\end{enumerate}
\end{restatable}

\begin{proof}
By induction on the structure of derivations.  The key idea is that
the type variables of $[[MCx0]]$ and $[[MCx1]]$ are the same, and
whenever $[[theta : MCx0 [= MCx']]$ is a solution, the definitions
made in $[[MCx1]]$ must hold as equations in $[[MCx']]$ for the
problem to be solved, so $[[theta]]$ can be rearranged to produce the
necessary cofactor $[[msubs : MCx1 [= MCx']]$.  For details, see
Appendix~\longref{apx:milner:unify-sound}.
\end{proof}

A lemma about the occurs check is needed for
completeness of unification.

\begin{lemma}[Occurs check]
\label{lem:milner:occurs-check}
Let $[[alpha]]$ be a metavariable and $[[tau]]$ a non-metavariable
type in $[[MCx]]$ such that $[[alpha :<: FMV(tau)]]$. There is no
context $[[MCx']]$ and metasubstitution $[[theta : MCx [= MCx']]$
such that $[[MCx' |- theta alpha == theta tau]]$.
\end{lemma}
\begin{proof}
Suppose otherwise.  By expanding definitions in $[[MCx']]$ we have a
type containing no defined metavariables that is equal to a proper
subterm of itself, but induction on the definition of equality shows
that this is impossible.
%% $[[MCx' |- theta alpha == theta tau]]$ must be by \EqRefl, so
%% $[[theta alpha = theta tau]]$, but as $[[alpha :<: FMV(tau)]]$ and
%% $[[tau]]$ is not $[[alpha]]$, $[[theta tau]]$ must be a proper subterm
%% of itself, which is impossible.
\end{proof}

Exposing the structure underlying unification makes termination of the
algorithm evident \citep{mcbride2003}.  Each unification or
instantiation step either shortens the overall context, shortens the
uninspected context left of the bar (for instantiation) or preserves
the context and decomposes types.

\begin{enumlemma}[Completeness of unification]
\label{lem:milner:unify-complete}
\item If $[[theta : MCx0 [= MCx']]$, 
  $[[MCx0 |- upsilon : * & tau : *]]$ and
  $[[MCx' |- theta upsilon == theta tau]]$, then there is some
  context $[[MCx1]]$ such that
  $[[MCx0 ->> MCx1 |- upsilon == tau]]$.

\item Moreover, if $[[theta : MCx0, XI [= MCx']]$ is such that
  $[[MCx' |- theta alpha == theta tau]]$ and the input conditions
  (Definition~\ref{def:milner:input-instantiate}) are satisfied, then
  $[[MCx0 | XI ->> MCx1 |- alpha == tau]]$.
\end{enumlemma}

\begin{proof}
Since the algorithm terminates, it suffices to show that it covers
every case such that a solution can exist.  Each step preserves
solutions: if the equation in a conclusion can be solved, so can those
in its premises.  The only omitted case is
$$[[MCx0, alpha : * | XI ->> MCx1 |- alpha == tau]]
    \quad\text{~with~} [[alpha :<: FMV(tau)]],$$
but Lemma~\ref{lem:milner:occurs-check} implies that this has no solutions.
\end{proof}



\section{Type inference with generalisation made easy}
\label{sec:milner:type-inference}

\begin{figure}
\milnerdefnterm{}
\caption{Declarative rules for type assignment}
\label{fig:milner:typing}
\end{figure}

\begin{figure}
~ \\[0.5em]
\milnerdefnsub{}
\caption{Generic instantiation for type schemes}
\label{fig:milner:geninst}
~\\[0.5em]
\end{figure}

The deduction rules for the typing statement $[[t : sch]]$ are given
in Figure~\ref{fig:milner:typing}.  Type inference involves making
this statement hold, but unlike unification, the type should be an
\remph{output} of problem-solving along with the solution context.
The definition of constraint problems in
Subsection~\ref{subsec:milner:constraints} is insufficiently general.
Instead, each parameter in a statement has a \define{mode}, either
\scare{input} or \scare{output}.

A \demph{type inference problem}\index{problem!type inference}
consists of a context $[[MCx0]]$ and a term $[[t]]$; a solution is a
metasubstitution $[[theta : MCx0 [= MCx1]]$ and a type $[[tau]]$ such
that $[[MCx1 |- t : tau]]$. Such a solution is \define{most general}
or \define{minimal} if any other solution
$([[theta' : MCx0 [= MCx']], [[upsilon]])$ factors through it with
cofactor $[[msubs]]$, such that $[[MCx' |- upsilon == msubs tau]]$.

Similarly, a \demph{type scheme inference problem}\index{problem!type
  scheme inference} consists of a context $[[MCx0]]$ and a term
$[[t]]$; a solution is a metasubstitution $[[theta : MCx0 [= MCx1]]$
and a scheme $[[sch]]$ such that $[[MCx1 |- t : sch]]$. Such a
solution is \define{most general} or \define{minimal} if any other
solution $([[theta' : MCx0 [= MCx']], [[sch']])$ factors through it
with cofactor $[[msubs]]$ such that $[[MCx' |- msubs sch >> sch']]$.

Here $[[sch >> sch']]$ is the generic instantiation relation, defined
in Figure~\ref{fig:milner:geninst}, meaning that any type which is an
instance of $[[sch']]$ is also an instance of $[[sch]]$.

Type schemes arise by quantifying a context suffix (a list of type
metavariables) $[[XI]]$ over a type $[[tau]]$, written
$[[XI gen tau]]$ and defined by
\milnerfundefngen{}
Any scheme $[[sch = all </ alphai // i /> . tau]]$ can be viewed in
this way, using the suffix $[[</ alphai : * // i />]]$.

\begin{lemma}
\label{lem:milner:gensuffix}
$[[MCx |- t : (XI gen tau)]]$ if and only if $[[MCx, XI |- t : tau]]$.
\end{lemma}

\begin{proof}
Straightforward induction on $[[XI]]$.
%% Supposing $[[MCx |- t : (XI gen tau)]]$, note that
%% $[[MCx, XI |- t : (XI gen tau)]]$ and proceed by induction on
%% $[[XI]]$.  Each metavariable can be replaced with the
%% corresponding metavariable in $[[XI]]$ by the specialisation
%% ($\forall$-elimination) rule, and each substituted definition can be
%% replaced with its definiendum by the conversion rule.
%%
%% Supposing $[[MCx, XI |- t : tau]]$, show $[[MCx |- t : (XI gen tau)]]$
%% by induction on $[[XI]]$ using the generalisation
%% ($\forall$-introduction) rule for metavariables and substituting out
%% definitions.
\end{proof}


\subsection{The Generalist's lemma}

Recall that $[[;]]$ markers divide the context into localities.  In
the type inference algorithm, the metavariables that can be
generalised are exactly those in the current locality.  This relies on
the following lemma, which states that a minimal solution to a type
scheme inference problem can be found from a minimal solution to a
type inference problem.

Crucially, a substitution for variables in a locality cannot depend on
variables in a \scare{more local} one: for example,
$[[ [beta/alpha, beta/beta] : alpha : * ; beta : * [= nil ; beta : *]]$
is forbidden.  This allows any $[[theta : MCx ; XI [= MCx' ; XI']]$
to be restricted to variables in $[[MCx]]$, so that
$[[theta|MCx : MCx [= MCx']]$.

\begin{lemma}[The Generalist's lemma]
\label{lem:milner:generalist}
If $[[theta : MCx0 ; [= MCx1 ; XI]]$ is a minimal solution of the type
inference problem for $[[t]]$ with output $[[tau]]$, then
$[[theta : MCx0 [= MCx1]]$ is a minimal solution of the type scheme
inference problem for $[[t]]$ with output $[[XI gen tau]]$.
\end{lemma}
\begin{proof}
If $[[theta : MCx0 ; [= MCx1 ; XI]]$ then $[[theta : MCx0 [= MCx1]]$ by
definition of $[[ [= ]]$.  Furthermore, $[[MCx1 |- t : (XI gen tau)]]$
holds iff $[[MCx1 ; XI |- t : tau]]$ by
Lemma~\ref{lem:milner:gensuffix}.

For minimality, suppose $[[theta' : MCx0 [= MCx']]$ is an information
increase and $[[all </ alphai // i /> . upsilon]]$ is a scheme such that
$[[MCx' |- t : all </ alphai // i /> . upsilon]]$.
Then $[[MCx', </ alphai : * // i /> |- t : upsilon]]$.  Now
$[[theta' : MCx0 ; [=  MCx' ; </ alphai : * // i />]]$
and $[[MCx' ; </ alphai : * // i /> |- t : upsilon]]$,
so by minimality of the hypothesis there is a cofactor
$[[msubs : MCx1 ; XI [= MCx' ; </ alphai : * // i />]]$ such that
$[[theta' = msubs . theta]]$ and
$[[MCx' ; </ alphai : * // i /> |- msubs tau == upsilon]]$.
Then $[[msubs|MCx1 : MCx1 [= MCx']]$,
$[[theta' == msubs|MCx1 . theta]]$ and
$[[MCx' |- msubs|MCx1 (XI gen tau) >> all </ alphai // i /> . upsilon]]$
as required.
\end{proof}


\subsection{Transforming type assignment into type inference}

The typing rules in Figure~\ref{fig:milner:typing} do not directly
lead to a type inference algorithm, as they permit unrestricted
generalisation and instantiation of type schemes.  To resolve this, an
equivalent system (assigning types rather than type schemes) is given
in Figure~\ref{fig:milner:transformed-typing}, where instantiation
occurs only at variables, and generalisation at let-bindings.  This
transformation is well known: a clear presentation is given by
\citet{clement1986} resulting in the rules of
Figure~\ref{fig:milner:milner-typing}.

\begin{figure}
\labelled{\noimplicitbreaks{\milnerdefntermtrans{}}}
\caption{Transformed rules for type assignment}
\label{fig:milner:transformed-typing}
\end{figure}

From the transformed rules, an algorithm can be constructed to match.
To convert a rule into algorithmic form, proceed clockwise starting
from the inputs to the conclusion.  For each premise, ensure that the
problem inputs are fully specified (by the inputs to the conclusion
and the outputs of previous premises), inserting metavariables to
stand for unknown inputs.  Instead of pattern matching on problem
outputs, ensure there are schematic variables in output positions, and
reintroduce unification constraints as necessary.

The type inference judgment $[[MCx0 ->> MCx1 |- t : tau]]$ and the
scheme inference judgment $[[MCx0 ->> MCx1 |- t : sch]]$ are defined
by the rules in Figure~\ref{fig:milner:infer-rules}.  As they are
structural on terms, they yield a terminating algorithm.  The
Optimist's lemma means that sequential solution of problems delivers a
minimal solution, and the Generalist's lemma makes it easy to reduce
type scheme inference problems to type inference problems.

The $\lambda$-rule now generates a metavariable for the argument
type. The rule for application assigns types to the function and
argument separately, then inserts an equation with a fresh name for
the codomain type.

The type inference algorithm is implemented in
Appendix~\longref{sec:milner:apx:infer}.

\begin{figure}
\labelled{\noimplicitbreaks{
\milnerdefninfersch{}
\milnerdefninfer{}
}}
\caption{Algorithmic rules for type inference}
\label{fig:milner:infer-rules}
\end{figure}


\subsection{Correctness of type inference}

Since the algorithmic rules correspond directly to the transformed
declarative system in Figure~\ref{fig:milner:transformed-typing}, it
is easy to prove soundness, completeness and generality of type
inference with respect to this system.

\begin{restatable}[Soundness and generality of type inference]{lemma}{lemMilnerInferSound}
\label{lem:milner:infer-sound}
If $[[MCx0 ->> MCx1 |- t : tau]]$, then $[[MCx0 [= MCx1]]$ is a
minimal solution to the type inference problem for $[[t]]$ with output
$[[tau]]$.  Similarly, if $[[MCx0 ->> MCx1 |- t : sch]]$ then
$[[MCx0 [= MCx1]]$ is a minimal solution to the type scheme inference
problem for $[[t]]$ with output $[[sch]]$.
\end{restatable}

\begin{proof}
By induction on derivations, using the Optimist's lemma
(\ref{lem:milner:optimist}) and Generalist's lemma
(\ref{lem:milner:generalist}).  For details, see
Appendix~\longref{apx:milner:infer-sound}.
\end{proof}


\begin{restatable}[Completeness of type inference]
                  {lemma}{lemMilnerInferComplete}
\label{lem:infer-complete} ~\\[-2em]
\begin{enumerate}[(a)]
\item If $([[MCx0]], [[t]])$ is a type inference problem with solution
  $[[(theta : MCx0 [= MCx', upsilon)]]$, then
  $[[MCx0 ->> MCx1 |- t : tau]]$ for some $[[MCx1]]$ and $[[tau]]$.

\item If $([[MCx0]], [[t]])$ is a scheme inference problem
  with solution $[[(theta : MCx0 [= MCx', sch')]]$, then
  $[[MCx0 ->> MCx1 |- t : sch]]$ for some $[[MCx1]]$ and $[[sch]]$.
\end{enumerate}
\end{restatable}

\begin{proof}
By induction on the derivation of $[[MCx' |- t : upsilon]]$ or
$[[MCx' |- t : sch']]$ in the transformed declarative system of
Figure~\ref{fig:milner:transformed-typing}.  Each case corresponds
directly to an algorithmic rule.  For details, see
Appendix~\longref{apx:milner:infer-complete}.
\end{proof}


\section{Elaboration, zipper style}
\label{sec:milner:zipper}

Elaboration is a step beyond type inference, where instead of merely
generating a type corresponding to the source term, a representation
of the term in a more explicit calculus is generated.  This might seem
excessive for the simple \hindleymilner\ system, but for more complex
type systems (particularly those involving dependent types) the
distinction is helpful.  In Chapter~\ref{chap:elaboration}, I will
discuss elaboration of a Haskell-like language.
Here, to introduce the idea of elaboration, I show how to elaborate
\hindleymilner\ terms into explicitly-typed predicative \SystemF.
This algorithm is implemented in
Appendix~\longref{sec:milner:apx:zipper}.

The grammar of \SystemF\ terms is
\shortgrammar{e}
where $\lambda$-bound variables have type annotations, and type
abstraction and application are explicit.  The type system is
standard, and hence omitted; it is essentially a syntax-directed
version of the declarative system in Figure~\ref{fig:milner:typing}.

So far in this chapter, the context structure has carried the
\scare{linguistic} context of term variables and type metavariables,
but the type inference algorithm has separately managed the
\scare{syntactic} context (the structure of the term).  Variable
bindings and the $[[;]]$ marker are vestiges of the syntactic context:
a variable represents the fact that type inference is taking place
under a $\lambda$- or let-binding, and a $[[;]]$ marker represents
\scare{being under a let-definiens}.  Let me take this idea to its
natural conclusion, identifying the syntactic and linguistic contexts
into a single data structure that represents progress through a type
inference problem.

\citet{huet1997:zipper} taught us how to use a \scare{zipper} data
structure to represent a position in a tree, such as a term.  The path
to the current location is represented as a list of layers, where each
layer corresponds to choosing a single branch at a node, and stores
the subtrees rooted at the other branches.
\citet{mcbride2001:derivative} observed that the type of the zipper
can be \remph{computed} by differentiation, and further refined the
structure to represent left-to-right progress through a term
\citep{mcbride2008:clowns-jokers}.  Terms \scare{to the left} of the
current location have been elaborated to a typed \SystemF\ term, while
those \scare{to the right} have not yet been visited.  Thus the syntax
of layers is given by
\shortgrammar{layer}
where a hole $[]$ represents the current position.  Contexts are
adapted to include layers rather than variables or $[[;]]$ markers:
\shortgrammar{MCxZip}


\newcommand{\elabdown}[5]{#1 &$\!\!\downarrow\;$ #2 & $\mapsto$ & #3 &$\downarrow$ #4 & #5 \\[\jot]}
\newcommand{\elabdownup}[6]{#1 &$\!\!\downarrow\;$ #2 & $\mapsto$ & #3 &$\uparrow$ #4 : #5 & #6 \\[\jot]}
\newcommand{\elabup}[7]{#1 &$\uparrow$ #2 \!:\! #3 & $\mapsto$ & #4 &$\uparrow$ #5 \!:\! #6
  \ifthenelse{\isempty{#7}}{}{\\ ~&~&~& \multicolumn{3}{l}{#7}} \\[\jot]}
\newcommand{\elabupdown}[6]{#1 &$\uparrow$ #2 \!:\! #3 & $\mapsto$ & #4 &$\downarrow$ #5
  \ifthenelse{\isempty{#6}}{}{\\ ~&~&~& \multicolumn{3}{l}{#6}} \\[\jot]}

\begin{figure}
\begin{tabular}{llclll}
%% \multicolumn{5}{l}{\textbf{Elaboration, downwards}} \\[\jot]
\elabdownup{$[[MCx]]$}
         {$[[x]]$}
         {$[[MCx, </ alphaj : * // j />]]$}
         {$[[x </ alphaj // j />]]$}
         {$[[tau]]$}
         {if $[[MCx :>: x : all </ alphaj // j /> . tau]]$}
\elabdown{$[[MCx]]$}
         {$[[s t]]$}
         {$[[MCx, [] t]]$}
         {$[[s]]$}
         {}
\elabdown{$[[MCx]]$}
         {$[[\ x . t]]$}
         {$[[MCx, alpha : *, \ x : alpha . [] ]]$}
         {$[[t]]$}
         {}
\elabdown{$[[MCx]]$}
         {$[[let x = s in t]]$}
         {$[[MCx, let x = [] in t]]$}
         {$[[s]]$}
         {}
\end{tabular}
\medskip

\begin{tabular}{llclll}
%% \multicolumn{5}{l}{\textbf{Elaboration, upwards}} \\[\jot]
\elabup  {$[[MCx, \ x : upsilon . [], XI]]$}
         {$[[e]]$}
         {$[[tau]]$}
         {$[[MCx, XI]]$}
         {$[[\ x : upsilon . e]]$}
         {$[[upsilon -> tau]]$}
         {}
\elabupdown{$[[MCx, let x = [] in t, XI]]$}
         {$[[e]]$}
         {$[[tau]]$}
         {$[[MCx, let x : XI gen tau = /\ XI . e in [] ]]$}
         {$[[t]]$}
         {}
\elabup  {$[[MCx, let x : sch = e' in [], XI]]$}
         {$[[e]]$}
         {$[[tau]]$}
         {$[[MCx, XI]]$}
         {$[[(\ x : sch . e) e']]$}
         {$[[tau]]$}
         {}
\elabupdown{$[[MCx, [] t, XI]]$}
         {$[[e]]$}
         {$[[tau]]$}
         {$[[MCx, XI, (e : tau) [] ]]$}
         {$[[t]]$}
         {}
\elabup  {$[[MCx, (e' : upsilon) [], XI]]$}
         {$[[e]]$}
         {$[[tau]]$}
         {$[[MCx']]$}
         {$[[e' e]]$}
         {$[[beta]]$}
         {where $[[MCx, XI, beta : * ->> MCx' |- upsilon == tau -> beta]]$}
\end{tabular}
\caption{Elaboration as state-transformation}
\label{fig:milner:elaboration}
\end{figure}


Now that $[[MCx]]$ represents the entire context of an elaboration
problem, elaboration can be implemented tail-recursively as an
state-transforming automaton.  Figure~\ref{fig:milner:elaboration}
shows the elaboration algorithm.  It is divided into two modes:
\begin{itemize}
\item The \scare{downwards} mode $[[MCx]] \downarrow [[t]]$ takes a
  context and a source term which is being elaborated.  If it is a
  variable, control switches to the \scare{upwards} mode, otherwise it
  moves into an appropriate subterm by extending the context.
\item The \scare{upwards} mode $[[MCx]] \uparrow [[e]] : [[tau]]$
  takes a context and an elaborated \SystemF\ term with its type.  It
  examines the context to move outwards, refocus on the next subterm
  to elaborate, then switch back to downwards mode.
\end{itemize}
The algorithm should be invoked in downwards mode with the empty
context and the original term to be elaborated.  Eventually, if the
term is well-typed, the upwards mode will run out of layers and
terminate with the elaborated version of the term and its type.

This explicit representation of partial progress through an
elaboration problem is very useful when constraints cannot always be
solved immediately, as in a dependently typed setting.  Elaboration is
no longer a left-to-right march through the term structure, but may
involve back-and-forth refocusing as the elaborator finds places where
progress can be made.  This is the basis of the implementation of
elaboration in \Epigram.


\clearpage
\section{Discussion}
\label{sec:milner:discussion}

In this chapter, I have given an implementation of
\hindleymilner\ type inference involving all the same steps as
\AlgorithmW, but not necessarily in the same order.  In particular,
the dependency panic that seizes \W\ in the let-rule becomes an
invariant that the unification algorithm maintain a well-founded
context.

The algorithm is presented as a problem transformation system locally
preserving solutions, hence finding a most general global solution if
any solutions exist at all.  Accumulating solutions to decomposed
problems is justified simply by stability of solutions on information
increase.  The discipline of problem solving established here is
happily complete for Hindley-Milner type inference, but in any case
couples soundness with generality.

Maintain context validity, make definitions anywhere and only where
there is no choice, so the solutions you find will be general and
generalisable locally: this is a key design principle for elaboration
of high-level code in systems like \Epigram\ and \Agda, and bugs arise
from its transgression.  The account given here of \scare{current
  information} in terms of contexts and their information ordering
provides a principled means to investigate and repair these troubles.

There is, however, some way to go.  \AlgorithmW\ is a conveniently
structural type inference process for \scare{finished} expressions in
a setting where unification is complete.  Each subproblem is either
solved or rejected on first inspection---there is never a need for a
\scare{later, perhaps} outcome.  As a result, \scare{direct style}
recursive programming is adequate to the task.  If problems could get
stuck, how might an algorithm abandon them and return to them later?
By storing their \remph{context}, of course!  In
Chapter~\ref{chap:miller}, I will take exactly this approach to deal
with higher-order unification problems.

First, though, I will extend the framework in another direction:
handling units of measure with the equational theory of abelian
groups.  Variable dependency becomes more subtle in the presence of a
nontrivial equational theory, and so maintaining a well-founded
context (in order to make generalisation straightforward) is even more
crucial.


%% Here, we have combined the \emph{linguistic} contexts for various sorts
%% of variable; our next acquisition is the
%% \emph{syntactic} context of the target term, interspersing variable
%% declarations with pieces of its
%% \emph{zipper}~\citep{huet1997}. We thus enable a flexible traversal
%% strategy, refocusing wherever progress can be
%% made. The tree-like proof states of McBride's thesis evolved into
%% exactly such \scare{zippers with binding} in the implementation of Epigram.

%% As we have seen, `information increase' is really the extension of
%% simultaneous substitution from variables-and-terms to
%% declarations-and-derivations. Our analysis of role declaration plays
%% in derivation shows that stability is endemic---an action of
%% hereditary substitution on \scare{cut-free} derivations.  And that is
%% just what it should be. We have rationalised Hindley-Milner type
%% inference, adapting a discipline for incremental term construction in
%% dependent types to manage unknowns for incremental problem solving.
%% The analysis can only become clearer, the technology simpler, as we
%% identify these two kinds of construction, mediating \emph{problems as
%%   types}.


\clearpage
\subsection{Related work}

The idea of assertions consuming an input context and producing an
output context goes back at least to \citet{pollack1990}.
\citet{nipkow1995} use unordered input and output contexts to pass
information about Haskell typeclass inference, with a conventional
substitution-based presentation of unification.

The work of \citet{dunfield2013:bidirectional} on higher-rank
polymorphism in a bidirectional type system, based on earlier work by
\citet{dunfield2009}, uses well-founded contexts that contain
existential type variables (amongst other things).  They rely on a
notion of context extension in a similar way to my definition of
information increase between input and output contexts, and while
their treatment of unification is different (since they are dealing
with subtyping for higher-rank polymorphism, rather than
let-generalisation) there are some similarities with the approach I
have described.

An alternative approach to generalisation, used in some ML
implementations for the sake of efficiency, involves assigning numeric
`ranks' to type variables based on the number of bindings they are
introduced under, then generalising over variables whose rank is
sufficiently large.  \citet{remy1992} implemented an algorithm based
on counting let-bindings as part of the OCaml typechecker, and
\citet{kiselyov2013:generalisation} gives a clear explanation of
R\'{e}my's algorithm which relates it to region-based memory
management.  \citet{kuan2007} formalised and compared approaches that
count let- and $\lambda$-bindings; they attribute the idea for
counting $\lambda$-bindings to \citet{damas1984}.  The algorithm I
described manages ranks implicitly, by representing type variables in
an ordered context, in which the $[[;]]$ marker corresponds to
increasing the rank.

