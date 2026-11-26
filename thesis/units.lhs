% -*- mode: Latex;-*-

%include mylhs2TeX.lhs
%format < = "\langle "
%format > = "\rangle "


\renewcommand{\ottaltcurrentprefix}{units}

\chapter{Unification and type inference for units of measure}
\label{chap:units}
\setcounter{subsection}{0}

In the previous chapter, I described a \scare{problem solving}
rationalisation of syntactic unification and \hindleymilner\ type
inference that provides a more refined account of dependency analysis.
Term and type variables live in a dependency-ordered context.
Problems are solved in small steps, each of which is most general and
involves minimal extra dependency.  This makes let-generalisation
particularly easy: simply \scare{skim off} generalisable type
variables from the end of the context, as nothing can depend on them.

I now move on to consider one of the many extensions of the
\hindleymilner\ system, namely units of measure in the style of
\citet{kennedy1996:equational, kennedy1996:thesis, kennedy2010}.  My
approach to type inference gives a clearer account of the subtle
issues surrounding generalisation in the presence of a nontrivial
equational theory on types.  This chapter is based on work presented
at TFP 2011 \citep{gundry2011:units-of-measure}.  A Haskell
implementation of the unification algorithm described here is
given in Appendix~\ref{apx:units}.

Consider this Haskell function, traditionally of type |Float -> Float|:

> distanceTravelled t = velocity * t + (acceleration * t * t) / 2
>   where  { velocity      = 2.0; acceleration  = 3.6}

\citet{kennedy1996:thesis} shows how to check units of measure for
such terms: with |velocity| and |acceleration| annotated with their
units ($[[m * sec^-1]]$ and $[[ m * sec^-2]]$), the system could infer
the type |Float <us> -> Float <um>| for the whole function.  Type
inference relies on unification, but units need a more liberal
equational theory than syntactic equality, as $[[m * sec^-1 * sec]]$
should mean the same thing as $[[m]]$.  Kennedy uses the theory of
abelian groups. He has introduced units of measure with polymorphism
into the functional programming language \Fsharp\ \citep{syme2010}.


\subsection{A troublesome example}
\label{subsec:units:trouble}

\AlgorithmW\ relies on dependency analysis for let-generalisation.
Using the occurs check to identify generalisable variables (those that
are free in the type but not the typing environment) is problematic
for the equational theory of \abelian\ groups, as \remph{variable
  occurrence does not imply variable dependency}.  Later I will show
another way of looking at this: given the equation
$[[ alpha == tau ]]$, where $[[alpha]]$ is a metavariable and
$[[tau]]$ is a type, the solution $[[ [tau/alpha] ]]$ is not
necessarily most general!  In this chapter, I will give an analysis of
dependency that exposes and resolves the difficulties with
generalisation.

\citet[p.~292]{kennedy2010} gives the example (notation adapted):
\newcommand{\kennedyexample}{
$$\begin{array}{c}
[[\ x . let y = div x in (y mass, y time)]], \qquad \text{where} \smallskip \\
[[div : all alpha : UN . all beta : UN . F<alpha * beta> -> F<alpha> -> F<beta>]],
\qquad
[[mass : F<kg>]],
\qquad
[[time : F<sec>]].
\end{array}
$$}
\kennedyexample
Here $[[F<unit>]]$ is a type of numbers with units $[[unit]]$, defined
in Subsection~\ref{subsec:units:framework}.  If one adds constraint
solving for units to \AlgorithmW\ with the usual occurrence-based
let-generalisation rule, the resulting algorithm fails to infer a type
for this term, because polymorphism is lost: $[[y]]$ is given the
monotype $[[F<alpha> -> F<beta * alpha^-1>]]$ where $[[alpha]]$ and
$[[beta]]$ are unification metavariables, and $[[alpha]]$ cannot unify
with $[[kg]]$ and $[[sec]]$. However, if $[[y]]$ is given its principal
type scheme $[[all alpha : UN . F<alpha> -> F<beta * alpha^-1>]]$, then
the term has type $[[F<beta> -> (F<beta * kg^-1>, F <beta * sec^-1>)]]$,
as described in Section~\ref{sec:units:type-inference}.

The difficulty is that the algorithm fails to assign principal type
schemes to open terms because of the nontrivial equational theory on
types.  One way around this difficulty is to apply a
\define{generaliser}, \quo{a substitution that \scare{reveals} the
  polymorphism available under a given type
  environment}\footnote{\citet[p.~23]{kennedy1996:equational}}, due to
\citet{kennedy1996:equational} and \citet{rittri1995}.  Such a
substitution preserves types in the context (up to the equational
theory) but rearranges group variables so that the
\AlgorithmW\ generalisation rule can be used.  Calculating a
generaliser is specific to the equational theory and technically
nontrivial.  It is not implemented in \Fsharp, so Kennedy's example
does not type check:
\begin{verbatim}
> fun x -> let y z = x / z in (y mass, y time) ;;
-----------------------------------------^^^^
error FS0001: Type mismatch.
Expecting a float<kg> but given a float<s>
The unit of measure 'kg' does not match the unit of measure 's'
\end{verbatim}


\subsection{Extending the framework}
\label{subsec:units:framework}


In this chapter I extend the unification algorithm from
Chapter~\ref{chap:milner} (and hence type inference) to the
theory of \abelian\ groups.  Mistaking occurrence for dependency will
show up as the source of the difficulty described above, leading to a
straightforward solution.  With more structure in the context than
just typing assumptions, it is easier to see where generality can be
lost, and the loss of polymorphism can be avoided in the first place
instead of recovered after the fact.

\ottshortgrammar

\begin{figure}
$$\begin{array}{lrcll}
\text{Term variables}     &\multicolumn{3}{l}{[[x]], [[y]]} \\
\text{Type metavariables} &\multicolumn{3}{l}{[[alpha]], [[beta]], [[mvar]]} \\
\text{Kinds}              &\unitskappa         \\
\text{Contexts}           &\unitsMCx           \\
\text{Suffixes}           &\unitsXI            \\
\text{Unit suffix}        &\unitsUps           \\
\text{Type expressions}   &\unitstyexp         \\
\text{Types}              &\unitstau           \\
\text{Units}              &\unitsunit          \\
\text{Base units}         &\unitsbu            \\
\text{Type schemes}       &\unitssch           \\
\text{Terms}              &\unitst             \\
\text{Statements}         &\unitsstmt          \\
\end{array}$$
\caption{Syntax}
\label{fig:units:syntax}
\end{figure}


The syntax of contexts, expressions and statements is given in
Figure~\ref{fig:units:syntax}.  As before, a context is a list of
metavariable declarations $[[alpha : kappa]]$, definitions
$[[alpha : kappa := tyexp]]$, term variable declarations $[[x : sch]]$
and $[[;]]$ markers.  Now, however, metavariables may have kind
$[[*]]$ (a type) or $[[UN]]$ (a unit).  Similarly, type schemes record
the kind of quantified variables, and the typing and equality
statements include kinds.  For example,
$$[[alpha : *, beta : UN, x : (all mvar : UN . alpha -> F<beta * mvar>)]]$$
is a valid context.  A common syntax of type expressions
$[[tyexp]]$ has subgrammars for types $[[tau]]$ and units $[[unit]]$.

\begin{figure}
\forcebreaks{\unitsdefnctx{}}
\unitsdefntype{}
\caption{Rules for context validity and well-formed type schemes}
\label{fig:units:context}
\end{figure}

\begin{figure}
\noimplicitbreaks{
  \unitsdefnmsubs{}
  \unitsdefnmsubsequiv{}
}
\caption{Rules for metasubstitutions}
\label{fig:units:msubs}
\end{figure}

Figure~\ref{fig:units:context} gives rules to construct a valid
context and interpret variables in the context. These are similar to
the rules for the \hindleymilner\ system from the previous chapter
(Figure \longpref{fig:milner:context}), with the addition of the kind
$[[UN]]$.  Types are extended to include a single new type
$[[F<unit>]]$ representing a numeric type indexed by a unit
$[[unit]]$.  A real implementation would allow user-defined
unit-indexed types, but one suffices for illustration.

The updated rules for metasubstitutions are given in
Figure~\ref{fig:units:msubs}.  These are obvious extensions of the
rules given in Subsection~\longref{subsec:milner:msubs}.

Recall that a statement $[[stmt]]$ is an assertion that can be judged
in a context.  The syntax of statements from the previous chapter is
extended with kind information, and the sanity conditions
(Lemma~\ref{lem:milner:sanity}) are updated appropriately:

\begin{lemma}[Sanity conditions]
\label{lem:units:sanity}
If $[[MCx |- stmt]]$ then $[[MCx |- San stmt]]$, where
\unitsfundefnsanity{}
\end{lemma}

\begin{proof}
By structural induction on derivations.
\end{proof}

The key results from the previous chapter, stability
(Lemma~\longpref{lem:milner:stability}), the category structure of
contexts (Lemma~\longpref{lem:milner:category}), the Optimist's lemma
(Lemma~\longpref{lem:milner:optimist}) and the isomorphism lemma
(Lemma~\longpref{lem:milner:isomorphism}) apply to the updated notions
of statement and metasubstitution without modification.


\section{Unification for the theory of \abelian\ groups}
\label{sec:units:group-unification}

I now consider \abelian\ group unification problems in the framework.
The syntax of types $[[tau]]$ is extended with units of measure
$[[unit]]$ given by
\longgrammar{unit}
where $[[bu]]$ ranges over some set of base units, which would be
user-defined in a real system for units of measure.  Note that units
of measure $[[unit]]$ are just type expressions of kind $[[UN]]$, but
the typing rules ensure they must belong to this grammar.

The rules for equivalence of types and units are given in
Figure~\ref{fig:units:equivalence}: reflexivity, symmetry,
transitivity and congruence, plus the four abelian group axioms of
commutativity, associativity, inverses and identity.

\begin{figure}
\unitsdefneq{}
\caption{Declarative rules for unit equivalence}
\label{fig:units:equivalence}
\end{figure}

Let $[[unit ^ k]]$ mean $[[unit]]$ multiplied by itself $[[k]]$ times
and $[[unit ^ (- k)]]$ mean $[[(unit ^ k)^-1]]$.  Units have a normal
form $[[prod </ uniti ^ ki // i />]]$ representing the product of some
distinct atoms (variables or constants) $[[uniti]]$, each raised to a
nonzero integer power $[[ki]]$.  For example, the expression
$[[alpha * alpha * beta * one * beta * alpha]]$ has normal form
$[[alpha^3 * beta^2]]$.

% (if $[[alpha]] < [[beta]]$ in the order).

Consider the equation $[[alpha^3 * beta^2 == one]]$ in the context
$[[alpha : UN, beta : UN]]$.  As $2$ does not divide $3$, $[[beta]]$
cannot be defined to solve this equation, but the problem can be
simplified by taking $[[beta := mvar * alpha^-1]]$ where $[[mvar]]$
is a fresh variable.  This leaves $[[alpha * mvar ^ 2 == one]]$ in the
context $[[alpha : UN, mvar : UN]]$, which is solved by rearranging
and defining $[[alpha := mvar ^ -2]]$.  Thus the solution is
$[[mvar : UN, alpha : UN := mvar^-2, beta : UN := mvar * alpha^-1]]$,
and indeed
$[[alpha^3 * beta^2 == (mvar^-2)^3 * (mvar * alpha^-1)^2]]
    [[==]] [[mvar^-6 * mvar^6]]
    [[==]] [[one]]$.
Along the way, the least common multiple of $2$ and $3$ has been
calculated.

More generally, when solving such an equation, one can ask whether a
variable has the largest power, and if not, reduce the other powers by
it to simplify the problem. Some notation is in order. Suppose
$[[unit == prod </ uniti ^ ki // i />]]$, and define:
$$
\begin{array}{rll}
[[maxpow(unit)]]  &= \max \{ [[| ki |]] : [[uniti]] \text{ metavariable} \},
                     &~\text{highest absolute variable \power;} \\
[[Quot k (unit)]] &= [[prod </ uniti ^ (ki quot k) // i />]],
                     &~\text{quotient by $[[k]]$ of every \power;} \\
[[Rem k (unit)]]  &= [[prod </ uniti ^ (ki rem k) // i />]],
                     &~\text{remainder by $[[k]]$ of every \power;}
\end{array}
$$
where $\quot$ is truncated integer division and
$\rem$ is the corresponding remainder.  The point is that
$[[unit == (Quot k (unit)) ^ k * Rem k (unit)]]$
and $[[maxpow(Rem k (unit))]] < k$.



\subsection{The \abelian\ group unification algorithm}

In this subsection, I give a new algorithm for unification problems
$[[unit == unit' : UN]]$. The inverse operation means it suffices to
solve problems $[[unit == one : UN]]$.

Figure~\ref{fig:units:group-unify} shows the algorithm presented as a
collection of inference rules. Given a context
$[[MCx0, Ups]]$ and a unit $[[unit]]$, the judgment
$[[MCx0 [Ups] ->> MCx1 |- unit one]]$ means that the algorithm
outputs the context $[[MCx1]]$ such that
$[[MCx1 |- unit == one : UN]]$.  Note that the rules are entirely
syntax-directed (up to the equational theory for units): at most one
rule applies for any possible initial context and unit.  They lead
directly to an implementation, which is given in
Appendix~\longref{sec:units:apx:groupunify}.

% Whenever $\maxpow{d}$ appears in a side condition, we implicitly
% assume the additional condition $\fvAG{d} \neq \emptyset$.

\begin{figure}[t]
\labelled{\noimplicitbreaks{\unitsdefnunitunify{}}}
\caption{Algorithmic rules for \abelian\ group unification}
\label{fig:units:group-unify}
\end{figure}


So how does the algorithm work? If the problem is $[[one == one]]$,
then it is solved by \UnityTrivial. Otherwise, the algorithm moves
back through the context, skipping over (meta)variables that do not
occur in the problem using \UnitySkipMTY\ or \UnitySkipTM, and moving
through localities using \UnitySkipSemi.

The suffix $[[Ups]]$ will either be empty (written $[[nil]]$) or
contain only the unknown variable with the strictly largest power in
$[[unit]]$, if any.  The \UnityReduce\ and \UnityCollect\ rules move
this variable back in the context, since there is no useful
simplification that can be applied to it.  Other rules will insert the
variable into the context when it no longer has the largest power.

The interesting cases arise when a metavariable $[[alpha]]$, that
occurs in the problem, in reached. This is written
$[[alpha ^ k * unit == one]]$, always meaning that
$[[alpha :/<: FMV(unit)]]$. Suppose the normal form of $[[unit]]$ is
$[[prod </ uniti ^ ki // i />]]$. There are four possibilities, either:
\begin{enumerate}[(1)]
\item $[[k]]$ divides $[[ki]]$ for all $[[i]]$;
\item $[[unit]]$ has at least one variable and $[[| k | <= maxpow(unit)]]$ but
  case (1) does not apply;
\item $[[unit]]$ has at least one variable and $[[| k | > maxpow(unit)]]$; or
\item $[[unit]]$ has no variables.
\end{enumerate}

\caseheading{Case (1).}
If $[[k]]$ divides $[[ki]]$ for all $[[i]]$, then there is some
$[[unit0]]$ such that $[[unit == unit0 ^ k]]$. The rule \UnityDefine\
applies and sets $[[alpha : UN := unit0^-1]]$ to give
$$[[alpha^k * unit]] [[==]] [[alpha^k * unit0^k]]
                     [[==]] [[(unit0^-1)^k * unit0^k]]
                     [[==]] [[one]].$$
This is clearly a solution, and it is most general for the free
\abelian\ group.
% (Other groups might admit incomparable solutions.)

\caseheading{Case (2).}
If not, and $[[|k| <= maxpow(unit)]]$, then the \UnityReduce\ rule
applies and simplifies the problem by reducing the powers modulo
$[[k]]$. Recall that we have
$[[unit == (Quot k (unit)) ^ k * Rem k (unit)]]$ where 
$[[Quot k (unit)]]$ takes the quotient by $[[k]]$ of the powers in
$[[unit]]$. Hence, generating a fresh variable $[[beta]]$ and
defining $[[alpha := beta * Quot k (unit)^-1]]$ gives
$$[[alpha^k * unit]] [[==]] [[(beta * Quot k (unit)^-1)^k * unit]]
                     [[==]] [[beta^k * Quot k (unit) ^ - k * unit]]
                     [[==]] [[beta^k * Rem k (unit)]].$$

\caseheading{Case (3).}
Suppose $[[|k| > maxpow(unit)]]$, so neither of the two previous cases
apply, but there is at least one variable in $[[unit]]$. Now $[[k]]$
is the largest power of a variable, so reducing the powers modulo
$[[k]]$ would leave them unchanged. Instead, the \UnityCollect\ rule
moves $[[alpha]]$ further back in the context.  This rule maintains
the invariant that $[[Ups]]$ contains only the variable with the
largest power, if any; the invariant also guarantees that $[[Ups]]$
will be empty when the rule applies.

\caseheading{Case (4).}
If $[[unit]]$ has no variables and $[[k]]$ does not divide the powers
of the constants in $[[unit]]$, then $[[alpha^k * unit == one]]$ has no
solution in the free \abelian\ group.


\FloatBarrier
\subsection{Correctness of \abelian\ group unification}

The problem-solving apparatus introduced in
Subsection~\ref{subsec:milner:constraints} carries over without change
to this new setting, where the language of statements is more general.
In particular, \abelian\ group unification delivers
minimal solutions.

\begin{restatable}[Soundness and generality of \abelian\ group unification]
                  {lemma}{lemUnitsGroupUnifySound}
\label{lem:units:group-unify-sound}
If the group unification algorithm succeeds with
$[[MCx0 [Ups] ->> MCx1 |- unit one]]$,
then $[[MCx0, Ups [= MCx1]]$ is a minimal solution of
$[[unit == one : UN]]$.
\end{restatable}

\begin{proof}
By induction on derivations, using the isomorphism lemma
(Lemma~\ref{lem:milner:isomorphism}).  For details, see
Appendix~\longref{apx:units:group-unify-sound}.
\end{proof}


\begin{restatable}[Completeness of \abelian\ group unification]
                  {lemma}{lemUnitsGroupUnifyComplete}
\label{lem:units:group-unify-complete}
If $[[unit]]$ is a well-formed unit of measure in $[[MCx0]]$, and
there is some $[[theta : MCx0 [= MCx']]$ such that
$[[MCx' |- theta unit == one : UN]]$, then the algorithm produces
$[[MCx1]]$ such that
$[[MCx0 [nil] ->> MCx1 |- unit one]]$.
\end{restatable}

\begin{proof}
A suitable metric shows that the algorithm terminates.  Completeness
is by the fact that the rules cover all solvable cases and preserve
solutions: if no rule applies then the original problem can have had
no solutions.  This occurs if a constant is equated to $[[one]]$
(e.g. $[[kg * sec == one]]$) or there is one variable and its power
does not divide the \power\ of one of the constants (e.g.  
$[[alpha^2 * kg == one]]$).  For details, see
Appendix~\longref{apx:units:group-unify-complete}.
\end{proof}




\section{Unification for types with units of measure}
\label{sec:units:type-unification}

Having developed a unification algorithm for \abelian\ groups, I now
extend type unification to support units of measure, calling group
unification from Section~\ref{sec:units:group-unification} as a
subroutine to solve constraints on units.  As in the type unification
algorithm of the previous chapter
(Figure~\longpref{fig:milner:unify-rules}), there are two kinds of rules:
\begin{itemize}
\item \scare{Unify} steps start the process: given an input context
  $[[MCx0]]$ and well-formed types $[[tau]]$ and $[[upsilon]]$, the
  judgment $[[MCx0 ->> MCx1 |- tau == upsilon]]$ means
  that the unification problem $[[tau == upsilon : *]]$ is solved
  with output context $[[MCx1]]$.

\item \scare{Instantiate} steps handle flex-rigid unification
  problems:\footnote{Recall that a \define{flex-rigid} problem is to
    unify a variable and a non-variable expression; a
    \define{flex-flex} problem has two variables and a
    \define{rigid-rigid} problem has two non-variables.} given a
  context $[[MCx0, XI]]$, a type metavariable $[[alpha]]$ in
  $[[MCx0]]$ and a well-formed non-variable type $[[tau]]$ over
  $[[MCx0, XI]]$, the judgment
  $[[MCx0 | XI ->> MCx1 |- alpha == tau]]$ means that the
  problem $[[alpha == tau : *]]$ is solved with output
  context $[[MCx1]]$. The context suffix $[[XI]]$ collects
  metavariable declarations that $[[tau]]$ depends on but that cannot
  be used to solve the problem.
\end{itemize}

%% The algorithm starts by applying the \name{Decompose} rule to split up
%% rigid-rigid problems into subproblems and solving them
%% sequentially. If a flex-flex problem $\alpha \equiv \beta$ is reached,
%% the context is searched for $\alpha$ and $\beta$, moving past other
%% entries with \name{Ignore} or \name{Skip}. When a variable is found,
%% the problem is either ignored by \name{Idle} if trivial, solved by
%% \name{Define}, or simplified by \name{Expand}.

%% If a flex-rigid problem $\alpha \equiv \tau$ is reached, the
%% \name{Solve} rule applies. Now the context is searched as in the
%% flex-flex case, except that a list $\Xi$ of hereditary dependencies of
%% $\tau$ (either type or group variables) is accumulated. These
%% must be moved back in the context until \name{DefineS} (solve $\alpha$
%% with $\tau$) or \name{ExpandS} (substitute out $\alpha$) applies. Note
%% the occurs check performed by both these rules: if $\alpha \in
%% \fvTY{\tau, \Xi}$ then $\alpha \equiv \tau$ has no solutions. The
%% suffix $\Xi$ may be moved into a previous locality by
%% \name{Repossess}, making its entries less generalisable, so
%% \name{DependS} only adds entries to it if necessary; otherwise
%% \name{IgnoreS} skips them.

%% For example, consider the context
%% $\hole{\beta}, \hole{\alpha} \fatsemi \hole{\gamma}$ and constraint
%% $\alpha \equiv \beta \arrow \gamma$. This is a flex-rigid
%% problem so the \name{Solve} rule applies, followed by \name{DependS} as
%% $\gamma$ appears in the type. The \name{Repossess} rule moves
%% into the previous locality, making the accumulated $\gamma$ less
%% generalisable. Finally, \name{DefineS} applies to solve the constraint
%% giving the final context
%% $\hole{\beta}, \hole{\gamma}, \alpha \defn \beta \arrow \gamma \fatsemi$.


Compared to the previous chapter, the language of types (of kind
$[[*]]$) now includes a single new type $[[F<unit>]]$ of numbers
parameterised by units.  I therefore add a type unification rule that
invokes \abelian\ group unification:
\displayrule{\labelled{\unitsdruleunit{}}}

Now suppose the algorithm is used to solve
$[[F<beta0 * beta1> -> alpha == F<beta0> -> F<beta1>]]$ in the context
$[[beta0 : UN, alpha : *, beta1 : UN]]$. First the constraint
$[[F<beta0 * beta1> == F<beta0> : *]]$ is reduced to
$[[beta0 * beta1 == beta0 : UN]]$ by \UnifyUnit, and this is solved by
group unification (Section~\ref{sec:units:group-unification}) to give
$[[beta0 : UN, alpha : *, beta1 : UN := one]]$.  Then the
constraint $[[alpha == F<beta1>]]$ is solved to give
$[[beta0 : UN, alpha : * := F<one>, beta1 : UN := one]]$

Do the rules in Figure~\ref{fig:milner:unify-rules} extended with the
\UnifyUnit\ rule give a correct unification algorithm for the extended
type system?  The unification algorithm should be sound and complete,
as the new algorithmic rule corresponds directly to the declarative
rule, but generality fails.  Most general unifiers are needed for
completeness of type inference, so something had better be done.


\subsection{Loss of generality and how to retain it}
\label{subsec:units:recover-generality}

Suppose the algorithm is used to solve the constraint
$[[alpha == F<beta0 * beta1>]]$ in the context
$[[alpha : * ; beta0 : UN, beta1 : UN]]$.  As the rules stand,
this flex-rigid problem is solved by moving $[[beta0]]$ and
$[[beta1]]$ into the previous locality, and defining $[[alpha]]$
resulting in the context
$[[beta0 : UN, beta1 : UN, alpha : * := F<beta0 * beta1> ;]]$.
However, another solution exists, namely
$[[mvar : UN, alpha : * := F<mvar> ; beta0 : UN, beta1 : UN := beta0^-1 * mvar]]$,
where $[[mvar]]$ is a fresh group variable.  This solution is more
general because $[[beta0]]$ is still local (it has not been moved past
the $[[;]]$ marker).  Why did the algorithm fail to find this?

The trouble is that, to solve a flex-rigid constraint, the
variable need not be \remph{syntactically} equal to the type: units
need be equal only up to the theory of \abelian\ groups. The property
that equivalent expressions have the same sets of free
variables\footnote{This property is sometimes called \index{regular
    (equational theory)}\demph{regularity} in the literature, but I
  avoid this term because it means too many different things in other
  contexts.} holds for the syntactic theory and some other useful
theories \citep{remy1992} but does not hold for groups. For example,
the equation $[[alpha * alpha^-1 == one]]$ has $[[alpha]]$ free on the
left but not the right. Thus variable occurrence does not imply
dependency. The occurs check in the unification algorithm is overly
syntactic.

To solve this, a flex-rigid constraint can be decomposed into a
constraint on types, with fresh variables in place of units, and
additional constraints to make the fresh variables equal to the
units. A rigid type decomposes into a \scare{hull}, or \scare{type
  skeleton}, that must match exactly, and a collection of constraints
in the richer equational theory. Similar techniques are used for type
inference in annotated type systems
\citep[\textsection 5.3.2]{nielson1999}.

In the example, the constraint $[[alpha == F<beta0 * beta1>]]$
decomposes into two constraints
$[[alpha == F<mvar> : * & mvar == beta0 * beta1 : UN]]$
in the context
$[[alpha : * ; beta0 : UN, beta1 : UN, mvar : UN]]$.
Solving the first constraint gives
$[[mvar : UN, alpha : * := F<mvar> ; beta0 : UN, beta1 : UN]]$,
and solving the second yields the most general solution
$[[beta' : UN, alpha : * := F<mvar> ; beta0 : UN,
      beta1 : UN := (beta0^-1 * mvar)]]$.

Committing only to the hull is the minimal commitment entailed by the
equation, as far as the equational theory on types goes.  One could
even go further and solve every flex-rigid equation one constructor
layer at a time, so $[[alpha == tau -> upsilon]]$ would be solved by
$[[alpha == beta0 -> beta1 & beta0 == tau & beta1 == upsilon]]$.

The rules from Figure~\longref{fig:milner:unify-rules} can be modified
to maintain the invariant that the only unit metavariables a
flex-rigid problem depends on (i.e.\ those in the rigid type $[[tau]]$
or suffix $[[XI]]$) are fresh unknowns.  Unit
metavariables are never made less local by collecting them in $[[XI]]$
as dependencies. Type unification does not prejudice locality of unit
metavariables: they must be left for group unification.
The rule
\displayrule{\labelled{\noimplicitbreaks{\milnerdruleinst{}}}} is
replaced by
\displayrule{\labelled{\unitsdruleinst{}}} where
$[[tau{</ uniti // i />}]]$ is the hull of the type $[[tau]]$,
parameterised by a vector of units (so
$[[F<unit0> -> F<unit1>]]$ has hull $[[F<_> -> F<_>]]$
and $[[tau{alpha0, alpha1} = F<alpha0> -> F<alpha1>]]$).  Vectors
of equations are solved one at a time, threading the context:
\newcommand{\myunitsdruleconj}{\unitsdrule
{\unitspremise{[[MCx0 [nil] ->> MCx1 |- beta0 * unit0^-1 one]] \quad...\quad [[MCxn-1 [nil] ->> MCxn |- betan-1 * unitn-1^-1 one]]}}
{[[MCx0 ->> MCxn |-&& beta0 == unit0 : UN & ... & betan-1 == unitn-1 : UN]]}
{\unitsdrulename{conj}}
}
\displayrule{\labelled{\myunitsdruleconj{}}}

The updated rules are given in Figures~\ref{fig:units:unify-rules} and
\ref{fig:units:unify-inst-rules}.  Apart from the addition of the
\UnifyUnit\ rule, and the modification to the \UnifyInst\ rule, the
only changes are minor generalisations, such as changing rules to work
with an arbitrary kind $[[kappa]]$, rather than just $[[*]]$.  Again,
symmetric variants of the \UnifyInst\ and \UnifyDefine\ rules have
been omitted.  The implementation is given in
Appendix~\longref{sec:units:apx:unify}.

Similarly to Definition~\longref{def:milner:input-instantiate} in the
previous chapter, the instantiation part of the algorithm expects a
number of conditions to be satisfied:

\begin{definition}
\label{def:units:input-instantiate}
The quadruple $([[MCx0]], [[XI]], [[alpha]], [[tau]])$
\demph{satisfies the input conditions}\index{input conditions} if
\begin{itemize}
\item $[[MCx0 |- alpha : *]]$ where $[[alpha]]$ is a metavariable,
\item $[[MCx0, XI |- tau : *]]$ where $[[tau]]$ is not a metavariable,
\item $[[XI]]$ contains only metavariable declarations
  $[[beta : kappa]]$ with $[[beta :<: FMV(tau)]]$, and
\item if $[[F<unit>]]$ is a subterm of $[[tau]]$ then $[[unit = beta]]$
  for some $[[beta]]$ with $[[XI :>: beta : UN]]$.
\end{itemize}
\end{definition}

The crucial addition, maintained by the new \UnifyInst\ rule, is the
last condition.  This is necessary for generality, as it ensures that
every unit metavariable in $[[XI]]$ is a true dependency of $[[tau]]$,
and completeness, as it ensures that $[[XI]]$ captures \remph{all} the
unit metavariable dependencies of $[[tau]]$, so the algorithm will not
encounter an unexpected unit metavariable dependency and get stuck.

\begin{figure}[p]
\labelled{\noimplicitbreaks{\unitsdefnunify{}}
\displayrule{\myunitsdruleconj}}
\caption{Algorithmic rules for type unification (part 1)}
\label{fig:units:unify-rules}
\end{figure}

\begin{figure}[p] 
\labelled{\noimplicitbreaks{\unitsdefninst{}}}
\caption{Algorithmic rules for type unification (part 2)}
\label{fig:units:unify-inst-rules}
\end{figure}


\subsection{Correctness of type unification}

With the above refinement, type unification gives most general
results.

\begin{restatable}[Soundness and generality of type unification]
                  {lemma}{lemUnitsTypeUnifySound}
\label{lem:units:type-unify-sound} ~\\[-2em]
\begin{enumerate}[(a)]
\item If $[[MCx0 ->> MCx1 |- tau == upsilon]]$, then
  $[[MCx0 [= MCx1]]$ is a minimal solution of $[[tau == upsilon : *]]$.
\item If $[[MCx0 | XI ->> MCx1 |- alpha == tau]]$, then
  $[[MCx0, XI [= MCx1]]$ is a minimal solution of $[[alpha == tau : *]]$.
\end{enumerate}
\end{restatable}

\begin{proof}
Proceed by induction on the structure of derivations, as in
Lemma~\longref{lem:milner:unify-sound}.  The majority of the cases are
similar to the previous proof, but the \UnifyUnit\ rule is new, the
\UnifyInst\ rule has been modified.  The \InstSkipSemi\ rule requires
a more subtle generality proof, in order to verify that instantiation
moves only genuine dependencies.  The input conditions ensure that
units always occur in the form $[[F<alpha>]]$, so it is obvious that
$[[alpha]]$ is a dependency.  For details, see
Appendix~\longref{apx:units:type-unify-sound}.
\end{proof}


\begin{restatable}[Completeness of type unification]
                  {lemma}{lemUnitsTypeUnifyComplete}
\label{lem:units:type-unify-complete} ~\\[-2em]
\begin{enumerate}[(a)]
\item If the types $[[upsilon]]$ and $[[tau]]$ are well-formed in
  $[[MCx0]]$ and there is some $[[theta : MCx0 [= MCx']]$ with
  $[[MCx' |- theta upsilon == theta tau : *]]$, then unification produces
  $[[MCx1]]$ such that $[[MCx0 ->> MCx1 |- upsilon == tau]]$.

\item Moreover, if $[[theta : MCx0, XI [= MCx']]$ is such that
  $[[MCx' |- theta alpha == theta tau : *]]$ and the input conditions
  (Definition~\ref{def:units:input-instantiate}) are satisfied,
  then there is some context $[[MCx1]]$ such that
  $[[MCx0 | XI ->> MCx1 |- alpha == tau]]$.
\end{enumerate}
\end{restatable}

\begin{proof}
Termination of the algorithm can be established via an appropriate
ordering.  Proceed by structural induction on the call graph,
observing that each rule preserves solutions, and that all
(potentially solvable) cases are covered.  Completeness of appeals to
group unification follows from
Lemma~\ref{lem:units:group-unify-complete}.  For more details, see
Appendix~\longref{apx:units:type-unify-complete}.
\end{proof}


\section{Type inference for units of measure}
\label{sec:units:type-inference}

I have given a unification algorithm for types containing units of
measure in Section~\ref{sec:units:type-unification}, and this extends
to a type inference algorithm for the corresponding type system. Given
the new types, amended unification algorithm and the ability for type
schemes to quantify over variables of kind $[[UN]]$, no changes to the
type inference algorithm from Section~\ref{sec:milner:type-inference}
are required.

Generalisation is easy and there is no need to complicate the type
inference algorithm to deal with units of measure. The initial context
can be extended with constant terms that use the new types.  Moreover,
thanks to the refinement of
Section~\ref{subsec:units:recover-generality}, the algorithm copes
naturally with the problematic term from
Subsection~\ref{subsec:units:trouble}, correctly inferring its most
general type. Recall the example:
\kennedyexample
At the crucial point when the type of $[[y]]$ is being inferred, the
situation is
$$[[alpha : *, x : alpha ; beta0 : UN, beta1 : UN |- div x : F<beta0> -> F<beta1>]]
\qquad \text{subject to } [[alpha == F<beta0 * beta1>]],$$
where $[[alpha]]$ is an unknown fresh type variable standing in for the
type of $[[x]]$. The constraint
decomposes into two simpler constraints
$[[alpha == F<mvar> : * & mvar == beta0 * beta1 : UN]]$
with $[[mvar]]$ a fresh unit metavariable. These
can be solved one at a time to give the solution
$[[mvar : UN, alpha : * := F<mvar>, x : alpha ; beta0 : UN, beta1 : UN := (mvar*beta0^-1)]]$.
Generalising by \scare{skimming off} type variables in the locality
gives the type scheme
$$[[mvar : UN, x : F<mvar> |- y : all beta0 : UN . F<beta0> -> F<mvar*beta0^-1>]],$$
which is principal. Type inference for the whole term
succeeds, giving the type
$$[[F<mvar> -> (F<mvar*kg^-1>, F<mvar*sec^-1>)]].$$


\section{Discussion}
\label{sec:units:discussion}

I have shown how to combine \abelian\ group unification with syntactic
unification while carefully tracking dependencies in a structured
context, so generalisation is straightforward.  Crucially, contexts
capture an appropriate notion of locality, so a local solution is more
general than a global one.  The algorithms presented here solve
unification problems by making gradual steps towards a solution, and
it is comparatively easy to check that each step is sound and most
general.  A key point is that flex-rigid equations $[[alpha == tau]]$
cannot always be solved by substituting $[[tau]]$ for $[[alpha]]$,
given a nontrivial equational theory.  Instead, $[[tau]]$ decomposes
into a \scare{hull} (the outer structure that $[[alpha]]$ must match
exactly) and a collection of constraints in the equational theory.

This technique can be applied to other equational theories and more
advanced type systems.  The integers are an \abelian\ group under
addition, so the work in this chapter could be combined with the
account of elaboration in Chapter~\ref{chap:elaboration} to elaborate
types indexed by integers.

In this chapter I have been following the trail that Kennedy blazed,
in the representation of units of measure using a free
\abelian\ group, the observation that unification has unique most
general unifiers in this case, and the application of these properties
to type inference.  To extend the technique to less convenient type
systems, I will need to deal with problems that cannot necessarily be
solved on the first attempt.  In the next chapter, I will examine
higher-order unification, which is useful for elaborating higher-rank
and dependent types.  \scare{Pattern unification} as introduced by
\citet{miller1992} provides a solid starting point, but here an
explicit representation of postponed unification problems will be
essential, because not all higher-order unification problems fall into
the fragment that can be solved immediately.


\subsection{Related work}

Many authors have proposed designs for systems of units of measure. I
have followed Kennedy's design, using integer powers, so units form an
\abelian\ group. Some authors use rational powers (giving a vector
space), including \citet{rittri1995}, who discusses the merits of both
approaches. \citet{chen2003} give a useful overview of work on units,
and describe an alternative approach using static analysis.

Several impressive implementations of units of measure use advanced
type system features such as GHC Haskell extensions
\citep{buckwalter2006:dimensional} and C++ templates
\citep{schabel2011:boost}. However, the difficulty of expressing a
nontrivial equational theory at the type level means that they are
complex, have limited inference capabilities and tend to expose the
internal implementation in unfriendly error messages. Making units a
type system extension, as in \Fsharp, results in a much more
user-friendly system.

\citet{remy1992} extends the ML type system with other equational
theories for which variable occurrence \remph{does} imply dependency
(specifically excluding abelian groups).  As discussed in the previous
chapter, his unification algorithm achieves easy generalisation by
tracking the `ranks' at which type variables are introduced.

\citet{sulzmann1999:hmx} propose a version of the \HMX\ framework for
representing type systems in constraint form, which avoids the
generalisation problems discussed in this chapter by allowing
constraints to be quantified over instead of solving them immediately.
This is a very useful technique, although it is practically desirable
to solve unification constraints as soon as possible (in the interests
of efficiency and good error reporting).

