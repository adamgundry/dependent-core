% -*- mode: Latex;-*-

%include mylhs2TeX.lhs

\renewcommand{\SchTel}{\boldsymbol{\Delta}}

\chapter{Producing the evidence: elaborating \inch}
\label{chap:elaboration}

Broadly construed, \define{elaboration} is a type-directed process of
translating a high-level source language into a more explicit
intermediate language, inferring details that were originally left
implicit.  Section~\longref{sec:milner:zipper} showed how to elaborate
$\lambda$-calculus with let-expressions into explicitly-typed
\SystemF.  GHC elaborates \Haskell\ programs into \SystemFC, which
adds algebraic datatypes, higher kinds and type equality constraints
to \SystemF.  Dependently typed languages such as \Epigram\ are
explained by elaboration into a type theory, with the elaborator
synthesising implicit arguments and solving higher-order unification
problems.

Following the Curry-Howard correspondence, elaboration of programming
languages is closely connected to generating proof objects from proof
scripts in interactive theorem provers (such as \Coq\ with its core
language \Gallina).  Here, the primary motivation is ensuring
correctness through the de Bruijn criterion.  A well-understood kernel
theory, with simple typechecking, allows the output from complex
tactics and decision procedures to be independently rechecked.
Likewise, GHC is an extremely complex program, and the ability to
easily typecheck programs in the intermediate language is crucial to
debugging the compiler.  Moreover, the intermediate language provides
a good basis for implementing optimisations, as all the typing
information is available explicitly.

In this chapter, I will describe the process for elaborating
\inch\ programs into the \evidence\ language defined in the last
chapter.  I begin by introducing \scare{type schemes}, which decorate
\evidence\ language types with information on implicit arguments
(\ref{sec:elaboration:schemes}), inspired by the work of
\citet{pollack1990}.  The formal syntax of the \inch\ language
(\ref{sec:elaboration:inch}) includes a large fragment of the
informally presented syntax.  Instead of giving this a type system
directly, I supply a non-deterministic elaboration system that relates
\inch\ terms to \evidence\ terms (\ref{sec:elaboration:nde}).

I then explain how partial knowledge and progress can be represented
(\ref{sec:elaboration:meta}), and describe a definite (and necessarily
incomplete) algorithm for elaboration
(\ref{sec:elaboration:elaboration}).  This is based on the work on
type inference in Part I, where unification variables and unsolved
constraints are explicitly represented using metacontexts.  The
algorithm reduces elaboration to constraint solving in the underlying
evidence language.  Designing a constraint solving algorithm is a
complex task in itself.  I will specify its required properties and
describe it at a high level, but I will not describe constraint
solving in detail.

Elaboration of case expressions, which is the basis for the treatment
of pattern-matching definitions, is somewhat involved and is therefore
postponed (\ref{sec:elaboration:case}).  The chapter concludes with
some contextualising remarks (\ref{sec:elaboration:discussion}).


\section{Type schemes}
\label{sec:elaboration:schemes}

\begin{figure}[t]
\shortgrammar{sch,SchGam}

\inchfundefnschemeToType{}
\inchfundefnSchTelToTel{}
\caption{Grammar and erasure of schemes and annotated telescopes}
\label{fig:elaboration:schemes}
\end{figure}

As discussed in Subsection~\longref{subsec:inch:implicit}, it is
desirable to have finer-grained control over which arguments are
automatically inferred than the current \Haskell\ policy of forcing
$\forall$-bound arguments to be implicit and other arguments to be
explicit.  Instead, constants and variables in the context will be
assigned a \define{type scheme} $[[sch]]$, consisting of a quantified
type with annotations indicating whether each argument is implicit
($\colonimplicit$) or explicit ($\colonexplicit$).  The grammar of
schemes is given in Figure~\ref{fig:elaboration:schemes}.  For
example, the type scheme of the equality constructor is

< (~) : (a Talli *, b Talli *, x Tdyne a, y Tdyne b) -> *

meaning that the first two arguments are implicit and the last two are
explicit, thereby justifying the usual use of |(~)| as a binary
operator.  The usual definition of vectors gives rise to the following
type schemes:

< Vec   :  (a Talle *, n Talle Nat) -> *
< Nil   :  (a Talli *, n Talli Nat, c Tprfi n ~ Zero) -> Vec a n
< Cons  :  (a Talli *, n Talli Nat, m Talli Nat,
<               x Tdyne a, xs Tdyne Vec a m, c Tprfi n ~ Suc m) -> Vec a n

I will not give formal rules for elaborating source language datatype
declarations into constructors with the appropriate type schemes.

Quantification over proofs (at phase $[[prf]]$) will always be
implicit, because coercions are not written in the source language.
On the other hand, dynamically quantified variables will be explicit,
as they cannot be determined by unification constraints.  Typeclasses
can be seen as a form of implicit dynamic quantification, with an
alternative strategy for finding the corresponding arguments, based on
instance search rather than unification.  This idea underlies \Agda's
support for \remph{instance arguments}
\citep{devriese2011:instance-arguments}.  I will not consider
typeclasses further, but it is straightforward to handle them using
the elaboration framework.

Like schemes, telescopes can be annotated to indicate whether the
argument is implicit or explicit, writing $[[SchTel]]$ instead of
$[[Tel]]$.  Erasing the annotations produces a type or telescope in
the \evidence\ language, written $[[|sch|]]$ or $[[|SchTel|]]$ and
defined in Figure~\ref{fig:elaboration:schemes}.  I will assume that
the signature $[[Sig]]$ assigns type schemes to constructors $[[H]]$
and annotated telescopes to shared functions $[[F]]$.  In general, I
will elide the distinction between a quantified \remph{type}
$[[phase a : kap . tau]]$ and an explicitly-quantified type
\remph{scheme} $[[phase a :e kap . tau]]$.

Quantifying a scheme over a telescope $[[SchTel [> sch]]$ and the
relativisation operator $[[SchTel oo phase]]$ extend the definitions
on \evidence\ expressions in the obvious way.
% \inchfundefnSchTeloo{}
% \inchfundefndischargeSchTel{}

I do not extend the type system of the \evidence\ language itself.
This avoids complicating the metatheory with details of implicit
arguments.  Rather, schemes are a tool for explaining how elaboration
should generate explicit \evidence\ terms.

To obtain good inference behaviour, the elaboration algorithm should
never attempt to \scare{guess} type schemes, only propagate them
through bidirectional type inference.  This avoids questions of how to
unify type schemes.  For this reason, the domain of an implicit
quantification is always a type rather than a scheme.

Following the \Agda\ convention, the application syntax
$[[thingt {a = thingt'}]]$ is used to supply explicitly an argument
that is usually implicit, with name $[[a]]$.  This means type schemes
cannot always be treated as equivalent up to $\alpha$-conversion, as
names may appear outside the scope in which they are bound.


\section{Formal syntax of \inch}
\label{sec:elaboration:inch}

\begin{figure}
\longgrammar{thingt}
\caption{Grammar of \inch\ expressions}
\label{fig:elaboration:inch-grammar}
\end{figure}

\begin{figure}
\longgrammar{scht,taut,t}
\shortgrammar{vect}
\caption{Grammar of \inch\ type schemes, types, terms and vectors}
\label{fig:elaboration:inch-grammar-restricted}
\end{figure}

The grammar of \inch\ is presented in
Figures~\ref{fig:elaboration:inch-grammar} and
\ref{fig:elaboration:inch-grammar-restricted}.  Like the
\evidence\ language, there is a common syntax for expressions
$[[thingt]]$, but I will usually use $[[taut]]$, $[[upsilont]]$ or
$[[kapt]]$ for types and $[[s]]$ or $[[t]]$ for runtime terms
(according to the respective subgrammars).  While the presentation
using a common syntax is compact, it is inessential and one may use
different syntaxes for the term and type levels.

The main additions, compared to the \evidence\ language, are:
let-expressions; the ability to ascribe a type scheme to an
expression, written $[[thingt : scht]]$; and the \scare{unknown}
marker $[[ [?] ]]$, which asks for a value to be inferred by the
elaborator.  All coercion proofs are omitted (as they will be
generated by constraint solving, not supplied by the user).  The
\inch\ syntax uses upright Greek letters such as $[[thingt]]$, where
the \evidence\ syntax would use the italic $[[thing]]$.

The syntax of \inch\ type schemes $[[scht]]$ is deliberately chosen to
resemble Haskell syntax.  It will be translated by elaboration into
the \evidence\ language type schemes of
Section~\ref{sec:elaboration:schemes}.  There is no explicit
quantifier at phase $\prfphase$, and the implicit quantifier does not
bind a variable, because proofs are invisible in the source language.
There is no implicit quantifier at phase $\dynphase$, because no
constraints would be able to determine the value of a dynamic argument
(absent typeclasses).

The source syntax should allow type ascriptions on quantifiers to be
omitted, but this can be dealt with by inserting $[[ [?] ]]$ markers
as necessary.  For example, the universal quantifier
$[[forall a . scht]]$ can be desugared into
$[[forall a : [?]  . scht]]$ before being elaborated into
the \evidence\ type scheme
$[[all a :i kap . sch]]$.

The treatment of (dependent) case analysis is postponed to
Section~\ref{sec:elaboration:case}.


\section{Non-deterministic elaboration}
\label{sec:elaboration:nde}

I start by giving a non-deterministic presentation of elaboration that
relates \inch\ syntax to well-typed \evidence\ terms, following the
account of elaboration for implicit argument synthesis in the Calculus
of Constructions by \citet{luther2003:elaboration}.  The
non-deterministic presentation resembles a type system for \inch, as
it allows types and \evidence\ terms to be assigned, but does not
indicate how they are to be discovered.  I will then show how missing
information can be reconstructed and give a deterministic algorithm.

The non-deterministic elaboration rules are presented in the
Figures~\ref{fig:elaboration:nde}--\ref{fig:elaboration:ndesubsumption}.
Intuitively, elaboration is built out of structural rules, which
preserve the structure of the input term, and wrapping rules, which
add information missing from the input.  It is a kind of
\scare{embedding} of \inch\ terms into \evidence\ terms.  The
judgments defined are:
\begin{itemize}
\item $[[Gam |- thingt ->> thing :phase sch]]$, meaning that the
  \inch\ expression $[[thingt]]$ can be elaborated into the
  \evidence\ expression $[[thing]]$ with scheme $[[sch]]$;
\item $[[SchGam |- vect ->> vec : SchTel]]$, meaning that the
  \inch\ vector $[[vect]]$ elaborates to $[[vec]]$ in the telescope
  $[[SchTel]]$, by inserting implicit arguments;
\item $[[SchGam |- scht ->> sch]]$, meaning that the \inch\ type
  scheme $[[scht]]$ elaborates to the \evidence\ type scheme $[[sch]]$; and
\item $[[Gam |- e : sch << e' : sch']]$, meaning that the type scheme
  $[[sch]]$ is subsumed by $[[sch']]$ and if $[[e]] : [[sch]]$ then
  $[[e']] : [[sch']]$.
\end{itemize}


\subsection{Non-deterministic elaboration of expressions}

\begin{figure}
\inchdefnnde{}
\caption{Non-deterministic elaboration of expressions}
\label{fig:elaboration:nde}
\end{figure}

The judgment $[[SchGam |- thingt ->> thing :phase sch]]$, defined in
Figure~\ref{fig:elaboration:nde}, means that in a context
$[[SchGam]]$, the \inch\ expression $[[thingt]]$ interpreted at phase
$[[phase]]$ can be elaborated to the \evidence\ term $[[thing]]$ with
type scheme $[[sch]]$.  This judgment is not defined at phase
$[[prf]]$ because coercions do not appear in the source language.  It
uses annotated contexts $[[SchGam]]$ so that variables record whether
they were explicitly bound, and hence in scope for the source
language, or implicitly bound, and hence inaccessible.

Most of the elaboration rules simply preserve the structure of the
source language expression in the target language.  An important
exception is the \scare{magic} rule for implicit $\lambda$-abstraction
\displayrule{\inchdrulendeXXiabs{}}
This rule inserts an abstraction based on the type scheme, leaving the
term $[[t]]$ unchanged.  The variable is \remph{implicitly} bound in
the context, so it cannot be used in the source language.
Similarly, the rules for $[[ [?] ]]$ markers and conversion
\displayrule{\inchdrulendeXXhole{} \qquad\qquad \inchdrulendeXXequate{}}
invent evidence out of thin air.  This shows the non-determinism
of the system.

Applications are elaborated using the judgment for vectors of
arguments, discussed below.  For example, if |f : Bool -> Int|
% < map : (a Talli *, b Talli *, f Tdyne (a -> b), x Tdyne [a]) -> [b]
then the source term |map f| will be elaborated using the telescope
|(a Talli *, b Talli *, f Tdyne (a -> b), x Tdyne [a]) -> [b]| of |map|,
inserting the two implicit arguments to produce
|map Bool Int f|.  Note that the vector may be empty, allowing
constants (e.g. |Nil|) to take implicit arguments.  Applications
need not be saturated, except for applications of shared functions.


\subsubsection{Non-deterministic elaboration of vectors}

The judgment $[[SchGam |- vect ->> vec : SchTel]]$, defined in
Figure~\ref{fig:elaboration:ndevecsch}, means that the vector $[[vect]]$
can be elaborated to $[[vec]]$ in the annotated telescope
$[[SchTel]]$.  This inserts implicit
arguments: for example, the source vector containing the single entry
$[[Bool]]$ can be elaborated in the telescope
$[[all a :i *, all b :e a]]$ to the two-element vector
$[[*, Bool]]$ where the first component has been inserted.
Usually-implicit arguments may also have been explicitly specified by
the user: for example, the source vector $[[{a = Int}, 3]]$ can be
elaborated in the telescope $[[all a :i *, all b :e a]]$ to $[[Int, 3]]$.


\subsubsection{Non-deterministic elaboration of type schemes}

\begin{figure}[p]
\inchdefnndevec{}
\inchdefnndesch{}
\caption{Non-deterministic elaboration of vectors and type schemes}
\label{fig:elaboration:ndevecsch}
\end{figure}

The judgment $[[SchGam |- scht ->> sch]]$, also defined in
Figure~\ref{fig:elaboration:ndevecsch}, means that the \inch\ type scheme
$[[scht]]$ can be elaborated to $[[sch]]$.  This is entirely
structural; the only interesting behaviour is when elaborating
types.  Elaborating the codomain of a type scheme always takes
place with the domain variable bound explicitly, even if the
quantification is implicit, since the variable is still in scope for
the codomain.   As an example, the type scheme for |replicate|

< forall a :: * . pi n :: Nat -> a -> Vec a n

can be elaborated to the \evidence\ type scheme

< (a Talli *, n Tpie Nat, x Tdyne a) -> Vec a n.


\subsection{Subsumption}
\label{subsec:elaboration:subsumption}

\begin{figure}
\inchdefnndesubsumption{}
\caption{Non-deterministic subsumption}
\label{fig:elaboration:ndesubsumption}
\end{figure}

Programs involving higher-rank types may require the elaborator to do
more than insert implicit arguments in order to assign the right type.
For example, if

< x  :: forall a . Bool -> a
< y  :: (forall b . (forall c . c) -> b) -> Bool

then the application |y x| should be well-typed.  The elaborator must
check that |x| has the scheme |forall b . (forall c . c) -> b|, which
is more specific than |forall a . Bool -> a| thanks to the
contravariance in the domain, as |Bool| is more specific than
|forall c . c|.

The conversion rule for terms
\displayrule{\noimplicitbreaks{\inchdrulendeXXsubsume{}}}
invokes the subsumption judgment
$[[SchGam |- e : sch << e' : sch']]$
to verify that $[[sch']]$ is more general than $[[sch]]$.  This
judgment, defined in Figure~\ref{fig:elaboration:ndesubsumption},
constructs $[[e']]$ corresponding to $[[e]]$ but with
appropriate (implicit) abstractions and applications so that it has
type scheme $[[sch']]$ rather than $[[sch]]$.

In the example given above, $[[e = x]]$ with scheme
$[[sch = all a :i *, dyn z :e Bool [> a]]$ and
$[[sch' = all b :i *, dyn z :e (all c :i * . c) [> b]]$.
The variable $[[b]]$ is bound in the context, so it can be substituted
for $[[a]]$.  Then both schemes are explicit
$\dynphase$-quantifications, so the contravariance rule applies and
checks that $[[all c :i * . c]]$ is below |Bool|.  In turn, this
instantiates $[[c]]$ with |Bool| and applies reflexivity.  Having
checked the domains, the contravariance rule checks the codomains,
which are identical.  The resulting evidence term is
$[[y (/\ b :all * . \ z : (all c : * . c) . x b (z Bool))]]$.

Since subsumption involves inserting implicit $\lambda$-abstractions,
it is only available for terms (at phase $[[dyn]]$).  It is not
possible at a static phase $[[typhase]]$ because there is no
type-level $\lambda$-abstraction.  Instead, the conversion
rule for types
\displayrule{\inchdrulendeXXequate{}}
can only appeal to a proof of type equality.  This restricts the
utility of higher-rank definitions at the type level.


\subsection{Soundness of non-deterministic elaboration}

Obviously, the non-deterministic system should be \define{sound} in
the sense that the resulting \evidence\ expression is actually
well-typed.

\begin{theorem}[Soundness of non-deterministic elaboration] ~\\[-2em]
\label{thm:elaboration:nde-sound}
\begin{enumerate}[(a)]
\item If $[[SchGam |- thingt ->> thing :altphase sch]]$ 
  for $[[altphase]] \in \{[[all]], [[pi]], [[dyn]]\}$, then
  $[[|SchGam| |- thing :altphase |sch|]]$.
\item If $[[SchGam |- scht ->> sch]]$ then
  $[[|SchGam| |- |sch| :all *]]$.
\item If $[[SchGam |- vect ->> vec : SchTel]]$ then
  $[[|SchGam| |- vec : |SchTel|]]$.
\item If $[[SchGam |- e : sch << e' : sch']]$ and $[[|SchGam| |- e :dyn |sch|]]$
  then $[[|SchGam| |- e' :dyn |sch'|]]$.
\end{enumerate}
\end{theorem}

\begin{proof}
Straightforward structural induction on derivations.
\end{proof}


While this system provides a helpful starting point, it does not
define an algorithm.  The same syntax can be translated in many
different ways depending on the placement of implicit applications and
quantifications.  For example, the \inch\ term $[[\ x . \ y . x y]]$
could be translated to $[[/\ a :all * . /\ b :all * . \ x : (a -> b)
    . \ y : a . x y]]$ or $[[/\ b :all * . \ x : (all a : * . a -> b)
    . \ y : Bool . x Bool y]]$ or many other mutually-incompatible
\evidence\ terms, with no principal or canonical choice.  Even if the
type scheme is known, there are many unspecified choices.

To describe the deterministic algorithm, I must first extend the type
system to support metavariables, which will stand for the unknown
types and proof obligations (constraints) that arise during
elaboration.


\section{Metavariables and information increase}
\label{sec:elaboration:meta}

Just as in the unification and type inference algorithms of Part I, a
metacontext $[[MCx]]$ contains declarations of metavariables to
represent unknowns that arise during elaboration.  This includes
types, represented by metavariables $[[alpha]]$ and $[[beta]]$, and
coercion proofs $[[zeta]]$.  Each metavariable has a telescope
$[[Tel]]$ of parameters, and a kind $[[kap]]$ that may depend on
$[[Tel]]$.

Metacontexts may also bind variables.  Like the annotated contexts of
Section~\ref{sec:elaboration:schemes}, these record whether the
binding is implicit or explicit.  Source language programs may refer
only to explicitly bound variables.

The grammar of metacontexts is given by
\longgrammar{MCx}
I will use $[[XI]]$ for a metacontext that contains only
metavariables; the telescopes $[[Gam]]$, $[[Tel]]$ are metacontexts
that contain only variables.

As in previous chapters, metacontexts are ordered by dependency.
Figure~\ref{fig:elaboration:metacontext} gives the rules for a valid
metacontext, generalising the judgment $[[Gam |- ctx]]$ defined in
Figure~\longref{fig:evidence:context}.  This ensures that metavariables
are defined uniquely and that their types are well-kinded.  The
sanity condition (Lemma~\longpref{lem:evidence:sanity})
continues to hold: if $[[MCx |- mctx]]$ then $[[Sig |- sig]]$.  The
typing rules in the previous chapter are generalised by replacing
$[[Gam]]$ with $[[MCx]]$ and $[[Gam |- ctx]]$ with $[[MCx |- mctx]]$.

The syntax of \evidence\ expressions is extended with a new form
$[[alpha [vec] ]]$ for metavariable occurrences, where $[[vec]]$ is a
vector in $[[Tel]]$.  I add a typing rule for metavariables to the
rules in Figure~\longref{fig:evidence:thing-typing}:
\displayrule{\inchdruletyXXmvar{}}

\begin{figure}
\noimplicitbreaks{\inchdefnmctx{}}
\caption{Validity of metacontexts}
\label{fig:elaboration:metacontext}
\end{figure}

\begin{figure}
\noimplicitbreaks{\inchdefnmsubst{}}
\caption{Metasubstitutions}
\label{fig:elaboration:metasubstitution}
\end{figure}


\subsubsection{Metasubstitutions}

A metasubstitution $[[MCx1 |- theta : MCx0]]$ gives values for
metavariables in the metacontext $[[MCx0]]$ in terms of the
metacontext $[[MCx1]]$.  Since metavariables have parameters, each
component of a metasubstitution takes the form
$[[Tel . thing / alpha]]$ where $[[Tel]]$ is the telescope for
$[[alpha]]$, and binds variables in $[[thing]]$.  Valid
metasubstitutions are defined in
Figure~\ref{fig:elaboration:metasubstitution}.  The rules ensure that
metasubstitutions preserve the structure of variables in the
metacontexts, as in Subsection~\longref{subsec:milner:msubs}.

Metasubstitutions act on syntax by the structural closure of
$$[[theta(alpha[vec])]] \mapsto [[ [vec/Tel] tau]]
\text{~ where $[[theta]]$ contains $[[Tel.tau / alpha]]$.}$$

The identity metasubstitution $[[id]]$ is defined in the usual way,
replacing each metavariable with itself.  I write $[[MCx0 [= MCx1]]$
where the information increase is by the identity metasubstitution.

\begin{lemma}[Metasubstitution]
\label{lem:elaboration:metasubstitution}
If $[[MCx1 |- theta : MCx0]]$ and $[[> MCx0 |- J]]$,
then $[[> MCx1 |- theta J]]$.
\end{lemma}

\begin{proof}
By induction on derivations.
\end{proof}



\section{Deterministic elaboration}
\label{sec:elaboration:elaboration}

The deterministic elaboration algorithm is built from the
non-deterministic relation by attaching input and output metavariable
contexts, allowing missing information to be replaced with
metavariables.  It is defined in a bidirectional style, based on the
following judgments defined in Figures~\ref{fig:elaboration:check}
and \ref{fig:elaboration:infer}:
\begin{itemize}
\item $[[MCx0 |-sch thingt ~>altphase thing : sch -| MCx1]]$, meaning
  that $[[thingt]]$ elaborates at phase $[[altphase]]$ to $[[thing]]$
  with assigned type scheme $[[sch]]$;
\item $[[MCx0 |- thingt ~>altphase thing : tau -| MCx1]]$, meaning
  that $[[thingt]]$ elaborates at phase $[[altphase]]$ to $[[thing]]$
  with inferred type $[[tau]]$; and
\item $[[MCx0 |- thingt : sch ~>altphase thing -| MCx1]]$, meaning
  that elaborating $[[thingt]]$ with the type scheme $[[sch]]$ at
  phase $[[altphase]]$ produces the \evidence\ term $[[thing]]$.
\end{itemize}

The following auxiliary judgments are defined in
Figures~\ref{fig:elaboration:elabsch}--\ref{fig:elaboration:subsumption}:
\begin{itemize}
\item $[[MCx0 |- scht ~> sch -| MCx1]]$, meaning that the type scheme
  $[[scht]]$ elaborates to $[[sch]]$;
\item $[[MCx0 |- (thing : sch) vect ~>altphase thing' : tau -| MCx1]]$,
  meaning that elaborating the spine of arguments $[[vect]]$ applied
  to the elaborated head $[[thing]] : [[sch]]$ results in
  $[[thing']] : [[tau]]$;
\item $[[MCx0 |- vect : SchTel ~> vec -| MCx1]]$, meaning that
  elaborating the components of the vector $[[vect]]$ in the telescope
  $[[SchTel]]$ results in $[[vec]]$; and
\item $[[MCx0 |- e : sch << sch' ~> e' -| MCx1]]$, meaning
  that the scheme $[[sch]]$ is subsumed by $[[sch']]$ and if
  $[[e]]$ has scheme $[[sch]]$ then $[[e']]$ is the
  corresponding term with scheme $[[sch']]$.
\end{itemize}

Finally, the judgment $[[MCx0 |- tau == upsilon ~> gam -| MCx1]]$,
means that $[[tau]]$ and $[[upsilon]]$ are unified, witnessed by the
coercion $[[gam]]$.  This is an invocation of the constraint solver,
which I do not specify in detail.  I discuss this further in
Subsection~\ref{subsec:elaboration:unification}.

For all these judgments, the parameters before the arrow $[[~>]]$ are
inputs, and they determine the outputs (which appear after the arrow).
In general, information flows clockwise through each inference rule,
with the inputs to the conclusion determining the inputs to the first
premise, whose outputs determine the inputs to the next premise, and
so forth, until the outputs from all the premises determine the
outputs of the conclusion.  In this way, the rules yield an algorithm.

The distinction between scheme assignment
$[[MCx0 |-sch thingt ~>altphase thing : sch -| MCx1]]$
and type inference
$[[MCx0 |- thingt ~>altphase thing : tau -| MCx1]]$
is that schemes are not inferred, only looked up in the context or
explicitly annotated by the user.  A single application rule allows an
expression with a scheme to have its type inferred, by checking the
vector of arguments (which may be empty) and completing the scheme to
produce a type.  Expressions with inferred types are embedded in those
with assigned schemes because the head of an application may be a
$\lambda$-expression (i.e. in a $\beta$-redex) or other expression
that does not have an assigned scheme.

\subsubsection{Example of elaboration}

Recall the example \inch\ term $[[\ x . \ y . x y]]$.  This is
elaborated by generating fresh metavariables for the domain types, so
under the abstractions the context will be
$[[all alpha : * [nil], dyn x :e alpha,
       all beta : * [nil], dyn y :e beta]]$.
The application $[[x y]]$ is elaborated by looking up the type
$[[alpha]]$ of $[[x]]$ in the context, and checking the vector $[[y]]$
against it.  Since the type does not start with a quantifier, fresh
metavariables $[[alpha0]]$ and $[[alpha1]]$ for the domain and codomain
are created, and the constraint $[[alpha ~ (alpha0 -> alpha1)]]$ passed
to the constraint solver.  Then $[[y]]$ is checked at type $[[alpha0]]$,
but looking up its type gives $[[beta]]$ and the subsumption judgment
generates another constraint, $[[beta ~ alpha0]]$.
Assuming no constraint solving, the resulting evidence term is
$$[[\ x : alpha . \ y : beta . (x |> zeta) (y |> zeta')]]$$
in the context
$$[[all alpha : * [nil], all beta : * [nil],
        all alpha0 : * [nil], all alpha1 : * [nil],
        prf zeta : alpha ~ (alpha0 -> alpha1) [nil],
        prf zeta' : beta ~ alpha0 [nil] ]].$$
In practice, the unifier will solve the constraints to give the context
$$[[all alpha0 : * [nil], all alpha1 : * [nil],
        all alpha : * := alpha0 -> alpha1 [nil],
        all beta : * := alpha0 [nil] ]]$$
with reflexive proofs of the coercion metavariables, and the evidence term
$$[[\ x : (alpha0 -> alpha1) . \ y : alpha0 . (x |> <alpha0 -> alpha1>) (y |> <alpha0>)]].$$


\subsubsection{Parameterisation}

The operation $[[liftParams Tel XI]]$ parameterises the
metavariables $[[XI]]$ over a telescope $[[Tel]]$:
\inchfundefnliftParams{} 
This allows a telescope of variables to be taken out of scope during
elaboration, such that any metavariables introduced retain the
appropriate parameters: if $[[MCx, FAKE Tel, XI |- mctx]]$ then
$[[MCx, liftParams Tel XI |- mctx]]$.  It permutes
existential quantifiers from right to left past universal quantifiers,
the \scare{raising} of \citet{miller1992}.

This definition and its uses involve a slight abuse of notation, as
formally all occurrences of metavariables from $[[XI]]$ should be
replaced with occurrences in which the parameters are prefixed by the
identity substitution: for example,
$[[all a :e kap, all beta : kap [nil] |- beta[nil] :all kap]]$ but
$[[all beta : kap[all a : kap], all a :e kap |- beta[a] :all kap]]$.
In practice, I will elide the necessary weakenings.

\begin{figure}
\inchdefncheck{}
\caption{Type-checking elaboration}
\label{fig:elaboration:check}
\end{figure}

\begin{figure}
\inchdefninfersch{}
\inchdefninfer{}
\caption{Type-reconstructing elaboration}
\label{fig:elaboration:infer}
\end{figure}

\begin{figure}
\inchdefnelabsch{}
\caption{Elaboration of type schemes}
\label{fig:elaboration:elabsch}
\end{figure}

\begin{figure}
\inchdefncheckspine{}
\inchdefncheckvec{}
\caption{Elaboration of spines and vectors}
\label{fig:elaboration:checkspinevec}
\end{figure}

\begin{figure}
\inchdefnsubsumption{}
\caption{Subsumption}
\label{fig:elaboration:subsumption}
\end{figure}


\FloatBarrier
\subsection{Unification}
\label{subsec:elaboration:unification}

The unification judgment $[[MCx0 |- tau == upsilon ~> gam -| MCx1]]$
means that unifying $[[tau]]$ with $[[upsilon]]$ in metacontext
$[[MCx0]]$ produces the proof $[[gam]]$ in metacontext $[[MCx1]]$.
Conceptually, it is defined using the single rule
\displayrule{\inchdruleunifyXXgo{}}
where a new proof obligation $[[zeta]]$ (a metavariable at phase
$[[prf]]$, also known as a goal) is added to the metacontext and a
backward chaining proof search procedure is invoked to take as many
steps $[[MCx ->> MCx']]$ as possible, solving or simplifying goals.

I will not define the proof search algorithm (the $[[->>]]$ relation)
fully, as my focus is on elaboration rather than constraint-solving,
but a few comments on the steps it would take are in order.

The basic inference rules for backward chaining are the coercion
constructors.  For example, if the metacontext includes a goal of type
$[[tau1 {typhase} upsilon1 ~ tau2 {typhase} upsilon2]]$, then backward
chaining on congruence of application would turn this into subgoals
with types $[[tau1 ~ tau2]]$ and $[[upsilon1 ~ upsilon2]]$.  The
coercion constructor allows a witness to the original goal to be built
from the subgoal metavariables.  In this example, the metacontext
$$[[MCx, prf zeta : tau1 upsilon1 ~ tau2 upsilon2 [Tel] ]]$$
can be replaced with
$$[[MCx, prf zeta0 : tau1 ~ tau2 [Tel],
         prf zeta1 : upsilon1 ~ upsilon2 [Tel], 
         prf zeta := conga typhase zeta0 zeta1 [Tel] ]].$$
Similarly, other congruence rules can be used to decompose rigid-rigid
constraints, the $[[step thing]]$ constructor can be used to reduce
(compute) expressions and coherence can be used to remove coercions
from equational goals.

Flex-flex or flex-rigid constraints (between two metavariables or a
metavariable and a rigid term) can be solved by inversion and
intersection, along the lines of the higher-order unification
algorithm discussed in Section~\longref{sec:miller:spec}.

The local parameter telescope of a goal contains the hypotheses
available for proving that goal, which may allow it to be solved or
simplified via backward chaining.  For example, the goal
$[[prf zeta : a ~ b [prf c : b ~ a] ]]$ can be solved by
$[[prf zeta := sym c [prf c : b ~ a] ]]$.  Introducing a hypothesis
uses $\lambda$-abstraction for coercions.

Since the integers form an abelian group, constraint solving for
linear integer constraints can follow the approach taken in
Chapter~\ref{chap:units}.


Assuming that the proof search algorithm is sound (i.e. all steps are
identity metasubstitutions), its embedding into elaboration is sound:

\begin{lemma}[Soundness of unification]
\label{lem:elaboration:unify-sound}
Suppose that for all $[[MCx]]$ and $[[MCx']]$,
$[[MCx ->> MCx']]$ implies $[[MCx [= MCx']]$.  If 
$[[MCx0 |- tau == upsilon ~> gam -| MCx1]]$ then
$[[MCx0 [= MCx1]]$ and
$[[MCx1 |- gam :prf tau ~ upsilon]]$.
\end{lemma}

\begin{proof}
By transitivity of metasubstitution and the typing rule for
metavariables.
\end{proof}


\subsection{Soundness of elaboration}

The elaboration algorithm is related back to the non-deterministic
specification by the following theorem, which states that the algorithm
produces one possible elaboration of the input term.

\begin{theorem}[Soundness of elaboration]
Suppose $[[altphase]] \in \{[[all]], [[pi]], [[dyn]]\}$.
\label{thm:elaboration:elab-sound}
\begin{enumerate}[(a)]
\item If $[[MCx0 |-sch thingt ~>altphase thing : sch -| MCx1]]$
  then $[[MCx0 [= MCx1]]$ and
  $[[MCx1 |- thingt ->> thing :altphase sch]]$.
\item If $[[MCx0 |- thingt ~>altphase thing : tau -| MCx1]]$
  then $[[MCx0 [= MCx1]]$ and
  $[[MCx1 |- thingt ->> thing :altphase tau]]$.
\item If $[[MCx0 |- thingt : sch ~>altphase thing -| MCx1]]$
  then $[[MCx0 [= MCx1]]$ and
  $[[MCx1 |- thingt ->> thing :altphase sch]]$.
\item If $[[MCx0 |- scht ~> sch -| MCx1]]$ then
  $[[MCx0 [= MCx1]]$ and
  $[[MCx1 |- scht ->> sch]]$.
\item If $[[MCx0 |- thingt ->> thing :altphase sch]]$ and
  $[[MCx0 |- (thing : sch) vect ~>altphase thing' : tau -| MCx1]]$
  then $[[MCx0 [= MCx1]]$ and
  $[[MCx1 |- thingt vect ->> thing' :altphase tau]]$.
\item If $[[MCx0 |- vect : SchTel ~> vec -| MCx1]]$ then
  $[[MCx0 [= MCx1]]$ and
  $[[MCx1 |- vect ->> vec : SchTel]]$.
\item If $[[MCx0 |- e : sch << sch' ~> e' -| MCx1]]$
  then $[[MCx0 [= MCx1]]$ and
  $[[MCx1 |- e : sch << e' : sch']]$.
\end{enumerate}
\end{theorem}

\begin{proof}
By induction on derivations, using
Lemma~\ref{lem:elaboration:unify-sound} for unification.
\end{proof}


\section{Elaboration for case analysis}
\label{sec:elaboration:case}

The system I have presented so far lacks case analysis, which is
rather important in practice.  Therefore, I will now present the
elaboration rules for case expressions, extending the previous
non-deterministic and deterministic systems.

I will consider only flat (non-nested) pattern matches; nested pattern
matching is a well-studied topic
\citep{augustsson1985:compiling-pattern-matching} that can be
presented via elaboration, but would complicate the presentation
further.

Moreover, I will continue to assume that case expressions are
covering.  It is easy to amend the elaboration rules for case
expressions to insert missing branches that generate an appropriate
runtime error.  True coverage checking is less straightforward,
because for each omitted data constructor the constraint solver must
establish that the constraints it introduces are unsolvable.
\citet{goguen2006:eliminating-dependent-pattern-matching} suggest
extending the language of patterns with \scare{refutations}, which
allow the programmer to indicate arguments that are uninhabited.

The grammar of expressions $[[thingt]]$ (and correspondingly terms
$[[t]]$ and types $[[taut]]$) is extended by $[[case]]$ and
$[[dcase]]$ expressions:
\shortgrammar{thingtCASE,altt,Telt}
Each branch $[[altt]]$ in the \inch\ source language matches a single
data constructor $[[K]]$ and binds variables $[[Telt]]$, some of which
may be implicit.  The syntax $\{a = b\}$ means that the implicitly bound
variable $[[a]]$ in the telescope of the data constructor should be
brought into scope with name $[[b]]$, that is, the right-hand side of
the equation is the binding occurrence.


\subsection{Extending the non-deterministic system}

\begin{figure}
\inchdefnndecase{}
\inchdefnndealt{}
\inchdefnndedalt{}
\inchdefnndeTelt{}
\caption{Non-deterministic elaboration of case expressions}
\label{fig:elaboration:ndecase}
\end{figure}

Figure~\ref{fig:elaboration:ndecase} gives the new non-deterministic
elaboration rules (extending those in
Figure~\ref{fig:elaboration:nde}) for non-dependent and dependent case
expressions.  In each rule, the scrutinee is elaborated to give an
expression of type $[[DT </ upsiloni // i/>]]$, then each of the
branches is elaborated and must deliver a common type $[[tau]]$, the
type of the whole expression, which must not depend on variables in
any of the branches.  For the dependent case, the scrutinee is
elaborated at phase $[[pi oo altphase]]$ (rather than $[[altphase]]$)
to ensure that it can appear in types and at runtime (if necessary).

The judgment
$[[Gam |- altt ->> alt :altphase DT </ upsiloni // i/> -> tau]]$
means that the case branch $[[altt]]$ can be elaborated to $[[alt]]$,
where the scrutinee has type $[[DT </ upsiloni // i />]]$, and the
result has type $[[tau]]$.  Branches must be of the form
$[[K Telt -> thingt]]$ where $[[K]]$ is a constructor of $[[DT]]$ and
is accessible at the current phase.  The implicit and explicit
variable bindings $[[Telt]]$ are elaborated in the constructor's
telescope $[[SchTel]]$ to produce another telescope $[[SchTel']]$ that
is in scope when the result of the branch is elaborated.  For GADT
matches, this telescope will include the equational constraints
encoded by the GADT.

Similarly, the judgment
$[[Gam |- altt ->> alt :altphase (sht : DT </ upsiloni // i/>) -> tau]]$
means that the dependent case branch $[[altt]]$ can be elaborated to
$[[alt]]$, under the assumption that the scrutinee is equal to
$[[sht]]$.

The judgment $[[Telt : SchTel ->> SchTel']]$ means that matching the
source language bindings $[[Telt]]$ against the annotated telescope
$[[SchTel]]$ of a data constructor results in the annotated telescope
$[[SchTel']]$.  This gives the telescope needed to elaborate the
result of a case branch, using the binding names from $[[Telt]]$ but
obtaining their types from $[[SchTel]]$. Implicit bindings are
introduced silently, or the user can explicitly bind a name that would
usually be implicitly bound.  This resembles the judgment for
elaborating vectors in Figure~\ref{fig:elaboration:ndevecsch}, but for
patterns rather than general expressions.

As an example, consider the following definition of |append|
via case analysis:

> append zs ys = case zs of
>     Nil                 -> Nil
>     Cons {m = m'} x xs  -> Cons x (append xs ys)

To check the |Cons| branch, recall that the type scheme for |Cons|
(after the GADT translation), is $[[SchTel [> Vec a b]]$ where
$$[[SchTel = all a :i *, all b :i Nat, all m :i Nat, 
        dyn x :e a, dyn xs :e Vec a m,
        prf c :i (b ~ Suc m)]].$$
The bindings $[[{m = m'}, x, xs]]$ are successfully matched against
the telescope $[[SchTel]]$, renaming $[[m]]$ to $[[m']]$ and
introducing $[[a]]$, $[[b]]$ and $[[c]]$ implicitly.  The branch
result |Cons x (append xs ys)| is then elaborated under the renamed
telescope of bindings.


Soundness of non-deterministic elaboration
(Theorem~\ref{thm:elaboration:nde-sound}) must be extended with the
following additional cases:

\begin{enumlemma}[Soundness of non-deterministic elaboration for case analysis]
\item If $[[Gam |- altt ->> alt :phase DT </ upsiloni // i /> -> tau]]$
  then $[[Gam |- alt :phase DT </ upsiloni // i /> -> tau]]$.
\item If $[[Gam |- altt ->> alt :phase (sht : DT </ upsiloni // i />) -> tau]]$
  then $[[Gam |- alt :phase (sht : DT </ upsiloni // i />) -> tau]]$.
\end{enumlemma}

\begin{proof}
By structural induction, mutually with
Theorem~\ref{thm:elaboration:nde-sound}.
\end{proof}


\subsection{Extending the deterministic system}

\begin{figure}
\inchdefninfercase{}
\inchdefncheckcase{}
\inchdefncheckalt{}
\inchdefncheckdalt{}
\caption{Elaboration of case expressions}
\label{fig:elaboration:elabcase}
\end{figure}

Extension of the deterministic elaboration system is mostly routine,
following the non-deterministic system.
Figure~\ref{fig:elaboration:elabcase} gives the additional elaboration
rules for case expressions (extending the rules in
Figures~\ref{fig:elaboration:infer} and \ref{fig:elaboration:check}).
As in the non-deterministic system, auxiliary judgments
$[[MCx0 |- altt : upsilon -> tau ~>altphase alt -| MCx1]]$ and
$[[MCx0 |- altt : (sht : upsilon) -> tau ~>altphase alt -| MCx1]]$
describe elaboration for individual branches.  I write a list of
semicolon-separated elaboration judgments to mean that the metacontexts
are threaded through from one to another.

In the deterministic system, case expressions are checked, rather than
having a type inferred.  Inference is dealt with by generating a fresh
metavariable $[[beta]]$ and checking that the expression has type
$[[beta]]$.  It is not immediately apparent how the datatype $[[DT]]$
is to be determined: it might be obvious from the type $[[upsilon]]$
of the scrutinee, but it might not (if a constraint must be solved to
show that $[[upsilon]]$ is an algebraic datatype).  Alternatively, the
types of the data constructors from the branches can be consulted,
provided the case expression is non-empty.

Soundness of elaboration (Theorem~\ref{thm:elaboration:elab-sound}) is
extended with the following:

\begin{enumlemma}[Soundness of elaboration for case expressions]
\item If
  $[[MCx0 |- altt : DT </ upsiloni // i /> -> tau ~>altphase alt -| MCx1]]$
  then $[[MCx1 |- altt ->> alt :altphase DT </ upsiloni // i /> -> tau]]$
  and $[[MCx0 [= MCx1]]$.
\item If
  $[[MCx0 |- altt : (sht : DT </ upsiloni // i />) -> tau ~>altphase alt -| MCx1]]$
  then $[[MCx1 |- altt ->> alt :altphase (sht : DT </ upsiloni // i />) -> tau]]$
  and $[[MCx0 [= MCx1]]$.
\end{enumlemma}

\begin{proof}
By structural induction on derivations, mutually with
Theorem~\ref{thm:elaboration:elab-sound}.
\end{proof}


\FloatBarrier
\subsection{Example of elaborating a function definition}

Recall the |replicate| example from previous chapters:

< replicate :: forall a :: * . pi n :: Nat -> a -> Vec a n
< replicate n x = dcase n of
<                   Zero   -> Nil
<                   Suc m  -> Cons x (replicate m x)

How will this be elaborated, as a shared function?  Elaborating
the type scheme produces |(SchTel) -> Vec a n| where
|SchTel = a Talli *, n Tpie Nat, x Tdyne a|,
so the body should be elaborated at phase $[[pi]]$ in the context
|replicate [SchTel] Tpi Vec a n, SchTel|.
Thus recursive calls to |replicate| can be made at
phase $[[pi]]$, and its arguments are in scope.

To elaborate the body, the |dcase| expression must be checked at type
|Vec a n|.  The scrutinee |n| is inferred to have type |Nat|.  It must
then be checked that each of the branches accepts this scrutinee and
produces a result of type |Vec a n|.

In the |Zero| branch, the constructor telescope is empty so the only
variable brought into scope is an implicit proof |c Tprfi n ~ Zero|.
The result |Nil| must then be elaborated at type |Vec a n| under this
hypothesis.  Since its type scheme is

< (a Talli *, n Talli Nat, c Tprfi n ~ Zero) -> Vec a n

the rule for elaborating a term applied to a spine of arguments
(empty, in this case) generates metavariables |alpha|, |beta|, |zeta|
for the implicit arguments, so |Nil| elaborates to
|Nil alpha beta zeta| of inferred type |Vec alpha beta| with the proof
obligation |zeta Tprf beta ~ Zero| in the context.  Subsumption allows
this term to be checked at type |Vec a n|, adding another proof
obligation |zeta' Tprf Vec alpha beta ~ Vec a n| and resulting in the
term |Nil alpha beta zeta ||> zeta'|. 
It should not be difficult for the unifier to solve |alpha := a| and
|beta := n|, so |zeta'| is reflexive.  Then |zeta Tprf n ~ Zero|
can be solved by |c|.  The final branch is:

< Zero (c Tprf n ~ Zero) -> Nil a n c |> REFL (Vec a n)

The coercion by reflexivity can be removed.  Other solutions to the
constraints are possible, but they affect only the coercions, which
are operationally irrelevant.

In the |Suc| branch, the constructor has telescope |y Tdyne Nat|, and
matching the source-level bindings against it gives
$[[m : (dyn y :e Nat) oo pi ->> pi m :e Nat]]$ so the match brings
into scope |m| and a proof |c Tprfi n ~ Suc m|.  Insertion of implicit
arguments proceeds similarly to the |Nil| case.  The scheme |SchTel|
for the recursive call to |replicate| is supplied by the context, and
is used to check its vector of arguments |a, m, x|.  The final result
of elaborating the branch (omitting coercions) is:

< Suc (m Tpi Nat, c Tprf n ~ Suc m) -> Cons a n m x (replicate(a, m, x)) c



\section{Discussion}
\label{sec:elaboration:discussion}

In this chapter, I have presented an algorithm for elaborating the
\inch\ source language of Chapter~\ref{chap:inch} to the
\evidence\ language of Chapter~\ref{chap:evidence}.  While it does not
cover every feature available in Haskell, it does demonstrate the way
in which an elaborator can be built up to cover a large source
language, retaining confidence in the system through translation of
source programs into an intermediate representation.  The elaborator
supports dependent $\Pi$-types with type-refining case analysis,
higher-rank types and GADTs, though the exact capabilities will depend
on the underlying unification algorithm.  I have also presented an
approach to implicit argument synthesis that generalises the current
Haskell policy of \scare{invisible types, visible terms} to allow for
explicit type application and implicit $\Pi$-types.


\subsection{Generalisation}

Chapter~\ref{chap:milner} demonstrated that generalisation of
polymorphic let-definitions can be performed through \scare{skimming
  off} metavariables from the context after inferring the type of the
definiens.  Chapter~\ref{chap:units} extended this to deal with
abelian group unification.  However, in the more complicated situation
of \inch\ elaboration, generalisation becomes yet more problematic.
The presence of local constraints and parameterised metavariables
means there is no reasonable way to decide which metavariables to
generalise: attempting to generalise over parameterised metavariables
leads to non-principal solutions.

For example, suppose the expression being generalised has type
$[[alpha -> alpha]]$, and the context suffix is
$[[all alpha : * [nil], prf zeta : alpha ~ Bool [prf c : beta ~ Bool] ]]$.
In this case, the type of $[[zeta]]$ does not depend on its
parameters, so we could discard the hypothesis $[[c]]$ and generalise
to produce a result of type
$[[all a :i * . prf z :i a ~ Bool . a -> a]]$, i.e. $[[Bool -> Bool]]$
up to isomorphism.  However, if we refrain from generalising and later
discover that $[[alpha ~ beta]]$ then the result has type
$[[alpha -> alpha]]$ for $[[alpha]]$ an unconstrained metavariable.
The order of constraint solving is now crucial, different solutions
may be found as a result of slight variations in the program, and in
general elaboration becomes fragile.

What hope, then, for generalisation?  In \inch, I follow the advice of
\citet{vytiniotis2010} that local \scare{let should not be
  generalised}.\footnote{Top level let-bindings can be generalised,
  because parameterised metavariables can either be solved or reported
  as errors.} This strategy has the advantage of simplicity, but other
choices (some with a more heuristic character) are available.  One
might choose to generalise whenever a let-expression did not give rise
to parameterised metavariables at all, perhaps because no local
constraints were introduced by case analysis of GADTs or
subexpressions with higher-rank types, or because all the constraints
introduced were solved by unification on the fly.  This has the
advantage of allowing generalisation in common cases, but it may be
difficult for programmers to predict whether generalisation will take
place without knowing the details of the inference algorithm.


\subsection{Related and future work}

The non-deterministic elaboration system is reminiscent of the
approach taken in the Definition of Standard ML
\citep{milner1997:definition}, which specifies elaboration via a
syntax-directed inductive relation, but leaves matters such as the use
of metavariables in type inference to implementations.  Such a
declarative specification can be turned into a logic program via mode
assignment \citep{berghofer2000:executing-hol}, with the underlying
constraints solved by first-order unification.  In the setting of this
chapter, however, constraints are more complex and the
non-deterministic system is not so easily operationalised.

\citet{brady2012:implementing} describes elaboration for \Idris\ in
terms of imperative tactics, taking inspiration from the work of
\citet{mcbride1999} on the \Oleg\ system.

A full specification of unification in such a rich setting is complex,
and I have only outlined the way it fits into the elaboration
framework.  The careful management of variable scope means that
unification could be specified similarly to the Miller pattern
unification algorithm of Chapter~\ref{chap:miller}.  The algorithm
used by GHC, described by \citet{vytiniotis2011:outsidein}, is very
powerful but not straightforward to understand or implement.  Further
work in this area is desirable.

I have outlined the treatment of higher-rank types, but have not
discussed the role of bidirectional type inference in detail.
\citet{dunfield2013:bidirectional} give an excellent account of a
sound and complete typechecking algorithm for higher-rank
polymorphism, in a similar spirit.

Soundness of the elaboration algorithm with respect to the
non-deterministic specification is easy to show, and
termination\footnote{Termination in the sense of reduction to
  constraint solving, that is; termination of the constraint solver is
  another matter.}  follows from its structurally recursive
definition, but it would be valuable to prove further properties.  In
particular, \citet{luther2003:elaboration} discusses the
\remph{coherence} property, which requires that all possible
(non-deterministic) elaborations of a term should be behaviourally
equivalent.  This formalises the intuition that elaboration should
fill in details for which there is only one sensible choice.
