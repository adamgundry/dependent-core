% -*- mode: Latex;-*-

%include mylhs2TeX.lhs
%format A = "\variable{A}"
%format B = "\variable{B}"
%format C = "\variable{C}"
%format S = "\variable{S}"
%format T = "\variable{T}"

%if False

> {-# LANGUAGE DataKinds, TypeOperators, TypeFamilies, GADTs #-}

%endif


\chapter{Introduction}
\label{chap:introduction}

This thesis explores the combination of the functional programming
language Haskell with dependent type theory.  It is addressed to the
functional programmer who wants a language that provides stronger
static guarantees and a more expressive type system than modern
Haskell, while maintaining the phase distinction and useful, if not
necessarily complete, type inference.  I will assume the reader has
some familiarity with Haskell or a similar functional language, but
not necessarily a great deal of familiarity with type theory.
Experience of advanced type system features such as generalised
algebraic datatypes and higher-rank types would be beneficial.

Haskell is a functional language with \hindleymilner\ type inference
in the tradition of ML.  Thanks to type inference, the burden of type
annotations is minimised, if not necessarily eliminated.\footnote{I
  include approaches requiring a little annotation, sometimes called
  \scare{type reconstruction}, under the general term \scare{type
    inference}.  Type inference is \define{pure} if no annotations are
  required.} Moreover, the typeclass system enables \remph{term
  inference}: types function as a real aid to the programmer, not just
a safety net that prevents bad programs, as the compiler can write
runtime code for the user.  For example, Haskell's |Eq| typeclass can
be used to compute an equality test for complex structured data from
the equality tests on the component types.

Dependent types allow term-level data into the static type system.
This allows more precise invariants to be specified: for example,
rather than the type of lists of arbitrary length, one can work with
the type of vectors of a statically-known length.  Term inference
becomes easier, because the presence of terms in types leads to
equational constraints on terms, and solving these constraints may
allow the compiler to discover runtime-relevant values.  While
typeclasses allow terms to be discovered by evaluating logic programs,
dependent types allow them to be discovered by solving equations in
the underlying functional language.

Haskell is a good basis for extension with dependent types because it
is already widely used as a testbed for type system extensions.
Numerous advanced features, that push the boundaries of type
inference, have been adopted in the Glasgow Haskell Compiler (GHC):
notably higher-rank types, which allow universal quantification in the
domain of a function, and generalised algebraic datatypes, which allow
data constructors to introduce equational constraints on types.  While
such extensions make pure type inference infeasible, this can be a
price worth paying, particularly given the huge increase in
expressivity achieved, the potential for term inference and the value
of annotations as machine-checked documentation.


\subsection{Contexts, variable scope and let-generalisation}

One of the main themes of this thesis is the proper management of
variable scope, which is crucial for correctly implementing type
inference.  Type inference algorithms create existential variables to
stand for unknown type expressions, then solve for these variables by
unification.  Once higher-rank types are available, it is necessary to
carefully manage which universally quantified variables are in scope
for each existential variable.  Even in the \hindleymilner\ system,
however, variable dependencies are key to understanding the process of
let-generalisation.

Let-generalisation is used to assign polymorphic types to definitions.
In

< let f x = (x, x) in (f True, f 3)  ::  ((Bool, Bool), (Int, Int)) 

the term is well-typed because |f| is assigned the type
|forall a . a -> (a, a)|.  This type is determined by inferring the
type |beta -> (beta, beta)|, where |beta| is an existential variable,
then quantifying over |beta|.  In more complex examples it is not
always possible to quantify over all the existential variables, as
they may have meaning outside the local scope of the let-binding.
This will be examined in more detail in Chapter~\ref{chap:milner}.

All this motivates taking more care over metavariables than is
traditional for the \hindleymilner\ system.  I will introduce a notion
of \define{context} that tracks metavariable declarations and imposes
a dependency-respecting order upon them.  Considering
\remph{contextualised} unification and type inference problems leads
to a precise notion of the minimal commitment necessary to solve a
problem, and reveals the underlying structure that makes sense of the
let-generalisation step.  This structure makes it easier to deal with
systems where variable dependency is more subtle than in
\hindleymilner, such as units of measure in the style of
\citet{kennedy2010}, considered in Chapter~\ref{chap:units}.  Contexts
can be extended to contain universal as well as existential variables,
a \scare{mixed prefix} in the language of \citet{miller1992}, allowing
the analysis to be extended to dependent types, as in
Chapter~\ref{chap:miller}.


\subsection{Dependent types in GHC Haskell}

Simulating dependent types in Haskell is a cottage industry
\citep{mcbride2002:faking-it}, and recent extensions to GHC allow some
dependent datatypes to be defined reasonably neatly.  The standard
example of vectors of a fixed length is given by:

> data Nat = Zero | Suc Nat
>
> data Vec :: * -> Nat -> * where
>   Nil   :: Vec a Zero
>   Cons  :: a -> Vec a n -> Vec a (Suc n)

Datatype promotion \citep{yorgey2012:promotion} allows the
data\remph{type} |Nat| to be used in the \remph{kind} of |Vec|, and
correspondingly the |Zero| and |Suc| \remph{data} constructors appear
in the \remph{types} of |Nil| and |Cons|.  Moreover, |Vec a m| is a
generalised algebraic datatype or GADT \citep{peytonjones2006:gadts},
meaning that pattern matching on its constructors supplies information
to the typechecker: a proof of the equation |m ~ Zero| in the |Nil|
branch, and a proof of |m ~ Suc n| in the |Cons| branch.

This type-level knowledge of length is useful for expressing more
precise invariants in types, leading to more reliable code.  The
|tail| function for vectors

> tail :: Vec a (Suc n) -> Vec a n
> tail (Cons _ xs) = xs

statically enforces the invariant that its argument list must be
non-empty, so this definition is total, and it is guaranteed to return
a result of the right length.

Type families \citep{chakravarty2005:assoc-types}, which approximate
functions on the type level, allow the definition of operations on
type-level data.  Addition for type-level naturals can be defined,
then used in the type of vector concatenation:

> type family (m :: Nat) + (n :: Nat) :: Nat
> type instance  Zero   + n  = n
> type instance  Suc m  + n  = Suc (m + n)
>
> append :: Vec a m -> Vec a n -> Vec a (m + n)
> append Nil          ys  = ys
> append (Cons x xs)  ys  = Cons x (append xs ys)

However, type families do not correspond exactly to term-level
functions, because they are open, that is, defining equations can be
added anywhere.  They are not translated into case analysis, but are
understood as rewrite rules on the syntax of type expressions.  This
gap between the term-level and type-level operational semantics is
problematic for dependent types, where the same expression may be used
both statically (in the typechecker) and dynamically (at runtime).


\subsection{The value of $\Pi$: going beyond GHC Haskell}
\label{subsec:introduction:pi}

Vector concatenation relies only on (implicit) universal quantifiers
and runtime functions.  However, consider the vector version of the
|replicate| function, which creates a vector of length |n| by
repeating its second argument |n| times:

< replicate :: pi (n :: Nat) -> a -> Vec a n
< replicate Zero     _  = Nil
< replicate (Suc n)  x  = Cons x (replicate n x)

Here the result type |Vec a n| depends on |n|, but the operational
behaviour of the function also makes uses of |n|, as it is defined by
pattern matching.  This shows the need for the dependent product
$\Pi$: it is a function space where the value is available both
statically and dynamically.  GHC Haskell does not currently support
$\Pi$, but it can be encoded in some cases.  Adding $\Pi$ to Haskell
is the main contribution of part II of this thesis.
Chapter~\ref{chap:inch} describes the resulting language.


\subsection{Type inference and term inference}

Dependent type theory offers a significant extension of the
verification that can be performed by types: ultimately, the full
power of constructive mathematics can be used to specify and prove
properties of programs.  However, this power comes at a cost.
Inferring the most general type of the composition operator

> (comp g f) x = g (f x)

is straightforward in Haskell, where it has type

< (b -> c) -> (a -> b) -> (a -> c).

If the codomain of |f| may depend on the value of |x|, and |g| may
depend on |x| and |f x|, then the type becomes more complicated.  A
possible type for composition is

< {A : Set}{B : A -> Set}{C : (a : A) -> B a -> Set}
<     (g : {a : A}(b : B a) -> C a b)(f : (a : A) -> B a)(a : A) -> C a (f a)

in \Agda\ notation,\footnote{A dependent function space ($\Pi$-type)
  is written |(x : S) -> T| or |{x : S} -> T|, where |x| is bound in
  |T|.  The type |Set| is a universe of small types, resembling the
  Haskell kind |*|.} ignoring universe polymorphism.  It is not
reasonable to ask a machine to reconstruct this type from the
definition.

As I have noted, types are not simply a form of statically-checked
documentation or a policing system that prohibits bad programs,
important as these roles are.  In exchange for writing more expressive
types, the programmer can be repaid by having to write less of their
program: term inference becomes feasible.  Typeclasses accomplish this
to a certain extent, but the presence of computational data in types
means that constraints on types can determine runtime information.
The |replicate| function defined in
Subsection~\ref{subsec:introduction:pi} makes crucial runtime use of
its natural number argument.  If it is used in a context demanding a
value of type |Vec a 42|, the programmer should not need to supply
that argument explicitly!

Users of a dependently typed language, if they wish to prove
properties of their programs, have much work to do in choosing
appropriate representations of data structures and ways to enforce
invariants.  On the other hand, significant benefits can be gained
with less work by selectively establishing invariants that use the
type system to prevent certain errors, guaranteeing the absence of a
class of bugs, if not the absence of bugs altogether.  Perhaps the way
forward lies in a mixed economy: a system that combines the
flexibility of Haskell with the reliability of dependent type theory.
This is the approach that I will pursue.


\section{Outline}
\label{sec:introduction:outline}

This thesis falls into two parts: the first develops foundations for
describing and analysing type inference, and the second builds on this
work to introduce the \inch\ system, extending Haskell with dependent
types.  Reference implementations of the algorithms in part I and
details of selected proofs are given in the appendices.


\subsubsection{Part I: Foundations of type inference}

In Chapter~\ref{chap:milner}, I start at the very beginning with a
rationalised reconstruction of type inference for the
\hindleymilner\ type system, and its constraint-solving algorithm,
first-order unification.  This introduces a method of contextualised
problem-solving that sustains the later development.  Paying careful
attention to variable scope makes evident the underlying structure on
first-order unification that explains let-generalisation.
Furthermore, I describe how to elaborate \hindleymilner\ terms into
\SystemF, representing term structure in the context.

Following on from this in Chapter~\ref{chap:units}, I extend the
basic \hindleymilner\ system with Kennedy-style units of measure.
This requires unification in the equational theory of abelian groups.
I show how the contextual structure introduced in
Chapter~\ref{chap:milner} makes let-generalisation straightforward,
even in this more complex setting where variable occurrence does not
imply dependency on that variable.

Taking a different direction in Chapter~\ref{chap:miller}, I apply the
same techniques of contextualised problem-solving to higher-order
unification, where the correct management of scope is crucial.  I
describe an algorithm for Miller pattern unification in a
full-spectrum dependent type theory.  Higher-order unification is
needed for implementing type inference for dependently-typed
programming languages, as constraint-solving must take place in the
definitional equality of the type theory.  Not all equations can be
solved immediately, so the algorithm must represent constraints
explicitly and make most general progress where possible.


\subsubsection{Part II: Haskell with dependent types}

Having constructed the foundations, I build on them in the second part
to create \inch, a language based on Haskell with $\Pi$-types and
type-level data.  In Chapter~\ref{chap:inch}, I introduce the main
features of the language by example and compare it to related work.
This chapter contains a more thorough introduction to the encoding of
dependently-typed programs in Haskell via GADTs and type families.

To explain \inch\ formally, I build an \evidence\ language in
Chapter~\ref{chap:evidence}, based on GHC's intermediate language
\SystemFC, but influenced by \MLTT.  The \evidence\ language is a very
explicit calculus for which typechecking is straightforward.  I give a
precise account of the phase distinction, as $\Pi$ means that the
categories of runtime and type-level data are no longer mutually
exclusive.  The operational semantics of the \evidence\ language, with
type safety proof, makes explicit the computational role of dependent
$\Pi$-types.  Also, I present a new approach to proving consistency of
coercions (which witness type equalities).

In Chapter~\ref{chap:elaboration}, I describe type inference for
\inch\ via elaboration into the \evidence\ language, using the ideas
of contextualised problem-solving from the first part of the thesis.
In particular, the elaboration algorithm clarifies the management of
implicit and explicit arguments.  Elaboration relies on an underlying
constraint solver, which I do not study in detail, though it would use
similar techniques to the unification algorithms from Part I.

The payoff for all this work appears in
Chapter~\ref{chap:applications}, where I present applications of
\inch, using dependent types to provide stronger guarantees of
correctness.  I give examples of vector functions, merge sort and
red-black tree insertion and deletion, and show how the time
complexity of such programs can be statically checked.  Additionally,
I demonstrate an approach to units of measure as a library based on
type-level integers, in contrast to the built-in treatment in
Chapter~\ref{chap:units}.

Finally, some concluding remarks form Chapter~\ref{chap:conclusion}.
