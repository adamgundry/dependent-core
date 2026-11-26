% -*- mode: Latex;-*-

%include mylhs2TeX.lhs

%format %+% = "\_\!" + "\!\_"
%format %++% = "\_\!" ++ "\!\_"

%if False

> {-# LANGUAGE NPlusKPatterns, DataKinds, RankNTypes, TypeFamilies,
>              TypeOperators, GADTs, PolyKinds, ScopedTypeVariables,
>              FlexibleInstances #-}

> import Prelude hiding (replicate)

> comp f g x = f (g x)
> dotdotdot = undefined

%endif

\renewcommand{\ottaltcurrentprefix}{inch}

\chapter{The \inch\ language: adding dependent types to Haskell}
\label{chap:inch}

Modern Haskell's poorly-concealed support for dependent types is
increasingly being used to obtain correctness guarantees for Haskell
programs \citep{mcbride2002:faking-it}.  From the ubiquitous vectors,
to well-scoped $\lambda$-terms and more exotic examples, dependent
types allow programmers to express their intentions more precisely.
However, many of these experiments are testaments to the versatility
of generalised algebraic datatypes, multi-parameter type classes,
functional dependencies and type families, rather than practical
programming techniques.  In particular, working with type-level
numbers and teaching arithmetic to a compiler is a complex,
inefficient business; the syntax is ugly, error messages are
convoluted and typechecking is sometimes difficult to predict.

Wouldn't it be nicer if we could write programs like the following?

< data Vec :: * -> Nat -> * where
<     Nil   :: Vec a Zero
<     Cons  :: a -> Vec a n -> Vec a (Suc n)
<
< append :: Vec a m -> Vec a n -> Vec a (m+n)
< append Nil          ys = ys
< append (Cons x xs)  ys = Cons x (append xs ys)
<
< replicate :: pi (n :: Nat) -> a -> Vec a n
< replicate Zero     _  = Nil
< replicate (Suc n)  x  = Cons x (replicate n x)

The \inch\ language presented in this part extends Haskell with
dependent functions ($\Pi$-types), promoted datatypes (including the
integers), type-level arithmetic operations and integer constraints.
This is not just an attempt to turn Haskell into \Agda\ or similar
full-spectrum dependently typed languages.  A clear account of the
phase distinction and the operational behaviour of programs is needed.
Working in a weaker system enables more powerful type inference.
Moreover, the equational theory of arithmetic is not just
$\beta$-reduction: programming with dependent types can be made easier
by automatically solving constraints that depend on algebraic
properties (such as the commutativity of addition).

This chapter consists of an overview of related systems (including
those based on current features of GHC) and an informal introduction
to the syntax and features of \inch\ by means of examples.  Following
this introduction to the high-level language, I will define a
corresponding language of \evidence\ in Chapter~\ref{chap:evidence}.
Typechecking the \evidence\ language is straightforward, and it is
suitable as an intermediate language during compilation.  It is very
explicit (for example, all type abstractions and applications must be
present in the syntax), so information omitted from \inch\ programs
must be inferred when producing the corresponding \evidence\ program.
This translation, called elaboration, is the focus of
Chapter~\ref{chap:elaboration}.  I will demonstrate larger examples of
the use of \inch\ in Chapter~\ref{chap:applications}.

The description of elaboration develops the approach to the
\hindleymilner\ system studied in Chapter~\ref{chap:milner}.  I will
not study constraint solving in detail, but the unification algorithm
for abelian groups in Chapter~\ref{chap:units} and the higher-order
unification algorithm in Chapter~\ref{chap:miller} demonstrate the
basic ideas.


\section{Related work}
\label{sec:inch:related-work}

No idea exists in a vacuum.  In this section, I will summarise the
ideas and predecessor systems on which \inch\ is based, including the
current state of Haskell as implemented in GHC, and more distantly
related work.  In the following section, I will lay out the key
features of \inch, comparing it to these systems as I do so.


\subsection{Full-spectrum dependently typed languages}
\label{subsec:inch:full-spectrum}

In full-spectrum dependently typed languages such as
\Agda\ \citep{norell2007}, based on \MLTT\ 
\citep{nordstrom1990:programming-mltt}, arbitrary terms can be used to
index types.  Numbers can be modelled as an inductive datatype and
mathematical operations defined on them by recursion.  The type theory
can be used to prove equations needed to make a program type check.
There are no limitations on the form of numeric expressions (to linear
functions or polynomials, for example), since the only automatic
constraint solving arises from computation ($\beta$-reduction) when
checking definitional equality.

Suppose we have the following standard definitions (in \Agda\ syntax):

< data Nat : Set where
<   Zero  : Nat
<   Suc   : Nat -> Nat
<
< %+% : Nat -> Nat -> Nat
< Zero   + n = n
< Suc m  + n = Suc (m + n)
<
< data Vec (A : Set) : Nat -> Set where
<   Nil   : Vec A Zero
<   Cons  : forall {n} -> A -> Vec A n -> Vec A (Suc n)

Vector concatenation is easily defined by recursion on the first
argument, because the |+| function is also recursive on its first
argument:

< %++% : forall {A m n} -> Vec A m -> Vec A n -> Vec A (m + n)
< Nil        ++ ys = ys
< Cons x xs  ++ ys = Cons x (xs ++ ys)

However, defining vector reverse is trickier, because |+| does not
reduce if its first argument is neutral and its second is
canonical.  Consider the following:

< reverse : forall {A m} -> Vec A m -> Vec A m
< reverse xs = help xs Nil
<   where
<     help : forall {A m n} -> Vec A m -> Vec A n -> Vec A (m + n)
<     help Nil          ys = ys
<     help (Cons x xs)  ys = help xs (Cons x ys)

The definition of |reverse| is not accepted, because |m + Zero /= m|,
and the second line of |help| is not accepted, because
|m + Suc n /= Suc (m + n)|.  Instead, the user must insert
explicit appeals to a proof of the commutativity of |+|.  The
equational theory of addition is not merely given by a recursive
definition!

In general, the user may need to prove many properties of the
mathematical operators they have defined. There has been some work on
automating this, particularly via tactics in the interactive theorem
prover \Coq\ \citep{gregoire2005:coq}, but integrating this with
programming can be difficult.

\clearpage
\subsection{Dependent ML}

\citet{xi1998:thesis,xi2007} describes \define{Dependent ML} (\DML), a
conservative extension of \ML\ that supports \quo{a restricted form of
  dependent types.}  Formally, \DML\ is a language schema
parameterised on a constraint domain $\Lang$ from which type indices
are drawn.  Type checking is reduced to constraint solving in $\Lang$.
Instantiating $\Lang$ with a language of arithmetic expressions
results in a system for type-level numbers, but other choices are
possible, such as the theory of free algebraic terms.
\citet{xi1998:eliminating} demonstrate one application of dependent
numeric types: the safe elimination of runtime array-bounds checks.

The development of \DML\ lead Xi and coworkers to design the
\define{Applied Type System} (\ATS) framework \citep{xi2003:ats} and
the \ATSlang\ language \citep{chen2006}.

\DependentML\ is a major inspiration for this work, but extending
Haskell with dependent types and type-level numbers requires more than
adapting Xi's work to another syntax.  While \DML\ extends \ML\ with a
fixed domain of indices and constraints, I show how extensions to the
\Haskell\ kind system allow indexing by arbitrary type-level
expressions, and I focus on the introduction on $\Pi$-types, which are
not supported by \DML.

One feature of \DML\ that is absent from \inch\ is support for
effects.  Since \Haskell\ is more-or-less a pure language, with
effects encapsulated in the |IO| monad, there is no need for specific
consideration of effects in the type system, nor for the value
restriction.  I will not discuss effects further in this thesis.


\subsection{Generalised algebraic datatypes}
\label{subsec:inch:gadts}

Unlike normal algebraic datatypes, \define{generalised algebraic
  datatypes} (GADTs) allow the return types of data constructors to
specialise the indices of the datatype, by imposing additional
equality constraints that must be satisfied on construction and become
available through pattern-matching.  Thus they are a kind of inductive
family indexed by type-level expressions.  By defining suitable type
constructors, numerically indexed types can be approximated, for
example:

> data ZeroType
> data SucType :: * -> *
>
> data VecGADT :: * -> * -> * where
>   NilGADT   :: VecGADT a ZeroType
>   ConsGADT  :: a -> VecGADT a n -> VecGADT a (SucType n)

The \define{GADT translation} replaces each expression in an index of
the result type with a variable, and imposes an equality constraint
between the variable and the original expression.  This gives:

< NilGADT   :: forall a m . m ~ ZeroType => VecGADT a m
< ConsGADT  :: forall a m n .  m ~ SucType n =>
<                                  a -> VecGADT a n -> VecGADT a m

The idea for GADTs dates back to a draft by
\citet{augustsson1994:silly}, although the closely related
\remph{inductive families} \citep{dybjer1994:inductive} have a much
longer history in the dependent types community.  A variety of names
have arisen for essentially the same concept.  Early theoretical
treatments of GADTs were given by \citet{xi2003:guarded} (under the
name \remph{guarded recursive datatypes}) and
\citet{cheney2003:phantom} (as \remph{first-class phantom types}).
They were later studied by \citet{sheard2008:equality} (as
\remph{equality-qualified types}), \citet{simonet2007:gadts} (as
\remph{guarded algebraic datatypes}) and
\citet{peytonjones2006:gadts} who christened them GADTs. Much
subsequent work has gone in to finding good type inference algorithms,
especially in the presence of other advanced type system features, and
they are well-supported in recent versions of GHC.

Moving beyond the free algebraic equational theory of type
constructors, the \define{associated type families}
\citep{chakravarty2005:assoc-types} extension to GHC allows type-level
functions to be defined. For example, addition can be given thus:

> type family m + n
> type instance  ZeroType   + n  = n
> type instance  SucType m  + n  = SucType (m + n)

A similar approach is possible using multi-parameter type classes and
functional dependencies \citep{jones2000:fundeps}.  In both cases,
however, the type-level programming is effectively untyped (as all
types have kind |*|).  There is nothing to stop one forming the type
|Integer + Bool|, or even declaring such nonsense as

> type instance Integer + Bool = Integer 


\subsection{Haskell libraries}

\citet{mcbride2002:faking-it} showed that \scare{faking it} is a viable
technique for simulating numeric dependent types in Haskell, including
type-safe vector operations and matrix multiplication.  Subsequently,
there have been numerous implementations of type-level numbers as
libraries using existing features of Haskell.  The Hackage repository
includes the packages \hackage{sized-types}, \hackage{type-level},
\hackage{type-level-numbers}, \hackage{type-level-natural-number},
\hackage{numtype} and undoubtedly some with more equivocal names!
\citet{kiselyov2005:number} discusses several possible encodings
including a particularly ingenious decimal representation, and manages
to get a long way without using any extensions to Haskell 98.

Many of these libraries have arisen in response to the need for
type-level numbers in a particular application.  For example, the
\hackage{sized-types} library is part of Kansas Lava
\citep{gill2009:kansas-lava}, a DSL for hardware description.  The
ForSyDe project \citep{acosta2008:forsyde} uses fixed-size vectors as
part of a DSL for modelling computation using signals and processes.
\citet{eaton2006:linear-algebra} describes a linear algebra library
that provides static guarantees about the dimensions of vectors and
matrices, ensuring compatibility when they are multiplied.

Impressive as these libraries are, they are all hampered by the
limitations imposed by the language, in such areas as syntax, type
inference and clarity of error messages.  Better language support for
type-level data would make it possible to move beyond these
limitations and produce a more user-friendly system.


\subsection{GHC \TypeNats}

Recently, \citet{diatchki:typenats} has developed an extension to GHC
that supports type-level natural numbers, adding a new kind |BadNat|.
The choice of natural numbers rather than integers is motivated by the
intended applications, such as measuring the sizes of datatypes, but
there is no fundamental reason why the alternative choice could not be
made.  Of course, natural numbers are easily recovered from integers
and an inequality constraint, but the reverse is not so easy.

Work is underway to support arithmetic operations on natural numbers,
including addition, multiplication and exponentiation.  The plan is
for them to be described by type families that trigger special
behaviour in GHC's constraint solver \citep{vytiniotis2011:outsidein}.


\section{Features of \inch}
\label{sec:inch:features}

Having described the giants on whose shoulders I am standing, I now
give an overview of the \inch\ language and compare it to its
predecessors.  The reader may wish to consult
Chapter~\ref{chap:applications} alongside this section, for more
extensive examples of the use of some of these features.


\subsection{Down with kinds}

The Haskell kind system has been expanding for some time.  From
including just the kind |*| and function spaces, it has grown to
encompass \scare{promoted} datatypes and kind polymorphism, as
described by \citet{yorgey2012:promotion}.  Promotion allows arbitrary
algebraic datatypes to be used as kinds.  For example,

> data BadNat = Zero | Suc BadNat

allows |BadNat| to be used as a kind, and its constructors to be used
as types, as in:

> data Vec :: * -> BadNat -> * where
>   Nil   :: Vec a Zero
>   Cons  :: a -> Vec a n -> Vec a (Suc n)

This is a significant improvement on the essentially untyped
type-level programming that is otherwise required with GADTs.
However, the class of types that can be promoted is somewhat limited.
In particular, GADTs cannot themselves be promoted.  This prevents
indexing a type by a GADT, which is necessary for more advanced
dependently typed programming.  For example, it is not straightforward
to extend the traditional GADT example of well-typed terms in the
simply-typed $\lambda$-calculus so that contexts are represented by
vectors.  The following is rejected, because |Vec| cannot be promoted:

< data Elem :: Vec k n -> k -> * where
<   Top  :: Elem (Cons a v) a
<   Pop  :: Elem v a -> Elem (Cons b v) a
<
< data Tm :: Vec * n -> * -> * where
<   Var  :: Elem v a -> Tm v a
<   Lam  :: Tm (Cons a v) b -> Tm v (a -> b)
<   App  :: Tm v (a -> b) -> Tm v a -> Tm v b

Now the kind system has algebraic datatypes, function spaces and
polymorphism, so it increasingly resembles the type system, or at
least the type system without recent extensions.  Why not simplify
matters by removing the distinction between types and kinds?  This
eliminates the boundary between \scare{promotable} and
\scare{non-promotable} datatypes.  It is a conceptual simplification,
because users do not need to learn two slightly different type
systems, and it means that type and kind checking become the same
operation, which may reduce the burden of specifying and implementing
the compiler.

\citet{weirich2012:down-with-kinds} show that this identification of
types and kinds gives a perfectly good intermediate language.  They
adopt the typing rule $[[*]] : [[*]]$, rather than a hierarchy of
universes, because \remph{logical} soundness of the system is not a
concern.  Haskell has general recursion anyway!  On the other hand,
\remph{type} soundness (progress and preservation) is retained.  The
\inch\ system follows their approach.

\ML\ lacks higher kinds (all types are of kind |*|), so
\DML\ distinguishes between types and indices, with the latter having
a sort drawn from the underlying constraint language $\Lang$.  It adds
a single index to each datatype, and ensures types appear only
applied to an index value.  Multiple indices can be supplied as pairs.

Integrating type-level data into a single type and kind system, as in
\inch, gives a great deal of extra expressivity.  For example, the
type of reflexive transitive closures of binary relations on |a| can
be defined in general, then specialised:

> data RTC :: (a -> a -> *) -> a -> a -> * where
>   Embed       :: r m n -> RTC r m n
>   Reflexive   :: RTC r n n
>   Transitive  :: RTC r l m -> RTC r m n -> RTC r l n

\DML\ supports polymorphism over type indices, but since parametric
polymorphism in \ML\ is restricted to types of kind |*|, a separate
quantifier is needed.  It uses $\Pi\, a \!:\! \gamma \,.\, \tau$ for
the universally quantified type of elements of $\tau$ polymorphic in
an index of sort $\gamma$.  Since this is a type, it can appear on the
left of an arrow, effectively permitting a limited form of higher-rank
polymorphism.  Unlike the usual notion of a dependent function space
($\Pi$-type) in type theory, this construct is parametric: the value
$a$ is not available at runtime and the function cannot eliminate it
by case analysis.  It thus corresponds to $\forall$ in \inch.



\subsection{Dependent functions}
\label{subsec:inch:dependent-functions}

How might the |replicate| function, which repeats a value |n| times
to produce a list, be extended to return vectors?  The type of the
resulting vector depends on the integer argument, so the argument must
be known statically (available during typechecking), but the
operational behaviour of the function also requires it, so it must be
available at runtime.  It really requires a dependent $\Pi$-type:

< replicate :: pi (n :: Nat) -> a -> Vec a n
< replicate Zero     _  = Nil
< replicate (Suc n)  x  = Cons x (replicate n x)

The variable |n| is bound in the range of the $\Pi$-type, just as for
a universally quantified type scheme, but it also appears in the
patterns defining the function.

An alternative to introducing explicit $\Pi$-types is connecting the
term and type levels using singleton types.  In this approach, a
family of types is indexed by type-level representations of term-level
data, so that each type has a single inhabitant.  In Haskell with
GADTs and datatype promotion, the example can be expressed using a
singleton type |SingNat| thus:

> data SingNat :: BadNat -> * where
>   SingZero  :: SingNat Zero
>   SingSuc   :: SingNat n -> SingNat (Suc n)
>
> replicateSing :: SingNat n -> a -> Vec a n
> replicateSing SingZero     _  = Nil
> replicateSing (SingSuc n)  x  = Cons x (replicateSing n x)


Converting between the representations requires additional functions.
Here a higher-rank function has been used to convert the runtime
|BadNat| into the singleton |SingNat|; an alternative approach is to
use existential types (see Subsection~\ref{subsec:inch:existential}).

> forget :: SingNat n -> BadNat
> forget SingZero     = Zero
> forget (SingSuc n)  = Suc (forget n)
>
> remember :: BadNat -> (forall n . SingNat n -> t) -> t
> remember Zero     f = f SingZero
> remember (Suc n)  f = remember n (comp f SingSuc)

There is some duplication and redundancy inherent in this approach,
since term-level data must be re-expressed at the type level, but some
of this can be taken care of by the compiler.  \citet{monnier2010}
show how to convert from the Calculus of Constructions into a
non-dependent language with singleton types.  The Strathclyde Haskell
Enhancement \citep{mcbride2010:she} supports defining the type-level
copy and singleton GADT for an algebraic datatype automatically, and
the \hackage{singletons} library of \citet{eisenberg2012:singletons}
goes even further than this, using Template Haskell to automatically
convert sufficiently simple term-level functions into type families.

\DependentML\ uses singletons, rather than $\Pi$-types in the sense
above.

\subsection{Dependent existential types}
\label{subsec:inch:existential}

A key feature of \DML\ is its support for dependent existential types,
allowing (for example) the type of lists to be replaced by vectors of
existentially quantified length.  This is useful for abstraction
purposes, or when the invariants being maintained are difficult to
express at the type level.  For example, the length of the list
returned by |filter| depends on how many elements satisfy the
predicate, and rather than building this into the type, another option
is to return a vector of existentially quantified length, with a type
like

< filter :: (a -> Bool) -> Vec a n -> exists m . Vec a m.

This is a powerful but complex feature, as the combination of
parametric polymorphism and existential dependent types significantly
complicates type inference.  An alternative, introduced by
\citet{laufer1992:abstract} and used in Haskell, is to associate
existential values with data constructors, closing the existential
package when data is constructed and opening it when pattern-matching.
A variable is existentially quantified if it does not appear in the
parameters associated with its constructor.  I use this option for
\inch.  It is less flexible than genuine existential types, as in
\DML, but it is also significantly simpler for type inference purposes
and is familiar to Haskell programmers through its support in GHC.

\citet{xi2007} argues that connecting existential types with data
constructors leads to a need for too many datatypes with slightly
different constraints, and \citet[p. 23]{chen2006} further suggests
that \quo{indirect support to existential types is simply impractical
  in the presence of dependent types}, using the example of the
singleton family of integers in \DML.  However, higher-kinded and
higher-rank polymorphism ameliorate the problem to an extent, as does
native support for $\Pi$-types rather than using the singleton
encoding.  For example, the datatype

> data Ex :: (k -> *) -> * where
>   MkEx :: f x -> Ex f

allows any singly-indexed type to be converted into an existential.
It can safely be eliminated via rank-2 polymorphism:

> unEx :: forall a f . (forall x . f x -> a) -> Ex f -> a
> unEx g (MkEx x) = g x

Admittedly, the usual problems with argument order for higher-kinded
types will arise: |Ex (Vec a)| is conveniently the type of vectors of
existentially quantified length, but if its arguments were reversed,
|Ex (Vec n)| would be the rather less useful type of vectors of fixed
length but unknown element type.  In general, a small amount of
bureaucratic constructor shuffling may be necessary, but this seems
reasonable given the complications of type inference for existentials.

%% Just as $\Pi$ differs from $\forall$, so the dependent $\Sigma$-type
%% differs from the existential type in that the first component is
%% available at runtime.

%% < data Sigma :: (k -> *) -> * where
%% <   MkSigma :: pi (x :: k) -> f x -> Sigma f


\subsection{Implicit and explicit arguments}
\label{subsec:inch:implicit}

When should it be possible to omit the argument of a function?
\citet{milner1978} achieved a remarkable coincidence, as
\citet{lindley2013:hasochism} observe:
\begin{center}
\begin{tabular}{>{\bfseries}l l l}
Syntactic category  &  Types                  &  Terms     \\
In source language  &  Implicit               &  Explicit  \\
Abstraction         &  Dependent $(\forall)$  &  Non-dependent $(\rightarrow)$  \\
Runtime             &  Erased                 &  Present
\end{tabular}
\end{center}
So neat is this coincidence that one may forget to distinguish these
concepts.

However, as more advanced type systems have been developed, Milner's
coincidence has been stretched.  On the positive side,
\citet{wadler1989:typeclasses} introduced typeclasses, a system of
implicit term-level arguments that are not erased at runtime.  More
negatively, current GHC sometimes insists on playing a frustrating
guessing game, where it does not allow a type-level argument to be
specified but tries to reconstruct it by unification, which is not
always possible.  That is, there are implicit static arguments that
would be better made explicit.

For example, consider the following definitions:

%if False

> type family F a
>
> f :: F a -> F a
> f x = x

%endif

< type family F a
<
< f :: F a -> F a
< f x = x
<
< g :: F a -> F a
< g = f

The definition of |g| is rejected by GHC even though its type is
syntactically identical to that of |f|, because it helpfully freshens
|a| to |a0|, then fails to solve for the original |a| since |F| might
not be injective.\footnote{In fact, GHC even rejects |g| without a
  type signature, presumably because it tries to recheck the type it
  has inferred and hits the same problem.}

A folklore trick often used to solve this problem is to declare a
\scare{proxy type} with a single phantom parameter.  This allows an
extra argument to be added to each function where the type should be
passed explicitly, annotating the proxy constructor appropriately:

> data Proxy (a :: k) = Proxy
>
> f' :: Proxy a -> F a -> F a
> f' _ x = x
>
> g' :: forall b . F b -> F b
> g' = f' (Proxy :: Proxy b)

While this provides a workaround for the problem, it is quite
invasive, as the original definition of the function needs to be
changed, and it is syntactically noisy.  The ability to write type
application explicitly in source Haskell is long overdue; the only
major stumbling block is deciding upon the concrete syntax.

On the other hand, it is often desirable to omit arguments that can be
reconstructed mechanically.  This does not necessarily correspond to
the type-level/term-level or compile-time/runtime distinctions:
runtime terms may well be inferred if the types determine them.  This
issue has been studied extensively in the setting of dependently typed
programming languages, in particular by \citet{pollack1990}.  A common
approach is to allow certain arguments of functions to be designated
\remph{implicit},\footnote{Implicit arguments are not the same as the
  \scare{implicit parameters} of
  \citet{lewis2000:implicit-parameters}, which are a construct for
  dynamic scoping.} with the idea that they will be found
automatically during type inference (typically by unification).  For
example, in \Agda\ the |replicate| function can be written

< replicate : {a : Set}{n : Nat} -> a -> Vec a n
< replicate {n = Zero}   _  = Nil
< replicate {n = Suc n}  x  = Cons x (replicate x)

Now |n| is implicit by default at use sites, since it can usually be
inferred from the context, even though it is critical for the runtime
behaviour of the function.  This is a big win: the compiler is writing
operationally relevant parts of the program!

Implicit arguments are written in curly braces in the type, and may be
omitted by default in patterns and expressions, or specified by
wrapping them in curly braces.  Both positional and named variants on
the notation are available.  In |{n = Suc n}|, the first |n| specifies
the implicit argument to match, and the second is a binding
occurrence.  The fact that an implicit argument can always be
specified explicitly if necessary avoids the problems discussed above.
\Agda-style notation would allow a much neater solution to the problem
discussed above:

< g'' :: forall b . F b -> F b
< g'' = f {a = b}

In Section~\ref{sec:elaboration:schemes}, I will show how
\inch\ supports implicit argument notation.  It adopts a slight
generalisation of the Haskell syntax for quantifiers in types: a dot
following the binder means the quantification is implicit, while an
arrow means the quantification is explicit.  Thus |forall a . tau| and
|pi (n :: Nat) . upsilon| are implicitly quantified, while
|forall (a :: *) -> tau| and |pi n -> upsilon| are explicitly
quantified.  For applications, the \Agda-style named implicit argument
notation is used, as in |f {a = b}|.


\subsubsection{Implicit $\Pi$-types}

Typeclasses provide a form of term-level implicit arguments for
Haskell.  Along with the singleton encoding, this allows an
approximation of an implicit $\Pi$-type:

> class ImplicitNat (n :: BadNat) where
>   sing :: SingNat n
>
> instance ImplicitNat Zero where
>   sing = SingZero
>
> instance ImplicitNat n => ImplicitNat (Suc n) where
>   sing = SingSuc sing

A class context containing |ImplicitNat n| means that |n| is passed
implicitly.  It is meaningful even though an obvious induction shows
that the predicate holds for every canonical |BadNat|.  An implicit
version of |replicate| can be defined thus:

> replicateImplicit :: ImplicitNat n => a -> Vec a n
> replicateImplicit = replicateSing sing

However, there are now three variations on a single type (|BadNat|,
|SingNat| and |ImplicitNat|), all of which must be understood by the
programmer.  Moreover, switching between explicit and implicit
arguments is clumsy: |sing :: Sing x| must be used in place of a
simple |x|.

Implicit $\Pi$-types are often useful in class instances.  For
example, in order to make |Flip Vec n| a monad, the length |n| must be
supplied at runtime so that |replicate| can be used in the
implementation of |return|:

%if False

> newtype Flip f x y = Flip { unFlip :: f y x }
>   deriving Show

> instance Functor (Flip Vec n) where
>   fmap f (Flip Nil) = Flip Nil
>   fmap f (Flip (Cons x xs)) = Flip (Cons (f x) (unFlip (fmap f (Flip xs))))

> instance ImplicitNat n => Monad (Flip Vec n) where
>   return  = comp Flip replicateImplicit
>   Flip xs >>= f = Flip (help xs (unFlip . f))
>     where
>       help :: Vec a m -> (a -> Vec b m) -> Vec b m
>       help Nil g = Nil
>       help (Cons x xs) g = Cons (vhead (g x)) (help xs (vtail . g))
>
>       vhead :: Vec a (Suc m) -> a
>       vhead (Cons x xs) = x
>
>       vtail :: Vec a (Suc m) -> Vec a m
>       vtail (Cons x xs) = xs

%endif

< newtype Flip f x y = Flip { unFlip :: f y x }
<
< instance pi (n :: Nat) . Monad (Flip Vec n) where
<   return         = comp Flip (replicate n)
<   Flip xs >>= f  = Flip (help xs (comp unFlip f))
<     where
<       help :: Vec a m -> (a -> Vec b m) -> Vec b m
<       help Nil          g = Nil
<       help (Cons x xs)  g = Cons (vhead (g x)) (help xs (comp vtail g))


\subsection{Type-level numbers}

I have already shown several examples of the use of type-level natural
numbers in measuring the lengths of vectors.  For many applications
involving measuring the sizes of datatypes, natural numbers suffice,
and they have an obvious inductive definition from zero and successor
constructors, as shown above.  Most Haskell libraries for type-level
numbers use naturals, as does the \TypeNats\ extension to GHC
\citep{diatchki:typenats}.

However, another choice is available: the integers.  This increases
expressivity as natural numbers can be recovered from integers using
inequality constraints (see
Subsection~\ref{subsec:inch:introduction:constraints}).
\DML\ \citep{xi2007} takes this choice.

The design considerations for a language extension are different to
those of a library.  There is no restriction to ad-hoc type-level
programming techniques.  Type inference may be easier for integers,
because they form an abelian group, allowing the unification algorithm
from Chapter~\ref{chap:units} to be used.

Moreover, there are some use cases that rely on negative as well as
positive integers, such as implementing a library for units of
measure.  Given a fixed set of base units, a derived unit can be
represented by its integer exponents: for example, metres per second
$(\mathbf{m/s})$ could be represented by $1$ as the exponent of
metres, $-1$ as the exponent of seconds and $0$ as the exponent of
other base units.  The NumType library of
\citet{buckwalter2009:numtype} is one of the few libraries to support
negative numbers for exactly this reason.  In
Chapter~\ref{chap:applications}, units of measure are developed using
the \inch\ system.

\citet{zenger1997} describes a Haskell-like language with types
indexed by polynomials over the complex numbers. Gr\"{o}bner basis
techniques can then be used to solve constraints. This is an
interesting choice of constraint domain, but does not quite match most
of the examples, which expect integers or natural numbers. This may
lead to overly permissive type-checking (if constraints with no
integer solution can be solved in $\mathbb{C}$) or failures to deduce
desired properties (for example, $n > 0$ does not imply $n \ge 1$).

The prototype implementation of the \inch\ language supports a kind
|Integer| of integers, plus a kind |Nat| of natural numbers that is
treated as syntactic sugar for |Integer| with an inequality
constraint.  I will focus on the addition of $\Pi$-types, rather than
numeric constraint solving, however.


\subsection{Supported operations}

Closely connected to the choice of numbers to represent is the
signature of operations that are available on them.  Addition is a
must for any nontrivial use of type-level numbers, even just appending
vectors.  If negative integers are permitted, then subtraction is also
useful.  If not, it is less clear what meaning (if any) to give
subtraction; though there are several options \citep{runciman1989},
perhaps it is easiest to require types to be rewritten to avoid it.

With just addition (and perhaps subtraction) one can express
multiplication by constants and many useful linear properties, while
remaining within the theory of Presburger arithmetic.  This theory is
decidable \citep[translated by \citet{stanisfer1984}]{presburger1930},
so complete constraint solving is feasible.  It should not be
dismissed out of hand, as many useful examples can be expressed in
this fragment.

Diatchki's \TypeNats\ extension includes addition, multiplication and
exponentiation on natural numbers, but omits their (partial) inverses.
This leads to interesting challenges in designing a suitable
constraint solver that is powerful enough to handle common constraints
but also allows the user to supply proofs.

Xi's constraint solver for \DML\ handles only linear constraints,
though his formalism allows for more complex numeric expressions, and
he mentions the possibility of postponing nonlinear constraints in the
hope that they will become linear and hence solvable.  In his
subsequent work on the \ATSlang\ programming language
\citep{xi2003:ats}, he argues for the combination of programming and
theorem proving to allow the user to supply proofs of difficult
constraints.


\subsection{Constraints}
\label{subsec:inch:introduction:constraints}

When working with GADTs or type families, it is frequently useful to
add equality constraints to qualified types; indeed GADTs are
implemented using equality constraints on constructors that are made
available by pattern-matching.  Similarly, equality and inequality
constraints are useful for type-level numbers.

The encoding of propositional equality in type theory
\citep{nordstrom1990:programming-mltt} can be translated into \Haskell\ thus
(writing $(\sim)$ for built-in equality constraints):

> data Id m n where
>   Refl :: m ~ n => Id m n
>
> elimEq :: forall a m n . Id m n -> (m ~ n => a) -> a
> elimEq Refl x = x

One could abstract |a| over an index in the definition of
|elimEq|, giving

> elimEq' ::  forall (a :: t -> *) m n . Id m n -> a m -> a n
> elimEq' Refl x = x

but since Haskell's type-level function space lacks first-class
$\lambda$-abstraction, it is easier to work in the former style, using
equality rather than abstraction.

A decision procedure that produces a witness to the equality can be
given by

< decideEq :: pi (m n :: Integer) -> Maybe (Id m n)

or even

< decideEq' :: pi (m n :: Integer) -> Either (Id m n) (Id m n -> Void)

where negation is expressed as a function to the type |Void| with no
constructors. This encoding of negation is not entirely satisfactory
in a non-total language, however, since all types are inhabited.

Alternatively, a function to compare two integers can be given a
rank-2 type:

< ifEq :: pi (m n :: Integer) -> (m ~ n => a) -> a -> a

In the third argument, the assumption that |m| and |n| are equal is
available to the typechecker.  The kind of continuation-passing style
demonstrated by |ifEq| is frequently useful to introduce additional
hypotheses or eliminate existential type variables, showing the need
for a system that integrates type-level data with arbitrary-rank
polymorphism.  Of course, it also makes use of Haskell's laziness and
the corresponding ease of writing control operators.

Going beyond equalities, inequality constraints $(<, \le, >, \ge)$ are
useful in order to express weak bounds.  For example, they allow safe
projection from a vector:

< index :: forall (m :: Nat) . pi (n :: Nat) -> n < m => Vec a m -> a
< index Zero     (Cons x xs) = x
< index (Suc n)  (Cons x xs) = index n xs

Similar techniques can be used to create a safe array library that
eliminates runtime bounds checks, as \citet{xi1998:eliminating} taught
us.

When used in a quantifier, the natural number kind imposes a
constraint on the bound variable: |pi (n :: Nat) . t| translates to
|pi (n :: Integer) . 0 <= n => t|.  This is similar to (though simpler
and less expressive than) \DML's notion of a \scare{subset sort}
\citep{xi1998:thesis}, which allows a new sort to be formed by
restricting an existing sort with some constraints.\footnote{
  A \DML\ sort is similar to a \Haskell\ kind, but
  restricted to terms in the index language $\Lang$.}


\subsubsection{Learning by testing}

A crucial feature for working with type-level data is the ability to
perform type-refining dynamic tests, enabling \quo{learning by
  testing} \citep{altenkirch2005}.  Dependently typed programming
languages typically exploit dependent pattern matching and techniques
such as views \citep{mcbride2004:view-from-the-left}.  Dependent
pattern matching is supported by \inch, as in the |replicate| example.

A small extension to Haskell's notation for guards is useful.  I use
curly braces to mark a guard, written in the constraint language, that
refines the type of the corresponding branch.  For example, the |ifEq|
function can be implemented as:\footnote{Here |~| is the equality type
  constraint, |==| the runtime equality test and |=| the Haskell
  syntax for a definition!}

< ifEq :: pi (m n :: Integer) -> (m ~ n => a) -> a -> a
< ifEq m n x y  | {m == n}   = x
<               | otherwise  = y

The runtime behaviour of such expressions is straightforward: drop the
curly braces to obtain the usual guard.  If-expressions can be handled
in a similar way.


\subsubsection{Helping the constraint solver}

Given an incomplete constraint solver, what can the user do if a
program is rejected because a true constraint was not solved by the
system?  Sometimes it may be possible to extend the type signature by
quantifying over the additional constraint, requiring callers to prove
it; eventually a caller may be reached that supplies concrete values
for variables, so the constraint is easily checked.  However, in some
cases it may not be possible to quantify over the required hypothesis,
for example if the function pattern-matches on a GADT introducing
local constraints.

One possibility is to supply additional information to the typechecker
using a higher-rank function.  For example, a term for commutativity
of multiplication

< commutes :: forall (m n :: Integer) -> (m * n ~ n * m => a) -> a

would allow the user to write |commutes m n x| in place of an
expression |x| that depends on the assumption |m * n ~ n * m|.  The
quantification over |m| and |n| is explicit, even though they are
erased at runtime.  This is necessary because the typechecker will not
be able to choose appropriate arguments.

A trusted library of properties could be implemented as \scare{unsafe}
coercions.  If the variables were available at runtime (quantified
over by $\Pi$ rather than $\forall$), such properties could be
\scare{proved} by writing a recursive function to perform the
necessary induction, but in a partial language this function must be
executed at runtime in order to ensure type safety, which is likely to
be undesirable.
