% -*- mode: Latex;-*-

%include mylhs2TeX.lhs

%format :*: = ","

\newcommand{\congdcasepremisehack}{[[Gam |- eta0 :prf alt0 ~~ alt'0]] \;\dots\; [[Gam |- etan :prf altn ~~ alt'n]]}

%if False

> {-# LANGUAGE TypeFamilies, KindSignatures, DataKinds, PolyKinds,
>              TypeOperators, GADTs #-}
> import Prelude hiding (Integer, replicate)

> type a :*: b = '(a, b)

%endif

\renewcommand{\SchTel}{\Delta}

\chapter{A language of \evidence}
\label{chap:evidence}

In this chapter, I describe the \evidence\ language, suitable as an
intermediate language for a Haskell compiler.  The next chapter will
describe how to elaborate \inch\ terms into \evidence\ terms.  The
language presented here is based on \SystemFC, the core language of
GHC\footnote{\SystemFC\ has developed over time; the main versions are
  discussed in Subsection~\ref{subsec:evidence:related-work}.}, with
modifications inspired by dependent type theory to support the new
features of \inch\ and make the presentation uniform.

One reason for compiling via an intermediate language, rather than
directly to a low-level language, is to ensure correctness.  It is
analogous to the use of an easily checked kernel type theory in a
proof assistant such as \Coq.  Typechecking intermediate language code
is straightforward, as expressions encode their own typing
derivations, and everything is fully explicit.  Terms can be checked
after elaboration and during optimisation, leading to early detection
of compiler bugs.

A key inspiration for this chapter is the work of
\citet*{weirich2012:down-with-kinds}.  Like them, I adopt the
dangerous-sounding rule $[[*]] : [[*]]$, so the kind of types
classifies itself.  To a dependent type theorist, this instantly
suggests paradox,\footnote{The 1971 type theory of
  \citet{martin-loef1975:itt-predicative, martin-loef1998:itt} was
  inconsistent for this reason.}  but the system will permit general
recursion at the type level in any case, so the potential paradox is
irrelevant.  There is no hope of proving strong normalisation in
general, but the usual subject reduction and progress properties are
maintained.  The system does include a logic of equality, and this
must be kept consistent, which can be achieved by keeping it weak.
Coercions encode the exact amount of computation to be done, so there
is no risk that typechecking an evidence term will fail to terminate.
Moreover, \quo{the point of writing a proof in a strongly normalizing
  calculus is that you don't need to normalize it}.\footnote{A saying
  of Randy Pollack, quoted by \citet{altenkirch2005}.}  There is no
need to compute coercions, whereas if coercions could be bogus, they
would need to be normalised before being relied upon to coerce values.

The main feature that the \evidence\ language adds to previous
versions of \SystemFC\ is $\Pi$-types, allowing types to depend on a
limited fragment of \scare{shared} runtime expressions.  To enable a
compact presentation of the system, I abstract over the possible
\scare{phases} of quantification and typing judgments, and write a
single set of typing rules covering both types and terms.  This
highlights the common structure and avoids repetition.  For example, a
single application rule replaces a multitude of rules for applying one
sort of expression to another.

Moreover, a single syntax and type system for type and term-level
constructs allows them to have a common operational semantics, in the
usual style of dependent type theory.  This is a fundamental
difference in perspective from \SystemFC.  It leads to the replacement
of type families (that are axiomatically defined and lacking
operational behaviour) with honest-to-goodness case analysis.
Type-level functions are then mere recursive definitions.  There is no
$\lambda$-abstraction at the type level, and type-level functions must
be saturated (fully applied), so the language of types is essentially
first-order and elaboration is as simple as possible.

Unlike type families, type-level functions as I define them do not
support case analysis on types or the open world assumption.  The two
are not necessarily mutually exclusive.  One could certainly imagine a
system in which type families and true type-level (or shared type- and
term-level) functions are both available.

In Subsection~\longref{subsec:inch:dependent-functions}, I gave the
example of the |replicate| function: 

< replicate :: pi (n :: Nat) -> a -> Vec a n
< replicate Zero     _ = Nil
< replicate (Suc n)  x = Cons x (replicate n x)

This uses its natural number argument both statically (as it occurs in
the type) and dynamically (for pattern-matching at runtime).  It can
be seen as a single shared function that makes sense at the type level
and the term level.

For comparison, here is the same thing implemented using a type family
and term-level singletons, the alternative to $\Pi$-types discussed in
Subsection~\ref{subsec:inch:dependent-functions}.\footnote{The
  |Replicate| type family is rejected by GHC 7.6, because it involves
  a promoted GADT.  It is forbidden by the system of
  \citet{weirich2012:down-with-kinds}, which does not permit the
  result kind of a type family to depend on its arguments, but this
  may not be a fundamental restriction.}

%if False

> data Vec a n where
>   Nil   :: Vec a Zero
>   Cons  :: a -> Vec a n -> Vec a (Suc n)

> data SingNat n where
>   SingZero  :: SingNat Zero
>   SingSuc   :: SingNat n -> SingNat (Suc n)

> replicate :: SingNat n -> a -> Vec a n
> replicate SingZero     _  = Nil
> replicate (SingSuc n)  x  = Cons x (replicate n x)

%endif

< type family Replicate (n :: Nat) (x :: a) :: Vec a n
< type instance Replicate Zero     _ = Nil
< type instance Replicate (Suc n)  x = Cons x (Replicate n x)
<
< replicateSing :: SingNat n -> a -> Vec a n
< replicateSing SingZero     _  = Nil
< replicateSing (SingSuc n)  x  = Cons x (replicateSing n x)

The type family version can be defined directly on the kind of natural
numbers, but the term-level version must use a singleton copy to
pattern-match at runtime.  The connection between the term and
type-level functions has been lost.

In the sequel, I introduce the syntax of the \evidence\ language
(\ref{sec:evidence:syntax}), discuss the key role that phase
distinctions play (\ref{sec:evidence:phase}) and give the type system
for the language (\ref{sec:evidence:type-system}).  I then define its
operational semantics and prove subject reduction
(\ref{sec:evidence:operational-semantics}).  Proving progress takes a
little more work (\ref{sec:evidence:consistency}).  Finally, I define
a runtime erasure operation that removes types and coercions
(\ref{sec:evidence:erasure}) and conclude with a discussion of
possible extensions, related systems and future work
(\ref{sec:evidence:discussion}).


\section{Syntax}
\label{sec:evidence:syntax}

In this section, I present the syntax for the \evidence\ language.  It
may be worth skipping quickly through this on first reading, and
returning to clarify details of the syntax.
Figure~\ref{fig:evidence:fortran} shows the naming conventions in use
in this chapter.

Figure \ref{fig:evidence:grammar-contexts} gives the syntax of
signatures and contexts.  The signature $[[Sig]]$ contains global
top-level symbols that may appear in expressions, including type
constructors $[[DT]]$, data constructors $[[K]]$, functions $[[F]]$
and axioms $[[C]]$.  The context or telescope $[[Gam]]$, $[[Tel]]$
contains variables bound locally.  Contexts will later be generalised
to metacontexts $[[MCx]]$, which include metavariables for use in
elaboration (discussed in Chapter~\ref{chap:elaboration}).

The common syntax of expressions is shown in
Figure~\ref{fig:evidence:grammar-things}.  Unifying the syntax avoids
redundancy, as there are unique forms for abstraction, application and
quantification, and it simplifies the operational semantics.  In
Section~\ref{sec:evidence:phase}, I will explain the use of phases
$[[phase]]$, $[[altphase]]$ to distinguish the different roles of
types, coercions and terms.  Saturated function applications
$[[F(vec)]]$ are syntactically distinguished from normal application.

For the sake of familiarity, Figure~\ref{fig:evidence:subgrammars}
gives subgrammars of $[[thing]]$ for type expressions $[[tau]],
[[upsilon]], [[kap]]$, coercions $[[gam]], [[eta]]$, runtime terms
$[[e]]$ and shared terms $[[sht]]$.  Variables are accounted for by a
single production but I will frequently write $[[a]], [[b]]$ for type
variables, $[[c]]$ for coercion variables and $[[x]], [[y]], [[z]]$
for term variables.  Propositions $[[phi]]$ are a subgrammar of types
that represent quantified equations.

\Citet{deBruijn1991:telescopic} showed that working with telescopes of
bindings $[[Tel]]$, and vectors of expressions $[[vec]]$ corresponding
to them, rather than single bindings and single substitution, is often
a significant simplification.  I write $[[tyvec]]$ for a vector
containing type expressions.

%% Previous work on kind polymorphism \citep{yorgey2012:promotion} had
%% separate binding forms in case branches for kind variables, type
%% variables, coercion variables and term variables, while
%% \citet{weirich2012:down-with-kinds} reduced this to a telescope of
%% type/coercion variables and separately bound term variables.  I
%% complete the identification by recording term variables in
%% telescopes, where they belong.

\begin{figure}
\begin{multicols}{2}
\begin{tabular}{ll}
$[[a]], [[b]]$                    & type variable \\
$[[c]]$                           & coercion variable \\
$[[e]]$                           & expression \\
$[[F]]$                           & function \\
$[[i]], [[j]], [[k]], [[l]], [[m]], [[n]]$ & integer \\
$[[er]]$                          & erased runtime term \\
$[[val]]$                         & value expression \\
$[[x]], [[y]], [[z]]$             & term variable \\
$[[C]]$                           & coercion axiom \\
$[[DT]]$                          & type constructor \\
$[[H]]$                           & rigid constructor \\
$[[K]]$                           & data constructor \\
$[[gam]], [[eta]]$                & coercion \\
$[[vec]]$                         & vector of expressions \\
$[[sht]]$                         & shared term \\
$[[id]]$                          & identity substitution \\
\end{tabular}
\columnbreak

\begin{tabular}{ll}
$[[kap]]$                         & kind \\
$[[\]]$                           & abstraction \\
$[[tyval]]$                       & value type \\
$[[thing]]$                       & expression \\
$[[tau]], [[upsilon]]$            & type \\
$[[phi]]$                         & proposition \\
$[[tyvec]]$                       & vector of type expressions \\
$[[telco]]$                       & telescoped coercion \\
$[[Gam]], [[Tel]]$                & context (telescope) \\
$[[/\]]$                          & abstraction \\
$\Pi$                             & dependent function space \\
$[[Sig]]$                         & signature \\
$[[typhase]]$                     & type phase \\
$[[phase]], [[altphase]]$         & phase \\
$[[nontyphase]]$                  & non-type phase \\
\end{tabular}
\end{multicols}
\caption{Naming conventions}
\label{fig:evidence:fortran}
\end{figure}


\begin{figure}
\shortgrammar{Sig,Gam,phase,typhase,nontyphase}
\caption{Grammar of signatures, contexts and phases}
\label{fig:evidence:grammar-contexts}
\end{figure}


\begin{figure}
\longgrammar{thing,H,evi}
\shortgrammar{vec,telco,dXXcase,alt}
\caption{Grammar of expressions}
\label{fig:evidence:grammar-things}
\end{figure}

\begin{figure}
\longgrammar{tau,gam,e,sht}
\shortgrammar{phi,tyvec}
\caption{Subgrammars of type expressions, coercions and terms}
\label{fig:evidence:subgrammars}
\end{figure}


\FloatBarrier
\section{Phase distinctions and promotion}
\label{sec:evidence:phase}

Existing work by \citet{yorgey2012:promotion} on \SystemFCpro, which
extends \SystemFC\ with type-level data, is based around the idea of
\scare{promoting} datatypes to the kind level and data constructors to
the type level.  By a fortuitous coincidence, some terms turn out to
be well-kinded type expressions, but there is no formal relationship
between well-typed terms and well-kinded types.  Not all datatypes can
be promoted, since the kind system is more restrictive than the type
system, although work is underway to change this
\citep{weirich2012:down-with-kinds}.

Adding $\Pi$-types to a system with \FCpro-like promotion is possible,
adding yet more abstraction and application forms, and another typing
judgment.  However, factoring out the common structure makes the
relationships between the phases clear.  This is particularly true
when it comes to the operational semantics: rather than trying to
juggle separate rules for runtime terms, shared terms and type
expressions, I can instead give a single system that covers them all.
Of course, the purpose of the phase distinction is maintained: type
expressions and coercions are erased at runtime, as discussed in
Section~\ref{sec:evidence:erasure}.

The \evidence\ language distinguishes between \demph{phases} given by
\longgrammar{phase}

There is a single typing judgment, annotated by the phase at which it
holds.  Phases occur on quantifiers, $\lambda$-abstractions and
context bindings, to indicate the phase at which variables are bound,
and on applications, to indicate the phase of the quantifier.  This
means that the typing rules have a single rule for each construct,
rather than a whole host of similar rules.  It is not essential to
unify these concepts; one might choose to present the phases
separately.  The $\prfphase$ phase must sometimes be distinguished, in
order to ensure it remains consistent.  In particular, it cannot admit
case analysis or recursive functions.

The phase annotations on typing judgments will justify the subgrammars
given in Figure~\ref{fig:evidence:subgrammars}, as whenever an
expression $[[thing]]$ is well-typed at phase $[[phase]]$, it will
belong to the subgrammar corresponding to $[[phase]]$.

The single syntax for quantifiers $[[phase a : tau . upsilon]]$
subsumes universal quantification and the runtime function space:
|forall a : tau . upsilon| becomes $[[all a : tau . upsilon]]$ and
$[[tau -> upsilon]]$ becomes $[[dyn x : tau . upsilon]]$.  The latter
is never dependent, however, as the typing rules ensure $[[x]]$
cannot be used in $[[upsilon]]$, so I will often write the familiar
syntax instead.

Similarly, the single syntax for abstractions
$[[/\ a :phase tau . thing]]$ subsumes $\lambda$-abstraction over
terms and $\Lambda$-abstraction over type expressions.  Again, I will
write the more familar $[[\ x : tau . e]]$ instead of
$[[/\ x :dyn tau . e]]$, but this is merely syntactic sugar. 
Abstractions may occur only at phase $[[dyn]]$ or $[[prf]]$:
there is no type-level $\lambda$-abstraction.



\subsection{The access policy}
\label{subsec:evidence:access-policy}

The fortuitous coincidence that some terms are also well-kinded type
expressions now turns into a solid metatheoretic property: all
well-typed shared terms are both well-typed runtime terms and
well-kinded type expressions.  The \scare{access policy} relation
$[[phase in altphase]]$ expresses when things at one phase can be used
at another.  This is a partial order, defined by the following Hasse
diagram:\footnote{So $[[pi in all]]$ and $[[pi in dyn]]$, while
  $[[prf]]$ is lonely.}
\medskip
\begin{center}
\begin{tikzpicture}[node distance = 2cm]
  \node (all)  at (0,0) {$[[all]]$};
  \node [below left of=all] (prf) {$[[prf]]$};
  \node [below right of=all] (pi) {$[[pi]]$};
  \node [above right of=pi] (dyn) {$[[dyn]]$};
  \draw (pi)  -- (all);
  \draw (pi)  -- (dyn);
\end{tikzpicture}
\end{center}
\medskip

The typing rule for variables (see
Figure~\ref{fig:evidence:thing-typing})
\displayrule{\noimplicitbreaks{\inchdruletyXXvar{}}}
uses this relation: any variable bound at phase $[[phase]]$ is
accessible at phase $[[altphase]]$.  A key result
(Lemma~\ref{lem:evidence:phase-inclusion}) extends this to show that
if a typing judgment holds at phase $[[phase]]$, and
$[[phase in altphase]]$, then it holds at phase $[[altphase]]$.


\subsection{Promoted data constructors}

Where does promotion fit in to this system?  The constructor
$[[Just]]$ has type $[[all a : *, dyn x : a [> Maybe a]]$, so it
seemingly expects a static and a runtime argument.  We want to be
able to use it at the type level with static arguments, so that
$[[Just * Bool]]$ has type $[[Maybe *]]$.  Thus the application rule
\displayrule{\noimplicitbreaks{\inchdruletyXXapp{}}}
calculates the phase $[[phase oo altphase]]$ at which to check the
argument from the phase $[[phase]]$ of the quantification and the
phase $[[altphase]]$ at which the expression is being checked.  The
\demph{relativisation} operator $[[phase oo altphase]]$,
pronounced \scare{$[[phase]]$ for $[[altphase]]$}, is defined by

\begin{center}
\begin{tabular}{c||cccc}
$[[oo]]$  & $[[dyn]]$ & $[[pi]]$  & $[[all]]$ & $[[prf]]$ \\
\hline                                                    
$[[dyn]]$ & $[[dyn]]$ & $[[pi]]$  & $[[all]]$ & $[[all]]$ \\
$[[pi]]$  & $[[pi]]$  & $[[pi]]$  & $[[all]]$ & $[[all]]$  \\
$[[all]]$ & $[[all]]$ & $[[all]]$ & $[[all]]$ & $[[all]]$ \\
$[[prf]]$ & $[[prf]]$ & $[[prf]]$ & $[[prf]]$ & $[[prf]]$ \\
\end{tabular}
\end{center}

When checking a runtime term, the phase of the typing judgment is
$[[dyn]]$, and $[[phase oo dyn]]$ is just $[[phase]]$, so
arguments to runtime functions must be of the phase stated in their
type.  However, when checking in a static context, the argument must
be known statically.  This causes implicit promotion:
$[[dyn oo all = all]]$ means that
$[[Just *]] :^{[[all]]} [[dyn x : * . Maybe *]]$ can be applied
to $[[Bool]] :^{[[all]]} [[*]]$.
Since $[[dyn notin all]]$ and $[[dyn notin phase oo all]]$ for
all $[[phase]]$, there is no way that a variable at phase $[[dyn]]$
can be used in a type expression at phase $[[all]]$.

I will usually omit the annotation on applications, writing
$[[thing thing']]$ instead of $[[thing {phase} thing']]$, since it is
easily recovered from the type of $[[thing]]$.  It is useful for
defining erasure as an operation on syntax rather than on typing
derivations in Section~\ref{sec:evidence:erasure}.


\subsection{Promoted functions}
\label{subsec:evidence:functions}

The |(+)| function is useful in terms, but appears also in the type of
|append| for vectors.  Therefore, the \evidence\ language introduces a
new style of \scare{shared} functions, which may occur in types and
terms.

Shared functions may appear as arguments at phase $[[pi]]$, so type
safety will require that reduction (in the operational semantics for
shared terms) implies propositional equality (in the language of
coercion proofs).  An easy way to achieve this is to give a consistent
operational semantics at all phases, rather than the different
semantics of term-level functions and type families possible in
Haskell.  The operational semantics will be given in
Section~\ref{sec:evidence:operational-semantics}.

Crucially, shared functions applications $[[F(vec)]]$ must be
saturated, to distinguish function application from normal
application.  This retains the injectivity of type-level application
from \SystemFC, and avoids introducing type-level
$\lambda$-abstractions, which would complicate type inference.

The signature $[[Sig]]$ contains function declarations
$[[phase F SchTel : kap]]$ that record the phase of the function, the
telescope $[[Tel]]$ of arguments, and the resulting type $[[kap]]$,
which may depend on $[[Tel]]$.  For example, the $[[(+)]]$ function is
declared at phase $[[pi]]$ (because it can be used in runtime terms
and in type expressions) with telescope $[[dyn x : Nat, dyn y : Nat]]$
and result type $[[Nat]]$.  I will write
$[[x]] + [[y]]$ instead of $[[(+)(x, y)]]$.

Function definitions $[[phase F SchTel : kap = thing]]$ are separate
from declarations, because the body $[[thing]]$ may call $[[F]]$
recursively.  They are expanded eagerly, with a call-by-name
semantics, and any pattern matching must be performed by explicit case
expressions (as discussed in the
Subsection~\ref{subsec:evidence:dcase}).

Since functions are not guaranteed to terminate, they may not appear
at phase $[[prf]]$, which needs to be kept consistent.  This means
that type safety will not depend on strong normalisation of functions
used in types, although they might lead to non-termination of type
inference for the source language, just as with type families in
\Haskell.  Of course, it is possible to impose conditions that
guarantee termination for a class of programs, as in \Agda.

Consider the type of the function

< vsplitAt :: forall a (n :: Nat) . pi (m :: Nat) -> Vec (m+n) a -> (Vec m a, Vec n a)
< vsplitAt Zero     xs           = (Nil, xs)
< vsplitAt (Suc m)  (Cons x xs)  = (Cons x ys, zs)
<   where (ys, zs) = vsplitAt m xs

This type applies the function |(+)| to arguments at phases $[[all]]$
and $[[pi]]$ respectively, building a result at phase $[[all]]$.  As
with promoted constructors, this is possible due to the
relativisation operator, applied to the function's telescope by the
rule
\displayrule{\noimplicitbreaks{\inchdruletyXXfn{}}}
Phases act on telescopes, written $[[Tel oo altphase]]$, thus:
\inchfundefnTeloo{} This operation will also be used in the typing
rule for dependent case branches, so the arguments to the constructor
will be available statically.


\subsection{Dependent case analysis}
\label{subsec:evidence:dcase}

The |replicate| and |vsplitAt| functions rely on dependent pattern
matching: case analysis on the |Nat| argument establishes that the
result is type-correct.  That is, it allows \scare{learning by
  testing} \citep{altenkirch2005}.  Recall the |replicate| example,
reformulated to use a dependent case expression:

< replicate :: forall a :: * . pi n :: Nat -> a -> Vec a n
< replicate n x = dcase n of
<                   Zero   -> Nil
<                   Suc m  -> Cons x (replicate m x)

In the |Zero| branch, |Nil| needs to have type |Vec a n|; this is
possible because a local constraint |n ~ Zero| is brought into scope.
Similarly, in the |Suc| branch, a local constraint |n ~ Suc m| is
available.  In general, each branch can make use of the information
that the scrutinee is equal to the matched constructor.

This resembles a GADT pattern match (see
Subsection~\longpref{subsec:inch:gadts}).  Indeed the singleton
construction makes use of GADTs to encode dependent pattern matching.
The crucial difference is that here the constraint is not an implicit
argument to the data constructor, as with GADTs, but is separately
brought into scope by the dependent case expression.\footnote{Of
  course, a GADT may appear as the scrutinee type in a dependent case
  expression.}

The $[[dcase]]$ construct of the \evidence\ language supports
dependent case analysis.  In the typing rule for dependent case
branches, an additional variable is brought into scope: a proof
that the scrutinee is equal to the matched constructor.  The scrutinee
must be well-typed at phase $[[all]]$, since it will appear in an
equality type.  This is ensured by checking it at phase
$[[pi oo altphase]]$ where $[[altphase]]$ is the phase of the case
expression; the access policy gives $[[pi oo altphase in all]]$.
A non-dependent $[[case]]$ construct is also available, allowing
runtime expressions to appear as scrutinees.

Thus the body of |replicate| could be translated into the
\evidence\ term

< dcase n of
<   Zero (c Tprf n ~ Zero)             -> Nil a n c
<   Suc (m Tpi Nat, c Tprf n ~ Suc m)  -> Cons a n m x (replicate(a, m, x)) c

where the types of the constructors, after the GADT translation, are:

< Nil   :  (a Tall *, n Tall Nat, c Tprf n ~ Zero) -> Vec a n
< Cons  :  (a Tall *, n Tall Nat, m Tall Nat,
<               x Tdyn a, xs Tdyn Vec a m, c Tprf n ~ Suc m) -> Vec a n

The mechanism for reconstructing the implicit arguments will be
discussed in Chapter~\ref{chap:elaboration}.  Note that the recursive
call to |replicate| uses an alternative syntax, with a comma-separated
vector of arguments, to emphasise the fact that it is a fully-applied
shared function (see Subsection~\ref{subsec:evidence:functions}).



\section{Type system}
\label{sec:evidence:type-system}

The \evidence\ type system consists of the following judgments:
\vspace*{-1em}
\begin{center}
\begin{tabular}{ll}
$[[Sig |- sig]]$              & $[[Sig]]$ is a valid signature \\
$[[Gam |- ctx]]$              & $[[Gam]]$ is a valid context \\
$[[Gam |- thing :altphase kap]]$ & $[[thing]]$ has type $[[kap]]$ at phase
                                   $[[altphase]]$ in context $[[Gam]]$ \\
$[[Gam |- alt :altphase upsilon -> tau]]$
  & $[[alt]]$ is a case branch with scrutinee type $[[upsilon]]$,
    result type $[[tau]]$ \\
$[[Gam |- alt :altphase (sht : upsilon) -> tau]]$
  & $[[alt]]$ is a dependent case branch, scrutinee $[[sht]] : [[upsilon]]$,
    result $[[tau]]$ \\
$[[Gam |- vec : Tel]]$        & $[[vec]]$ is a vector in $[[Tel]]$ \\
$[[Gam |-tc telco : Tel]]$    & $[[telco]]$ is a telescoped coercion with
                                    domain $[[Tel]]$ \\
\end{tabular}
\end{center}
All judgments except $[[Sig |- sig]]$ are implicitly parameterised
by a signature $[[Sig]]$.


\subsection{Well-formed signatures and contexts}

Figure~\ref{fig:evidence:context} defines the signature and context
well-formedness judgments.  These check that each declared name is
fresh (written $\#$) and well-typed in the appropriate sense, and that
it is introduced at suitable phase.  The signature $[[Sig]]$ contains
global top-level definitions: type constructors $[[DT]]$, data
constructors $[[K]]$, functions $[[F]]$ and axioms $[[C]]$.  The
context $[[Gam]]$ binds variables.

Type constructors are always static, whereas data constructors may be
static, dynamic or shared (but not proofs).  A \Haskell-style datatype
declaration corresponds to a single type constructor and a number of
data constructors.  \SystemFC\ encodes datatypes in the same way,
although my use of telescopes $[[Tel]]$ to collect type and term
bindings represents a slight simplification.  For GADT data
constructors, the return type is an application of the type
constructor to variables, but the telescope will include constraints
on the variables.

As discussed in Subsection~\ref{subsec:evidence:functions}, functions
$[[F]]$ are separated into declarations $[[phase F SchTel : kap]]$ and
definitions $[[phase F SchTel : kap = thing]]$, with the declaration
appearing before the definition in the signature, in order to permit
general recursion.  They have a telescope $[[SchTel]]$ of parameters,
which the result type $[[kap]]$ may depend on.  Function applications
will always be saturated (written $[[F(vec)]]$ where $[[vec]]$ is a
vector in $[[SchTel]]$).

Axioms $[[prf C : phi]]$ assert that all closed instances of
the proposition $[[phi]]$ hold.  For example, the proposition
$[[all a : Nat, all b : Nat [> (a + b) ~ (b + a)]]$
asserts that addition is commutative, but this fact is not otherwise
derivable as a coercion (because the proof language does not permit
induction).  Adding this as an axiom makes it available
when generating evidence for equalities.  Since the exact form of
proofs is unimportant, much like in Observational Type Theory
\citep{altenkirch2007:observational-equality-now}, any consistent
axiom may be added without affecting computation.

In contexts, the validity rules require that the type of each variable
is well-kinded.  They distinguish between coercion variables $[[c]]$
and other variables $[[a]]$, because the type of a coercion variable
must be syntactically a proposition $[[phi]]$ rather than an arbitrary
type $[[kap]]$, for technical reasons in the consistency proof.


\begin{figure}
\inchdefnsig{}
\inchdefnctx{}
\caption{Validity of signatures and contexts}
\label{fig:evidence:context}
\end{figure}

\subsection{Well-typed terms}

\begin{figure}
\inchdefntype{}
\inchdefnalt{}
\inchdefndalt{}
\caption{Typing rules}
\label{fig:evidence:thing-typing}
\end{figure}

Figure~\ref{fig:evidence:thing-typing} defines the expression typing
judgment $[[Gam |- thing :altphase kap]]$, meaning that $[[thing]]$ is
an expression of type $[[kap]]$ when checked at phase $[[altphase]]$.
The same judgment is given additional rules in
Figure~\ref{fig:evidence:coercion-typing}, as discussed in the next
subsection.  The variable, application and function rules were
introduced in Section~\ref{sec:evidence:phase}.

Type constructors $[[DT]]$ and data constructors $[[K]]$ are available
as declared in the signature.  In addition, there are two built-in
constants: $[[*]]$ (the kind of types) and heterogeneous equality
$[[(~)]]$.  I will write the equality relation infix, using the
syntactic sugar introduced in Subsection~\ref{subsec:evidence:sugar}.

The rule for casts $[[thing |> gam]]$ explicitly changes the type of
$[[thing]]$ using the coercion $[[gam]]$.  This replaces the
conversion rule, which would prevent decidability of typechecking
since type expressions are not strongly normalising.  Casting a proof
uses a separate rule, described in the next subsection.

Abstractions $[[/\ a :phase kap . thing]]$ are available at phases
$[[nontyphase]] \in \{ [[dyn]], [[prf]] \}$, but may not appear
directly in types (at phase $[[all]]$ or $[[pi]]$).

Case expressions were discussed in
Subsection~\ref{subsec:evidence:dcase}.  They may not occur in proofs,
since nontermination might result.  Case branches are checked using
two auxiliary judgments, $[[Gam |- alt :phase upsilon -> tau]]$ and
$[[Gam |- alt :phase (sht : upsilon) -> tau]]$, meaning that the
branch $[[alt]]$ matches a scrutinee of type $[[upsilon]]$ and returns
an expression of type $[[tau]]$ at phase $[[phase]]$.  The second
judgment makes an extra assumption, that the scrutinee is equal to
$[[sht]]$, available in the branch.


\subsection{Well-typed coercions}

\begin{figure}
\inchdefnev{}
\caption{Well-typed coercions}
\label{fig:evidence:coercion-typing}
\end{figure}

\begin{figure}
\inchfundefnalteq{}
\inchfundefnteleq{}
\caption{Evidence for equality of case branches}
\label{fig:evidence:alteq}
\end{figure}

\begin{figure}
\inchdefnevderivable{}

\begin{align*}
[[<tau>]] &\quad\mapsto\quad
  [[resp nil nil tau]]
\\
[[sym gam]] &\quad\mapsto\quad
  [[<tau1> |> resp ((kap1, kap2, kind gam), (tau1, tau2, gam))
                   (all a : *, all b : a)
                   (b ~ tau1)]]
\\
[[gam1 ; gam2]] &\quad\mapsto\quad
  [[gam1 |> resp ((kap2, kap3, kind gam2), (tau2, tau3, gam2))
                 (all a : *, all b : a)
                 (tau1 ~ b)]]
\\
[[cong dyn eta gam]] &\quad\mapsto\quad
  [[resp ((tau1, tau2, eta), (upsilon1, upsilon2, gam))
         (all a : *, all b : *)
         (a -> b)]]
\\
[[conga dyn gam eta]] &\quad\mapsto\quad
  \inchkw{resp}\, (([[kap1]], [[kap2]], [[lft (kind gam)]]),
                  ([[upsilon1]], [[upsilon2]], [[rgt (kind gam)]]),
\\
 &\qquad\qquad\qquad\qquad
                  ([[tau1]], [[tau2]], [[gam]]),
                  ([[tau1']], [[tau2']], [[eta]]))
\\
 &\qquad\qquad\qquad
     [[(all a : *, all b : *, all x : (a -> b), all y : a)]]
     \;[[(x y)]]
\\
[[nth i gam]] &\quad\mapsto\quad
  \inchkw{right} (\underbrace{\inchkw{left} \ldots \inchkw{left}}_{n-i ~\text{times}} \, [[gam]])
  \quad\text{where $[[</ taui // i/>]]$ and $[[</ upsiloni // i />]]$
             have $[[n]]$ elements}
\end{align*}
\caption{Derivable rules for coercions}
\label{fig:evidence:derivable}
\end{figure}

Figure~\ref{fig:evidence:coercion-typing} adds rules for well-typed
coercions to the typing judgment of
Figure~\ref{fig:evidence:thing-typing}.  Thus variables,
applications and abstractions are available for coercions as well as
other expressions.  Coercions have a specialised version of the
cast rule $[[gam |> eta]]$, which ensures that the result of the 
cast is syntactically a proposition $[[phi']]$.

The coercion syntax includes the general-purpose congruence rule
$[[resp telco Tel tau]]$,\footnote{It is sometimes useful to optimise
  coercions (such as replacing a coercion whose subterms are all
  reflexive with a direct appeal to reflexivity).  This is possible
  with the $\inchkw{resp}$ formulation, but may be easier if all the
  structural rules are introduced separately.} making various
structural rules derivable by asserting that
$[[ [lefts telco/Tel] tau ~ [rights telco/Tel] tau]]$.  In particular,
it means that reflexivity, symmetry, transitivity and congruence for
dynamic functions are all derivable rules, as shown in
Figure~\ref{fig:evidence:derivable}.

Making congruence an explicit coercion form avoids the need to prove
its admissibility (called the \scare{lifting theorem} in previous work
on \SystemFC) and reduces the number of structural rules required.
The system is proof-irrelevant so the exact
form of the coercion language is unimportant.  The formulation given
here is not general enough to prove the congruence rules for
application ($[[conga typhase gam eta]]$ and
$[[conga prf gam (eta1, eta2)]]$), quantification
($[[cong phase eta gam]]$) and case analysis
($[[cong d_case gam </ etai // i />]]$), so these must be present
explicitly.\footnote{A more general congruence rule,
  allowing local parameterisation in the telescope, could be used to
  remove these.}

The congruence rule for case analysis relies on the auxiliary
definitions in Figure~\ref{fig:evidence:alteq} for computing the
equality proposition between two case branches.  The operation
$[[Tel <~> Tel']]$ combines two telescopes that bind corresponding
variables, but may assign them types that are only propositionally
equal.  It produces a single telescope that
quantifies over variables of both types and a proof of their equality.
Equality between two case branches $[[alt ~~ alt']]$ takes the
proposition that the branch results are equal and quantifies over the
combined telescope.

Just like in \SystemFC, injectivity rules $[[lft gam]]$ and
$[[rgt gam]]$ allow decomposition of an equation between
applications or non-dependent function spaces.
Instantiation rules $[[gam@eta]]$ and $[[gam@(eta1, eta2)]]$
play a similar role for dependent quantifications.

As in the work of \citet{weirich2012:down-with-kinds}, heterogeneous
equality uses the \scare{$\Sigma$-interpretation} in which an equation
between expressions of different kinds implies that the kinds
themselves are equal.  This is witnessed by the $[[kind gam]]$
coercion.  Also present in their work and Observational Type Theory is
the coherence rule $[[coh gam eta]]$, which states that casts do not
change the identity of an expression.

New in the \evidence\ language is the $[[step tau]]$ rule, making a
redex equal to its reduct.  Thus the operational semantics, given by
the $\xrightarrow{\mathrm{kpush} }$ relation to be
defined in Section~\ref{sec:evidence:operational-semantics}, is
embedded in the propositional equality.  The presence of
$\inchkw{step}$ constructors means that the
computation necessary to typecheck a term is finite.


\subsection{Vectors and telescoped coercions}

\begin{figure}
\inchdefnsubst{}
\inchdefntelco{}
\inchfundefnlefts{}
\inchfundefnrights{}
\caption{Vectors and telescoped coercions}
\label{fig:evidence:subs-telco}
\end{figure}

Figure~\ref{fig:evidence:subs-telco} gives the rules for vectors and
telescoped coercions.  A \define{vector} $[[vec]]$ contains
expressions that can be substituted for a telescope $[[Tel]]$.  Thus
each expression in the vector must be checked at the appropriate
phase, with the type determined by substituting for the preceding
telescope.

Equality of types $[[(~)]]$ extends to equality of
vectors.  A \define{telescoped coercion} $[[telco]]$ represents two
vectors ($[[lefts telco]]$ and $[[rights telco]]$) along with proofs
of equality for the type expressions they contain.  Thus it consists
of pairs of type expressions plus a coercion between them
$[[(tau, upsilon, gam)]]$, and pairs of terms $[[(e, e')]]$ or
coercions $[[(gam, gam')]]$.  No proof of equality is needed for
runtime terms because they cannot appear in types; no proof is needed
for coercions because the system is proof-irrelevant.


\subsection{Syntactic sugar}
\label{subsec:evidence:sugar}

\begin{figure}
\begin{align*}
[[thing thing']] &\quad\mapsto\quad
  [[thing {phase} thing']]
  \quad\text{ where } [[Gam |- thing :altphase phase a : tau . upsilon]]
\\
[[thing vec]] &\quad\mapsto\quad
  \begin{cases}
    [[thing]]               &\text{ if } [[vec = nil]] \\
    [[(thing vec') thing']] &\text{ if } [[vec = vec', thing']]
  \end{cases}
\\[\jot]
[[tau -> upsilon]] &\quad\mapsto\quad
  [[dyn x : tau . upsilon]]
\\
[[\ x : tau . e]] &\quad\mapsto\quad
  [[/\ x :dyn tau . e]]
\\[\jot]
[[(tau1 : kap1) ~ (tau2 : kap2)]] &\quad\mapsto\quad
  [[(~) kap1 kap2 tau1 tau2]]
\\
[[tau1 ~ tau2]] &\quad\mapsto\quad
  [[(~) kap1 kap2 tau1 tau2]]
  \quad\text{ where } [[Gam |- tau1 :all kap1]]
  \text{ and } [[Gam |- tau2 :all kap2]]
\end{align*}
\caption{Syntactic sugar}
\label{fig:evidence:sugar}
\end{figure}

Some convenient abbreviations are given in
Figure~\ref{fig:evidence:sugar}.
Just as \SystemFC\ formally distinguishes between type, term and
coercion application, so applications $[[thing {phase} thing']]$ carry
a phase, but this is easily recoverable from the type of $[[thing]]$,
so I will usually omit it.  The presence of phase annotations on
applications allows the erasure operation
(Section~\ref{sec:evidence:erasure}) to be defined on the syntax of
terms, rather than on typing derivations, but it is otherwise harmless
to omit the annotations.  I will write the application of an
expression to a vector $[[thing vec]]$.

Since dynamic variables cannot occur in type expressions, thanks to
the phase distinction, the function space $[[dyn x : tau . upsilon]]$
may be written $[[tau -> upsilon]]$, as there is no possibility of
$[[x]]$ occurring in $[[upsilon]]$.  The familiar notation
$[[\ x : tau . e]]$ is used for inhabitants of this function space.



\FloatBarrier
\subsection{Meta-theoretic properties}

I will now prove some results for working with telescopes, the usual
weakening and substitution lemmas, and a more liberal form of the
substitution lemma required for subject reduction.  Where proofs have
been omitted, they are by induction on derivations.  Writing a vector
of arguments instead of a single argument for an application is
justified by the first lemma, which I will often use implicitly.

\begin{lemma}
\label{lem:evidence:vector-args}
Suppose $[[Gam |- thing :phase Tel [> tau]]$.  Then
$[[Gam |- thing vec :phase [vec/Tel] tau]]$ if and only if
$[[Gam |- vec : Tel oo phase]]$.
\end{lemma}


\begin{lemma}
\label{lem:evidence:tcsubs}
If $[[Gam |-tc telco : Tel]]$ then $[[Gam |- lefts telco : Tel]]$
and $[[Gam |- rights telco : Tel]]$.
\end{lemma}


\begin{lemma}[Weakening]
\label{lem:evidence:weakening}
Let $[[J]]$ be an arbitrary judgment.  If $[[> Gam, Gam' |- J]]$ and
$[[Gam, Tel |- ctx]]$ where the variables in $[[Tel]]$ and $[[Gam']]$
are distinct, then $[[> Gam, Tel, Gam' |- J]]$.
\end{lemma}


To prove the substitution lemma, I must show that judgments are
preserved under phase increases following the access policy, as
described in Subsection~\ref{subsec:evidence:access-policy}.

\begin{lemma}[Phase inclusion]
\label{lem:evidence:phase-inclusion}
Suppose $[[phase in altphase]]$.
\begin{enumerate}[(a)]
\item If $[[Gam |- thing :phase kap]]$ then
    $[[Gam |- thing :altphase kap]]$.
%% \item If $[[Gam |- alt :phase upsilon -> tau]]$ then
%%     $[[Gam |- alt :altphase upsilon -> tau]]$.
%% \item If $[[Gam |- alt :phase (sht : upsilon) -> tau]]$ then
%%     $[[Gam |- alt :altphase (sht : upsilon) -> tau]]$.
\item If $[[Gam |- vec : Tel oo phase]]$ then
    $[[Gam |- vec : Tel oo altphase]]$.
\item If $[[Gam |-tc telco : Tel oo phase]]$ then
    $[[Gam |-tc telco : Tel oo altphase]]$.
\end{enumerate}
\end{lemma}

\begin{proof}
By induction on derivations, following from the use of the access
policy $[[phase in altphase]]$ for the variable rule, the
right-monotonicity of $[[oo]]$ for application, and the transitivity
of $[[phase in altphase]]$ for case analysis.
\end{proof}


\begin{lemma}[Substitution]
\label{lem:evidence:substitution}
Suppose $[[Gam |- vec : Tel]]$ and let $[[Gam']]$ be a telescope.
\begin{enumerate}[(a)]
\item If $[[Gam, Tel, Gam' |- ctx]]$ then
      $[[Gam, [vec/Tel] Gam' |- ctx]]$.
\item If $[[Gam, Tel, Gam' |- thing :phase kap]]$ then
      $[[Gam, [vec/Tel] Gam' |- [vec/Tel] thing :phase [vec/Tel] kap]]$.
%% \item If $[[Gam, Tel, Gam' |- alt :phase tau -> upsilon]]$ then
%%       $[[Gam, [vec/Tel] Gam' |- [vec/Tel] alt :phase [vec/Tel] tau -> [vec/Tel] upsilon]]$.
%% \item If $[[Gam, Tel, Gam' |- alt :phase (sht : tau) -> upsilon]]$ then \\
%%       $[[Gam, [vec/Tel] Gam' |- [vec/Tel] alt :phase ([vec/Tel] sht : [vec/Tel] tau) -> [vec/Tel] upsilon]]$.
\item If $[[Gam, Tel, Gam' |- vec' : Tel']]$ then
      $[[Gam, [vec/Tel] Gam' |- [vec/Tel] vec' : [vec/Tel] Tel']]$.
\item If $[[Gam, Tel, Gam' |-tc telco : Tel']]$ then
      $[[Gam, [vec/Tel] Gam' |-tc [vec/Tel] telco : [vec/Tel] Tel']]$.
\end{enumerate}
\end{lemma}

\begin{proof}
By induction on derivations.  The interesting case is for variables in
$[[Tel]]$.  Here $[[vec]]$ contains an expression that is well-typed
at the phase of the variable, and
Lemma~\ref{lem:evidence:phase-inclusion} means it is well-typed at the
phase at which the variable is used.
\end{proof}


To prove subject reduction in the presence of promotion, I will need a
more liberal substitution lemma
(Lemma~\ref{lem:evidence:substitution-at-phase}), where the vector
being substituted inhabits $[[Tel oo phase]]$ rather than $[[Tel]]$.
This depends on the fact that if a typing judgment holds at phase
$[[phase]]$, then it still holds when the $[[oo]][[phase]]$ operator
is applied to part of the context.  However, a straightforward
inductive proof of this property fails, due to the phase change in the
application rule.  Instead, I must prove a more general property
relating the phases involved
(Lemma~\ref{lem:evidence:context-for-phase}), using the \scare{relevance}
relation $[[phase cares4 altphase]]$ defined in
Figure~\ref{fig:evidence:cares}.

\begin{figure}[t]
\inchdefnphasecares{}
\vspace*{-2em}
\caption{Relevance relation}
\label{fig:evidence:cares}
\end{figure}


\begin{lemma}
\label{lem:evidence:caring}
If $[[phase cares4 altphase]]$ and $[[phase' in altphase]]$ then
$[[phase' oo phase in altphase]]$.
\end{lemma}


\begin{lemma}[Context for phase]
\label{lem:evidence:context-for-phase}
Suppose $[[phase cares4 altphase]]$.
\begin{enumerate}[(a)]
\item If $[[Gam, Tel, Gam' |- ctx]]$ then
  $[[Gam, Tel oo phase, Gam' |- ctx]]$.
\item If $[[Gam, Tel, Gam' |- thing :altphase kap]]$ then
  $[[Gam, Tel oo phase, Gam' |- thing :altphase kap]]$.
\item If $[[Gam, Tel, Gam' |- vec : Tel' oo altphase]]$ then
  $[[Gam, Tel oo phase, Gam' |- vec : Tel' oo altphase]]$.
\item If $[[Gam, Tel, Gam' |-tc telco : Tel' oo altphase]]$ then
  $[[Gam, Tel oo phase, Gam' |-tc telco : Tel' oo altphase]]$.
\end{enumerate}
\end{lemma}

\begin{proof}
By induction on derivations.  In the variable case, if
$[[phase' x : kap :<: Tel]]$ and $[[phase' in altphase]]$, then
$[[phase' oo phase in altphase]]$ by Lemma~\ref{lem:evidence:caring}.
Thus the variable rule still applies.
For application at phase $[[phase']]$, the argument is well-typed at
phase $[[phase' oo altphase]]$, and
$[[phase cares4 phase' oo altphase]]$ by definition, so the result
follows by induction.
\end{proof}


\begin{lemma}[Substitution at phase]
\label{lem:evidence:substitution-at-phase}
Suppose $[[Gam |- vec : Tel oo phase]]$ and fix $[[Gam']]$.
\begin{enumerate}[(a)]
\item If $[[Gam, Tel, Gam' |- ctx]]$ then
      $[[Gam, [vec/Tel] Gam' |- ctx]]$.
\item If $[[Gam, Tel, Gam' |- thing :phase kap]]$ then
      $[[Gam, [vec/Tel] Gam' |- [vec/Tel] thing :phase [vec/Tel] kap]]$.
\item If $[[Gam, Tel, Gam' |- vec' : Tel' oo phase]]$ then
      $[[Gam, [vec/Tel] Gam' |- [vec/Tel] vec' : [vec/Tel] Tel' oo phase]]$.
\item If $[[Gam, Tel, Gam' |-tc telco : Tel' oo phase]]$ then
      $[[Gam, [vec/Tel] Gam' |-tc [vec/Tel] telco : [vec/Tel] Tel' oo phase]]$.
\end{enumerate}
\end{lemma}

\begin{proof}
In each case, Lemma~\ref{lem:evidence:context-for-phase} gives that
$[[> Gam, Tel, Gam' |- J]]$ implies
$[[> Gam, Tel oo phase, Gam' |- J]]$ (by reflexivity of $[[cares4]]$).
Then the result follows from Lemma~\ref{lem:evidence:substitution}.
\end{proof}


Each judgment has associated sanity conditions, giving admissible
rules:

\begin{lemma}[Sanity conditions]
\label{lem:evidence:sanity}
Let $[[Sig]]$ be the implicit signature.
$$\begin{array}{rcl}
[[Gam |- ctx]]              &\text{implies} &[[Sig |- sig]] \\
[[Gam |- thing :phase tau]] &\text{implies} &[[Gam |- tau :all *]] \text{~and~}
                                             [[Gam |- ctx]] \\
[[Gam |- vec : Tel]]        &\text{implies} &[[Gam |- ctx]] \\
[[Gam |-tc telco : Tel]]    &\text{implies} &[[Gam |- ctx]] \\
\end{array}$$
\end{lemma}

\begin{proof}
By induction on derivations, using the preceding results.
Consider the application rule as an example:
\displayrule{\inchdruletyXXapp{}}
Induction on the first premise gives
$[[Gam |- phase a : kap1 . kap2 :all *]]$, so
$[[Gam, phase a : kap1 |- kap2 : all *]]$ by inversion.  Then
Lemma~\ref{lem:evidence:substitution-at-phase} gives
$[[Gam |- [thing'/a] kap2 :all *]]$.
\end{proof}



\section{Operational semantics}
\label{sec:evidence:operational-semantics}

\begin{figure}
\inchdefnstep{}
\inchdefnkpushstep{}
\caption{Operational semantics for shared terms}
\label{fig:evidence:operational-semantics}
\end{figure}

In this section, I will give a small-step operational semantics for
expressions.  The reduction rules are given in
Figure~\ref{fig:evidence:operational-semantics}.  These are
essentially the rules of \SystemFC\ \citep{sulzmann2007}, with the
addition of function definitions and dependent case analysis.  The
other novelty is that the rules apply to type expressions as well as
terms.

The syntax of \define{values} $[[val]]$ and \define {value types}
$[[tyval]]$ is:
\shortgrammar{val,tyval}
A value type is a value that has kind $[[*]]$ at phase $[[all]]$ (so
$\lambda$-abstraction is excluded).  In the usual \SystemFC\ fashion,
expressions reduce to values that may be wrapped in a coercion, so
there are rules to push coercions out of the way when they would
otherwise prevent reduction.  Of particular note is the push rule for
the scrutinee of a case expression, described in
Subsection~\ref{subsec:evidence:kpush}.

The same rules apply to phases $\allphase$, $\piphase$ and
$\dynphase$, but coercions (at phase $\prfphase$) are not evaluated.
For type expressions, evidence that the redex is equal to the reduct
may be required.  The usual practice in dependent type theory is to
build reduction into the definitional equality, but here there is no
guarantee that reduction will terminate, so explicit coercions are
required to retain decidability of typechecking.  The $\inchkw{step}$
coercion provides the necessary evidence:
$$\inchdruleevXXstep{}$$ 
The second premise is only to ensure that the relevant sanity
property, that $[[tau ~ tau']]$ is well-kinded, does not depend on
subject reduction.

Computing an expression can change the type of a surrounding
construction to something provably equal but not syntactically
identical.\footnote{In Type Theory, definitional equality
  includes computation, so this problem does not arise.}  For example,
suppose $[[F]] : [[pi a : tau . upsilon]]$ and $[[thing ---> sht]]$,
then $[[F(thing)]] : [[ [thing/a] upsilon]]$ but
$[[F(sht)]] : [[ [sht/a] upsilon]]$.  It is not straightforward to
construct the coercion manipulations required to preserve the type,
especially where there is a telescope of arguments, though the
$\inchkw{resp}$ congruence can be used to prove the required
equations.  I take a simpler approach.  By giving a call-by-name
semantics to shared functions and lifting case analysis to the type
level, I avoid the need for reduction in an argument position.

In the rule for dependent case analysis, when the scrutinee
takes a step, the branches must be coerced so that they remain type
correct, since their types depend on a proof that the scrutinee is
equal to the relevant constructor.  Define coercion of a branch
$[[alt |> gam]]$ by
\inchfundefndaltcast{}
so that
$[[Gam |- alt :phase (sht : upsilon) -> tau]]$ and
$[[Gam |- gam :prf FAKE sht ~ FAKE sht']]$ implies
$[[Gam |- alt |> gam :phase (sht' : upsilon) -> tau]]$.



\subsection{The push rule for scrutinees}
\label{subsec:evidence:kpush}

Each push rule has a similar form: given an expression with a coerced
value that blocks reduction, push the coercion deeper into the term.
Coerced data constructors may block reduction if they appear as the
scrutinee of a case expression, so a rule is needed to push the
coercion inside the arguments of the data constructor.
For example, suppose $[[Gam |- gam :prf Maybe Bool ~ Maybe a]]$ and
consider the scrutinee $[[(Just Bool True) |> gam]]$.  Pushing the
coercion inside the arguments produces $[[Just a (True |> rgt gam)]]$,
an applied constructor, so the case expression can reduce.

The push rule for scrutinees is formulated as an extra reduction step,
available when evaluating the scrutinee of a case expression, as shown
in Figure~\ref{fig:evidence:operational-semantics}.  It is not
available elsewhere as this would lead to nondeterminism: in
particular, terms like $[[(K |> gam) thing]]$ could reduce in two
different ways.

Given a coerced data constructor
$[[K </ taui // i /> vec |> gam]]$, where
$[[Gam |- gam :prf DT </ taui // i /> ~ DT </ upsiloni // i />]]$
and
$[[Sig :>: phase K : </ all ai : kapi // i />, Tel [> DT </ ai // i />]]$,
each $[[taui]]$ needs to be replaced with $[[upsiloni]]$ and the
elements of the vector $[[vec]]$ coerced appropriately.  The
telescoped coercion
$[[</ (taui, upsiloni, nth i gam) // i />]]$ is formed for
$[[</ all ai : kapi // i />]]$, then extended by $[[vec]]$ in
$[[Tel]]$ to produce a telescoped coercion
$[[</ (taui, upsiloni, nth i gam) // i />, telco]]$ in
$[[</ all ai : kapi // i />, Tel]]$ such that
$[[</ upsiloni // i />, rights telco]]$ is the new
vector of arguments for $[[K]]$.

Recall that a telescoped coercion $[[telco]]$ represents two vectors
in some telescope $[[Gam]]$, given by $[[lefts telco]]$ and
$[[rights telco]]$, plus proofs that they are equal.  If $[[Tel]]$ is
a telescope extending $[[Gam]]$ and $[[vec]]$ is a vector in
$[[ [lefts telco/Gam] Tel]]$, then
$[[telco' = telco : Gam << vec : Tel]]$
is such that $[[telco, telco']]$ is a telescoped coercion in
$[[Gam, Tel]]$, and $[[lefts telco' = vec]]$.
The telescoped coercion extension operation is defined thus:
\vspace*{-0.5em}
\begin{inchfundefnblock}{[[telco : Gam << vec : Tel]]}{}
\inchfunclause{[[telco : Gam << nil : nil]]}
              {[[nil]]}
\inchfunclause{[[telco : Gam << (vec, tau) : (Tel, typhase a : kap)]]}
              {[[telco', (tau, tau |> gam, sym (coh < tau > gam))]]}
\inchfunextraclause{\text{where } [[telco' = telco : Gam << vec : Tel]]}
\inchfunextraclause{\text{and } [[gam = resp (telco, telco') (Gam, Tel) kap]] }
\inchfunclause{[[telco : Gam << (vec, thing) : (Tel, nontyphase x : tau)]]}
              {[[telco', (thing, thing |> resp (telco, telco') (Gam, Tel) tau)]]}
\inchfunextraclause{\text{where } [[telco' = telco : Gam << vec : Tel]]}
\end{inchfundefnblock}

The point of this definition, upon which subject reduction will
depend, is:

\begin{lemma}[Telescoped coercion extension]
\label{lem:evidence:tcext}
Suppose that $[[Gam |-tc telco0 : Tel0]]$,
$[[Gam |- lefts telco0, vec : Tel0, Tel1]]$
and $[[telco1 = telco0 : Tel0 << vec : Tel1]]$.  Then 
$[[Gam |-tc telco0, telco1 : Tel0, Tel1]]$.
\end{lemma}

\begin{proof}
By induction on the definition of telescoped coercion extension. 
\end{proof}


\FloatBarrier
\subsection{Subject reduction}
\label{subsec:evidence:subject-reduction}

The point of all the work pushing coercions around is that subject
reduction is easy to prove.  It is enough to inspect the reduction
steps and verify that each one preserves the type up to syntactic
equality.

\begin{theorem}[Subject reduction]
\label{thm:evidence:subject-reduction}
The operational semantics preserves types: if
$[[Gam |- thing :phase tau]]$ and $[[thing kpush---> thing']]$ then
$[[Gam |- thing' :phase tau]]$.
\end{theorem}

\begin{proof}
By induction on the reduction step.  I consider some illustrative
cases.

For the $\beta$-reduction step
\displayrule{\inchdrulestepXXbeta{}}
inversion gives
$[[Gam |- (/\ a :phase kap . e) thing :dyn [thing/a] tau]]$,
so
$[[Gam |- /\ a :phase kap . e :dyn phase a : kap . tau]]$ and
$[[Gam |- thing :phase oo dyn kap]]$.  Then inversion on the first
premise gives $[[Gam, phase a : kap |- e :dyn tau]]$ and
substitution (Lemma~\ref{lem:evidence:substitution}) gives
$[[Gam |- [thing/a] e :dyn [thing/a] tau]]$ as required.

If the scrutinee of a dependent case expression takes a step, its type
is preserved by induction, and the definition of coercion for case
branches ensures that the whole expression is well-typed (by the
substitution lemma).

For the dependent case analysis step
\displayrule{\inchdrulestepXXdcase{}}
from
$[[Gam |- dcase K tyvec vec of </ alti // i /> :phase tau]]$
inversion gives that
$[[Gam |- K tyvec vec :pi oo phase DT tyvec]]$ and
$[[Gam |- alti :phase (K tyvec vec : DT tyvec) -> tau]]$.
Suppose $[[K]]$ has type
$[[</ all aj : kapj // j />, Tel [> DT </ aj // j />]]$,
then
$[[Gam |- tyvec, vec : (</ all aj : kapj // j />, Tel) oo (pi oo phase)]]$
by Lemma~\ref{lem:evidence:vector-args}.  Now substitution gives that
$[[Gam |- vec, <K tyvec vec> : [tyvec / </ all aj : kapj // j />] Tel oo pi oo phase,
                                   prf c : K tyvec vec ~ K tyvec {Tel}]]$.
Inversion on the rule for case branches gives
$[[Gam, [tyvec / </ all aj : kapj // j />] Tel oo pi,
        prf c : K tyvec vec ~ K tyvec {Tel} |- thing :phase tau]]$
and applying Lemma~\ref{lem:evidence:substitution-at-phase} gives
$[[Gam |- [(vec, <K tyvec vec>)/Tel] thing :phase tau]]$.

For the scrutinee reduction step
\displayrule{\inchdrulestepXXkpush{}}
from
$[[Gam |-tc </ (taui, upsiloni, nth i gam) // i /> : </ all ai : kapi // i />]]$
and
$[[Gam |- </ taui // i />, vec : </ all ai : kapi // i />, Tel oo phase]]$,
Lemma \ref{lem:evidence:tcext} gives
$[[Gam |-tc </ (taui, upsiloni, nth i gam) // i />, telco : </ all ai : kapi // i />, Tel oo phase]]$.
Hence Lemma~\ref{lem:evidence:tcsubs} implies that
$[[Gam |- </ upsiloni // i />, rights telco : </ all ai : kapi // i />, Tel oo phase]]$
and so
$[[Gam |- K </ upsiloni // i /> rights telco :phase DT </ upsiloni // i />]]$.
\end{proof}


\section{Consistency and progress}
\label{sec:evidence:consistency}

To prove progress, I must demonstrate the consistency
of closed terms in the $[[prf]]$ fragment, as the existence of a
coercion between dissimilar types would lead to stuck terms.  For
example, if $[[nil |- gam :prf Bool ~ (Bool -> Bool)]]$ then
$[[(True |> gam) False]]$ is well-typed but stuck.  I will prove
consistency as a corollary of a more general theorem, by defining
a compatibility relation between type expressions that implies they
have the same head constructor, and showing that provably equal
expressions are compatible.  Compatibility will require that
closed expressions reduce to head-normal forms with identical
outermost constructors and compatible subcomponents, if they terminate
at all.

Consistency and progress depend on the usual canonical forms lemma,
which is easy to prove thanks to the very restricted definitional
equality.

\begin{lemma}[Canonical forms]
\label{lem:evidence:canonical-forms}
If $[[val]]$ is a value and $[[Gam |- val :phase tau]]$ then $[[tau]]$
is a value type.  Moreover,
\begin{enumerate}[(a)]
\item If $[[tau = phase a : kap . upsilon]]$ then $[[val]]$ is of the
  form $[[/\ a :phase kap . e]]$ or $[[K vec]]$.
\item If $[[tau = DT tyvec]]$ then $[[val]]$ is of the form
  $[[K vec]]$. 
\item If $[[tau = *]]$ then $[[val]]$ is a value type.
\end{enumerate}
\end{lemma}

\begin{proof}
By induction on the typing derivation.
\end{proof}


\subsection{The definition of compatibility}

Given the reduction relation on types, obvious choices for
a type equivalence relation include joinability or the equivalence
closure of reduction.  These ensure that equivalent types have the
same head constructors, so would guarantee consistency.  However, they
are too strong: for example, there is a coercion between
$[[prf c : (DT1 ~ DT2) . DT1]]$ and $[[prf c : (DT1 ~ DT2) . DT2]]$
given by
$[[cong prf < DT1 ~ DT2 > (/\ prf c1 : DT1 ~ DT2, prf c2 : DT1 ~ DT2, prf c' : c1 ~ c2 . c1)]]$,
but these types are clearly not joinable if $[[DT1]]$ and $[[DT2]]$
are distinct constructors.

\citet{weirich2012:down-with-kinds} get round this problem by
restricting the well-typed coercions so that they cannot use
potentially inconsistent assumptions.  This is necessarily
over-restrictive, because there can be no decision procedure for
consistency of a set of assumptions.  A coercion between distinct
types can exist in an inconsistent context, and this does not endanger
consistency of the whole system.  Instead, I define compatibility on
closed types to ensure they have the same head constructors, and
extend it to open types by considering closed instances.  All types
are equivalent in an inconsistent context, since there are no closed
instances.  Thus the existence of a coercion between two types can
imply their compatibility.  This novel approach works well for the
\evidence\ language, where types have a well-defined operational
semantics; it would be interesting to see if it can be applied to
\SystemFC\ with type families.

The definitions and proofs in this section are rather technical, and
can safely be skipped by the casual reader.  The payoff comes in
Subsection~\ref{subsec:evidence:progress}: the \evidence\ language has
the progress and type safety properties.  I will present the structure
of the argument here, and defer the details of proofs to
Appendix~\ref{apx:proofs-evidence}.

I will define $[[Alive_k(phi)]]$ where $[[phi]]$ is a proposition and
$[[k]]$ is a natural number, to mean that $[[phi]]$ cannot be
falsified within $[[k]]$ steps.  A proposition \scare{really} holds if
the relation holds for all $[[k]]$.  This indexing ensures that the
relation is well-founded, and facilitates proof by induction on the
index, like a step-indexed logical relation.

\begin{definition}[Computational, coerced and structural type expressions]
A type expression is \define{computational} if it is a function
application $[[F(vec)]]$ or a case expression
$[[d_case tau of </ alti // i />]]$; \define{coerced} if it is a
coercion $[[tau |> gam]]$; otherwise it is \define{structural}.
\end{definition}

Roughly speaking, $[[Alive_k(tau ~ upsilon)]]$ means that if $[[tau]]$
and $[[upsilon]]$ are computational, they can both take a step and
remain related, whereas if they are structural, they both have the
same structure and the substructures are compatible.  Any coercions
are ignored (but must be between compatible types).  Moreover, the
kinds of the expressions must be compatible.

\begin{definition}[Compatibility]
\label{defn:evidence:twiddles}
Define $[[Alive_k(phi)]]$ inductively on $[[k]]$ , provided there
exists $[[gam]]$ such that $[[nil |- gam :prf phi]]$.  For such a
$[[gam]]$, I write $[[Alive_k(gam : phi)]]$ to mean that
$[[Alive_k(phi)]]$ holds.  The index $[[k]]$ represents the depth of
comparison to perform.  $[[Alive_{oh}(phi)]]$ holds for any
well-typed coercion.  For $k > 0$, $[[Alive_k(phi)]]$ is defined based
on $[[phi]]$.

If $[[phi]]$ equates two computational expressions, their reducts must
be compatible:
\begin{itemize}
\item
$[[Alive_k((tau1 : kap1) ~ (tau2 : kap2))]]$ for $[[tau1]]$
  and $[[tau2]]$ computational if
  $[[Alive_{k-un}(kap1 ~ kap2)]]$, $[[tau1 ---> upsilon1]]$,
  $[[tau2 ---> upsilon2]]$ and
  $[[Alive_{k-un}(upsilon1 ~ upsilon2)]]$.
\end{itemize}

If $[[phi]]$ equates two structural expressions, these must be the
same structure and the subcomponents must be compatible:
\begin{itemize}
\item $[[Alive_k((H : kap) ~ (H : kap))]]$ if $[[Alive_{k-un}(kap ~ kap)]]$;
\item $[[Alive_k((tau1 {phase} upsilon1 : kap1)
               ~ (tau2 {phase} upsilon2 : kap2))]]$
      for $[[phase /= prf]]$
      if $[[Alive_{k-un}(kap1 ~ kap2)]]$, $[[Alive_k(tau1 ~ tau2)]]$
      and $[[Alive_k(upsilon1 ~ upsilon2)]]$;
\item $[[Alive_k((tau1 {prf} eta1 : kap1) ~ (tau2 {prf} eta2 : kap2))]]$
      if $[[Alive_{k-un}(kap1 ~ kap2)]]$, $[[Alive_k(tau1 ~ tau2)]]$,
      $[[Alive_{k-un}(eta1 : phi1)]]$ and $[[Alive_{k-un}(eta2 : phi2)]]$;
\item $[[Alive_k(tau1 -> upsilon1 ~ tau2 -> upsilon2)]]$
      if $[[Alive_k(tau1 ~ tau2)]]$ and
      $[[Alive_k(upsilon1 ~ upsilon2)]]$;
\item $[[Alive_k(typhase a1 : kap1 . tau1 ~ typhase a2 : kap2 . tau2)]]$
      if $[[Alive_k(kap1 ~ kap2)]]$ and for all
      $l < k$,
      $[[Alive_{l}((upsilon1 : kap1) ~ (upsilon2 : kap2))]]$ implies
      $[[Alive_{l}([upsilon1/a1] tau1 ~ [upsilon2/a2] tau2)]]$.
\item $[[Alive_k(prf c1 : phi1 . tau1 ~ prf c2 : phi2 . tau2)]]$ 
      if $[[Alive_k(phi1 ~ phi2)]]$ and for all
      $l < k$,
      $[[Alive_{l}(gam1 : phi1)]]$ and 
      $[[Alive_{l}(gam2 : phi2)]]$ imply
      $[[Alive_{l}([gam1/c1] tau1 ~ [gam2/c2] tau2)]]$.
\end{itemize}

If one side is structural and the other is computational, the
computational expression must reduce to a compatible structure:
\begin{itemize}
\item $[[Alive_k(tau1 ~ tau2)]]$ where $[[tau1]]$ is structural and
  $[[tau2]]$ is computational if $[[tau2 ---*> upsilon]]$ where
  $[[upsilon]]$ is structural or coerced and $[[Alive_k(tau1 ~ upsilon)]]$;
\item $[[Alive_k(tau1 ~ tau2)]]$ where $[[tau1]]$ is computational and
  $[[tau2]]$ is structural if $[[tau1 ---*> upsilon]]$ where
  $[[upsilon]]$ is structural or coerced and $[[Alive_k(upsilon ~ tau2)]]$.
\end{itemize}

If either side is coerced, the coercion must be between compatible
types and the underlying expressions must be compatible:
\begin{itemize}
\item $[[Alive_k(tau1 |> eta ~ tau2)]]$ if $[[Alive_k(tau1 ~ tau2)]]$
  and $[[Alive_{k-un}(eta : kap1 ~ kap2)]]$;
\item $[[Alive_k(tau1 ~ tau2 |> eta)]]$ where $[[tau1]]$ is not
  coerced if $[[Alive_k(tau1 ~ tau2)]]$ and
  $[[Alive_{k-un}(eta : kap1 ~ kap2)]]$.
\end{itemize}

Now the definition of compatibility is extended to quantified
equations, by taking closed instances:
\begin{itemize}
\item $[[Alive_k(typhase a : kap . phi)]]$ if for all $l < k$,
  $[[Alive_{l}((tau : kap) ~ (tau : kap))]]$ implies
  $[[Alive_{l}([tau/a] phi)]]$;
\item $[[Alive_k(prf c : phi' . phi)]]$ if for all $l < k$,
  $[[Alive_{l}(eta : phi')]]$ implies
  $[[Alive_{l}([eta/c] phi)]]$;
\item $[[Alive_k(dyn x : tau . phi)]]$ if $[[Alive_k(phi)]]$.
\end{itemize}
\end{definition}


This definition extends naturally to closed telescoped coercions,
requiring that all the coercions are between compatible types.

\begin{definition}
Define $[[Alive_k(telco : Tel)]]$ where $[[nil |-tc telco : Tel]]$ by
\begin{itemize}
\item $[[Alive_k(nil : nil)]]$ always;
\item $[[Alive_k(telco, (tau, upsilon, gam) : Tel, typhase a : kap)]]$
  if $[[Alive_k(telco : Tel)]]$ and $[[Alive_k(gam : tau ~ upsilon)]]$;
\item $[[Alive_k(telco, (eta, eta') : Tel, prf c : phi)]]$ if
  $[[Alive_k(telco : Tel)]]$ and both
  $[[Alive_{k-un}(eta : [lefts telco/Tel] phi)]]$ and
  $[[Alive_{k-un}(eta' : [rights telco/Tel] phi)]]$;
\item $[[Alive_k(telco, (e, e') : Tel, dyn x : kap)]]$
  if $[[Alive_k(telco : Tel)]]$.
\end{itemize}
\end{definition}

For consistency and progress, the signature $[[Sig]]$ must not contain
any inconsistent axioms or malformed types (as they would invalidate
consistency), or any undefined runtime functions (as they would
invalidate progress).  These conditions are encapsulated in the
following definition.

\begin{definition}[Good declaration and signature]
\label{def:evidence:good}
A signature $[[Sig]]$ is \define{good} if all the entries in $[[Sig]]$
are good, where:
\begin{itemize}
\item An axiom $[[prf C : phi]]$ is good if $[[Alive_k(phi)]]$ and
  $[[Alive_k(phi ~ phi)]]$ for all $[[k]]$.
\item A constructor $[[phase H : tau]]$ is good if
  $[[Alive_k(tau ~ tau)]]$ for all $[[k]]$.
\item A static function declaration $[[typhase F SchTel : kap]]$ is good if
  it has a unique corresponding definition $[[typhase F SchTel : kap = tau]]$
  in $[[Sig]]$, such that
  $[[Alive_k(telco : Tel)]]$ implies
  $[[Alive_k([lefts telco/Tel] tau ~ [rights telco/Tel] tau)]]$.
\item A dynamic function declaration $[[dyn F SchTel : kap]]$ is
  always good, since it cannot occur in types.
\end{itemize}
\end{definition}

From now on I will implicitly assume that the signature $[[Sig]]$ is
good.


\subsection{Properties of compatibility}

I now prove that compatibility is a partial equivalence relation on
types, that it respects computation and is a congruence.  It is
reflexive on well-typed expressions, but to prove this I must show
that all well-typed coercions are compatible, which is the main result
in the following section.


\begin{lemma}[Symmetry]
\label{lem:evidence:alive-sym}
If $[[Alive_k(tau ~ upsilon)]]$ then $[[Alive_k(upsilon ~ tau)]]$.
\end{lemma}

\begin{proof}
By inversion on the definition.  It is clear that every case is
symmetric.
\end{proof}


\begin{restatable}[Transitivity]{lemma}{lemEvidenceAliveTrans}
\label{lem:evidence:alive-trans}
If $[[Alive_k(tau ~ upsilon)]]$ and $[[Alive_k(upsilon ~ kap)]]$
then $[[Alive_k(tau ~ kap)]]$.
\end{restatable}

\begin{proof}
By induction on $[[k]]$ and inversion on $[[Alive_k(phi)]]$.  For
details, see Appendix~\longref{apx:proofs:alive-trans}.
\end{proof}


In the usual step-indexed fashion, decreasing the step index preserves
the relation, because strictly less of the expressions' structures are
compared.

\begin{enumlemma}[Downward closure]
\label{lem:evidence:downward-closure}
\item If $[[Alive_{k+un}(phi)]]$ then $[[Alive_k(phi)]]$.
\item If $[[Alive_{k+un}(telco : Tel)]]$ then $[[Alive_k(telco : Tel)]]$.
\end{enumlemma}

\begin{proof}
Part (a) is by induction on $[[k]]$ and inversion on
$[[Alive_{k+un}(phi)]]$.  Part (b) follows from part (a) by structural
induction on $[[telco]]$.
\end{proof}


To show that the $\inchkw{step}$ coercion preserves compatibility, use
the following:

\begin{restatable}[Reduction preserves compatibility]{lemma}{lemEvidenceAliveReduction}
\label{lem:evidence:alive-reduction}
If $[[tau kpush---> upsilon]]$ and $[[Alive_k(tau ~ tau)]]$ then
$[[Alive_{k-un}(tau ~ upsilon)]]$.
\end{restatable}

\begin{proof}
By induction on $[[k]]$ and the reduction step
$[[tau kpush---> upsilon]]$.  For details, see
Appendix~\longref{apx:proofs:alive-reduction}.
\end{proof}



The definition of compatibility makes it a congruence for structural
expressions and coercions.  I must prove that it is a congruence for
case analysis.

\begin{restatable}[Congruence for case analysis]{lemma}{lemEvidenceCongCase}
\label{lem:evidence:cong-case}
If $[[Alive_k(FAKE sht ~ FAKE sht')]]$ and
$[[Alive_k(alti ~~ alti')]]$ for all $[[i]]$, then
$[[Alive_k(d_case FAKE sht of </ alti // i />
         ~ d_case FAKE sht' of </ alti' // i />)]]$.
\end{restatable}

\begin{proof}
By induction on $[[k]]$ and case analysis on $[[sht]]$ and
$[[sht']]$, using Lemma~\ref{lem:evidence:alive-reduction}.  For
details, see Appendix~\longref{apx:proofs:cong-case}.
\end{proof}


To show compatibility of the $[[kind gam]]$ coercion, which extracts a
proof that the kinds are equal from a proof that two types are equal,
I will need the following:

\begin{lemma}[Compatibility of kinds]
\label{lem:evidence:kind-equality}
If $[[Alive_k((tau1 : kap1) ~ (tau2 : kap2))]]$ holds, then
$[[Alive_{k-un}((kap1 : *) ~ (kap2 : *))]]$.
\end{lemma}

\begin{proof}
By induction on $[[k]]$ and inversion on $[[Alive_k(phi)]]$.
\end{proof}



\subsection{Well-typed coercions are compatible}

Finally, I can show that the existence of a coercion between types
implies their compatibility.  Consistency is then an immediate
corollary.  Crucially, the logical unsoundness of the type language,
due to the presence of general recursion and the paradoxical
$[[*]] : [[*]]$, does not affect the $[[prf]]$ fragment.  General
recursion is not available in coercions, and they may perform only a
finite amount of computation.

\begin{restatable}[Basic Lemma]{lemma}{lemEvidenceBasic}
\label{lem:evidence:basic} ~\\[-2em]
\begin{enumerate}[(a)]
\item\label{itm:evidence:basic:type}
  If $[[Gam |- tau :all kap]]$ then for all $[[k]]$, 
  $[[Alive_k(telco0 : Gam)]]$ implies
  $[[Alive_k([lefts telco0/Gam] tau ~ [rights telco0/Gam] tau)]]$.
\item\label{itm:evidence:basic:alt}
  If $[[Gam |- alt :all upsilon -> tau]]$ or
  $[[Gam |- alt :all (sht : upsilon) -> tau]]$ then for all
  $[[k]]$, $[[Alive_k(telco0 : Gam)]]$ implies
  $[[Alive_k([lefts telco0/Gam] alt ~~ [rights telco0/Gam] alt)]]$.
\item\label{itm:evidence:basic:coercion}
  If $[[Gam |- gam :prf phi]]$ then for all $[[k]]$,
  $[[Alive_k(telco0 : Gam)]]$ implies
  $[[Alive_k([lefts telco0/Gam] phi)]]$ and
  $[[Alive_k([rights telco0/Gam] phi)]]$.
%  $[[Alive_k([lefts telco0/Gam] phi ~ [rights telco0/Gam] phi)]]$.
\item\label{itm:evidence:basic:telco}
  If $[[Gam |-tc telco : Tel]]$ then for all $[[k]]$,
  $[[Alive_k(telco0 : Gam)]]$ implies
  $[[Alive_k([telco0/Gam] telco : Tel)]]$.
\end{enumerate}
\end{restatable}

\begin{proof}
By structural induction on typing derivations.  Note that $[[k]]$ is
quantified inside the inductive hypothesis.  For details, see
Appendix~\longref{apx:proofs:basic}.
\end{proof}


\begin{theorem}[Consistency]
\label{thm:evidence:consistency}
If $[[nil |- gam :prf (tyval0 : *) ~ (tyval1 : *)]]$ then $[[tyval0]]$
and $[[tyval1]]$ have the same head constructor (that is, either
$[[tyvali = phase ai : kapi . taui]]$ or $[[tyvali = H tyveci]]$).
\end{theorem}

\begin{proof}
This follows from the special case of
Lemma~\ref{lem:evidence:basic}(\ref{itm:evidence:basic:coercion})
where $[[Gam]]$ is empty, since
$[[Alive_un(tyval1 ~ tyval2)]]$ implies $[[tyval1]]$ and
$[[tyval2]]$ have the same head constructor, by definition.
\end{proof}


\subsection{Progress}
\label{subsec:evidence:progress}

Thanks to the consistency proof, progress is straightforward, as in
previous work.  Type safety is an immediate corollary.

\begin{theorem}[Progress]
\label{thm:evidence:progress}
If $[[nil |- e :dyn tau]]$ then either $[[e]]$ is a value, $[[e]]$ is
a coerced value or there is some $[[e']]$ such that $[[e ---> e']]$.
\end{theorem}

\begin{proof}
By structural induction on the typing derivation.  When a coerced
value prevents reduction, Theorem~\ref{thm:evidence:consistency}
ensures that the relevant push rule applies.
\end{proof}


\begin{corollary}[Type safety]
\label{cor:evidence:type-safety}
If $[[nil |- e :dyn tau]]$ and $[[e ---*> e']]$ then either $[[e']]$
is a value, $[[e']]$ is a coerced value or there is some $[[e'']]$
such that $[[e' ---> e'']]$.
\end{corollary}



\section{Erasure}
\label{sec:evidence:erasure}

The erasure operation, defined in Figure~\ref{fig:evidence:erase},
produces a runtime version $[[erase(e)]]$ of an evidence term $[[e]]$
(phase $[[dyn]]$) by removing static subterms (phases $[[all]]$ and
$[[prf]]$).  Similarly, an erasure operation $[[eraseVec(vec : Tel)]]$
is defined for a vector $[[vec]]$ in telescope $[[Tel]]$.

Runtime terms $[[er]]$ are a subgrammar of evidence terms $[[e]]$,
except that $\lambda$-abstractions do not record their types and an
additional marker $[[ERASED]]$ is used to indicate where a subterm has
been erased.  This could be implemented with a unit type.  No casts
are present in runtime terms, and dependent case analysis has been
turned into normal case analysis.  The grammar of runtime terms is:
\shortgrammar{er}

Erasure uses the phase annotations on applications to avoid
reconstructing the type of the term, but if they were not present it
would be easy to define erasure in a typed fashion, since the evidence
term encodes its typing derivation.  Saturated function applications
$[[F(vec)]]$ are not annotated with phases, so erasure for vectors
$[[eraseVec(vec : Tel)]]$ uses the telescope $[[Tel]]$ from the
declaration of the function.

The operational semantics of runtime terms is given in
Figure~\ref{fig:evidence:erasedstep}.  It is a subset of the rules
from Figure~\ref{fig:evidence:operational-semantics}, omitting those
related to coercions, and erasing the bodies of functions defined in
the signature.


\begin{figure}
\begin{inchfundefnblock}{$[[erase(e)]]$}{}
\inchfunclause{[[erase(x)]]}{[[x]]}
\inchfunclause{[[erase(/\ x :phase kap . e)]]}{[[\ x . erase(e)]]}
\inchfunclause{[[erase(e {all} tau)]]}{[[erase(e) ERASED]]}
\inchfunclause{[[erase(e {prf} gam)]]}{[[erase(e) ERASED]]}
\inchfunclause{[[erase(e {pi} sht)]]}{[[erase(e) erase(sht)]]}
\inchfunclause{[[erase(e {dyn} e')]]}{[[erase(e) erase(e')]]}
\inchfunclause{[[erase(K)]]}{[[K]]}
\inchfunclause{[[erase(F(vec))]]}{[[F(eraseVec(vec : Tel))]] \text{ where } [[Sig :>: phase F SchTel : kap]]}
\inchfunclause{[[erase(d_case e of </ Ki Teli -> ei // i />)]]}{[[case erase(e) of </ Ki Teli -> erase(ei) // i />]]}
\inchfunclause{[[erase(e |> gam)]]}{[[erase(e)]]}
\end{inchfundefnblock}
\inchfundefnerasevec{}
\caption{Erasure of terms and vectors}
\label{fig:evidence:erase}
\end{figure}

\begin{figure}
\inchdefnerasedstep{}
\caption{Operational semantics of erased terms}
\label{fig:evidence:erasedstep}
\end{figure}


The motivation for replacing erased subterms with the $[[ERASED]]$
marker, rather than removing them (and the corresponding
$\lambda$-abstractions) altogether,\footnote{Of course, subsequent
  optimisation of runtime terms could remove the unnecessary redexes.}
is that it simplifies the correspondence between the original and
erased operational semantics.  This correspondence is shown by the
following lemma.

\begin{lemma}
\label{lem:evidence:erasure}
If $[[nil |- e :dyn tau]]$, then either
\begin{itemize}
\item $[[e]]$ is a coerced value and $[[erase(e)]]$ is a value; or
\item $[[e ---> e']]$ and either $[[erase(e) = erase(e')]]$ or
  $[[erase(e) ---> erase(e')]]$.
\end{itemize}
\end{lemma}

\begin{proof}
If $[[e]]$ is a coerced value, it is easy to see that $[[erase(e)]]$
is a value.  If not, Theorem~\ref{thm:evidence:progress} means that
$[[e]]$ can take a step to some $[[e']]$; proceed by induction on the
step taken.  For most steps, the result follows immediately by
induction or the fact that both $[[e]]$ and $[[e']]$ are identical
after erasure.  The cases for $\beta$-reduction and definitional
expansion make use of the fact that erasure commutes with
substitution, i.e.
$[[erase([vec/Tel] e) = [eraseVec(vec : Tel) / Tel] erase(e)]]$.  When
the scrutinee of a case expression takes a push step, this does not
change its erasure.
\end{proof}


The erasure operation described above removes all static information
from \evidence\ terms.  In some cases it is also possible to erase
dependencies without erasing types entirely: datatype indices are
removed and $\Pi$-types become non-dependent functions.  For example,
in \inch\ syntax,

< data Vec :: * -> Nat -> * where
<     Nil   :: Vec a Zero
<     Cons  :: a -> Vec a n -> Vec a (Suc n)

would be erased to

< data Vec :: * -> * where
<     Nil   :: Vec a
<     Cons  :: a -> Vec a -> Vec a

otherwise known as the type of lists, and

< replicate :: pi (n :: Nat) -> a -> Vec a n

would be erased to

< replicate :: Nat -> a -> Vec a

Thus an \inch\ term can sometimes be converted into a Haskell term, or
an \evidence\ term can be converted into a \SystemFC-like term.
However, this is not possible for terms containing large eliminations,
where a type is computed from a shared term by type-level case
analysis.  This approach is used in the prototype implementation, as
discussed in Chapter~\ref{chap:applications}.



\section{Discussion}
\label{sec:evidence:discussion}

I conclude this chapter with comments on possible extensions to the
\evidence\ language, and a comparison to its predecessors.  In the
following chapter, I will show how high-level \inch\ source code can
be translated to the \evidence\ language discussed in this chapter, by
a process of elaboration.


\subsection{Representing numbers}

So far I have said a great deal about how to manage $\Pi$-types, and
indeed phases more generally, but I have not said much about numbers.
How might the evidence language described here be extended to support
them?

One option is to adopt the traditional algebraic datatype
presentation of natural numbers and integers:

> data Nat = Zero | Suc Nat
>
> data Integer = NonNegative Nat | StrictlyNegative Nat

Mathematical operations such as addition can be defined on these
representations as pattern-matching functions, and the machinery in
this chapter will allow them to be used on the type level.  This is
rather inefficient, though perhaps the compiler could replace the
representation with a native version after typechecking.

However, the equational theory desired for these operations is more
than the behaviour delivered by computation.  By adding axioms to
the signature, properties such as the commutativity of addition can be
made available as coercions, and hence used by the elaborator.
Consistency of the system, and hence type safety, are ensured provided
the conditions of Definition~\ref{def:evidence:good} are
satisfied.

In particular, any new axioms must be compatible, i.e. true on closed
instances.  The commutativity of addition axiom
$$[[all a : Nat, all b : Nat [> (a + b) ~ (b + a)]]$$
is fine, because $[[(a + b) ~ (b + a)]]$ holds by computation whenever
$[[a]]$ and $[[b]]$ are replaced with closed values, but a bogus axiom
such as
$$[[all a : Nat . a ~ Suc a]]$$
will not be compatible.

One problem with this approach is that some valid axioms do not
satisfy the compatibility relation, because they change termination
properties.  For example,
$$[[all a : Int . (a - a) ~ Zero]]$$
is not accepted, because if $[[a]]$ is instantiated with a closed
divergent term, then the left-hand side diverges but the right does
not.  This could be resolved by extending the definition of
compatibility, so that rather than considering reduction alone,
numeric expressions could be simplified via axioms.  Consistency would
then depend on a global property of the axioms, that they could not be
used to derive $[[Zero ~ Suc Zero]]$.

There is also more work to do on the evidence for inequality
constraints.  These can be encoded using algebraic datatypes, for
example

> data m <= n where
>   Z  :: Zero <= n
>   S  :: m <= n -> Suc m <= Suc n

but it might be preferable to make use of the $[[prf]]$ fragment to
record known-consistent (and hence erasable) inequality proofs, just
as coercions are known-consistent equality proofs.



\subsection{Adding $\eta$-laws}

Another desirable extension of the compatibility relation is support
for $\eta$-conversion of single-constructor (record) datatypes.  For
example, the usual |fst| and |snd| projections from pairs are
perfectly good shared definitions, so they can be used at the type
level.  It would be useful to support the $\eta$-axiom
$$[[all a : *, all b : *, all x : (a, b) [> x ~ (fst(x), snd(x))]]$$
which says that any inhabitant of a pair type is equal to the pair of
its projections.

For example, this is needed to show that the type of paths in a binary
relation

> data Path :: ((a, a) -> *) -> ((a, a) -> *) where
>   Stop  :: Path r (x :*: x)
>   Step  :: r (x :*: y) -> Path r (y :*: z) -> Path r (x :*: z)

forms an indexed monad.  The following definition is accepted

> returnIx :: r (x :*: y) -> Path r (x :*: y)
> returnIx v = Step v Stop

but its type is insufficiently general; it should have the type

< returnIx :: r c -> Path r c

which requires $\eta$-expansion.

As in the previous section, $\eta$-axioms change termination
properties, because $[[x]]$ might diverge, so they do not satisfy the
existing definition of compatibility.  However, as with numeric
axioms, compatibility could be modified to build in $\eta$-expansion,
by defining $[[Alive_k((tau, tau') ~ upsilon)]]$ for computational
expressions $[[upsilon]]$ to mean $[[Alive_k(tau ~ fst(upsilon))]]$
and $[[Alive_k(tau' ~ snd(upsilon))]]$.



\subsection{Related work}
\label{subsec:evidence:related-work}

\SystemFCX\ was introduced by \citet{sulzmann2007} as a new core
language for GHC.  It is based on \SystemF, the second-order
polymorphic $\lambda$-calculus \citep{reynolds1974,
  girard1989:proofs-and-types}, but adds algebraic datatypes, higher
kinds and explicit coercions (proofs of type equality).  It was
motivated by the need to elaborate GADTs and type families, both of
which can be understood as extensions to the equational theory of
types: case analysis on GADTs introduces new equational hypotheses,
which may be used to show the body is well-typed, while type families
add axiomatically-defined type-level functions.  This was a major
advance on the previous approach used in GHC, of adding GADTs to
System F directly.  The $(X)$ parameterisation in the system
represents its dependence on an unspecified decision procedure for
checking that a context is consistent, i.e. that the axioms and
equational hypotheses do not entail a contradiction.  The system was
subsequently revised by the authors in the light of implementation
experience \citep{sulzmann2009:systemfc}.

\citet{weirich2011:gta-tlc} developed \SystemFCtwo\ to rectify a
consistency problem discovered in the implementation of GHC.  This
resulted from the combination of newtypes, which introduce axioms
asserting their equality with the underlying representation type, and
type families, which can distinguish between a newtype and its
representation.  They proved that their system is consistent if type
family declarations are non-overlapping, using an approach based on
rewriting.

Development continued with \SystemFCpro\ \citep{yorgey2012:promotion},
which adds datatype promotion and kind polymorphism. This allows
algebraic datatypes to be used as kinds, so type-level programming
need not be entirely untyped: for example, a datatype of Peano
numerals can be promoted to the kind level and used to index a GADT of
vectors.  However, kind equality in \FCpro\ is purely syntactic, so it
is not possible to promote GADTs.
\citet{vytiniotis2012:deferred-type-errors} tweaked \SystemFCpro\ to
support deferred type errors, by distinguishing between an
\scare{unlifted} type of known-good equality proofs and a
\scare{lifted} type of potentially bogus proofs that must be evaluated
before use.

\citet{weirich2012:down-with-kinds} took the datatype promotion and
kind polymorphism ideas to their logical conclusion, by eliminating
the distinction between types and kinds.  The \evidence\ language
described in this chapter continues in this direction, as it makes no
distinction between types and kinds.  It goes further in that terms
and types share a common syntax and typing rules, though the phase
restrictions mean not every expression form is available at every
phase.  Moreover, it adds $\Pi$-types, allowing real dependency
without the need for the singleton construction.


\subsection{Future work}

A key idea of this chapter is the use of a common syntax for terms,
types and kinds, while the phase distinction is maintained by indexing
typing judgments with the phase at which they apply.  Variables in the
context carry a phase, and application allows for promotion
implicitly, as described in Section~\ref{sec:evidence:phase}.  An
ordering on phases makes it possible for data at one phase to be used
at another, thereby streamlining the presentation of $\Pi$-types.

Phases need not be confined to this system, however: they can be
defined for any Pure Type System.  The set of phases need not be
$\{[[all]], [[prf]], [[pi]], [[dyn]]\}$ as in this chapter, but could
be any partially ordered set with a suitable relativisation operator
$[[phase oo altphase]]$.  For example, a system with two phases could
model a dependent type theory that distinguishes between runtime and
compile-time data.  The results of this chapter illustrate the
properties required for a system of phases.  Work is ongoing to
develop the theory of phases and investigate its applications.

The novel consistency proof for coercions given in
Section~\ref{sec:evidence:consistency} takes a different approach to
previous work, and thereby lifts a technical restriction on the use of
potentially inconsistent assumptions in coercions between
$\prfphase$-quantified types.  However, this approach relies on the common
operational semantics for types and terms, and in particular the
treatment of type functions via case analysis.  It remains to be seen
whether the method can be extended to support the notion of type
families in \SystemFC, which are defined axiomatically.
