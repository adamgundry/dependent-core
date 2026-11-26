% -*- mode: Latex;-*-

%include mylhs2TeX.lhs

%if False

> {-# OPTIONS_GHC -F -pgmF inch #-}
> {-# LANGUAGE GADTSyntax, RankNTypes, KindSignatures,
>              ScopedTypeVariables, NPlusKPatterns #-}

> import Prelude hiding (head, tail, reverse, lookup)

> comp f g x = f (g x)
> upup = (^^)

%endif

\chapter{Applications}
\label{chap:applications}
\setcounter{subsection}{0}

In this chapter, the hard work of the previous chapters finally pays
off.  Having introduced the \inch\ language and explained how to
elaborate it into the \evidence\ language, I now give examples of
using it to write programs.  I start with some familiar operations on
vectors (\ref{sec:applications:vectors}), before implementing merge
sort (\ref{sec:applications:mergesort}) and left-leaning red-black
tree insertion and deletion (\ref{sec:applications:red-black}).  I
demonstrate an approach to checking the time complexity of function
definitions (\ref{sec:applications:cost}).  Finally, I show how to
implement units of measure based on numeric constraints
(\ref{sec:applications:units}), in contrast to the built-in support
for abelian groups described in Chapter~\ref{chap:units}.


\subsubsection{The \inch\ preprocessor}

The examples in this chapter have been checked with a prototype
implementation of
\inch\footnote{\url{http://hackage.haskell.org/package/inch},
  \url{https://github.com/adamgundry/inch}}.  The prototype consists
of a preprocessor that typechecks a source file and converts it into
type-correct GHC Haskell, erasing type dependencies.  This means that
certain features cannot be supported.  For example, large eliminations
(where types depend on shared terms) are impossible to implement.

The prototype implementation differs from the language laid out in the
previous chapters in a number of respects.  In particular, it retains
a strong distinction between the term, type and kind levels, which
limits its flexibility compared to the final design.  The kind system
consists only of |*|, |Integer| and higher kinds; other promoted
datatypes and kind polymorphism are not implemented.

The language of shared expressions, that may occur in terms and in
types, is heavily restricted: only integers and arithmetic operations
are available.  Similarly, type equality constraints may involve only
integers, and GADTs may use only integer indices.  The kind |Nat| is
represented by |Integer| with an inequality constraint.

The flexible approach to implicit and explicit arguments based on type
schemes, described in Section~\longref{sec:elaboration:schemes}, is
not implemented.  Rather, $\forall$-quantifiers are always implicit
and $\Pi$-quantifiers are always explicit, even though they are
written with a dot (so |pi (m :: Nat) . tau| means
|pi (m :: Nat) -> tau|).

Terms that lie in the shared fragment must be marked
with braces.  This includes applications of $\Pi$-quantified functions
and the patterns that define them.  For example, if
|f :: pi (n :: Nat) . Vec a n| then |f {x + 2} :: Vec a (x + 2)|.
Otherwise, the syntax is broadly that of Haskell extended with
kind signatures, scoped type variables, GADTs and higher-rank types.
One minor extension is that multiple variables may share a kind
signature: for example, |forall (m n :: Nat) . t| is legal.

Type inference is implemented along the lines of elaboration as
described in Chapter~\ref{chap:elaboration}, although instead of
generating evidence terms, dependency-erased Haskell programs are
produced.  Constraint solving is based on the abelian group
unification algorithm in Chapter~\ref{chap:units}, extended to the
ring $\mathbb{Z}$.  Any remaining purely numeric constraints are
checked using a decision procedure for Presburger arithmetic
\citep{diatchki:presburger}.  This works well for linear constraints,
but means that support for constraints involving multiplication is
more limited.

Kind inference is not performed, so kinds must be annotated explicitly
(otherwise they default to |*|).  This means that variables will
usually be explicitly quantified.  In a more complete implementation,
this would not be necessary.

Newtypes are not supported; where they are used in examples, they have
been manually translated to the corresponding single-constructor data
type behind the scenes.  Support for typeclasses is extremely limited,
and they will generally not be used in the examples.

Despite these restrictions, it is still possible to implement useful
examples.  Where relevant, I will point out opportunities to improve
the examples given a full-scale implementation of the \inch\ system.


\section{Vectors}
\label{sec:applications:vectors}

Recall the definition of vectors as an indexed family of
types:\footnote{Sensitive Haskell programmers may wonder why the kind
  of |Vec| is not |Nat -> * -> *|, since then |Vec n| is a monad for
  any |n| with the diagonal |join|, as shown in
  Subsection~\longref{subsec:inch:implicit}.  Unfortunately, this
  would make it harder to regard |Vec| as a type indexed by |Nat|,
  since Haskell treats type application as injective.}

> data Vec :: * -> Nat -> * where
>     Nil   :: Vec a 0
>     Cons  :: forall a (n :: Nat) . a -> Vec a n -> Vec a (n+1)

Here are some standard functions on vectors.  The types of |head| and
|tail| ensure they are never called on the empty vector, and lengths
are tracked appropriately in the other cases.  Most of the function
definitions use polymorphic recursion and pattern-matching on GADTs,
so their types must be specified.  As discussed in
Subsection~\longref{subsec:inch:full-spectrum}, the helper function
for |reverse| implicitly requires a proof that
|(m + 1) + n ~ m + (n + 1)|, so additional constraint solving beyond
the inductive definition of |+| is required.  The |lookup| function
demonstrates the use of $\Pi$-types: the index |m| must be supplied at
runtime, but statically known to be below the length |n|.

> head :: forall (n :: Nat) a. Vec a (n+1) -> a
> head (Cons x _) = x
>
> tail :: forall (n :: Nat) a. Vec a (n+1) -> Vec a n
> tail (Cons _ xs) = xs
>
> append :: forall a (m n :: Nat) . Vec a m -> Vec a n -> Vec a (m + n)
> append Nil          ys  = ys
> append (Cons x xs)  ys  = Cons x (append xs ys)
>
> reverse :: forall (n :: Nat) a . Vec a n -> Vec a n
> reverse xs = help xs Nil
>   where
>     help :: forall (m n :: Nat) a . Vec a m -> Vec a n -> Vec a (m+n)
>     help Nil          ys = ys
>     help (Cons x xs)  ys = help xs (Cons x ys)
>
> lookup :: forall (n :: Nat) a . pi (m :: Nat) . m < n => Vec a n -> a
> lookup {0}    (Cons x _)   = x
> lookup {k+1}  (Cons _ xs)  = lookup {k} xs

The fold for vectors has a rank-2 type, because for the |Cons|
constructor it needs to abstract over the length |m| of the tail.
Apart from the more informative type signature, it is essentially the
same as the traditional |foldr| for lists.  Indeed, it will erase to
such a function at runtime.

> foldVec ::  forall (f :: Nat -> *) a (n :: Nat) .
>               f 0 -> (forall (m :: Nat) . a -> f m -> f (m + 1)) -> Vec a n -> f n
> foldVec n c Nil          = n
> foldVec n c (Cons x xs)  = c x (foldVec n c xs)

As one would expect, |foldVec Nil Cons| is well-typed and equal to the
identity function on vectors.  Unfortunately the usual definition of
|append| via a fold,

< append' xs ys = foldVec ys Cons xs

does not typecheck, because of the lack of type-level
$\lambda$-abstraction.  It is possible to work around this, at the
cost of some syntactic overhead, using a newtype:

%if False

> data Plus :: (Nat -> *) -> Nat -> Nat -> * where
>     Plus :: forall (a :: Nat -> *)(m n :: Nat) . a (m + n) -> Plus a m n

> unPlus :: forall (a :: Nat -> *)(m n :: Nat) . Plus a m n -> a (m + n)
> unPlus (Plus x) = x

%endif

< newtype Plus a m n = Plus { unPlus :: a (m + n) }

> append'' :: forall a (m n :: Nat) . Vec a m -> Vec a n -> Vec a (m + n)
> append'' xs ys = unPlus (foldVec  (Plus ys)
>                                   (\ z zs -> Plus (Cons z (unPlus zs))) xs)


\section{Merge sort}
\label{sec:applications:mergesort}

I now implement merge sort, based on a similar example by
\citet{altenkirch2005} in the dependently typed programming language
\Epigram\ \citep{mcbride2004:view-from-the-left}.  The type of the
sorting function guarantees that it preserves the length of the vector
and returns a sorted result, if anything.  No proof manipulation is
necessary, and the program erases to a natural implementation of merge
sort for lists of integers.  I do not show that the result is a
permutation of the input, as this would require a more expressive type
system; \citet{xi2008:quicksort} does so for quicksort in \ATSlang.
On similar lines, \citet{xi1998:thesis} gives an example of merge sort
in \DependentML\ that verifies the length of the input is preserved.

Of course, Haskell's type system does not check the totality of our
programs, so this is only a partial correctness result.  Higher-rank
types allow me to express the fold-based recursion structure of the
key functions, making the termination reasoning more obvious to the
reader, if not the compiler.

In principle, it is possible to express something similar using GADTs
and type families, but the complexity of the implementation and the
manual proofs involved would be much greater.  \citet{mu2007} provides
an impressive example that verifies length-preservation, but not
ordering, in this manner.

The point of this example is not that it is a verified implementation
of merge sort, as there are many such programs already.  Rather, it
shows the utility of type-level numbers in Haskell and the ease with
which they integrate with Haskell programming idioms (such as folds)
and features (higher-rank types and polymorphic recursion).

A |Tree| is a leaf-labelled binary tree indexed by the number of
leaves.  Its construction ensures that it is balanced, as the subtrees
of each node differ in size by at most one.

> data Tree :: * -> Nat -> * where
>   Empty  ::  Tree a 0
>   Leaf   ::  a -> Tree a 1
>   Even   ::  forall a (n :: Nat) . 1 <= n => Tree a n -> Tree a n ->
>                  Tree a (2*n)
>   Odd    ::  forall a (n :: Nat) . 1 <= n => Tree a (n+1) -> Tree a n ->
>                  Tree a (2*n+1)

Just like for vectors, the fold for trees uses higher-rank types.
This version is slightly simplified, as it hides the distinction
between even and odd nodes.

> foldTree ::  forall (f :: Nat -> *) a (n :: Nat) .
>                  f 0 -> (a -> f 1) -> (forall (m n :: Nat) . f m -> f n -> f (m + n)) ->
>                  Tree a n -> f n
> foldTree e l n Empty       = e
> foldTree e l n (Leaf a)    = l a
> foldTree e l n (Even x y)  = n  (foldTree e l n x) (foldTree e l n y)
> foldTree e l n (Odd x y)   = n  (foldTree e l n x) (foldTree e l n y)


A tree can be built by folding over a vector, replacing |Nil| with
|Empty| and inserting elements using the balance-preserving |insert|
function:

> mkTree :: forall a (n :: Nat) . Vec a n -> Tree a n
> mkTree = foldVec Empty insert
>   where
>     insert :: forall a (n :: Nat) . a -> Tree a n -> Tree a (n+1)
>     insert i Empty       = Leaf i
>     insert i (Leaf j)    = Even (Leaf i) (Leaf j)
>     insert i (Even l r)  = Odd (insert i l) r
>     insert i (Odd l r)   = Even l (insert i r)

A simple definition such as |mkTree|, which does not pattern-match on
GADTs or use polymorphic recursion, does not need a top-level type
signature.  The bidirectional type inference algorithm is quite
capable of inferring this type.  However, I include the signature
for consistency and clarity.

Ordered vectors are indexed by lower and upper bounds, plus length.
They are restricted to containing integers (by the $\Pi$-quantifier).
Ideally one should extend |Integer| with top and bottom elements, to
allow unbounded data.  These restrictions derive from the limitations
of the preprocessor; the theory given in Chapter~\ref{chap:evidence}
can support the general case.

> data OVec :: Integer -> Integer -> Nat -> * where
>   ONil   ::  forall (l u :: Integer) . l <= u => OVec l u 0
>   OCons  ::  forall (l u :: Integer)(n :: Nat) . pi (x :: Integer) . l <= x =>
>                OVec x u n -> OVec l u (n+1)


Given two ordered vectors, the |merge| function combines them to
produce a single ordered vector.  It uses the syntax for guards that
introduce local constraints described in
Subsection~\ref{subsec:inch:introduction:constraints}.  The second
guard is redundant, but to see this the implementation would need to
negate the results of previous tests when checking patterns, which is
not currently supported.

> merge ::  forall (l u :: Integer)(m n :: Nat) .
>               OVec l u m -> OVec l u n -> OVec l u (m+n)
> merge ONil            ys                         = ys
> merge xs              ONil                       = xs
> merge (OCons {x} xs)  (OCons {y} ys)
>   | {x <= y}  = OCons {x} (merge xs (OCons {y} ys))
>   | {x >  y}  = OCons {y} (merge (OCons {x} xs) ys)

The type |In l u| represents integers in the interval |[l, u]|:

> data In :: Integer -> Integer -> * where
>   In :: forall (l u :: Integer) . pi (x :: Integer) . (l <= x, x <= u) => In l u

The |flatten| function converts a binary tree of numbers in an
interval to an ordered vector on that same interval, by invoking the
higher-rank fold over the tree, calling |merge| at each node and
converting each leaf value into a vector of length 1.

> flatten :: forall (l u :: Integer)(m :: Nat) . l <= u => Tree (In l u) m -> OVec l u m
> flatten = foldTree ONil invec merge
>    where  invec :: forall (l u :: Integer) . In l u -> OVec l u 1
>           invec (In {i}) = OCons {i} ONil

To merge sort a vector of numbers in an interval to produce an ordered
vector, it is enough to construct and |flatten| a tree:

> sort :: forall (l u :: Integer)(m :: Nat) . l <= u => Vec (In l u) m -> OVec l u m
> sort = comp flatten mkTree

Now evaluating |sort (Cons (In {3}) (Cons (In {1}) (Cons (In {2}) Nil)))|
produces the sorted list |OCons {1} (OCons {2} (OCons {3} ONil))| as
expected.



\section{Left-leaning red-black trees}
\label{sec:applications:red-black}

I now move on to a more advanced example data structure, red-black
trees.  A \define{left-leaning red-black tree} is a self-balancing
binary search tree, designed to give good performance for insertion,
deletion and membership test operations.\footnote{Left-leaning
  red-black trees were introduced by
  \citet{sedgewick2008:left-leaning}, as a simplification of the
  original red-black trees of \citet{bayer1972}, obtained by omitting
  invariant 2.  Regarding red nodes as part of their
  parent nodes, an LLRBT is a 2-3 tree;
  a normal red-black tree is a 2-3-4 tree.}  Every node is
coloured either red or black, subject to the following invariants:
\begin{enumerate}
\item All leaves, and both children of a red node, are black.
\item The right child of a black node is black.
\item Both children of an internal node have the same black height
  (the number of black nodes on any path to a leaf).
\end{enumerate}

There has been much research on implementing red-black trees in
functional languages, building on foundations laid by
\citet{okasaki1998:data-structures}, who dealt with insertion but not
deletion.  \citet{might:red-black} showed how to extend Okasaki's
implementation to deletion by adding two extra colours for tracking
temporary invariant violations.  \citet{yamamoto2011:left-leaning}
applied Okasaki's work to left-leaning trees.

Another strand of research focused on provably correct functional
implementations.  \citet{kahrs2001:red-black-types} demonstrated an
ingenious technique for enforcing the balance invariant of red-black
trees using the Haskell type system.  \citet{ek2011:left-leaning} used
\Agda\ to verify the binary search tree and colour invariants of
left-leaning red-black tree insertion, and
\citet{oster2011:left-leaning} extended this to deletion.

Most implementations of red-black trees (both functional and
imperative) work by constructing unbalanced trees and then applying a
separate rebalancing operation.  This does not work well when
enforcing the invariants through the type system, because of the need
to represent slightly malformed trees.  \citet{xi2007}
implemented red-black trees in \ATSlang, following Okasaki's approach,
indexing trees by the number of red-red colour violations they
contain, and requiring that well-formed trees contain no colour
violations.  In this implementation, I will use McBride and McKinna's
idea\footnote{Red-black tree insertion was implemented as an example
  with the \Epigram\ 1 distribution.} of representing the path to the
point where there would be an invariant violation using a Huet-style
zipper.  This avoids the need to represent trees that do not obey the
invariants.

The choice of left-leaning red-black trees here is not crucial.  The
technique of avoiding malformed trees using a zipper works well for
other self-balancing binary search trees such as normal red-black
trees or AVL trees.


\subsection{Enforcing red-black tree invariants via types}

To keep track of colours in the type system, I define the following
singleton GADT.  This is a limitation of the preprocessor: in a full
implementation, one could simply define an algebraic data type for
colours (or use the booleans) and use its constructors promoted to the
type level, which would be slightly neater.

> type Black  = 0
> type Red    = 1
>
> data Colour :: Integer -> * where
>   Black  :: Colour Black
>   Red    :: Colour Red


The type |RBTree| represents well-formed red-black trees. Trees are
indexed by lower and upper bounds, their colour and black height, and
the type checker guarantees that all the invariants hold.  Each leaf
|E| stores a proof that its lower bound is strictly smaller than its
upper bound, ensuring that the keys are stored in ascending order and
there are no duplicated keys.  There are separate constructors for red
and black internal nodes (|TR| and |TB| respectively).  The indexing
ensures that the colour invariants are observed.  A $\Pi$-type is used
to store the key |x| on an internal node, so that the ordering
invariant can be maintained.

> data RBTree :: Integer -> Integer -> Integer -> Nat -> * where
>   E   ::  forall (i j :: Integer) . i < j => RBTree i j Black 0
>   TR  ::  forall (i j :: Integer)(n :: Nat) . pi (x :: Integer) .
>               RBTree i x Black n -> RBTree x j Black n -> RBTree i j Red n
>   TB  ::  forall (i j c :: Integer)(n :: Nat) . pi (x :: Integer) .
>               RBTree i x c n -> RBTree x j Black n -> RBTree i j Black (n+1)

The interface that would exposed to the user of the red-black tree
library hides the colour (always black) and the black height using the
existential type |RBT|.  However, the lower and upper bounds are
visible.  This distinguishes between invariants used only for the
implementation of the library, which will change as nodes are inserted
and deleted, from those relevant for the user.  Alternative choices,
such as concealing the bounds as well, are also possible.
 
> data RBT :: Integer -> Integer -> * where
>   RBT :: forall (i j :: Integer)(n :: Nat) . RBTree i j Black n -> RBT i j


\clearpage
Given the type |RBTree|, the corresponding type of one-hole contexts
can be derived mechanically \citep{mcbride2001:derivative}.  These can
be used to navigate a tree via a zipper \citep{huet1997:zipper}.  The
type of one-hole contexts is indexed by two copies of the |RBTree|
indices: those provided at the root, and those required at the hole.
Since the root is always black, however, I can do away with one of
the indices.

%% It corresponds to regarding |RBTree| as a function on vectors indexed
%% by $\mathbb{Z}^4$, and taking the Jacobian matrix of partial
%% derivatives.  (Since the root is always black, however, we can do away
%% with one of the indices.)

> data TreeZip ::  Integer -> Integer -> Nat ->             -- root indices
>                  Integer -> Integer -> Integer -> Nat ->  -- hole indices
>                  * where
>   Root  :: forall (i j :: Integer)(n :: Nat) . TreeZip i j n i j Black n
>   ZRL   :: forall (i j i' j' :: Integer)(n n' :: Nat) . pi (x :: Integer) .
>                TreeZip i' j' n' i j Red n -> RBTree x j Black n ->
>                    TreeZip i' j' n' i x Black n
>   ZRR   :: forall (i' j' i j :: Integer)(n' n :: Nat) . pi (x :: Integer) .
>                RBTree i x Black n -> TreeZip i' j' n' i j Red n  ->
>                    TreeZip i' j' n' x j Black n
>   ZBL   :: forall (i' j' i j c :: Integer)(n' n :: Nat) . pi (x :: Integer) . 
>                TreeZip i' j' n' i j Black (n+1)  -> RBTree x j Black n ->
>                    TreeZip i' j' n' i x c n
>   ZBR   :: forall (i' j' i j c :: Integer)(n' n :: Nat) . pi (x :: Integer) .
>                RBTree i x c n -> TreeZip i' j' n' i j Black (n+1) ->
>                    TreeZip i' j' n' x j Black n

Given a context and a tree that fits in the hole, the whole tree can
be rebuilt by |plug|.  This function is well-typed because the
indexing discipline of |TreeZip| exactly matches the demands of
|RBTree|.  This also could be obtained for free using generic
programming techniques \citep{loeh2011:generic-programming}.

> plug ::  forall (i' j' i j c :: Integer)(n n' :: Nat) .
>              RBTree i j c n -> TreeZip i' j' n' i j c n -> RBTree i' j' Black n'
> plug t Root           = t
> plug t (ZRL {x} z r)  = plug (TR {x} t r) z
> plug t (ZRR {x} l z)  = plug (TR {x} l t) z
> plug t (ZBL {x} z r)  = plug (TB {x} t r) z
> plug t (ZBR {x} l z)  = plug (TB {x} l t) z


\clearpage
\subsection{Search}

When searching for a key |x| in a red-black tree, it can either be
|Found z t|, where |z| is the context in which it was found and |t| is
the subtree with |x| at the root, or |Missing z|, where |z| is the
context that should have contained |x|.  This detailed search result
information will later be used to implement insertion and deletion.

> data SearchResult :: Integer -> Integer -> Integer -> Nat -> * where
>   Found    ::  forall (x i' j' i j c :: Integer)(n' n :: Nat) .
>                    TreeZip i' j' n' i j c n -> RBTree i j c n ->
>                        SearchResult x i' j' n'
>   Missing  ::  forall (x i' j' i j :: Integer)(n' :: Nat) . (i < x, x < j) =>
>                    TreeZip i' j' n' i j Black 0 ->
>                        SearchResult x i' j' n'

To |search| a tree, a context is built up by comparing the key |x| to
the value |y| stored at each node, and descending into the appropriate
subtree, until the key is found or a leaf is reached.  The invariants
make it hard to get wrong: if a conditional test is omitted, or an
invalid result returned, the typechecker will object.

> search ::  forall (i' j' :: Integer)(n' :: Nat) . pi (x :: Integer) . (i' < x, x < j') =>
>                RBTree i' j' Black n' -> SearchResult x i' j' n'
> search {x} = help Root
>   where
>     help ::  forall (i j c :: Integer)(n :: Nat) . (i < x, x < j) =>
>                  TreeZip i' j' n' i j c n -> RBTree i j c n ->
>                      SearchResult x i' j' n'
>     help z E                       = Missing z
>     help z (TR {y} l r) | {x < y}  = help (ZRL {y} z r) l
>     help z (TR {y} l r) | {x ~ y}  = Found z (TR {y} l r)
>     help z (TR {y} l r) | {x > y}  = help (ZRR {y} l z) r
>     help z (TB {y} l r) | {x < y}  = help (ZBL {y} z r) l
>     help z (TB {y} l r) | {x ~ y}  = Found z (TB {y} l r)
>     help z (TB {y} l r) | {x > y}  = help (ZBR {y} l z) r

The user of the library can be presented with a simple membership
test:

> member ::  forall (i j :: Integer) . pi (x :: Integer) . (i < x, x < j) => RBT i j -> Bool
> member {x} (RBT t) = case search {x} t of
>                        Missing _  -> False
>                        Found _ _  -> True


\subsection{Insertion}

To insert an element into a red-black tree, use |search| to find the
appropriate location, then add a new node and proceed back up the
tree, rebalancing on the way.  The |InsProb| datatype represents the
kind of problems that may be encountered when rebalancing the tree:
either it is on the level (inserting a tree into a hole of the correct
black height, though not necessarily the same colour) or in a panic
(because a red child would have a red parent).

> data InsProb :: Integer -> Integer -> Integer -> Nat -> * where
>   Level    ::  forall (i j c c' :: Integer)(n :: Nat) .
>                    Colour c' -> RBTree i j c' n ->
>                        InsProb i j c n
>   PanicRB  ::  forall (i j :: Integer)(n :: Nat) . pi (x :: Integer) .
>                    RBTree i x Red n -> RBTree x j Black n ->
>                        InsProb i j Red n
>   PanicBR  ::  forall (i j :: Integer)(n :: Nat) . pi (x :: Integer) .
>                    RBTree i x Black n -> RBTree x j Red n ->
>                        InsProb i j Red n

The |insertRBT| function searches for the element |x|, and if it is
not present, calls the |ins| function defined below with the
appropriate insertion problem.

> insertRBT ::  forall (i j :: Integer) . pi (x :: Integer) . (i < x, x < j) =>
>                RBT i j -> RBT i j
> insertRBT {x} (RBT t) = solveIns (search {x} t)
>   where
>     solveIns :: forall (n :: Nat) . SearchResult x i j n -> RBT i j
>     solveIns (Missing z)  = ins (Level Red (TR {x} E E)) z
>     solveIns (Found _ _)  = RBT t

To solve an insertion problem, move out through the context, updating
the problem appropriately at each step.  While this definition looks
intimidating (!), the types make it difficult to get wrong: the
typechecker will object if a tree is ever constructed that breaks the
invariants (either ordering or colouring).  It is much easier to
construct interactively than in batch mode.  In fact, I first
implemented it in \Agda\ using the support for interactive
construction, then transcribed it for \inch.  The \Agsy\ proof search
tool \citep{lindblad2004:agsy} is able to fill in many cases
automatically, further reducing the effort involved.

> ins ::  forall (i' j' i j c :: Integer)(n' n :: Nat) . 
>                 InsProb i j c n -> TreeZip i' j' n' i j c n -> RBT i' j'
> ins (Level Red (TR {x} t0 t1))  Root  = RBT (TB {x} t0 t1)
> ins (Level Black  t)            Root  = RBT t
> 
> ins (Level Red    t)  (ZRL {x} z t')  = ins (PanicRB {x} t t') z
> ins (Level Red    t)  (ZRR {x} t' z)  = ins (PanicBR {x} t' t) z
> ins (Level Black  t)  (ZRL {x} z t')  = ins (Level Red (TR {x} t t')) z
> ins (Level Black  t)  (ZRR {x} t' z)  = ins (Level Red (TR {x} t' t)) z
> ins (Level c      t)  (ZBL {x} z t')  = ins (Level Black (TB {x} t t')) z
> ins (Level Black  t)  (ZBR {x} t' z)  = ins (Level Black (TB {x} t' t)) z
> ins (Level Red (TR {y} t1 t2))  (ZBR {x} E z)  =
>     RBT (plug (TB {y} (TR {x} E t1) t2) z)
> ins (Level Red (TR {y} t1 t2))  (ZBR {x} (TB {w} t t') z)  =
>     RBT (plug (TB {y} (TR {x} (TB {w} t t') t1) t2) z)
> ins (Level Red (TR {y} t1 t2))  (ZBR {x} (TR {w} t t') z)  =
>     ins (Level Red (TR {x} (TB {w} t t') (TB {y} t1 t2))) z
>
> ins (PanicRB {y} (TR {w} t0 t1) t2)  (ZBL {x} z t)  =
>     ins (Level Red (TR {y} (TB {w} t0 t1) (TB {x} t2 t))) z
> ins (PanicBR {y} t0 (TR {w} t1 t2))  (ZBL {x} z t)  =
>     ins (Level Red (TR {w} (TB {y} t0 t1) (TB {x} t2 t))) z
>
> ins (PanicRB {y} (TR {w} t0 t1) t2)  (ZBR {x} t z)  =
>     ins (Level Red (TR {w} (TB {x} t t0) (TB {y} t1 t2))) z
> ins (PanicBR {y} t0 (TR {w} t1 t2))  (ZBR {x} t z)  =
>     ins (Level Red (TR {y} (TB {x} t t0) (TB {w} t1 t2))) z


\subsection{Deletion}

Deleting a key from a red-black tree is slightly more complicated than
insertion.  The |search| function positions the focus on the node to
be deleted, then calls |delFocus|, assuming the key exists.

> delete ::  forall (i j :: Integer) . pi (x :: Integer) . (i < x, x < j) => RBT i j -> RBT i j
> delete {x} (RBT t) = solveDel (search {x} t)
>   where
>     solveDel :: forall (n :: Nat) . SearchResult x i j n -> RBT i j
>     solveDel (Missing _)  = RBT t
>     solveDel (Found z t)  = delFocus t z


To delete the node at the focus, provided the right subtree has black
height 1 or more, the deleted key can be replaced with the minimum of
its right subtree (using |findMin| defined below).  The base cases
(where the right subtree has black height zero) are handled
individually.

> delFocus ::  forall (i' j' i j c :: Integer)(n' n :: Nat) . 
>                  RBTree i j c n -> TreeZip i' j' n' i j c n -> RBT i' j'
> delFocus E                                   z = RBT (plug E z)
> delFocus (TR {x} E E)                        z = RBT (plug E (wantBlack z))
> delFocus (TB {x} E E)                        z = del E z
> delFocus (TB {x} (TR {y} E E) E)             z = RBT (plug (TB {y} E E) z)
> delFocus (TR {x} t0 (TB {y} t1 t2))          z =
>     findMin (TB {y} t1 t2) (\ {k} -> ZRR {k} (wkTree t0) z)
> delFocus (TB {x} t0 (TB {y} t1 t2))          z =
>     findMin (TB {y} t1 t2) (\ {k} -> ZBR {k} (wkTree t0) z)

The only context in which a red node can occur is the left child of a
black node, which also accepts black nodes.  Thus the |wantBlack|
function can change the type from the former to the latter.

> wantBlack ::  forall (i' j' i j :: Integer)(n' n :: Nat) .
>                   TreeZip i' j' n' i j Red n -> TreeZip i' j' n' i j Black n
> wantBlack (ZBL {x} z r) = ZBL {x} z r

Deletion may require the upper bound of a subtree to be weakened,
which needs a traversal of its right spine to satisfy the type
checker.  This could be replaced with |unsafeCoerce|, since the
inequality proofs being manipulated are not retained at runtime, so it
is operationally the identity function.

> wkTree ::  forall (i j j' c n :: Integer) . j < j' => RBTree i j c n -> RBTree i j' c n
> wkTree E               = E
> wkTree (TR {x} t0 t1)  = TR {x} t0 (wkTree t1)
> wkTree (TB {x} t0 t1)  = TB {x} t0 (wkTree t1)


The |findMin| function works inside the right subtree of the node
whose key is being deleted, looking for the minimum key, which will be
used to replace the deleted one.  The zipper context abstracts over
the (as yet unknown) minimum key.  If the minimum is found on a red
node, it can simply be removed and the tree be reconstructed. However,
if the minimum is on a black node or leaf, then the |del| function is
called to decrease the black height.

> findMin ::  forall (i' j' i j c :: Integer)(n' n :: Nat) . RBTree i j c (n+1) ->
>                 (pi (k :: Integer) . i < k => TreeZip i' j' n' k j c (n+1)) ->
>                     RBT i' j'
> findMin (TB {x} E E)             f = del E (f {x})
> findMin (TB {x} (TR {y} E E) t)  f = RBT (plug E (ZBL {x} (f {y}) t))
> findMin (TR {x} (TB {y} E E) t)  f = del E (ZRL {x} (f {y}) t) 
> findMin (TR {x} (TB {y} (TR {k} E E) t0) t1)     f =
>     RBT (plug E (ZBL {y} (ZRL {x} (f {k}) t1) t0))
>
> findMin (TR {x} (TB {y} (TB {w} t0 t1) t2) t3)   f =
>     findMin (TB {w} t0 t1) (\ {k} -> ZBL {y} (ZRL {x} (f {k}) t3) t2)
> findMin (TB {x} (TB {y} t0 t1) t2)               f =
>     findMin (TB {y} t0 t1)  (\ {k} -> ZBL {x} (f {k}) t2)


When deleting a black leaf (either directly or because it is the
minimum in the right subtree of a deleted internal node), the black
height must be decremented.  Generally, the problem is to fit a tree
of black height |n| into a hole that expects a tree of height |n+1|.
The |del| function works its way upwards, rebalancing after deletion,
in a similar way to |ins|.  Again, this definition is much easier to
write than to read, thanks to the automation tool \Agsy\ \citep{lindblad2004:agsy}.

> del ::  forall (i' j' i j :: Integer)(n' n :: Nat) . RBTree i j Black n ->
>                  TreeZip i' j' n' i j Black (n+1) -> RBT i' j'
> del t Root = RBT t
> del t (ZRL {x} z (TB {y} t0 t1))              = colourOf t0
>       (RBT (plug (TB {y} (TR {x} t t0) t1) (wantBlack z)))
>       (\ {w} t0' t0'' -> RBT (plug (TR {w} (TB {x} t t0') (TB {y} t0'' t1)) z))
> del t (ZRR {x} (TB {y} t0 t1) z)              = colourOf t0
>       (RBT (plug (TB {x} (TR {y} t0 t1) t) (wantBlack z)))
>       (\ {w} t0' t0'' -> RBT (plug (TR {y} (TB {w} t0' t0'') (TB {x} t1 t)) z))
> del t (ZBL {x} z (TB {y} t0 t1)) = colourOf t0
>       (del (TB {y} (TR {x} t t0) t1) z)
>       (\ {w} t0' t0'' -> RBT (plug (TB {w} (TB {x} t t0') (TB {y} t0'' t1)) z))
> del t (ZBR {x} (TR {y} t0 (TB {w} t1 t2)) z) = colourOf t1
>       (RBT (plug (TB {y} t0 (TB {x} (TR {w} t1 t2) t)) z))
>       (\ {v} t1' t1'' -> RBT (plug (TB {w}  (TR {y} t0 (TB {v} t1' t1''))
>                                             (TB {x} t2 t)) z))
> del t (ZBR {x} (TB {y} t0 t1) z) = colourOf t0
>       (del (TB {x} (TR {y} t0 t1) t) z)
>       (\ {w} t0' t0'' -> RBT (plug (TB {y} (TB {w} t0' t0'') (TB {x} t1 t)) z))


The |colourOf| eliminator determines if a tree is red or black, and
calls the corresponding argument.  For red trees, it provides the
children of the node to the callback.  This reduces the number of
cases in |del|, because each case depends on the colour of a subtree,
but not whether it is a leaf or an internal node.

> colourOf :: forall a (i j c n :: Integer) .
>                  RBTree i j c n ->
>                  ((c ~ Black) => a) ->
>                  ((c ~ Red) => pi (x :: Integer) .  RBTree i x Black n ->
>                                                     RBTree x j Black n -> a) -> a
> colourOf E               b g  = b
> colourOf (TB {x} _ _)    b g  = b
> colourOf (TR {x} t0 t1)  b g  = g {x} t0 t1


\section{Tracking time complexity}
\label{sec:applications:cost}

\citet{danielsson2008:time} introduced the \Thunk\ library for
verifying the time complexity of purely functional data structures in
the dependently typed programming language \Agda.  He indexes a monad
by the number of computation steps required to deliver a value in weak
head normal form.  Function definitions must be annotated with calls
to an operation that increments this number.

< newtype Cost (n :: Nat) a = Hide { force :: a }

%if False

> data Cost :: Nat -> * -> * where
>   Hide :: forall (n :: Nat) a . a -> Cost n a

> instance Show a => Show (Cost 0 a) where
>   show (Hide x) = show x

> instance Monad (Cost 0) where
>   return  = returnCost
>   (>>=)   = bindCost

> force :: forall (n :: Nat) a . Cost n a -> a
> force (Hide a) = a

%endif

The implementation of |Cost| and the primitive functions on it are
hidden, because |Cost| is really a newtype with phantom type parameter
|n|.  This avoids runtime overhead, but if it was exposed to the user
then the library invariants would be easily violated.  \Agda\ provides
a language construct |abstract| to support this, and a similar
abstraction barrier can be created in Haskell using modules.

The |returnCost| and |bindCost| functions witness the fact that |Cost|
is a monad indexed by the monoid |(Nat, +)|.  That is, any value can
be computed in no steps, and if some |a| can be computed in |m| steps,
and used to compute some |b| in |n| steps, then the overall
computation takes |m+n| steps.

> returnCost :: a -> Cost 0 a
> returnCost = Hide
>
> bindCost :: forall (m n :: Nat) a b . Cost m a -> (a -> Cost n b) -> Cost (m+n) b
> bindCost (Hide x) f = wait (f x)

If a value can be computed in |m| steps, then it can be computed in
|n| steps for any |n| larger than |m|.  Unlike Danielsson's version,
which requires the caller to specify a number of steps to wait, this
exploits the inequality constraints of \inch\ to provide a more
flexible interface. 

> wait :: forall (m n :: Nat) a . m <= n => Cost m a -> Cost n a
> wait (Hide a) = Hide a

A crucial part of the methodology is to annotate every line of every
function definition being counted with a call to |tick|, which
increments the counter.

> tick :: forall (n :: Nat) a . Cost n a -> Cost (n + 1) a
> tick = wait

A useful helper function, |returnW|, allows a value to be injected
into the monad with an arbitrary weakening of the upper bound.

> returnW :: forall (n :: Nat) a . a -> Cost n a
> returnW x = wait (returnCost x)

Danielsson's approach works well for verifying the time complexity of
the merge sort and red-black tree operations defined in the previous
sections.  The \inch\ constraint solver is able to deal with the proof
obligations automatically, rather than requiring the user to supply
proofs of trivial arithmetic properties.  There are some obligations
on the user of the library not captured by the types: every user
function must be annotated with calls to |tick|, the |force| function
must not occur inside code being timed, and library functions must not
be partially applied.

To show how the approach works, I will reimplement red-black tree
search with complexity annotations, proving that the time for the
membership test is linear in the height of the tree.\footnote{That is,
it is logarithmic in the number of elements.}

\clearpage
First, the data type declaration for the zipper must have an extra
index, to count its depth.  This is needed to express some of the
complexity invariants that the helper functions satisfy.

> data TreeZip' ::  Integer -> Integer -> Nat ->             -- root indices
>                   Integer -> Integer -> Integer -> Nat ->  -- hole indices
>                   Nat ->                                   -- depth
>                   * where
>   Root'  :: forall (i j :: Integer)(n :: Nat) . TreeZip' i j n i j Black n 0
>   ZRL'   :: forall (i j i' j' :: Integer)(n n' d :: Nat) . pi (x :: Integer) .
>                TreeZip' i' j' n' i j Red n d -> RBTree x j Black n ->
>                    TreeZip' i' j' n' i x Black n (d+1)
>   ZRR'   :: forall (i' j' i j :: Integer)(n' n d :: Nat) . pi (x :: Integer) .
>                RBTree i x Black n -> TreeZip' i' j' n' i j Red n d  ->
>                    TreeZip' i' j' n' x j Black n (d+1)
>   ZBL'   :: forall (i' j' i j c :: Integer)(n' n d :: Nat) . pi (x :: Integer) . 
>                TreeZip' i' j' n' i j Black (n+1) d  -> RBTree x j Black n ->
>                    TreeZip' i' j' n' i x c n (d+1)
>   ZBR'   :: forall (i' j' i j c :: Integer)(n' n d :: Nat) . pi (x :: Integer) .
>                RBTree i x c n -> TreeZip' i' j' n' i j Black (n+1) d ->
>                    TreeZip' i' j' n' x j Black n (d+1)

The |SearchResult| type packs up the extra index, but is otherwise
unchanged.

> data SearchResult' :: Integer -> Integer -> Integer -> Nat -> * where
>   Found'    ::  forall (x i' j' i j c :: Integer)(n' n d :: Nat) .
>                    TreeZip' i' j' n' i j c n d -> RBTree i j c n ->
>                        SearchResult' x i' j' n'
>   Missing'  ::  forall (x i' j' i j :: Integer)(n' d :: Nat) . (i < x, x < j) =>
>                    TreeZip' i' j' n' i j Black 0 d ->
>                        SearchResult' x i' j' n'

The |searchCost| function returns a result in the |Cost| monad,
showing that it takes $2n'+2$ steps where $n'$ is the black height of
the tree.  Some work is needed to choose the appropriate invariant to
be maintained in the helper function.  In this case, the invariant
depends on the colour of the tree, so a separate helper function is
needed when the subtree is black.  The lines of the helper functions
are annotated with calls to |tick|.  Pure values are inserted into the
|Cost| monad with |returnW|.  The |wait| function is used to weaken a
bound where the result is computed more quickly than the type
requires.

> searchCost ::  forall (i' j' :: Integer)(n' :: Nat) . pi (x :: Integer) . (i' < x, x < j') =>
>                    RBTree i' j' Black n' ->
>                        Cost (2 * n' + 2) (SearchResult' x i' j' n')
> searchCost {x} t = tick (helpB Root' t)
>   where

>     help ::  forall (i j c :: Integer)(n d :: Nat) .
>                  ((1 + (2 * n) + d) <= (2 * n'), i < x, x < j) =>
>                  TreeZip' i' j' n' i j c n d -> RBTree i j c n ->
>                      Cost (2 + 2 * n) (SearchResult' x i' j' n')
>     help z E                       = tick (returnW (Missing' z))
>     help z (TR {y} l r) | {x < y}  = tick (helpB (ZRL' {y} z r) l)
>     help z (TR {y} l r) | {x ~ y}  = tick (returnW (Found' z (TR {y} l r)))
>     help z (TR {y} l r) | {x > y}  = tick (helpB (ZRR' {y} l z) r)
>     help z (TB {y} l r) | {x < y}  = tick (wait (help (ZBL' {y} z r) l))
>     help z (TB {y} l r) | {x ~ y}  = tick (returnW (Found' z (TB {y} l r)))
>     help z (TB {y} l r) | {x > y}  = tick (wait (help (ZBR' {y} l z) r))
>
>     helpB :: forall (i j :: Integer)(n d :: Nat) .
>                  (((2 * n) + d) <= (2 * n'), i < x, x < j) =>
>                      TreeZip' i' j' n' i j Black n d -> RBTree i j Black n ->
>                          Cost (2 * n + 1) (SearchResult' x i' j' n')
>     helpB z E                      = tick (returnW (Missing' z))
>     helpB z (TB {y} l r) | {x < y} = tick (help (ZBL' {y} z r) l)
>     helpB z (TB {y} l r) | {x ~ y} = tick (returnW (Found' z (TB {y} l r)))
>     helpB z (TB {y} l r) | {x > y} = tick (help (ZBR' {y} l z) r)

The membership test can be implemented as before, inserting the
necessary monadic plumbing and calls to |tick|.  Thus it returns a
result in $2n+4$ steps.

> memberCost ::  forall (i j :: Integer)(n :: Nat) . pi (x :: Integer) . (i < x, x < j) =>
>                RBTree i j Black n -> Cost (2 * n + 4) Bool
> memberCost {x} t = tick (bindCost (searchCost {x} t) f)
>   where
>     f :: SearchResult' x i j n -> Cost 1 Bool
>     f (Missing' _)  = tick (return False)
>     f (Found' _ _)  = tick (return True)

The |force| function can be used to escape the |Cost| monad and
acquire a value.

> member' ::  forall (i j :: Integer) . pi (x :: Integer) . (i < x, x < j) => RBT i j -> Bool
> member' {x} (RBT t) = force (memberCost {x} t)


This approach can be used to show that both insertion and deletion are
linear in the black height of the tree.  The types given to the main
functions are:

< insert ::  forall (i j :: Integer)(n :: Nat) . pi (x :: Integer) . (i < x, x < j) =>
<                Tree i j Black n -> Cost (4 * n + 6) (RBT i j)
<
< delete :: forall (i j :: Integer)(n :: Nat) . pi (x :: Integer) . (i < x, x < j) =>
<           Tree i j Black n -> Cost (5 * n + 6) (RBT i j)

As in the |member| example, the main difficulty is in choosing
appropriate invariants; the annotation is routine.  Interactive
program construction makes this easier, as it enables exploratory
programming.


\section{Units of measure}
\label{sec:applications:units}

This section demonstrates a use for type-level integers, rather than
natural numbers: a library for representing units of measure.  Unlike
the approach taken in Chapter~\ref{chap:units}, which requires a
language extension but can support an arbitrary set of base units,
this library can be implemented using existing features of \inch, but
the base units must be fixed ahead of time.  Moreover, type errors
will reveal the underlying representation of units, rather than being
expressed in an easy-to-understand format.  The \hackage{dimensional}
package of \citet{buckwalter2006:dimensional} is a much more
comprehensive implementation of units of measure using this approach,
but with type-level integers implemented via existing features of GHC
\Haskell.

The |Unit| constructor has arguments for the powers of three base
units (metres, seconds and kilograms).  A real units of measure
implementation would supply more base units, but the number would
still be fixed.  The |Quantity| newtype wraps a numeric value, and has
a phantom type parameter that will be instantiated with some
application of |Unit|.  This separation makes it easy to write
functions that are completely polymorphic in the units.

< data Unit :: Integer -> Integer -> Integer -> *
< newtype Quantity u a = Q { value :: a }

%if False

> data Unit :: Integer -> Integer -> Integer -> * where
> data Quantity :: * -> * -> * where
>     Q :: a -> Quantity u a
>   deriving Show

> value :: Quantity u a -> a
> value (Q x) = x

%endif

The |Q| constructor should not be exported from the module in which it
is defined, in order to prevent clients of the library from changing
units arbitrarily.  Instead, all access must be through the functions
defined below.

In the full \inch\ system, with support for promoted datatypes, |Unit|
would be a data constructor rather than a type constructor.  Type
synonyms can be defined for common units.  If type families or
type-level functions were available, one could define operations to
combine units (such as multiplication of units).

> type Dimensionless     = Unit 0 0 0
> type Metres            = Unit 1 0 0
> type Seconds           = Unit 0 1 0
> type Kilograms         = Unit 0 0 1
> type MetresPerSecond   = Unit 1 (-1) 0
> type Newtons           = Unit 1 (-2) 1

Users of the library will have access to smart constructors, which
wrap the underlying newtype constructor |Q|, but specify the units.

%if False

> dimensionless  :: a -> Quantity Dimensionless a
> metres         :: a -> Quantity Metres a
> seconds        :: a -> Quantity Seconds a
> kilograms      :: a -> Quantity Kilograms a
>
> dimensionless  = Q
> metres         = Q
> seconds        = Q
> kilograms      = Q

%endif

< dimensionless  :: a -> Quantity Dimensionless a
< metres         :: a -> Quantity Metres a
< seconds        :: a -> Quantity Seconds a
< kilograms      :: a -> Quantity Kilograms a
< (dimensionless, metres, seconds, kilograms) = (Q, Q, Q, Q)

The usual arithmetic operations can be defined on quantities, with the
types ensuring that the units are respected.  However, |Quantity u a|
cannot be made an instance of the |Num| typeclass, because
multiplication does not preserve units.

> plus :: Num a => Quantity u a -> Quantity u a -> Quantity u a
> plus (Q x) (Q y) = Q (x + y)
>
> minus :: Num a => Quantity u a -> Quantity u a -> Quantity u a
> minus (Q x) (Q y) = Q (x - y)

The type signatures of the following operations would be significantly
simpler if type-level functions could be defined.

> times :: forall (m s g m' s' g' :: Integer) a . Num a => 
>              Quantity (Unit m s g) a -> Quantity (Unit m' s' g') a ->
>                  Quantity (Unit (m + m') (s + s') (g + g')) a
> times (Q x) (Q y) = Q (x * y)
>
> inv :: forall (m s g :: Integer) a . Fractional a => 
>            Quantity (Unit m s g) a -> Quantity (Unit (-m) (-s) (-g)) a
> inv (Q x) = Q (recip x)
>
> over :: forall (m s g m' s' g' :: Integer) a . (Num a, Fractional a) => 
>              Quantity (Unit m s g) a -> Quantity (Unit m' s' g') a ->
>                  Quantity (Unit (m - m') (s - s') (g - g')) a
> over x y = times x (inv y)
>
> pow :: forall (m s g :: Integer) a . Fractional a =>
>            pi (k :: Nat) . Quantity (Unit m s g) a ->
>                Quantity (Unit (k * m) (k * s) (k * g)) a
> pow {k} (Q x) = Q (upup x k)


Scaling a quantity by a dimensionless constant is useful:

> scale :: Num a => a -> Quantity u a -> Quantity u a
> scale x (Q y) = Q (x * y)
>
> minutes  = comp (scale 60) seconds
> hours    = comp (scale 60) minutes


More generally, unit prefixes can be written as transformers of the
constructors that scale by an appropriate constant:

> type Prefix u a = (a -> Quantity u a) -> a -> Quantity u a
>
> prefix :: Num a => a -> Prefix u a
> prefix n f = comp (scale n) f
>
> kilo   = prefix 1000
> centi  = prefix (recip 100)
> milli  = prefix (recip 1000)

This allows prefixed units to be expressed neatly:

> km  = kilo metres
> cm  = centi metres
> mm  = milli metres


Finally, a special case of flipped application allows expressions such
as |units 3 cm| and |units 15 km `over` units 3 hours|.

> units :: a -> (a -> Quantity u b) -> Quantity u b
> units x f = f x


As an example of using the library, here is a variant of the function
from the introduction to Chapter~\ref{chap:units} that calculates the
distance travelled over time by an object with a fixed initial
velocity and constant acceleration.  The top-level type annotation is
entirely optional.

> distanceTravelled ::  (Num a, Fractional a) =>
>                           Quantity Seconds a -> Quantity Metres a
> distanceTravelled t = plus (times vel t) (times accel (pow {2} t))
>   where
>     vel    = over (units 20 metres) (units 1 seconds)
>     accel  = over (units 36 metres) (pow {2} (units 1 seconds))


\citet[\S 3.10]{kennedy2010} gave an example of a function whose
type cannot be inferred by the units-of-measure type system in
\FSharp, because of difficulties with generalisation, as explained in
Subsection~\ref{subsec:units:trouble}.

> trouble = \ x ->  let d = over x
>                   in (d mass, d time)
>   where
>     mass  = units 5 kilograms
>     time  = units 3 seconds

The \inch\ system has no trouble inferring the most general type for
this function

> trouble :: forall a (m :: Integer) (s :: Integer) (g :: Integer) .
>             (Num a, Fractional a) =>
>               Quantity (Unit m s g) a ->
>                (Quantity (Unit m s (g - 1)) a, Quantity (Unit m (s - 1) g) a)

although the fixed basis of units means it is more limited than
Kennedy's solution or the algorithm in Chapter~\ref{chap:units}.
