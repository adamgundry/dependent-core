% -*- mode: Latex;-*-

%include mylhs2TeX.lhs

\section{Correctness of abelian group unification}

\lemUnitsGroupUnifySound*
\label{apx:units:group-unify-sound}

\begin{proof}
Proceed by induction on derivations.  For soundness, it
is easy to verify that $[[theta : MCx0, Ups [= MCx1]]$ and
$[[MCx1 |- theta unit == one : UN]]$.  Now consider generality for
each rule in Figure~\longref{fig:units:group-unify}.  In each case,
suppose $[[theta : MCx0, Ups [= MCx']]$ is such that
$[[MCx' |- unit == one : UN]]$, and exhibit a cofactor
$[[msubs : MCx1 [= MCx']]$.

For \UnityTrivial, the result is obvious.

For \UnitySkipSemi, if $[[Ups]]$ is empty then the result is
straightforward. Otherwise, $[[Ups]]$ contains a single unknown
variable $[[beta : UN]]$; let $[[unit == beta^k * unit']]$. Moreover, suppose
$[[theta : MCx0 ; beta : UN [= MCx' ; XI]]$ is such that
$[[MCx' ; XI |- theta (beta^k * unit') == one]]$.  Rearranging gives
$[[MCx' ; XI |- (theta beta) ^ k == (theta unit') ^ -1]]$ but
$[[theta unit']]$ is defined over $[[MCx']]$ so $[[theta beta]]$ must
be defined over $[[MCx']]$. Thus
$[[theta : MCx0, beta : UN [= MCx']]$ and the result follows by the
inductive hypothesis.

For \UnitySkipMTY, \UnitySkipTM and \UnitySubs, it is straightforward
to check that the inductive hypothesis gives the required cofactor.

For \UnityDefine, suppose $[[theta : MCx0, alpha : UN, Ups [= MCx']]$
is such that $[[MCx' |- theta (alpha^k * unit^k) == one]]$.  Then
$[[MCx' |- (theta (alpha * unit))^k == one]]$ and hence
$[[MCx' |- theta (alpha * unit) == one]]$ for 
the \remph{free} \abelian\ group. Thus
$[[MCx' |- theta alpha == theta (unit ^ -1)]]$ and so
$[[theta == theta . [unit^-1 / alpha] : MCx0, Ups [= MCx']]$.

For \UnityReduce, apply the isomorphism lemma
(Lemma~\longpref{lem:milner:isomorphism}).  The inductive hypothesis
gives that $[[MCx0, Ups, beta : UN [= MCx1]]$ is a minimal solution of
$[[beta^k * Rem k (unit) == one]]$.  Moreover
$[[ [alpha * Quot k (unit)^-1 / beta] :
        MCx0, Ups, beta : UN [= MCx0, alpha : UN, Ups]]$
is an isomorphism with inverse
$[[ [beta * Quot k (unit) / alpha] :
        MCx0, alpha : UN, Ups [= MCx0, Ups, beta : UN]]$,
so the isomorphism lemma gives that
$[[MCx0, alpha : UN, Ups [= MCx1, alpha : UN := beta * Quot k (unit)]]$
is a minimal solution of $[[alpha^k * unit == one]]$.

For \UnityCollect, appeal directly to the inductive hypothesis.
\end{proof}



\lemUnitsGroupUnifyComplete*
\label{apx:units:group-unify-complete}

\begin{proof}
First, establish termination of the rules when viewed as an algorithm,
where hypotheses correspond to recursive calls.  Termination is by the
lexicographic order on the total length of the context (including
$[[Ups]]$), the maximum power of a variable in the expression being
unified, and the length of the first part of the context (excluding
$[[Ups]]$).  Only the \UnityReduce\ and \UnityCollect\ rules do not
decrease the total length on recursive calls; moreover,
\UnityReduce\ decreases the maximum power of a variable and
\UnityCollect\ decreases the length of the first part of the
context. Note that the final result may be longer than the original
context, due to \UnityReduce.

The algorithm terminates, so proceeding by induction on the call graph
allows reasoning about completeness.  By inspection of the rules,
observe that only two possible cases are not covered: either
$[[unit]]$ is a constant that is not equal to $[[one]]$, or $[[unit]]$
contains exactly one variable $[[alpha]]$, and the power of
$[[alpha]]$ does not divide the powers of the constants.  In either
case, there are no possible solutions of the unification problem
$[[unit == one : UN]]$.

Finally, note that each rule preserves solutions: that is, if the
initial problem (conclusion of the rule) has a solution then the
rewritten problem (hypothesis of the rule) must also have a
solution. Hence failure of the algorithm indicates that the original
problem had no solutions.
\end{proof}


\lemUnitsTypeUnifySound*
\label{apx:units:type-unify-sound}

\begin{proof}
Proceed by induction on the structure of derivations, as in
Lemma~\longref{lem:milner:unify-sound}.  The majority of the cases are
similar to the previous proof, but the \UnifyUnit\ rule is new, the
\UnifyInst\ rule has been modified.  The \InstSkipSemi\ rule requires
a more subtle generality proof, in order to verify that instantiation
moves only genuine dependencies.  The input conditions ensure that
units always occur in the form $[[F<alpha>]]$, so it is obvious that
$[[alpha]]$ is a dependency.

For the \UnifyUnit\ rule, the result follows from the soundness and
generality of abelian group unification
(Lemma~\ref{lem:units:group-unify-sound}).

For the \UnifyInst\ rule, use the Optimist's lemma
(Lemma~\longpref{lem:milner:optimist}), which states that the minimal
solution to a conjunction of problems is found by
\scare{optimistically} solving the first problem in the original
context, then solving the second problem in the resulting
context. This rule fits the pattern as solutions to
$[[alpha == tau{</ uniti // i />} : *]]$ are the same as solutions to
$[[(alpha == tau{</ betai // i />} : *) & </ betai == uniti : UN // i />]]$
up to the equational theory.

Recall the \InstSkipSemi\ rule
\displayrule{\unitsdruleinstXXskipXXsemi{},}
and suppose $[[theta : MCx0 ; XI [= MCx' ; XI']]$ is such that
$[[MCx' ; XI' |- theta alpha == theta tau : *]]$.   Now
$[[alpha : * :<: MCx0]]$ by the conditions for the algorithmic
judgment, so $[[theta alpha]]$ is a $[[MCx']]$-type and
$[[theta tau]]$ is equal to it.  In the previous proof, I argued that
$[[theta tau]]$ could not depend on $[[XI']]$, but this does not hold
for the equational theory of abelian groups, because equivalent
expressions can have different sets of free variables.  However,
if $[[beta : UN :<: XI]]$ then $[[F<beta>]]$ is a subterm of $[[tau]]$,
so $[[F<theta beta>]]$ is a subterm of $[[theta tau]]$ and hence 
there is some of $[[MCx']]$-unit $[[unit]]$ with
$[[theta beta == unit]]$. 
Similarly, if $[[mvar : * :<: XI]]$ then $[[mvar :<: FMV(tau)]]$ so
$[[theta mvar]]$ is defined over $[[MCx']]$.  Hence
there is some $[[theta' : MCx0 ; XI [= MCx' ;]]$ with
$[[theta == theta']]$, so $[[theta' : MCx0, XI [= MCx']]$ and
by induction there exists $[[msubs : MCx1 [= MCx']]$ as required.
\end{proof}


\lemUnitsTypeUnifyComplete*
\label{apx:units:type-unify-complete}

\begin{proof}
First establish that the system terminates, if viewed as an algorithm
with inputs $[[MCx0]]$ (and $[[XI]]$), $[[upsilon]]$ (or $[[alpha]]$)
and $[[tau]]$, giving outputs $[[MCx1]]$ and $[[theta]]$. The
\scare{unify} judgments terminate because each recursive call removes
a type metavariable from the context, decomposes the types or removes
a unit metavariable. The \scare{instantiate} judgments either shorten
the whole context or the part of the context before the bar. Note that
the \UnifyInst\ rule may add unit metavariables, but a type
variable will be removed from the context by instantiation. Only the
\UnifyDecompose\ rule makes more than one recursive call to type
unification, and it decomposes types so it does not matter that the
intermediate context may have more unit metavariables.

Now proceed by structural induction on the call graph, observing that
each rule in turn preserves solutions, and that all (potentially
solvable) cases are covered. The only cases not covered are
rigid-rigid mismatches (e.g. unifying $[[upsilon -> tau]]$ with
$[[F<unit>]]$) and the flex-rigid problem $[[alpha == tau]]$ in
context $[[MCx0, alpha : *, XI]]$ where
$[[alpha :<: FMV(tau)]]$. The latter has no solutions because the
occurs check fails (if $[[alpha]]$ is in $[[XI]]$ then the conditions
of the lemma ensure $[[tau]]$ depends on it), as in
Lemma~\ref{lem:milner:unify-complete}. The algorithm may also fail in
\abelian\ group unification, for which completeness is by
Lemma~\ref{lem:units:group-unify-complete}.
\end{proof}
