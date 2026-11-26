% -*- mode: Latex;-*-

%include mylhs2TeX.lhs

\section{Correctness of unification and type inference}

\lemMilnerUnifySound*
\label{apx:milner:unify-sound}

\begin{proof}
By induction on the structure of derivations.  For each \scare{unify}
rule, one must verify that it gives a solution (i.e.\
$[[MCx0 [= MCx1]]$ and $[[MCx1 |- tau == upsilon]]$), and that this
solution is minimal (i.e.\ given any other solution
$[[theta : MCx0 [= MCx']]$ such that
$[[MCx' |- theta tau == theta upsilon]]$, there is a cofactor
$[[msubs : MCx1 [= MCx']]$ with $[[theta == msubs . id]]$).

For each \scare{instantiate} rule one must verify
$[[MCx0, XI [= MCx1]]$, $[[MCx1 |- alpha == tau]]$
and that given any other solution $[[theta : MCx0, XI [= MCx']]$
such that $[[MCx' |- theta alpha == theta tau]]$ there is a
cofactor $[[msubs : MCx1 [= MCx']]$ with
$[[theta == msubs . id]]$.

The key idea is that the type variables of $[[MCx0]]$ and $[[MCx1]]$
are the same, and the definitions made in $[[MCx1]]$ must hold as
equations in $[[MCx']]$ for the problem to be solved, so the solution
$[[theta]]$ can be rearranged to produce the necessary cofactor.  I
consider some of the more interesting cases.

For the \UnifyDecompose\ rule, solutions to
$[[tau0 -> tau1 == upsilon1 -> upsilon1]]$ are exactly those that
solve $[[tau0 == upsilon0 & tau1 == upsilon1]]$, so it gives a minimal
solution by the Optimist's lemma (Lemma~\ref{lem:milner:optimist}).

For the \UnifySkipSemi\ rule, suppose that
$[[theta : MCx0 ; [= MCx' ; XI]]$ solves $[[alpha == beta]]$, so
$[[MCx' ; XI |- theta alpha == theta beta]]$.  Now
$[[theta|MCx0 : MCx0 [= MCx']]$
by definition of the
$[[ [= ]]$ relation, so by induction
there exists $[[msubs : MCx1 [= MCx']]$ with
$[[theta == msubs . id]]$.  Then
$[[msubs : MCx1 ; [= MCx' ; XI]]$ is the required cofactor.

For the \InstSkipSemi\ rule, suppose that $[[theta : MCx0 ; XI [= MCx' ; XI']]$
solves $[[alpha == tau]]$, so
$[[MCx' ; XI' |- theta alpha == theta tau]]$.  Now
$[[MCx0]]$ declares $[[alpha]]$ by
the input conditions (Definition~\ref{def:milner:input-instantiate}), so
$[[theta alpha]]$ is
a $[[MCx']]$-type and $[[theta tau]]$ is equal to it.  Hence
$[[theta tau]]$ does not depend on any metavariables in $[[XI']]$.
Now all the metavariables declared in $[[XI]]$ occur in $[[tau]]$, giving
$[[theta : MCx0 ; XI [= MCx' ;]]$ and hence
$[[theta : MCx0, XI [= MCx']]$.  By induction there exists
$[[msubs : MCx1 [= MCx']]$ such that
$[[theta == msubs . id]]$.
\end{proof}


\lemMilnerInferSound*
\label{apx:milner:infer-sound}

\begin{proof}
Proceed by induction on derivations.  It is straightforward to show that
$[[MCx0 [= MCx1]]$ and $[[MCx1 |- t : tau]]$ or $[[MCx1 |- t : sch]]$.
The more interesting part is establishing that the solution is
minimal, for which suppose $[[theta : MCx0 [= MCx']]$ is a solution,
and exhibit a cofactor $[[msubs : MCx1 [= MCx']]$.

The Generalist's lemma proves the property required for the
\InferGen\ rule.

For the \InferVar\ rule, suppose $[[x : (XI gen upsilon) :<: MCx0]]$,
$[[theta : MCx0 [= MCx']]$ and
$[[MCx' |- x : upsilon']]$. By inversion, the proof must consist of
the \TmTransVar\ rule, so $[[MCx' |- theta (XI gen upsilon) >> upsilon']]$.
Thus there is some substitution $[[msubs : MCx', theta @ XI [= MCx']]$
such that
$[[MCx' |- msubs (theta upsilon) == upsilon']]$
and $[[msubs]]$ is the identity on $[[MCx']]$.  Weakening $[[theta]]$ gives
$[[theta' : MCx0, XI [= MCx', theta @ XI]]$ and hence
$[[msubs . theta' : MCx0, XI [= MCx']]$ is the required cofactor.

For the \InferLam\ rule, suppose
$[[theta : MCx0 [= MCx']]$ and $[[MCx' |- \ x . t : upsilon -> tau']]$, 
then $[[MCx', x : upsilon |- t : tau']]$ by inversion.  Now
$[[(theta, upsilon/alpha) :
       MCx0, alpha : *, x : alpha [= MCx', x : upsilon]]$
so induction on the first premise gives
$[[msubs : MCx1, x : alpha, XI [= MCx', x : upsilon]]$ such that
$[[(theta, upsilon/alpha) == msubs . id]]$ and
$[[MCx' |- tau' == msubs tau]]$.  Thus
$[[msubs : MCx1, XI [= MCx']]$ is the required cofactor.

For the \InferApp\ rule, the Optimist's lemma does not directly apply
because it does not apply to problems with outputs, but the same
reasoning applies.\footnote{The lemma can be generalised to apply to
  this rule \citep{gundry2010}, but I omit the more general
  formulation here for simplicity of presentation.}
Suppose $[[theta : MCx0 [= MCx']]$ and $[[MCx' |- s t : tau]]$.  By
inversion, $[[MCx' |- s : tau' -> tau]]$ and
$[[MCx' |- t : tau']]$ for some $[[tau']]$.  Thus induction on the
first premise gives $[[msubs : MCx1 [= MCx']]$ such that
$[[theta == msubs . id]]$ and $[[MCx' |- msubs upsilon == tau' -> tau]]$.
Now induction on the second premise gives
$[[msubs' : MCx2 [= MCx']]$ such that $[[msubs == msubs' . id]]$ and
$[[MCx' |- msubs' upsilon' == tau']]$.  Since there is a solution
$[[(msubs', tau/alpha) : MCx2, alpha : * [= MCx']]$ such that
$[[MCx' |- (msubs', tau/alpha) upsilon == (msubs', tau/alpha) (upsilon' -> alpha)]]$,
Lemma~\ref{lem:milner:unify-sound}
applied to the third premise gives $[[msubs'' : MCx3 [= MCx']]$ with
$[[(msubs', tau/alpha) == msubs'' . id]]$.
Now $[[theta == msubs'' . id]]$ so $[[msubs'']]$ is the required cofactor.

\clearpage

For the \InferLet\ rule, suppose $[[theta : MCx0 [= MCx']]$ gives
$[[MCx' |- let x = s in t : tau']]$, then by inversion,
$[[MCx' ; XI' |- s : upsilon]]$ and
$[[MCx', x : (XI' gen upsilon) |- t : tau']]$ for some $[[upsilon]]$.
Now $[[MCx' |- s : (XI' gen upsilon)]]$ so by induction on the first
premise there must be some $[[msubs : MCx1 [= MCx']]$ such that
$[[theta == msubs . id]]$ and
$[[MCx' |- msubs sch >> (XI' gen upsilon)]]$.  Now
$[[msubs : MCx1, x : sch [= MCx', x : msubs sch]]$ so by induction on
the second premise there must be some
$[[msubs' : MCx2, x : sch, XI [= MCx', x : msubs sch]]$ such that
$[[msubs == msubs' . id]]$ and
$[[MCx', x : msubs sch |- msubs' tau == tau']]$.  Thus
$[[msubs' : MCx2, XI [= MCx']]$ is the required cofactor since
$[[theta == msubs' . id]]$ and
$[[MCx' |- msubs' tau == tau']]$.
\end{proof}


\lemMilnerInferComplete*
\label{apx:milner:infer-complete}

\begin{proof}
Proceed by induction on the derivation of $[[MCx' |- t : upsilon]]$ or
$[[MCx' |- t : sch']]$ in the transformed declarative system
(Figure~\longpref{fig:milner:transformed-typing}).

For the \TmTransVar\ case, $[[MCx' :>: x : sch]]$ so
$[[MCx0 :>: x : sch0]]$ for some $[[sch0]]$ by definition of
information increase, and hence the \InferVar\ rule applies.

For the \TmTransLam\ case, 
$[[(theta, tau/alpha) : MCx0, alpha : *, x : alpha [= MCx', x : tau]]$
with $[[upsilon]]$ is a solution to the type inference problem
for $[[t]]$, so by induction,
$[[MCx0, alpha : *, x : alpha ->> MCx1' |- t : tau']]$
for some $[[MCx']]$ and $[[tau']]$.
Moreover, $[[MCx1' = MCx1, x : alpha, XI]]$
by soundness of type inference and they
definition of information increase, 
so the \InferLam\ rule applies.

For the \TmTransApp\ case, inversion gives $[[MCx' |- s : tau' -> tau]]$
and $[[MCx' |- t : tau']]$.  Two appeals to the inductive hypothesis
show that inference succeeds for $[[s]]$ and $[[t]]$, with types
$[[upsilon]]$ and $[[upsilon']]$.  Now generality of 
type inference gives $[[msubs : MCx2 [= MCx']]$ such that
$[[theta == msubs . id]]$ and
$[[MCx' |- msubs upsilon == tau' -> tau & msubs upsilon' == tau']]$.
Then $[[(msubs, tau/alpha) : MCx2, alpha : * [= MCx']]$
and $[[MCx' |- msubs upsilon == msubs upsilon' -> tau]]$
so Lemma~\ref{lem:milner:unify-complete} shows that the \InferApp\ rule applies.

For the \TmTransLet\ case, observe that
$[[MCx' |- s : XI gen upsilon]]$ so by induction using part (b),
$[[MCx0 ->> MCx1 |- s : sch]]$ for some $[[MCx1]]$ and $[[sch]]$.  By
generality of type inference, there exists
$[[msubs : MCx1 [= MCx']]$ such that
$[[MCx' |- msubs sch >> XI gen upsilon]]$.
Note that $[[msubs : MCx1, x : sch [= MCx', x : msubs sch]]$.
Now $[[MCx', x : XI gen upsilon |- t : tau]]$ and hence
$[[MCx', x : msubs sch |- t : tau]]$,
so the \InferLet\ rule applies by induction.


In part (b), suppose $[[theta : MCx0 [= MCx']]$ is a solution to the
scheme inference problem for $[[t]]$, with output
$[[XI' gen upsilon]]$.  Then $[[MCx' ; XI' |- t : upsilon]]$.  Now
$[[theta : MCx0 ; [= MCx' ; XI']]$ so induction using part (a) gives
$[[MCx0 ; ->> MCx1 ; XI |- t : tau]]$ and hence the
\InferGen\ rule applies.
% and generality gives
% $[[msubs : MCx1 ; XI [= MCx' ; XI']]$ such that
% $[[MCx' ; XI' |- msubs tau == upsilon]]$.  Then
% $[[msubs|MCx1 : MCx1 [= MCx']]$ by definition of information increase,
\end{proof}
