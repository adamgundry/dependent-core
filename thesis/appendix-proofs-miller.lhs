% -*- mode: Latex;-*-

%include mylhs2TeX.lhs

\section{Correctness of Miller pattern unification}

\subsection{Consistency of the unification logic}

To prove consistency of the unification logic, as described in
Section~\longref{sec:miller:correctness}, it is enough to show that
every derivation has a normal form.

\lemMillerTrueImpliesHappy*
\label{apx:proofs:true-implies-happy}

\begin{proof}
By induction on the derivation of $[[MCx | Gam |- P true]]$.

\rulecase{\millerdruleprobXXtrueXXtrivial{}}
Trivial.

\rulecase{\millerdruleprobXXtrueXXfalseXXelim{}}
By induction, $[[MCx | Tel |- FF holds]]$, which is
impossible.

\rulecase{\millerdruleprobXXtrueXXlam{}}
$[[MCx | Tel, x : subs S |- subs P holds]]$ follows from the inductive
hypothesis, and hence $[[MCx | Tel |- all x : subs S . subs P holds]]$.

\rulecase{\millerdruleprobXXtrueXXlamXXtwins{}}
Similarly to the previous case, induction gives
$[[MCx | Tel |- subs S =[U]= subs T : Type]]$ and
$[[MCx | Tel, x : U |- {(x,x)/x^} subs P holds]]$,
and hence
$[[MCx | Tel |- all x : subs S & subs T . subs P holds]]$.

\rulecase{\millerdruleprobXXtrueXXlamXXtwinsXXeq{}}
Similar to the previous case.

\rulecase{\millerdruleprobXXtrueXXapp{}}
By induction, $[[MCx | Tel |- all x : subs S . subs P holds]]$, so
inversion gives
$[[MCx | Tel, x : subs S |- subs P holds]]$.  Then
$[[MCx | Tel |- {s/x} subs P holds]]$ by the substitution lemma.

\rulecase{\millerdruleprobXXtrueXXappXXtwins{}}
By induction, $[[MCx | Tel |- all x : subs S & subs T . subs P holds]]$,
so $[[MCx | Tel |- subs S =[U]= subs T : Type]]$ and
$[[MCx | Tel, x : U |- {(x, x)/x^} subs P holds]]$ by inversion.  Then
$[[MCx | Tel |- subs u : U]]$ so substitution gives
$[[MCx | Tel |- {(subs u, subs u)/x^} subs P holds]]$.

\rulecase{\noimplicitbreaks{\millerdruleprobXXtrueXXhyp{}}}
$[[P]]$ is solved, so use
Lemma~\longref{lem:miller:subs-holds}.

\paragraph{Conjunction introduction and elimination.}
Straightforward appeal to the inductive hypotheses.

\rulecase{\millerdruleprobXXtrueXXpiXXinj{}}
The inductive hypothesis gives
$[[MCx | Tel |- Pi x : subs A . subs B ~~ Pi x : subs S . subs T holds]]$ so
inversion using the definition of $\mathkw{is}$ gives
$[[MCx | Tel |- Pi x : subs A . subs B =bde Pi x : subs S . subs T : Set]]$.
Then inversion on the definitional equality gives
$[[MCx | Tel |- subs A =[U]= subs B : Set]]$ and
$[[MCx | Tel, x : U |- subs B =bde subs T : Set]]$. Thus
$[[MCx | Tel |- subs A ~~ subs B && all x : subs S & subs T . {x^</x} subs B ~~ {x^>/x} subs T holds]]$.

\rulecase{\millerdruleprobXXtrueXXsigmaXXinj{}}
Similar to the previous case.

\paragraph{Reflexivity, symmetry and transitivity.}
By Lemma \longref{lem:miller:subs} and the
definition of $[[MCx | Tel |- (s : S) ~~ (t : T) holds]]$.

\rulecase{\noimplicitbreaks{\millerdruleprobXXtrueXXvar{}}}
Here $[[subs]]$ identifies twins, so it must be the case that
$[[MCx | Tel |- (subs x^< : subs S) ~~ (subs x^> : subs T) holds]]$.

\paragraph{Congruence rules (Figure~\longpref{fig:miller:prob-cong}).}
Each congruence rule corresponds to a rule of the definitional
equality, except for the presence of twins.  The heterogeneity
invariant means that the types of twins are provably equal, so
induction means they are definitionally equal and can be replaced with
a single variable.
\end{proof}


\subsection{Soundness}

If twins have definitionally equal types, they can be replaced with a
single variable:

\begin{lemma}
\label{lem:miller:twin-elimination}
Suppose $[[MCx | Gam |- A =[U]= S : Type]]$.  Then
$[[MCx | Gam |- all x : A & S . P true]]$ if and only if
$[[MCx | Gam |- all x : U . {(x, x) / x^} P true]]$.
\end{lemma}

\begin{proof}
For the forward direction, observe that
$[[MCx | Gam, y : U |- all x : A & S . P true]]$ and instantiate
this with $[[(y, y) / x^]]$ to get
$[[MCx | Gam, y : U |- {(y, y)/x^} P true]]$, so
$[[MCx | Gam |- all y : U . {(y, y)/x^} P true]]$.  For the
reverse direction, if
$[[MCx | Gam |- all x : U . {(x, x) / x^} P true]]$ then
$[[MCx | Gam, y : U |- all x : U . {(x, x) / x^} P true]]$ so
$[[MCx | Gam, y : U |- {(y, y) / x^} P true]]$ and hence
$[[MCx | Gam |- all x : S & T . {(s, t) / x^} P true]]$
by an inference rule.
\end{proof}


The following lemma justifies decomposition of rigid-rigid equations
between eliminated variables, which is part of the soundness of
problem decomposition.

\begin{lemma}
\label{lem:miller:spiny-sound}
Suppose $[[spiny tw E tw' E']] \mapsto [[P]]$,
$[[MCx | Gam |- tw.E :=> S]]$ and
$[[MCx | Gam |- tw'.E' :=> S']]$.
Then $[[MCx | Gam |- P wf]]$, and if
$[[MCx | Gam |- P true]]$ then
$[[MCx | Gam |- E[tw] ~~ E'[tw'] true]]$.
\end{lemma}

\begin{proof}
Prove both parts simultaneously by induction on $[[E]]$.
\end{proof} 


All the judgments are insensitive to $\eta$-contraction:

\begin{enumlemma}
\label{lem:miller:eta-contract}
\item\label{itm:miller:eta-contract:eq-lam}
  If $[[MCx | Gam |- {\x . NEU x / y} t : T]]$ then
  $[[MCx | Gam |- {\ x . NEU x / y} t =bde {NEU / y} t : T]]$.
\item\label{itm:miller:eta-contract:eq-pair}
  If $[[MCx | Gam |- {(NEU !, NEU -) / y} t : T]]$ then
  $[[MCx | Gam |- {(NEU !, NEU -) / y} t =bde {NEU / y} t : T]]$.
\item\label{itm:miller:eta-contract:true-lam}
  If $[[MCx | {\ x . NEU x / y} Gam |- {\ x . NEU x / y} P true]]$ then
  $[[MCx | {NEU/y} Gam |- {NEU/y} P true]]$.
\item\label{itm:miller:eta-contract:true-pair}
  If $[[MCx | {(NEU !, NEU -) / y} Gam |- {(NEU !, NEU -) / y} P true]]$ then
  $[[MCx | {NEU/y} Gam |- {NEU/y} P true]]$.
\item\label{itm:miller:eta-contract:holds-lam}
  If $[[MCx | {\ x . NEU x / y} Gam |- {\ x . NEU x / y} P holds]]$ then
  $[[MCx | {NEU/y} Gam |- {NEU/y} P holds]]$.
\item\label{itm:miller:eta-contract:holds-pair}
  If $[[MCx | {(NEU !, NEU -) / y} Gam |- {(NEU !, NEU -) / y} P holds]]$ then
  $[[MCx | {NEU/y} Gam |- {NEU/y} P holds]]$.
\item\label{itm:miller:eta-contract:expand-lam}
  If $[[MCx | {\ x . NEU x / y} Gam |- {\ x . NEU x / y} P wf]]$ and
  $[[MCx | {NEU/y} Gam |- {NEU/y} P true]]$ then \\
  $[[MCx | {\ x . NEU x / y} Gam |- {\ x . NEU x / y} P true]]$.
\item\label{itm:miller:eta-contract:expand-pair}
  If $[[MCx | {(NEU !, NEU -) / y} Gam |- {(NEU !, NEU -) / y} P wf]]$ and
  $[[MCx | {NEU/y} Gam |- {NEU/y} P true]]$ then \\
  $[[MCx | {(NEU !, NEU -) / y} Gam |- {(NEU !, NEU -) / y} P true]]$.
\end{enumlemma}

\begin{proof}
Parts (\ref{itm:miller:eta-contract:eq-lam}) and
(\ref{itm:miller:eta-contract:eq-pair}) are by structural induction on
derivations.  The remaining parts follow from them by induction on
derivations, using context conversion
(Lemma~\ref{lem:miller:context-conversion}) and conversion
(Lemma~\ref{lem:miller:conversion}).
\end{proof}


The problem decomposition operation, summarised in
Figure~\longref{fig:miller:prob-decompose}, is sound in that it
preserves well-formedness and provability of problems:

\lemMillerDecompSound*
\label{apx:miller:decomp-sound}

\begin{proof}[Proof of part (a)]
For reflexivity \eqref{eqn:miller:decompose:refl}, $[[Q]]$ is trivial
and hence well-formed.

For $\eta$-expanion of functions \eqref{eqn:miller:decompose:fun},
$[[MCx | Gam |- Pi x : A . B ~~ Pi x : S . T true]]$ from the definition
of problem well-formedness, so
$[[MCx | Gam |- A ~~ S && all x : A & S . {x^</x} B ~~ {x^>/x} T true]]$ by
injectivity.  The case of $\eta$-expansion of pairs
\eqref{eqn:miller:decompose:pair} is similar.

For rigid-rigid decomposition of equations between $\Pi$-types
\eqref{eqn:miller:decompose:pi} or $\Sigma$-types
\eqref{eqn:miller:decompose:sigma}, the second component of the
conjunction is well-formed because the first component may be assumed
as a hypothesis.

For rigid-rigid decomposition of variable applications
\eqref{eqn:miller:decompose:neu}, use
Lemma~\ref{lem:miller:spiny-sound}.

For rigid-rigid mismatch \eqref{eqn:miller:decompose:rigid-fail},
$[[Q]]$ is false and hence well-formed.

For $\eta$-contraction of subterms \eqref{eqn:miller:simp:fun},
\eqref{eqn:miller:simp:pair}, use Lemma~\ref{lem:miller:eta-contract}.

The cases that drop unused parameters or twins
\eqref{eqn:miller:simp:discard}--\eqref{eqn:miller:simp:discard-left-twin}
correspond to proving admissibility for appropriate forms of
strengthening.

Simplification of identical twins \eqref{eqn:miller:simp:refl-twins}
and $\Sigma$-splitting of parameters
\eqref{eqn:miller:simp:param-sigma} give well-formed results by the
substitution lemma (Lemma~\longpref{lem:miller:subs}).
\end{proof}

\begin{proof}[Proof of part (b)]
For reflexivity \eqref{eqn:miller:decompose:refl}, $[[P]]$ holds
definitionally.

For the steps that perform $\eta$-expansion and rigid-rigid
decomposition of $\Pi$ or $\Sigma$-types
\eqref{eqn:miller:decompose:fun}--\eqref{eqn:miller:decompose:sigma},
in each case, $[[P]]$ follows from $[[Q]]$ by a single application of
the appropriate congruence rule from Figure~\ref{fig:miller:prob-cong}.

For rigid-rigid decomposition of variable applications
\eqref{eqn:miller:decompose:neu}, use
Lemma~\ref{lem:miller:spiny-sound}.

For rigid-rigid mismatch \eqref{eqn:miller:decompose:rigid-fail}, the
proof of $[[Q = FF]]$ can be eliminated to produce a proof of $[[P]]$.

For $\eta$-contraction steps \eqref{eqn:miller:simp:fun} and
\eqref{eqn:miller:simp:pair}, use Lemma~\ref{lem:miller:eta-contract}.

The cases that drop unused parameters or twins
\eqref{eqn:miller:simp:discard}--\eqref{eqn:miller:simp:discard-left-twin}
correspond to proving admissibility for appropriate forms of
weakening. 

Lemma~\ref{lem:miller:twin-elimination} proves the required property for
simplification of twins \eqref{eqn:miller:simp:refl-twins}.

For $\Sigma$-splitting of parameters
\eqref{eqn:miller:simp:param-sigma}, instantiating $[[Q]]$ with
$[[\ Tel . x $$ Tel !]]$ for $[[y]]$ and $[[\ Tel . x $$ Tel -]]$ for
$[[z]]$ gives the $[[P]]$ (up to uses of surjective pairing, using
Lemma~\ref{lem:miller:eta-contract}).
% , and instantiating
% $[[P]]$ with $[[\ Tel . (y $$ Tel, z $$ Tel)]]$ gives $[[Q]]$.
\end{proof}

\clearpage

\begin{lemma}[Soundness of pruning]
\label{lem:miller:pruning-sound}
Suppose $[[MCx = MCx0, beta : Pi Tel . T, MCx1]]$.
\begin{enumerate}[(a)]
\item If $[[MCx |- mctx]]$ and
  $[[prune Vars Tel </ ti // i /> |-> Tel']]$
  then $[[MCx0 | Tel' |- ctx]]$, $[[vars(Tel') c= vars(Tel)]]$.
\item If $[[MCx |- mctx]]$ and
  $[[pruneTm Vars t |-> beta Tel']]$ then
  $[[MCx0 | nil |- Pi Tel' . T : Type]]$ and
  $[[MCx0, mvar : Pi Tel' . T | nil |- \ Tel . mvar $$ Tel' : Pi Tel . T]]$.
\end{enumerate}
\end{lemma}

\begin{proof}
Part (a) is by induction on the definition of $[[prune]]$, observing
that the bindings in $[[Tel']]$ are a subset of those in $[[Tel]]$,
and that $[[prune]]$ retains a binding $[[x : S]]$ only if the free
variables of $[[S]]$ have been retained in $[[Tel']]$.
Part (b) then follows from part (a), and the fact that $[[pruneTm]]$
checks that $[[FV(T) c= vars(Tel')]]$, so the type $[[Pi Tel' . T]]$
is well-formed.
\end{proof}



\lemMillerStepSound*
\label{apx:miller:step-sound}

\begin{proof}
By induction on the step taken.

For inversion \eqref{eqn:miller:unify:solve},
$[[id : MCx, alpha : T, MCx [= MCx, MCx0, alpha := \ </ xi // i /> . t : T, MCx1]]$
since $[[MCx0, MCx1]]$ is a dependency-respecting permutation of $[[MCx]]$
and the solution for $[[alpha]]$ is well-typed.  Moreover
$[[all Gam . alpha </ xi // i /> ~~ t]]$ holds since
$[[EQNS alpha </ xi // i /> =bde `(\ </ xi // i /> . t) </ xi // i />` =bde t]]$.

For occurs check failure \eqref{eqn:miller:unify:occur-check-fail}, the
result is trivial since any problem is true in a failed
metacontext.

For equation solving by intersection \eqref{eqn:miller:unify:same},
observe that
$[[all Gam . alpha </ xi // i /> ~~ alpha </ yi // i />]]$ holds since
$[[EQNS alpha </ xi // i /> =bde `(\ Tel . beta $$ Tel') </ xi // i />` =bde beta $$ Tel']]$
by the definition of intersection, and similarly
$[[EQNS alpha </ yi // i /> =bde `(\ Tel . beta $$ Tel') </ yi // i />` =bde beta $$ Tel']]$.

For pruning \eqref{eqn:miller:unify:prune}, use
Lemma~\ref{lem:miller:pruning-sound}.

For pruning failure \eqref{eqn:miller:unify:prune-fail}, the result is
trivial since $[[MCx']]$ is failed.

For $\Sigma$-splitting \eqref{eqn:miller:metasimp:sigma}, it suffices
to check that if $[[MCx | nil |- Pi Tel . Sigma x : S . T : Type]]$
then $[[MCx | nil |- Pi Tel . S : Type]]$;
$[[MCx, alpha0 : Pi Tel . S | nil |- Pi Tel . {alpha0 $$ Tel / x} T : Type]]$ and
$[[MCx, alpha0 : Pi Tel . S, alpha1 : Pi Tel . {alpha0 $$ Tel / x} T | nil |- \ Tel . (alpha0 $$ Tel, alpha1 $$ Tel) : Pi Tel . Sigma x : S . T]]$.

For uncurrying \eqref{eqn:miller:metasimp:pi-sigma}, a similar check
is needed.

For problem decomposition \eqref{eqn:miller:unify:decompose},
Lemma~\ref{lem:miller:decomp-sound} gives that
$[[MCx, ? all Gam . P |- mctx]]$ and $[[P |=>d Q]]$ implies
$[[MCx, ? all Gam . Q | nil |- all Gam . P true]]$, since
$[[MCx, ? all Gam . Q | Gam |- Q true]]$.

For conjunction splitting \eqref{eqn:miller:unify:conj} and removing
trivial problems \eqref{eqn:miller:unify:trivial}, the result is
trivial.

For the symmetry step \eqref{eqn:miller:unify:sym}, the result follows
by induction and symmetry of the definitional equality
(Lemma~\ref{lem:miller:equivalence}).

For the suffix step \eqref{eqn:miller:unify:suffix}, observe that if
$[[theta : MCx [= MCx']]$ and $[[MCx, MCx0 |- mctx]]$ then
$[[MCx', theta @ MCx0 |- mctx]]$ and weakening means that
$[[(theta, id) : MCx, MCx0 [= MCx', theta @ MCx0]]$.
\end{proof}



\subsection{Generality}

I will need standard no confusion and no cycle results for the
definitional equality, in order to prove that the steps that reject
impossible equations are most general.


\begin{lemma}[No confusion]
\label{lem:miller:no-confusion}
If $[[s _||_ t]]$ then there are no $[[MCx]]$ and $[[Gam]]$ such that
$[[MCx | Gam |- s =bde t : T]]$.  Moreover, if $[[s _||_ t]]$ then
$[[theta s _||_ theta t]]$ for any metasubstitution $[[theta]]$.
\end{lemma}

\begin{proof}
By induction on the derivation of $[[s _||_ t]]$, and inversion on the
definitional equality relation for the first part.
\end{proof}

\begin{lemma}[No cycle]
\label{lem:miller:no-cycle}
Suppose $[[t]]$ contains a strong rigid occurrence of
$[[_alpha </ ti // i />_]]$, or a rigid occurrence of
$[[_alpha </ yi // i />_]]$.  Then there are no $[[MCx]]$, $[[Gam]]$,
$[[theta]]$ and $[[T]]$ such that
$[[MCx | Gam |- theta (alpha </ xi // i />) =bde theta t : T]]$.
\end{lemma}

\begin{proof}
Suppose otherwise, and without loss of generality assume that
$[[theta]]$ substitutes $[[\ </ xi // i /> . s]]$ for $[[alpha]]$, so
$[[theta (alpha </ xi // i />) = s]]$.  If $[[_alpha </ ti // i />_]]$
occurs strong rigidly (under a canonical constructor such as $\Pi$) in
$[[t]]$, then
$[[ [</ ti/xi // i />] s = [</ ti/xi // i />] (theta t)]]$ occurs
strong rigidly in $[[theta t]]$.  But substitution cannot remove
strong rigid occurrences of subterms, so repeating this observation
shows that $[[s]]$ contains an infinitely deep tree of canonical
constructors, which is a contradiction.
%% cf. Reed's Theorem 5.1.7

If $[[_alpha </ yi // i />_]]$ occurs rigidly (under a canonical
constructor or variable) in $[[t]]$, then $[[ [</ yi/xi // i />] s]]$
occurs rigidly in $[[theta t]]$.  Now renaming does not change the
size of a term, so $[[s]]$ is the same size as a subterm of itself,
which is a contradiction.
\end{proof}


\begin{lemma}
\label{lem:miller:eq-fv}
If $[[MCx | Gam |- s =bde t : T]]$ then
$[[FV(s) = FV(t)]]$.
% $[[FVrig(s) c= FV(t)]]$ and $[[FVrig(t) c= FV(s)]]$.
\end{lemma}

\begin{proof}
By induction on the derivation.
\end{proof}


\lemMillerDecompGeneral*
\label{apx:miller:decomp-general}

\begin{proof}
Lemma~\longref{lem:miller:metasubs} implies
$[[MCx' | nil |- theta (all Gam . P) true]]$,
so $[[MCx' | nil |- theta (all Gam . P) holds]]$ by
Corollary~\longref{cor:miller:true-implies-holds}.  Now proceed by case
analysis on $[[P |=>d Q]]$, supposing that $[[theta (all Gam . P)]]$
is solved and showing that $[[theta (all Gam . Q)]]$ is solved.
Without loss of generality assume that $[[Gam]]$ contains no
twins,\footnote{By definition, a problem involving twins is solved if
  the types are equal and the corresponding problem without twins is
  solved.}  so suppose $[[MCx' | theta @ Gam |- P holds]]$ and show that
$[[MCx' | theta @ Gam |- Q holds]]$.

For reflexivity \eqref{eqn:miller:decompose:refl}, $[[Q]]$ is trivial.

For the $\eta$-expansion and rigid-rigid decomposition steps
\eqref{eqn:miller:decompose:fun}--\eqref{eqn:miller:decompose:neu},
each case follows from inversion on the definitional equality: for
example, consider the rule for $\Pi$-types
\eqref{eqn:miller:decompose:pi}.  If
$[[MCx' | theta @ Gam |- Pi x : theta A . theta B =[Pi x : U . V]= Pi x : theta S . theta T : Set]]$
then
$[[MCx' | theta @ Gam |- theta A =[U]= theta S : Set]]$  and
$[[MCx' | theta @ Gam, x : U |- theta B =[V]= theta T : Set]]$
by inversion.  Hence
$[[MCx' | nil |- theta (all Gam . A ~~ S && all x : A & S . {x^</x} B ~~ {x^>/x} T) holds]]$.

For the rigid-rigid mismatch step
\eqref{eqn:miller:decompose:rigid-fail}, observe that metasubstitution
cannot remove rigid differences, and rigidly different terms cannot be
definitionally equal, by Lemma~\ref{lem:miller:no-confusion}.  Thus
there can be no solution $[[theta]]$.

For the $\eta$-contraction steps \eqref{eqn:miller:simp:fun} and
\eqref{eqn:miller:simp:pair}, use Lemma~\ref{lem:miller:eta-contract}.

The cases that drop unused parameters or twins
\eqref{eqn:miller:simp:discard}--\eqref{eqn:miller:simp:discard-left-twin}
correspond to proving admissibility for appropriate forms of
strengthening.

For simplification of twins \eqref{eqn:miller:simp:refl-twins}, there
is nothing to prove, as the definition of
$[[all x : S & T . P holds]]$ means
$[[MCx | Gam |- S =[U]= T : Type]]$ and
$[[all x : U . {(x,x)/x^} P holds]]$.

For $\Sigma$-splitting of parameters
\eqref{eqn:miller:simp:param-sigma}, use
Lemma~\longref{lem:miller:subs-holds}.
\end{proof}


\begin{lemma}[Generality of pruning]
\label{lem:miller:pruning-general}
If $[[pruneTm (FV(E)) t |-> beta Tel']]$ and there is some
$[[theta : MCx, beta : Pi Tel . T, MCx' [= MCx1]]$ such that
$[[MCx1 | theta @ Gam |- theta (E[alpha]) =bde theta t : U]]$, then
there exists
$[[msubs : MCx, mvar : Pi Tel' . T,
  beta := \ Tel . mvar $$ Tel' : Pi Tel . T, MCx', ? all Gam . E[alpha] ~~ t
  [= MCx1]]$ with
$[[theta == msubs . id]]$.
\end{lemma}

\begin{proof}
Let $[[theta = (theta0, s/beta, theta1)]]$ and observe that
$[[s =bde \ Tel . u]]$ up to $\eta$-conversion.  To see that
$[[FV(u) c= vars(Tel')]]$, suppose otherwise, i.e. assume
$[[xj :<: FV(u) \ vars(Tel')]]$.  
By definition of pruning there is some subterm
$[[beta </ ti // i />]]$ of $[[t]]$ such that
$[[prune Vars Tel </ ti // i /> |-> Tel']]$.  Thus
$[[theta t]]$ contains some $[[theta tj]]$ with
$[[FVrig(theta tj) c/= Vars]]$.  Hence
$[[FV(theta t) c/= FV(theta (E[alpha]))]]$, which 
contradicts Lemma~\ref{lem:miller:eq-fv}.
Thus $[[FV(u) c= vars(Tel')]]$, so the cofactor $[[msubs]]$ can be taken to be
$[[(theta0, (\ Tel' . u)/mvar, (\ Tel . u)/beta, theta1)]]$.
\end{proof}


%% A metasubstitution $[[theta : MCx [= MCx']]$ is an
%% \define{isomorphism} if there exists $[[theta' : MCx' [= MCx]]$ such that
%% $[[theta' . theta == id : MCx [= MCx]]$ and
%% $[[theta . theta' == id : MCx' [= MCx']]$.  Observe that
%% conjunction splitting \eqref{eqn:miller:unify:conj} and metavariable
%% simplification \eqref{eqn:miller:metasimp:sigma},
%% \eqref{eqn:miller:metasimp:pi-sigma} induce isomorphisms. 


\thmMillerGeneral*
\label{apx:miller:general}

\begin{proof}
By induction on the step taken.  In each case, construct a suitable
cofactor $[[msubs]]$.  If the induced metasubstitution 
$[[id : MCx0 [= MCx1]]$ is an isomorphism, its inverse can be
composed with $[[theta]]$ to obtain the required cofactor
(Lemma~\longpref{lem:milner:isomorphism}).

For equation solving by inversion \eqref{eqn:miller:unify:solve}, let
$[[msubs]]$ be the appropriate permutation of $[[theta]]$.  Observe
that $[[theta]]$ is a solution so
$[[MCx' | nil |- theta (all Gam . alpha </ xi // i /> ~~ t) holds]]$
and hence
$[[MCx' | theta @ Gam |- `(theta alpha) </ xi // i />` =bde theta t : T]]$.
Then
$[[MCx' | nil |- theta alpha =bde theta (\ </ xi // i /> . t) : Pi Tel . T]]$
by congruence of $\lambda$, $\eta$-expansion and strengthening, so
$[[theta == msubs . id]]$.

For occurs check failure \eqref{eqn:miller:unify:occur-check-fail},
there can be no solution $[[theta]]$ by
Lemma~\ref{lem:miller:no-cycle}.

For equation solving by intersection \eqref{eqn:miller:unify:same},
$[[MCx' | nil |- theta (all Gam . alpha </ xi // i /> ~~ alpha </ yi // i />) holds]]$
implies
$[[MCx' | theta @ Gam |- `(theta alpha) </ xi // i />` =bde `(theta alpha) </ yi // i />` : T]]$.
Up to $\eta$, $[[theta alpha]]$ is of the form $[[\ Tel . t]]$, and
any variable bound in $[[Tel]]$ corresponding to distinct variables in
$[[</ xi // i />]]$ and $[[</ yi // i />]]$ must not occur in $[[t]]$,
as the above definitional equality would fail.  Hence
$[[msubs]]$ can substitute $[[\ Tel' . t]]$ for $[[beta]]$.

For pruning \eqref{eqn:miller:unify:prune}, use
Lemma~\ref{lem:miller:pruning-general}.

For pruning failure \eqref{eqn:miller:unify:prune-fail},
observe that metasubstitution cannot add free variables
(i.e.\ $[[FV(theta s) c= FV(s)]]$) or remove rigid occurrences of free
variables (i.e.\ $[[FVrig(s) c= FVrig(theta s)]]$), so the existence
of a solution would contradict Lemma~\ref{lem:miller:eq-fv}.

For $\Sigma$-splitting \eqref{eqn:miller:metasimp:sigma}, the induced
metasubstitution is an isomorphism, with the inverse given by substituting
$[[\ Tel . alpha !]]$ for $[[alpha0]]$ and $[[\ Tel . alpha -]]$ for
$[[alpha1]]$.

Similarly, uncurrying \eqref{eqn:miller:metasimp:pi-sigma} induces an
isomorphism (with the inverse given by currying).

For problem decomposition \eqref{eqn:miller:unify:decompose},
Lemma~\ref{lem:miller:decomp-general} shows that
$[[msubs = theta]]$ suffices.

For conjunction splitting \eqref{eqn:miller:unify:conj} and removal of
trivial problems \eqref{eqn:miller:unify:trivial}, the induced
metasubstitution is an isomorphism.

For the symmetry step \eqref{eqn:miller:unify:sym}, the result follows
from the inductive hypothesis and the fact that definitional equality
is symmetric.

For the suffix step \eqref{eqn:miller:unify:suffix}, the result
follows by induction.
\end{proof}



\subsection{Partial completeness}

\lemMillerProgress*
\label{apx:miller:progress}

\begin{proof}
By case analysis on the first unsolved problem in $[[MCx]]$, using step
\eqref{eqn:miller:unify:suffix} to skip later problems.  If the first
problem is a conjunction, step \eqref{eqn:miller:unify:conj} applies.
If not, it is of the form $[[all Gam . (s : S) ~~ (t : T)]]$.
Without loss of generality, assume that $[[Gam]]$ contains no twins
(otherwise they can be removed by step
\eqref{eqn:miller:simp:refl-twins}).  Now
$[[MCx | Gam |- (S : Type) ~~ (T : Type) true]]$ by the heterogeneity
invariant, and hence $[[MCx | Gam |- S =bde T : Type]]$ by
Corollary~\ref{cor:miller:true-implies-holds}.  In particular,
$[[FV(S) = FV(T)]]$ by Lemma~\ref{lem:miller:eq-fv}.

If $[[E'[beta] ]]$ is a subterm of $[[s]]$ or $[[t]]$, the pattern
condition means that $[[E']]$ consists only of projections and
applications to variables.  But any projections may be eliminated by
the lowering step \eqref{eqn:miller:metasimp:sigma}, so assume
it includes only variables.

Now consider the possible cases for $[[s]]$ and $[[t]]$.  If they are
identical, then step \eqref{eqn:miller:decompose:refl} removes the
reflexive equation.  If one of them is a function or pair, then the
appropriate $\eta$-expansion step \eqref{eqn:miller:decompose:fun} or
\eqref{eqn:miller:decompose:pair} applies.

If they are both rigid, then either the heads match so one of the
decomposition steps
\eqref{eqn:miller:decompose:pi}--\eqref{eqn:miller:decompose:neu}
applies, or they do not and the algorithm fails with
\eqref{eqn:miller:decompose:rigid-fail}.

Otherwise, one of them is flexible.  Suppose without loss of
generality, using the symmetry step \eqref{eqn:miller:unify:sym} if
necessary, that $[[s = alpha </ xi // i />]]$, and consider the
possible cases for $[[t]]$.

If $[[t = alpha </ yi // i />]]$ then step
\eqref{eqn:miller:unify:same} applies: intersection always succeeds,
and the condition on the free variables must hold since $[[S]]$ and
$[[T]]$ have the same free variables, so any variable removed by
intersection cannot occur in the type of $[[alpha]]$.

If $[[t]]$ has a flexible occurrence of a variable that is not one of
the $[[</ xi // i />]]$, then pruning will take a step
\eqref{eqn:miller:unify:prune}; the pattern condition ensures it will
not get stuck.  If $[[t]]$ has a rigid occurrence of a forbidden
variable, then unification will fail with step
\eqref{eqn:miller:unify:prune-fail}.

If $[[t]]$ contains a rigid occurrence of $[[alpha]]$, then the occur
check step \eqref{eqn:miller:unify:occur-check-fail} applies, since
the evaluation context of $[[alpha]]$ consists only of variables.  By
the pattern condition, $[[t]]$ contains no flexible occurrences of
$[[alpha]]$.

Finally, to apply the solution step \eqref{eqn:miller:unify:solve},
an appropriate permutation of the
metacontext must exist, so that all the dependencies of $[[t]]$ can be
moved before $[[alpha]]$.  Observe that the type of $[[t]]$ does not
transitively depend on $[[alpha]]$, since it is equal to the type of
$[[alpha </ xi // i />]]$.  Now by induction on the typing derivation
for $[[t]]$, using the pattern condition and the fact that $[[t]]$
does not contain $[[alpha]]$, none of the subterms of $[[t]]$ have
types that depend on $[[alpha]]$.  In particular, none of the
metavariables that occur in $[[t]]$ have types that depend on
$[[alpha]]$, so an appropriate permutation exists.  (This
induction requires the result type of an if-expression to contain no
metavariables.)
\end{proof}
