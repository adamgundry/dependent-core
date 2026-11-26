% -*- mode: Latex;-*-

%include mylhs2TeX.lhs

\section{Consistency of evidence language coercions}
\label{apx:proofs-evidence}

The overall structure of the consistency proof for coercions in the
evidence language is described in
Section~\longref{sec:evidence:consistency}.  Here I will detail the
proofs that were previously omitted, and prove required additional
results.

Note that the reduction relation is closed under substitution:

\begin{lemma}
\label{lem:evidence:stepsubst}
If $[[thing kpush---> thing']]$ then
$[[ [vec/Tel] thing kpush---> [vec/Tel] thing']]$.
\end{lemma}

\begin{proof}
By induction on the reduction step used.
\end{proof}


\lemEvidenceAliveTrans*
\label{apx:proofs:alive-trans}

\begin{proof}
Proceed by induction on $[[k]]$ and inversion on $[[Alive_k(phi)]]$.

Consider the case for quantifiers, where 
$[[Alive_k(typhase a1 : kap1 . tau1 ~ typhase a2 : kap2 . tau2)]]$ and
$[[Alive_k(typhase a2 : kap2 . tau2 ~ typhase a3 : kap3 . tau3)]]$.
By definition, $[[Alive_k(gam1 : kap1 ~ kap2)]]$ 
for some $[[gam1]]$, and
$[[Alive_k(kap2 ~ kap3)]]$, so
induction gives
$[[Alive_k(kap1 ~ kap3)]]$.
In order to demonstrate that
$[[Alive_k(typhase a1 : kap1 . tau1 ~ typhase a3 : kap3 . tau3)]]$,
suppose $[[upsilon1]]$ and $[[upsilon3]]$ have
$[[Alive_l((upsilon1 : kap1) ~ (upsilon3 : kap3))]]$
for $l < k$, and seek to prove
$[[Alive_l([upsilon1/a1] tau1 ~ [upsilon3/a3] tau3)]]$.
But
$[[Alive_l([upsilon1/a1] tau1 ~ [upsilon1 |> gam1/a2] tau2)]]$ and
$[[Alive_l([upsilon1 |> gam1/a2] tau2 ~ [upsilon3/a3] tau3)]]$, 
so the result follows by induction.

The other cases where all three types are structural are similar.

If all three types are computational, then they can each take a step
by definition, and the reducts are related by induction.

If $[[tau]]$ is computational but $[[upsilon]]$ and $[[kap]]$ are
structural, then the definition gives $[[tau']]$ structural or coerced
such that $[[tau ---*> tau']]$ and $[[Alive_k(tau' ~ upsilon)]]$.
Then induction gives $[[Alive_k(tau' ~ kap)]]$ and hence
$[[Alive_k(tau ~ kap)]]$ by definition.

%% If $[[upsilon]]$ is computational but $[[tau]]$ and $[[kap]]$ are
%% structural, then there is some $[[upsilon']]$ such that
%% $[[upsilon ---*> upsilon']]$, $[[Alive_k(tau ~ upsilon')]]$ and
%% $[[Alive_k(upsilon' ~ kap)]]$.  Then the result follows by induction.

If $[[tau]]$ and $[[upsilon]]$ are computational but $[[kap]]$ is
structural, then the definition gives $[[upsilon']]$ structural or
coerced such that $[[upsilon ---*> upsilon']]$ and
$[[Alive_k(upsilon' ~ kap)]]$.  Then there exists $[[tau']]$ such 
that $[[tau ---*> tau']]$ and $[[Alive_k(tau' ~ upsilon')]]$, so
induction gives $[[Alive_k(tau' ~ kap)]]$ and hence
$[[Alive_k(tau ~ kap)]]$.

The other cases where some of the types are computational and some
are structural are similar.

If any of $[[tau]]$, $[[upsilon]]$ and $[[kap]]$ are coerced, then the
coercion(s) can be removed and the underlying types are compatible by
induction.
\end{proof}


I need a couple of auxiliary results to prove that compatibility is
closed under reduction.  The first is straightforward.

\begin{lemma}
\label{lem:evidence:alive-h-telco}
Suppose $[[nil |- H :all Tel [> tau]]$ and $[[nil |-tc telco : Tel]]$.  Then
for any $k$,
$[[Alive_k(H lefts telco ~ H rights telco)]]$ if and only if
$[[Alive_k(telco : Tel)]]$.
\end{lemma}

\begin{proof}
By induction on the length of $[[telco]]$.
\end{proof}


Showing that compatible expressions satisfy progress is more
interesting.  This does not imply progress in general, because only
type expressions (at phase $[[all]]$) are covered and they must be in
the diagonal of compatibility.

\begin{lemma}[Progress for compatible expressions]
\label{lem:evidence:alive-progress}
If $[[Alive_k(tau ~ tau)]]$ for $k > 0$ then either $[[tau]]$ is a
coerced value type or $[[tau]]$ can take a step.
\end{lemma}

\begin{proof}
By induction on $[[tau]]$ and inversion on
$[[Alive_k(tau ~ tau)]]$.  If $[[tau]]$ is
computational then the definition states that it can take a step.  If
$[[tau = tau' |> gam]]$ is coerced then
$[[Alive_k(tau' ~ tau')]]$ so by induction either $[[tau']]$ is
a coercion, a coerced value or can take a step, which implies the
result.  Otherwise, $[[tau]]$ is structural: either it is
immediately a value type, or it is an application $[[tau' thing]]$
and $[[Alive_k(tau' ~ tau')]]$ so induction on $[[tau']]$
implies the result.
\end{proof}


To deal with one coercion being cast by another, I need to show that
compatibility of two propositions ($[[phi1 ~ phi2]]$) means
compatibility of $[[phi1]]$ implies compatibility of $[[phi2]]$.
Observe that $[[phi1]]$ and $[[phi2]]$ are syntactically restricted to
be quantified equations, not arbitrary types.  Proving this lemma is
the motivation for restricting quantification at phase $[[prf]]$ to
syntactic propositions only.

\begin{lemma}
\label{lem:evidence:cast-cast}
If $[[Alive_k(phi1)]]$ and $[[Alive_k(phi1 ~ phi2)]]$ then
$[[Alive_k(phi2)]]$.
\end{lemma}

\begin{proof}
Proceed by induction on $[[k]]$ and case analysis on $[[phi1]]$ and
$[[phi2]]$.  Since they are both equations or quantified propositions,
the definition of $[[Alive_k(phi1 ~ phi2)]]$ implies that they have
the same form.

If $[[phi1 = tau1 ~ upsilon1]]$ then
$[[phi2 = tau2 ~ upsilon2]]$ where
$[[Alive_k(tau1 ~ tau2)]]$ and $[[Alive_k(upsilon1 ~ upsilon2)]]$.
Moreover $[[Alive_k(tau1 ~ upsilon1)]]$, so
$[[Alive_k(tau2 ~ upsilon2)]]$ by transitivity
(Lemma~\ref{lem:evidence:alive-trans}).

If $[[phi1 = prf c1 : phi1' . phi1'']]$ then
$[[phi2 = prf c2 : phi2' . phi2'']]$.
For $[[Alive_k(prf c2 : phi2' . phi2'')]]$,
suppose $[[eta]]$ is such that $[[Alive_l(eta : phi2')]]$
for some $l < k$.  Now
$[[Alive_l(gam : phi2' ~ phi1')]]$ for some $[[gam]]$ by definition
of $[[Alive_k(phi1 ~ phi2)]]$ and downward closure
(Lemma~\longpref{lem:evidence:downward-closure}).  By induction,
$[[Alive_l(eta |> gam : phi1')]]$.  Then
$[[Alive_l([eta |> gam/c1] phi1'' ~ [eta/c2] phi2'')]]$
by definition of $[[Alive_k(phi1 ~ phi2)]]$.
Moreover, $[[Alive_l([eta |> gam/c1] phi1'')]]$ by definition
of $[[Alive_k(phi1)]]$.  Hence
$[[Alive_l([eta/c2] phi2'')]]$ by induction, so
$[[Alive_k(prf c2 : phi2' . phi2'')]]$ as required.

If $[[phi1 = dyn x1 : tau1 . phi1']]$ then
$[[phi2 = dyn x2 : tau2 . phi2']]$.  Now the assumptions imply
$[[Alive_k(phi1')]]$ and $[[Alive_k(phi1' ~ phi2')]]$,
so $[[Alive_k(phi2')]]$ by induction, and hence $[[Alive_k(phi2)]]$.

Finally, if
$[[phi1 = typhase a1 : kap1 . phi1']]$ then
$[[phi2 = typhase a2 : kap2 . phi2']]$.
To show $[[Alive_k(typhase a2 : kap2 . phi2')]]$,
suppose $[[nil |- tau :all kap2]]$ and
$[[Alive_l(tau ~ tau)]]$ for some $l < k$.
Now $[[Alive_k(phi1 ~ phi2)]]$ implies
$[[Alive_k(eta : kap2 ~ kap1)]]$ for some $[[eta]]$.
Moreover,
$[[Alive_l([tau |> eta/a1] phi1')]]$ 
and
$[[Alive_l([tau |> eta/a1] phi1' ~ [tau/a2] phi2')]]$
follow from the assumptions, so
$[[Alive_l([tau/a2] phi2')]]$ by induction.  Hence
$[[Alive_k(typhase a2 : kap2 . phi2')]]$ as required.
\end{proof}


The following result shows that the $\inchkw{step}$ coercion preserves
compatibility.

\lemEvidenceAliveReduction*
\label{apx:proofs:alive-reduction}

\begin{proof}
By induction on $[[k]]$ and the reduction step $[[tau ---> upsilon]]$.

\rulecase{\inchdrulestepXXcxXXcast{}}
If $[[Alive_k(THINGY thing |> eta ~ thing |> eta)]]$ then
$[[Alive_k(THINGY thing ~ thing)]]$ and $[[Alive_{k-un}(eta : phi)]]$.  Hence
$[[Alive_{k-un}(THINGY thing ~ thing')]]$ by induction, so
$[[Alive_{k-un}(THINGY thing |> eta ~ thing' |> eta)]]$ as required.

\rulecase{\inchdrulestepXXcxXXapp{}}
If $[[Alive_k(THINGY thing thing'' ~ thing thing'')]]$ then
$[[Alive_k(THINGY thing ~ thing)]]$ so by induction
$[[Alive_{k-un}(THINGY thing ~ thing')]]$ and hence
$[[Alive_{k-un}(THINGY thing thing'' ~ thing' thing'')]]$.

\rulecase{\inchdrulestepXXcxXXcase{}}
If
$[[Alive_k(THINGY case thing of </ alti // i />
               ~ case thing of </ alti // i />)]]$
then
$[[Alive_{k-un}(THINGY case thing' of </ alti // i />
                   ~ case thing' of </ alti // i />)]]$
by definition.
By Lemma~\ref{lem:evidence:alive-progress}, there is $[[tau]]$ with
$[[case thing' of </ alti // i /> ---> tau]]$, and induction gives
$[[Alive_{k-2}(THINGY case thing' of </ alti // i /> ~ tau)]]$.  Hence
by definition
$[[Alive_{k-un}(THINGY case thing of </ alti // i />
                    ~ case thing' of </ alti // i />)]]$.

\rulecase{\inchdrulestepXXcxXXdcase{}}
Similar to previous case.

\rulecase{\inchdrulestepXXcase{}} \\
If
$[[Alive_k(case K tyvec vec of </ alti // i />
         ~ case K tyvec vec of </ alti // i />)]]$
then $[[Alive_{k-un}(THINGY [vec/Tel] thing ~ [vec/Tel] thing)]]$ by
definition.  If $[[ [vec/Tel] thing]]$ is computational, then proceed
as in the previous two cases.  If it is structural, then
$[[Alive_{k-un}(THINGY case K tyvec vec of </ alti // i />
                      ~ [vec/Tel] thing)]]$
is immediate from the definition.  If it is coerced, then unwrap
coercions until a computational or structural type is reached, and the
required property follows as before.

\rulecase{\inchdrulestepXXdcase{}}
Similar to previous case.

\rulecase{\inchdrulestepXXdef{}}
Similar to previous case.

%% \rulecase{\inchdrulestepXXbeta{}}
%% Impossible since $\lambda$-abstractions are not well-typed at phase
%% $[[all]]$.

\rulecase{\inchdrulestepXXtpush{}} \\
If $[[Alive_k(THINGY (val |> gam) tau ~ (val |> gam) tau)]]$ then
the definition gives
$[[Alive_k(THINGY val ~ val)]]$,
$[[Alive_k(tau ~ tau)]]$ and
$[[Alive_{k-un}(gam : typhase a1 : kap1 . tau1 ~ typhase a2 : kap2 . tau2)]]$.  Hence
$[[Alive_{k-un}(THINGY val |> gam ~ val)]]$.  Now
$[[Alive_{k-un}(gam0 : kap2 ~ kap1)]]$, so
$[[Alive_{k-un}(tau ~ tau |> gam0)]]$
and $[[Alive_{k-2}(gam1 : [tau |> gam0 / a1] tau1 ~ [tau/a2] tau2)]]$.
Thus
$[[Alive_{k-un}(THINGY (val |> gam) tau ~ val (tau |> gam0) |> gam1)]]$.

\rulecase{\inchdrulestepXXcpush{}}
If $[[Alive_k(THINGY (val |> gam) eta ~ (val |> gam) eta)]]$ then
$[[Alive_k(THINGY val ~ val)]]$,
$[[Alive_{k-un}(eta : phi2)]]$ and
$[[Alive_{k-un}(gam : prf c1 : phi1 . tau1 ~ prf c2 : phi2 . tau2)]]$.
Hence
$[[Alive_{k-un}(THINGY val |> gam ~ val)]]$.  Now
$[[Alive_{k-un}(gam0 : phi2 ~ phi1)]]$, so
$[[Alive_{k-2}(eta |> gam0 : phi1)]]$ by
Lemma~\ref{lem:evidence:cast-cast},
and $[[Alive_{k-2}(gam1 : [eta |> gam0 / c1] tau1 ~ [eta/c2] tau2)]]$.
From this it follows that
$[[Alive_{k-un}(THINGY (val |> gam) eta ~ val (eta |> gam0) |> gam1)]]$.

\rulecase{\inchdrulestepXXpush{}}
If $[[Alive_k(THINGY (val |> gam) thing ~ (val |> gam) thing)]]$ then
$[[Alive_k(THINGY val ~ val)]]$,
$[[Alive_k(THINGY thing ~ thing)]]$ and
$[[Alive_{k-un}(gam : dyn a1 : kap1 . tau1 ~ dyn a2 : kap2 . tau2)]]$.
Hence
$[[Alive_{k-un}(THINGY val |> gam ~ val)]]$.  Now
$[[Alive_{k-un}(gam0 : kap2 ~ kap1)]]$
and $[[Alive_{k-2}(gam1 : tau1 ~ tau2)]]$.
Hence
$[[Alive_{k-un}(THINGY thing ~ thing |> gam0)]]$
and so
$[[Alive_{k-un}(THINGY (val |> gam) thing ~ val (thing |> gam0) |> gam1)]]$.

\rulecase{\inchdrulestepXXcoe{}}
If $[[Alive_k(THINGY (val |> gam) |> gam' ~ (val |> gam) |> gam')]]$ then
$[[Alive_k(THINGY val ~ val)]]$, $[[Alive_{k-un}(gam : tau0 ~ tau1)]]$ and
$[[Alive_{k-un}(gam' : tau1 ~ tau2)]]$.
Transitivity gives $[[Alive_{k-un}(tau0 ~ tau2)]]$ and hence
$[[Alive_k(THINGY (val |> gam) |> gam' ~ val |> (gam ; gam'))]]$.

\rulecase{\inchdrulestepXXkpush{}} \\
If $[[Alive_k((K </ taui // i /> vec) |> gam
              ~ (K </ taui // i /> vec) |> gam)]]$
then the definition gives
$[[Alive_k(K </ taui // i /> vec ~ K </ taui // i /> vec)]]$ and
$[[Alive_{k-un}(gam : DT </ taui // i /> ~ DT </ upsiloni // i />)]]$.
Lemma~\ref{lem:evidence:alive-h-telco} gives
$[[Alive_{k-un}(</ (taui , upsiloni , nth i gam) // i />
                : </ all ai : kapi // i />)]]$
and
$[[Alive_{k-un}(</ (taui , upsiloni , nth i gam) // i />, telco
                : </ all ai : kapi // i />, Tel)]]$
follows from the definition on coerced types since telescoped coercion
extension appends coerced copies of types.
Hence
$[[Alive_{k-un}(K </ taui // i /> lefts telco
            ~ K </ upsiloni // i /> rights telco)]]$ 
and so
$[[Alive_{k-un}((K </ taui // i /> vec) |> gam
             ~ K </ upsiloni // i /> rights telco)]]$
as required.
\end{proof}


To prove congruence for case analysis, I need that whenever an
expression is equivalent to an applied constructor, the expression
reduces to the same head constructor (possibly under a coercion).
This follows from the definition of compatibility on structural
expressions.

\begin{lemma}
\label{lem:evidence:alive-matchH}
If $[[Alive_k(H vec ~ tau)]]$ then either $[[tau ---*> H vec']]$ or
$[[tau ---*> H vec' |> gam]]$, and $[[Alive_k(H vec ~ H vec')]]$.
\end{lemma}

\begin{proof}
By induction on the length of $[[vec]]$ and the structure of
$[[tau]]$.
\end{proof}



\lemEvidenceCongCase*
\label{apx:proofs:cong-case}

\begin{proof}
By induction on $[[k]]$, $[[sht]]$ and $[[sht']]$.

If $[[sht kpush---> sht0]]$ and $[[sht' kpush---> sht0']]$, then
Lemma~\longref{lem:evidence:alive-reduction} and transitivity give
$[[Alive_{k-un}(FAKE sht0 ~ FAKE sht0')]]$, and
$[[Alive_{k-un}(d_case FAKE sht0 of </ alti // i />
             ~ d_case FAKE sht0' of </ alti' // i />)]]$
by induction, so the result follows.

Suppose without loss of generality that $[[sht]]$ cannot step, then
by Lemma~\ref{lem:evidence:alive-progress} either $[[k = oh]]$ (and
the result is trivial) or $[[sht]]$ is a value.  It
cannot have an outermost coercion, since
Lemma~\ref{lem:evidence:alive-matchH} ensures the case scrutinee push step would be
applicable.  The canonical forms lemma
(Lemma~\ref{lem:evidence:canonical-forms}) means that
$[[sht = K </ tauj // i /> vec]]$.  By
Lemma~\ref{lem:evidence:alive-matchH},
$[[sht' ---*> K </ tauj' // i /> vec']]$ and
$[[Alive_k(K </ tauj // i /> vec ~ K </ tauj' // i /> vec')]]$.

For $[[case]]$ expressions, there are
$[[K Tel0 -> tau0 :<: </ alti // i />]]$ and
$[[K Tel0' -> tau0' :<: </ alti' // i />]]$, so
$$[[case K </ tauj // i /> vec of </ alti // i/> ---> [vec/Tel0] tau0]]
\text{  and  } 
[[case K </ tauj' // i /> vec' of </ alti' // i/> ---> [vec'/Tel0'] tau0']].$$
Moreover $[[Alive_k(K Tel0 -> tau0 ~~ K Tel0' -> tau0')]]$ gives
$[[Alive_k(Tel0 <~> Tel0' [> (tau0 ~ tau'))]]$.  Instantiating
this with $[[vec]]$ and $[[vec']]$ yields
$[[Alive_{k-un}([vec/Tel0] tau0 ~ [vec'/Tel0'] tau0')]]$, so
$$[[Alive_k(case K </ tauj // i /> vec of </ alti // i/> ~ case K </ tauj' // i /> vec' of </ alti' // i />)]].$$
Now 
$[[Alive_k(case FAKE sht' of </ alti' // i /> ~ case K </ tauj' // i /> vec' of </ alti' // i />)]]$
follows from Lemma~\ref{lem:evidence:alive-reduction} since the left side
reduces to the right side, so
$[[Alive_k(case FAKE sht of </ alti // i/> ~ case FAKE sht' of </ alti' // i />)]]$.

The argument for $[[dcase]]$ expressions is similar: $[[vec]]$ and
$[[vec']]$ are replaced with $[[vec, <K </ tauj // i /> vec>]]$ and
$[[vec', <K </ tauj' // i /> vec'>]]$; proof irrelevance means
nothing more is needed.
\end{proof}


If $[[vec]]$ is a vector then let $[[<<vec>>]]$ be the telescoped
coercion with
$[[lefts <<vec>>]] = [[vec]] = [[rights <<vec>>]]$ and the coercion 
proofs given by reflexivity.  Note that
$[[Gam |- vec : Tel]]$ is equivalent to
$[[Gam |-tc <<vec>> : Tel]]$.

Finally, I can prove the key result, that well-typed coercions are
compatible.  This is a massive mutual structural induction on typing
derivations, using the preceding results.  Unlike most of the previous
results, however, $k$ is quantified inside the inductive hypothesis,
because some cases need to increase it when making appeals to
induction.

\clearpage

\lemEvidenceBasic*
\label{apx:proofs:basic}

\begin{proof}[Proof of part (\ref{itm:evidence:basic:type})]
Fix $[[k]]$ and $[[telco0]]$ such that $[[Alive_k(telco0 : Gam)]]$.
Proceed by induction on the derivation of
$[[Gam |- tau :all kap]]$ to show
$[[Alive_k([lefts telco0/Gam] tau ~ [rights telco0/Gam] tau)]]$.

\rulecase{\inchdruletyXXvar{}}
Here $[[Alive_k(telco0 : Gam)]]$ gives
$[[Alive_k([lefts telco0/Gam] a ~ [rights telco0/Gam] a)]]$.

\rulecases{\inchdruletyXXdatacon{}}{{\inchdruletyXXtycon{}}}
Trivial.

\rulecase{\noimplicitbreaks{\inchdruletyXXfn{}}}
Let $[[telco = [telco0/Gam] <<vec>>]]$ so that
$[[lefts telco = [lefts telco0/Gam] vec]]$ and
$[[rights telco = [rights telco0/Gam] vec]]$.
Then the goal
$[[Alive_k([lefts telco0/Gam] F(vec) ~ [rights telco0/Gam] F(vec))]]$
is
$[[Alive_k(F(lefts telco) ~ F(rights telco))]]$.
Now $[[F(lefts telco) ---> [lefts telco/Tel] tau]]$ and
$[[F(rights telco) ---> [rights telco/Tel] tau]]$ where
$[[Sig :>: phase F SchTel : kap = tau]]$.
Moreover, induction using part (\ref{itm:evidence:basic:telco}) gives
$[[Alive_{k-un}(telco : Tel)]]$, and
$[[Alive_{k-un}([lefts telco/Tel] tau ~ [rights telco/Tel] tau)]]$
follows since the function definition is good.  Hence
$[[Alive_k(F(lefts telco) ~ F(rights telco))]]$ as required.

\rulecase{\noimplicitbreaks{\inchdruletyXXapp{}}} \\
By induction,
$[[Alive_k(THINGY [lefts telco0/Gam] thing
               ~ [rights telco0/Gam] thing)]]$
and
$[[Alive_k(THINGY [lefts telco0/Gam] thing'
               ~ [rights telco0/Gam] thing')]]$.
Now
$[[Alive_{k-un}([lefts telco0/Gam] (phase a : kap1 . kap2)
           ~ [rights telco0/Gam] (phase a : kap1 . kap2))]]$
by Lemma~\ref{lem:evidence:kind-equality}, so
the definition on quantifiers gives
$[[Alive_{k-un}([lefts telco0/Gam] ([thing'/a] kap2)
            ~ [rights telco0/Gam] ([thing'/a] kap2))]]$.
Hence
$[[Alive_k(THINGY [lefts telco0/Gam] (thing thing') 
                ~ [rights telco0/Gam] (thing thing'))]]$
as required.

\rulecase{\noimplicitbreaks{\inchdruletyXXquant{}}} \\
To show
$[[Alive_k([lefts telco0/Gam] (phase a : kap . tau)
        ~ [rights telco0/Gam] (phase a : kap . tau))]]$,
first observe that
$[[Alive_k([lefts telco0/Gam] kap ~ [rights telco0/Gam] kap)]]$
follows by induction.
Suppose $l< k$, $[[upsilon]]$ and $[[upsilon']]$ with
$[[Alive_l(upsilon ~ upsilon')]]$, then
$[[Alive_l([upsilon/a][lefts telco0/Gam] tau
            ~ [upsilon'/a][rights telco0/Gam] tau)]]$
also follows by induction.

\rulecase{\noimplicitbreaks{\inchdruletyXXcast{}}} \\
Here
$[[Alive_k(THINGY [lefts telco0/Gam] thing
               ~ [rights telco0/Gam] thing)]]$
by induction, and
$[[Alive_{k-un}([lefts telco0/Gam] (kap ~ kap'))]]$ and
$[[Alive_{k-un}([rights telco0/Gam] (kap ~ kap'))]]$
by part (\ref{itm:evidence:basic:coercion}).  Hence
$[[Alive_k(THINGY [lefts telco0/Gam] (thing |> gam)
               ~ [rights telco0/Gam] (thing |> gam))]]$.

\rulecases{\inchdruletyXXstar{}}{\inchdruletyXXeq{}}
Trivial.

\rulecase{\inchdruletyXXcase{}}
By induction, using part (\ref{itm:evidence:basic:alt}), and
congruence for case analysis (Lemma~\ref{lem:evidence:cong-case}).

\rulecase{\inchdruletyXXdcase{}}
As previous case.
\end{proof}


\begin{proof}[Proof of part (\ref{itm:evidence:basic:alt})]
Fix $[[k]]$ and $[[telco0]]$ such that $[[Alive_k(telco0 : Gam)]]$.
Proceed by induction on the derivation to show
$[[Alive_k([lefts telco0/Gam] alt ~~ [rights telco0/Gam] alt)]]$.

\rulecase{\inchdrulealt{}}
First let $[[Tel' = [</ upsiloni / ai // i />] Tel]]$ and
$[[Tel'' = [lefts telco0/Gam] Tel' <~> [rights telco0/Gam] Tel']]$.
The goal is
$[[Alive_k(THINGY Tel'' [> [lefts telco0/Gam] thing
                        ~ [rights telco0/Gam] thing)]]$.
Equivalently, suppose $[[telco]]$ is such that
$[[Alive_k(telco0, telco : Gam, Tel')]]$, then 
it suffices to show
$[[Alive_k(THINGY [lefts (telco0, telco)/Gam, Tel'] thing
               ~ [rights (telco0, telco)/Gam, Tel'] thing)]]$,
which follows from part (\ref{itm:evidence:basic:type}).

\rulecase{\inchdruledalt{}} 
Similar.
\end{proof}


\begin{proof}[Proof of part (\ref{itm:evidence:basic:coercion})]
Fix $[[k]]$ and $[[telco0]]$ such that $[[Alive_k(telco0 : Gam)]]$.
Proceed by induction on the derivation of
$[[Gam |- gam :prf phi]]$ to show
$[[Alive_k([lefts telco0/Gam] phi)]]$.
In each case, it is straightforward to further show
$[[Alive_k([rights telco0/Gam] phi)]]$.

\rulecase{\inchdruleevXXextraXXvar{}} 
Here the definition of $[[Alive_k(telco0 : Gam)]]$ gives
$[[Alive_k([lefts telco0/Gam] phi)]]$.

\rulecase{\inchdruleevXXextraXXappXXnonprf{}}
Here $[[Alive_k([lefts telco0/Gam](phase a : kap . phi))]]$
by induction, and part (\ref{itm:evidence:basic:type}) gives
$[[Alive_k([lefts telco0/Gam] tau ~ [rights telco0/Gam] tau)]]$, so
$[[Alive_k([lefts telco0/Gam][tau/a] phi)]]$ 
follows immediately from the definition.

\rulecase{\inchdruleevXXextraXXappXXprf{}}
Induction gives
$[[Alive_k([lefts telco0/Gam] prf c : phi' . phi)]]$ from
the first hypothesis and
$[[Alive_k([lefts telco0/Gam] phi')]]$ from the second, so
$[[Alive_k([lefts telco0/Gam] [eta/c] phi)]]$
follows from the definition.
%% Similarly
%% $[[Alive_{k+un}([lefts telco0/Gam] prf c : phi' . phi ~ [rights telco0/Gam] prf c : phi' . phi)]]$ and
%% $[[Alive_k([lefts telco0/Gam] phi' ~ [rights telco0/Gam] phi')]]$, so
%% $[[Alive_k([lefts telco0/Gam] [eta/c] phi ~ [rights telco0/Gam] [eta/c] phi)]]$.

\rulecase{\inchdruleevXXextraXXabs{}}
First suppose $[[phase /= prf]]$, and let $[[tau]]$ be such that
$[[nil |- tau :all kap]]$ and
$[[Alive_k(tau ~ tau)]]$.  Induction gives
$[[Alive_k([(lefts telco0,tau)/Gam, phase a : kap] phi)]]$, so
$[[Alive_k([lefts telco0/Gam] (phase a : kap . phi))]]$
as required.  The case $[[phase = prf]]$ is similar.

\rulecase{\inchdruleevXXaxiom{}}
Here the goodness of $[[Sig]]$ gives $[[Alive_k(phi)]]$ and
hence $[[Alive_k([lefts telco0/Gam] phi)]]$
since $[[phi]]$ is closed.
%% Similarly $[[Alive_k(phi ~ phi)]]$ and hence
%% $[[Alive_k([lefts telco0/Gam] phi ~ [rights telco0/Gam] phi)]]$.

\rulecase{\inchdruleevXXresp{}}
Part (\ref{itm:evidence:basic:telco}) gives
$[[Alive_k([telco0/Gam] telco : Tel)]]$,
then part (\ref{itm:evidence:basic:type}) gives
$[[Alive_k([lefts telco0/Gam] ([lefts telco/Tel] tau
                             ~ [rights telco/Tel] tau))]]$
as required.

%% \rulecase{\inchdruleevXXsym{}}
%% By induction and symmetry (Lemma~\ref{lem:evidence:alive-sym}).

%% \rulecase{\inchdruleevXXtrans{}}
%% By induction and transitivity (Lemma~\ref{lem:evidence:alive-trans}).

\rulecase{\inchdruleevXXlft{}}
By induction,
$[[Alive_k([lefts telco0/Gam] (tau tau' ~ upsilon upsilon'))]]$,
and hence $[[Alive_k([lefts telco0/Gam] (tau ~ upsilon))]]$
by definition.

\rulecase{\inchdruleevXXrgt{}}
Similar to the previous case.

\rulecase{\inchdruleevXXdom{}} \\
By induction,
$[[Alive_k([lefts telco0/Gam] ((phase a1 : kap1 . tau1)
                             ~ (phase a2 : kap2 . tau2)))]]$,
and hence $[[Alive_k([lefts telco0/Gam] (kap1 ~ kap2))]]$ 
by definition.
%% Similarly
%% $[[Alive_k([lefts telco0/Gam] ((phase a1 : kap1 . tau1) ~ (phase a2 : kap2 . tau2)) ~ [rights telco0/Gam] ((phase a1 : kap1 . tau1) ~ (phase a2 : kap2 . tau2)))]]$,
%% so
%% $[[Alive_k([lefts telco0/Gam] (kap1 ~ kap2) ~ [rights telco0/Gam] (kap1 ~ kap2))]]$
%% by definition.

\rulecase{\inchdruleevXXcod{}}
Here the inductive hypothesis gives
$[[Alive_k([lefts telco0/Gam] ((kap1 -> tau1) ~ (kap2 -> tau2)))]]$, so
$[[Alive_k([lefts telco0/Gam] (tau1 ~ tau2))]]$ by definition.

\rulecase{\inchdruleevXXappXXty{}} \\
By induction,
$[[Alive_{k+un}([lefts telco0/Gam] (tau1 ~ tau2))]]$ and
$[[Alive_k([lefts telco0/Gam] (upsilon1 ~ upsilon2))]]$.
Moreover Lemma~\ref{lem:evidence:kind-equality} gives
$[[Alive_k([lefts telco0/Gam] ((phase a1 : kap1 . kap1') 
                        ~ (phase a2 : kap2 . kap2')))]]$
and hence
$[[Alive_{k-un}([lefts telco0/Gam] ([upsilon1/a1] kap1' ~ [upsilon2/a2] kap2'))]]$.
Thus
$[[Alive_k([lefts telco0/Gam] (tau1 upsilon1 ~ tau2 upsilon2))]]$
as required.  Note that this case relies on the fact that $[[k]]$
is universally quantified inside the inductive hypothesis.

\rulecase{\inchdruleevXXappXXprf{}} \\
Similar to previous case.

\rulecase{\inchdruleevXXquantXXty{}} \\
$[[Alive_k([lefts telco0/Gam] (kap1 ~ kap2))]]$
and
$[[Alive_k([lefts telco0/Gam] (phase a1 : kap1, phase a2 : kap2, prf c : a1 ~ a2 [> tau1 ~ tau2))]]$ by induction.
Hence
$[[Alive_k([lefts telco0/Gam] ((phase a1 : kap1 . tau1) ~ (phase a2 : kap2 . tau2)))]]$.

\rulecase{\inchdruleevXXquantXXprf{}} \\
Similar to previous case.

\rulecase{\inchdruleevXXdcase{}} \\
By induction and Lemma~\ref{lem:evidence:cong-case}.

\rulecase{\inchdruleevXXcast{}}
By induction,
$[[Alive_k([lefts telco0/Gam] phi)]]$
and
$[[Alive_k([lefts telco0/Gam] (phi ~ phi'))]]$.
Then Lemma~\ref{lem:evidence:cast-cast} gives the required result.

\rulecase{\inchdruleevXXinstXXty{}} \\
Here induction gives
$[[Alive_{k+un}([lefts telco0/Gam] ((typhase a1 : kap1 . tau1)
                        ~ (typhase a2 : kap2 . tau2)))]]$
and
$[[Alive_k([lefts telco0/Gam] (upsilon1 ~ upsilon2))]]$,
so by definition,
$[[Alive_k([lefts telco0/Gam] ([upsilon1/a1] tau1 ~ [upsilon2/a2] tau2))]]$.

\rulecase{\inchdruleevXXinstXXprf{}}
Similar to previous case.

\rulecase{\inchdruleevXXcoh{}}
By induction,
$[[Alive_k([lefts telco0/Gam] (tau1 ~ tau2))]]$
and
$[[Alive_{k-un}([lefts telco0/Gam] (kap1 ~ kap2))]]$.
Hence
$[[Alive_k([lefts telco0/Gam] (tau1 |> eta ~ tau2))]]$
as required.

\rulecase{\inchdruleevXXstep{}} \\
Here induction using part (\ref{itm:evidence:basic:type}) gives
$[[Alive_{k+un}([lefts telco0/Gam] (tau ~ tau))]]$,
and Lemma~\ref{lem:evidence:stepsubst} gives
$[[ [lefts telco0/Gam] tau kpush---> [lefts telco0/Gam] tau' ]]$,
so Lemma~\ref{lem:evidence:alive-reduction} gives
$[[Alive_k([lefts telco0/Gam] (tau ~ tau'))]]$.

\rulecase{\inchdruleevXXkind{}}
By induction and Lemma~\ref{lem:evidence:kind-equality}.

%% \rulecase{\inchdruleevXXirrel{}}
%% Here we have
%% $[[Alive_{k-un}([lefts telco0/Gam] (phi ~ phi'))]]$
%% by induction, so
%% $[[Alive_k([lefts telco0/Gam] ((gam : phi) ~ (gam' : phi')))]]$
%% by definition.
\end{proof}


\begin{proof}[Proof of part (\ref{itm:evidence:basic:telco})]
Fix $[[k]]$ and $[[telco0]]$ such that $[[Alive_k(telco0 : Gam)]]$.
Proceed by induction on the derivation of
$[[Gam |-tc telco : Tel]]$ to show
$[[Alive_k([telco0/Gam] telco : Tel)]]$.

\rulecase{\inchdruletcXXnil{}}
Trivial.

\rulecase{\inchdruletcXXty{}}
Here $[[Alive_k([telco0/Gam] telco : Tel)]]$ by induction, and
$[[Alive_k([lefts telco0/Gam] tau ~ [lefts telco0/Gam] upsilon)]]$ and
$[[Alive_k([rights telco0/Gam] tau ~ [rights telco0/Gam] upsilon)]]$
from part (\ref{itm:evidence:basic:coercion}).  Moreover
$[[Alive_k([lefts telco0/Gam] tau ~ [rights telco0/Gam] tau)]]$ from
part (\ref{itm:evidence:basic:type}).  Hence symmetry and
transitivity give
$[[Alive_k([lefts telco0/Gam] tau ~ [rights telco0/Gam] upsilon)]]$
as required.

\rulecase{\inchdruletcXXprf{}}
Let $[[telco' = telco0, [telco0/Gam] telco]]$.
By induction, $[[Alive_k([telco0/Gam] telco : Tel)]]$,
$[[Alive_{k-un}([lefts telco'/Gam,Tel] phi)]]$ and
$[[Alive_{k-un}([rights telco'/Gam,Tel] phi)]]$
as required.

\rulecase{\inchdruletcXXdyn{}}
By induction, $[[Alive_k([telco0/Gam] telco : Tel)]]$.
\end{proof}
