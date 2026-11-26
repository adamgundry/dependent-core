% -*- mode: Latex;-*-

%include mylhs2TeX.lhs

\chapter{Reference implementation of Miller pattern unification}
\label{apx:miller}

Having specified the pattern unification algorithm in
Chapter~\ref{chap:miller}, I now implement it in Haskell.  The code is
organised along similar lines to the previous two appendices, although
the details differ substantially.  First I describe the representation
of object language terms (Section~\ref{sec:miller:apx:tm}) and the
domain-specific language in which I will implement the algorithm
(Section~\ref{sec:miller:apx:context}).  I then give implementations
of type and equality checking (Section~\ref{sec:miller:apx:check}),
and unification (Section~\ref{sec:miller:apx:unify}).

\section{Representation of terms}
\label{sec:miller:apx:tm}
%include Code/type-inference/src/PatternUnify/Tm.lhs

\section{Problems and contexts}
\label{sec:miller:apx:context}
%include Code/type-inference/src/PatternUnify/Context.lhs

\section{Type and equality checking}
\label{sec:miller:apx:check}
%include Code/type-inference/src/PatternUnify/Check.lhs.filtered

\section{Unification}
\label{sec:miller:apx:unify}
%include Code/type-inference/src/PatternUnify/Unify.lhs.filtered
