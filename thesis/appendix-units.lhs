% -*- mode: Latex;-*-

%include mylhs2TeX.lhs

\chapter{Reference implementation of units of measure}
\label{apx:units}

This appendix extends the implementation of unification in
Appendix~\ref{apx:milner} to support the units of measure of
Chapter~\ref{chap:units}.  Section~\ref{sec:units:apx:group}
introduces the data types representing units of measure in normal
form, using the \hackage{signed-multiset} library of
\citet{holdermans:signed-multiset}.  Section~\ref{sec:units:apx:type}
extends the representation of types and contexts from
Section~\ref{sec:milner:apx:type} to support the syntax of units.  The
implementation of unification for units of measure is given in
Section~\ref{sec:units:apx:groupunify}, and this is used to implement
type unification in Section~\ref{sec:units:apx:unify}.  There is no
change to the implementation of type inference from
Section~\ref{sec:milner:apx:infer}, other than using the new
unification algorithm.

\section{Representation of units of measure}
\label{sec:units:apx:group}
%include Code/type-inference/src/Units/Group.lhs

\section{Representation of types}
\label{sec:units:apx:type}
%include Code/type-inference/src/Units/Type.lhs

\section{Unification of unit expressions}
\label{sec:units:apx:groupunify}
%include Code/type-inference/src/Units/GroupUnify.lhs

\section{Unification of types}
\label{sec:units:apx:unify}
%include Code/type-inference/src/Units/Unify.lhs
