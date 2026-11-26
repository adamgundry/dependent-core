% -*- mode: Latex;-*-

%include mylhs2TeX.lhs

\chapter{Reference implementation of \hindleymilner\ type inference}
\label{apx:milner}

In this appendix and the two that follow I will present reference
implementations for the unification and type inference algorithms
described in Part I of this thesis.  The implementations are presented
in literate Haskell, and I will take slight liberties with the Haskell
syntax.  In particular, I will use italicised capital letters
(e.g.\ |_A|) for Haskell variables, while sans-serif capital letters
(e.g.\ |A|) will continue to stand for data constructors.  This allows
me to retain more of the syntactic conventions of the earlier
chapters, such as using |mcx| for a metacontext and |_A| for an object
language type.  I will omit boilerplate code such as module import
lists and straightforward typeclass instances, and routine support
code for pretty-printing and testing.

The code has been tested using version 7.6.3 of the Glasgow Haskell
Compiler, with version 2013.2.0.0 of the Haskell Platform and version
0.6 of the Strathclyde Haskell Enhancement \citep{mcbride2010:she}.
It is available
online\footnote{\url{https://github.com/adamgundry/type-inference/}}
and with the electronic version of this thesis.  In addition to the
standard libraries, the Binders Unbound library of
\citet{weirich2011:binders-unbound} is used to represent syntax with
names and bindings, deriving $\alpha$-equivalence and substitution
functions automatically.

In this appendix, I implement syntactic unification and
\hindleymilner\ type inference, as described in
Chapter~\ref{chap:milner}.  Section~\ref{sec:milner:apx:type} gives
datatypes representing types, terms and contexts in the object
language; Section~\ref{sec:milner:apx:unify} gives the implementation
of unification, and this is used in Section~\ref{sec:milner:apx:infer}
to implement type inference.  Finally,
Section~\ref{sec:milner:apx:zipper} contains an implementation of
elaboration from \hindleymilner\ terms into \SystemF, based on a zipper.


\section{Representation of types and terms}
\label{sec:milner:apx:type}
%include Code/type-inference/src/Milner/Type.lhs

\section{Unification}
\label{sec:milner:apx:unify}
%include Code/type-inference/src/Milner/Unify.lhs

\section{Type inference}
\label{sec:milner:apx:infer}
%include Code/type-inference/src/Milner/Infer.lhs

\section{Elaboration, zipper style}
\label{sec:milner:apx:zipper}
%include Code/type-inference/src/Milner/Zipper.lhs
