%% < data Tm  =  N Head (Bwd Elim)      -- neutral application
%% <          |  L (Bind Nom Tm)       -- $\lambda$-abstraction
%% <          |  TYPE                  -- sort of types
%% <          |  SET                   -- type of sets
%% <          |  Pi Tm (Bind Nom Tm)   -- function space
%% <          |  Sig Tm (Bind Nom Tm)  -- dependent sum
%% <          |  PAIR Tm Tm            -- inhabits $\Sigma$
%% <          |  BOOL                  -- set of booleans
%% <          |  TT                    -- true
%% <          |  FF                    -- false

%% < data Head  = V Nom Twin | M Nom
%% < data Twin  = Only | TwinL | TwinR
%% < data Elim  = A Tm | Hd | Tl | If (Bind Nom Type) Tm Tm

%% < (%%)  :: Tm -> Elim -> Tm  -- elimination
%% < ($$)  :: Tm -> Tm -> Tm   -- application

%% < type Subs = [(Nom, Tm)]
%% < substs    :: Subs -> Tm -> Tm    -- substitution
%% < compSubs  :: Subs -> Subs -> Subs  -- composition

%% < type Type = Tm


%% Figure~\ref{fig:miller:impl:context} shows the data types representing the
%% metacontext, unification problems and parameters.  The algorithm will
%% move about in the context, keeping track of its position in
%% traditional zipper fashion \citep{huet1997:zipper}, using a pair of
%% lists for entries to the left and right of the cursor.  The list to
%% the right may also contain suspended substitutions, which will be used
%% in subsection~\ref{subsec:miller:impl:ambulando} to propagate information
%% about updated metavariables.

%% \TODO{Figure out what this should be}

%% < data Dec        =  HOLE | DEFN Tm
%% < data Entry      =  E Nom (Type, Dec)
%% < type Context    =  ([Entry], [Either Subs Entry])

%% < data Problem       =  All Param (Bind Nom Problem)
%% <                    |  Unify Equation
%% < data Equation      = EQN Type Tm Type Tm

%% < data Param = P Type | Twins Type Type


%% \begin{figure}
%% Context manipulation:

%% < popL        ::  Contextual Entry
%% < popR        ::  Contextual (Maybe (Either Subs Entry))
%% < pushL       ::  Entry -> Contextual ()
%% < pushR       ::  Either Subs Entry -> Contextual ()
%% < lookupMeta  ::  Nom -> Contextual (Type, Dec)

%% Parameters:

%% < ask          ::  Contextual [(Nom, Param)]
%% < local        ::  ([(Nom, Param)] -> [(Nom, Param)]) ->
%% <                       Contextual a -> Contextual a
%% < lookupVar    ::  Nom -> Twin -> Contextual Type

%% Fresh name generation and error handling:

%% < freshNom    ::  Contextual Nom
%% < throwError  ::  String -> Contextual a
%% < catchError  ::  Contextual a -> (String -> Contextual a) ->
%% <                     Contextual a

%% Type and equality checking:

%% < equal      :: Type -> Tm -> Tm -> Contextual Bool
%% < typecheck  :: Type -> Tm -> Contextual Bool

%% Stashing problems in the context:

%% < active     ::  Problem -> Contextual ()
%% < block      ::  Equation -> Contextual ()

%% Creating and solving metavariables:

%% < hole    ::  [(Nom, Type)] -> Type ->
%% <                 (Tm -> Contextual a) -> Contextual a
%% < define  ::  [(Nom, Type)] -> Nom -> Type -> Tm ->
%% <                     Contextual ()

%% \caption{Summary of operations on |Contextual| monad}
%% \label{fig:miller:impl:ops}
%% \end{figure}




rigid-rigid
 equations between non-metavariable terms (Figure~\ref{fig:miller:impl:decompose}),
 flex-rigid equations between a metavariable and a rigid term
 (Figure~\ref{fig:miller:impl:flex-rigid}), and flex-flex equations between two
 metavariables (Figure~\ref{fig:miller:impl:flex-flex}). When the equation is
 between two functions, we use twins (see
 subsection~\ref{subsec:miller:twins}) to decompose it heterogeneously. If it
 is in fact homogeneous, the twins will be simplified away later.
