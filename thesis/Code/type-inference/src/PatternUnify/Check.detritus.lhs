> canTy ::  (Applicative m, Monad m) => (Type -> Tm -> m b) ->
>               Type -> Can Tm -> m (Can b)
> canTy chk TYPE         Set         = pure Set
> canTy chk TYPE         v           = canTy chk SET v
> canTy chk SET          Bool        = pure Bool
> canTy chk BOOL         Tt          = pure Tt
> canTy chk BOOL         Ff          = pure Ff
> canTy chk SET          Nat         = pure Nat
> canTy chk NAT          Ze          = pure Ze
> canTy chk NAT          (Su t)      = Su <$> chk NAT t
> canTy chk (Sig _S _T)  (Pair s t)  = Pair <$> chk _S s <*> chk (inst _T s) t
> canTy chk _T           t           = fail $  "canTy: type " ++ pp _T
>                                                ++ " does not accept " ++ pp t




> checkBinder :: Type -> Type -> Bind Nom Tm -> Contextual ()
> checkBinder _S _T b = withBinderInScope_ (P _S) b (const (check _T))

> checkDepBinder :: Type -> Bind Nom Type -> Bind Nom Tm -> Contextual ()
> checkDepBinder _S _T b = do  Just (x, _T', _, b') <- unbind2 _T b
>                              inScope x (P _S) $ check _T' b'


> check :: Type -> Tm -> Contextual ()
> check _S          (C v)        =  canTy (\ _T t -> check _T t >> return t) _S v >> return ()
> check TYPE        t            =  check SET t
>
> check SET         (Pi _S _T)   =  do
>                                   check SET _S
>                                   checkBinder _S SET _T
>
> check SET         (Sig _S _T)  =  do
>                                   check SET _S
>                                   checkBinder _S SET _T
>
> check (Pi _S _T)  (L b)        =  checkDepBinder _S _T b
>
> check _T          (N u as)     =  do  
>                                   _U   <- infer u
>                                   _T'  <- checkSpine _U u B0 (fwd as)
>                                   eq   <- (_T <-> _T')
>                                   unless eq $ fail $ "Inferred type " ++ pp _T' ++
>                                                   " of " ++ pp (N u as) ++
>                                                   " is not " ++ pp _T
>
> check _T          (L _)        =  fail $ "check: lambda cannot inhabit " ++ pp _T




> checkSpine :: Type -> Head -> Bwd Elim -> [Elim] -> Contextual Type
> checkSpine _T           _  _  []        =  return _T
> checkSpine (Pi _S _T)   h  e  (A s:ts)  =  do
>                                            check _S s
>                                            checkSpine (inst _T s) h (e :< A s) ts
> checkSpine (Sig _S _T)  h  e  (Hd:ts)   =  checkSpine _S h (e :< Hd) ts
> checkSpine (Sig _S _T)  h  e  (Tl:ts)   =  checkSpine (inst _T (N h (e :< Hd))) h (e :< Tl) ts
> checkSpine BOOL         h  e  (If _T s t:ts) = do
>     checkBinder BOOL TYPE _T
>     check (inst _T TT) s
>     check (inst _T FF) t
>     checkSpine (inst _T (N h e)) h (e :< If _T s t) ts
> checkSpine ty           _  _  (s:_)     = fail $ "checkSpine: type " ++ pp ty
>                                            ++ " does not permit " ++ pp s


> quoteBinder :: Type -> Type -> Bind Nom Tm -> Contextual (Bind Nom Tm)
> quoteBinder _S _T b = withBinderInScope (P _S) b (const (quote _T))

> quote :: Type -> Tm -> Contextual Tm
> quote SET          (Pi _S _T)   =  Pi <$> quote SET _S <*> quoteBinder _S SET _T
> quote SET          (Sig _S _T)  =  Sig <$> quote SET _S <*> quoteBinder _S SET _T
>
> quote (Pi _S _T)   f            =  L <$> withBinderInScope (P _S) _T (\ x _T' -> quote _T' (f $$ var x))
>
> quote (Sig _S _T)  v            =  PAIR  <$> quote _S (v %% Hd)
>                                          <*> quote (inst _T (v %% Hd)) (v %% Tl)
>
> quote _S           (C v)        =  C <$> canTy quote _S v
> quote TYPE         t            =  quote SET t
>
> quote _T           (N h as)     =  do
>                                    _S <- infer h
>                                    quoteSpine _S (N h B0) (fwd as)
>
> quote _T           t            =  error $ "quote: type " ++ pp _T ++
>                                        " does not accept " ++ pp t


> quoteSpine :: Type -> Tm -> [Elim] -> Contextual Tm
> quoteSpine _T           u []        =  return u
> quoteSpine (Pi _S _T)   u (A s:as)  =  do
>                                        s' <- quote _S s
>                                        quoteSpine (inst _T s') (u $$ s') as
> quoteSpine (Sig _S _T)  u (Hd:as)   =  quoteSpine _S (u %% Hd) as
> quoteSpine (Sig _S _T)  u (Tl:as)   =  quoteSpine (inst _T (u %% Hd)) (u %% Tl) as
> quoteSpine BOOL         u (If _T s t:as) = do
>     _T'  <- quoteBinder BOOL TYPE _T
>     s'   <- quote (inst _T' TT) s
>     t'   <- quote (inst _T' FF) t
>     quoteSpine (inst _T' u) (u %% If _T' s' t') as
> quoteSpine _T           u (s:_)     =  error $  "quoteSpine: type " ++ pp _T ++
>                                                 " of " ++ pp u ++
>                                                 " does not permit " ++ pp s



> equal :: Type -> Tm -> Tm -> Contextual Bool
> equal _T s t = (==) <$> quote _T s <*> quote _T t


> (<->) :: Type -> Type -> Contextual Bool
> _S <-> _T = equal TYPE _S _T
