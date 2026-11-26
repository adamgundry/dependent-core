> {-# LANGUAGE StandaloneDeriving, GADTs, FlexibleContexts,
>              MultiParamTypeClasses, TemplateHaskell, FlexibleInstances,
>              UndecidableInstances, ScopedTypeVariables #-}

> module Inch.Context where

> import Control.Applicative
> import Control.Monad.State
> import Control.Monad.Error
> import Control.Monad.Reader
> import qualified Data.Foldable as F
> import Data.Map (Map)
> import qualified Data.Map as Map
> import Data.Traversable

> import Common.BwdFwd hiding ((<><))
> import Common.Context
> import Common.Names
> import Common.PrettyPrint

> import Inch.Syntax hiding (B)
> import Inch.Type


> forallTy :: String -> Kind -> Type -> Type
> forallTy = allTy . s2n

> qualTy :: String -> Kind -> Type -> Type
> qualTy = prfTy . s2n

> (=>>) :: Kind -> Type -> Type
> (=>>) = qualTy "_=>>"

> _Pi :: String -> Kind -> Type -> Type
> _Pi = piTy . s2n

> _Lam :: String -> Phase -> Type -> Tm -> Tm
> _Lam x ph tau t = Lam ph tau (bind (s2n x) t)

> tvar :: String -> Thing
> tvar x = Var (s2n x)

> bnd :: (Alpha b, Alpha p) => String -> p -> Binds p b -> Binds p b
> bnd x p = BKind p . bind (s2n x)

> dtCstr :: String -> Thing
> dtCstr s = Cstr (DtCstr (MkDtCstr s))

> tyCstr :: String -> Thing
> tyCstr s = Cstr (TyCstr (MkTyCstr s))

> boolTy, trueC, falseC :: Thing
> boolTy = tyCstr "Bool"
> trueC = dtCstr "True"
> falseC = dtCstr "False"

> vecTy :: Type -> Type -> Type
> vecTy tau m       = tyCstr "Vec" `appAll` tau `appAll` m

> nilC :: Type -> Tm
> nilC tau          = dtCstr "Nil" `appAll` tau `appAll` 0 `appPrf` Rfl 0

> consC :: Type -> Thing -> Tm -> Tm -> Tm
> consC tau n x xs  = dtCstr "Cons" `appAll` tau `appAll` (1 + n) `appAll` n
>                         `appPrf` Rfl (1 + n) `appDyn` x `appDyn` xs

> maybeTy :: Type -> Type
> maybeTy tau = tyCstr "Maybe" `appAll` tau

> nothingC :: Type -> Tm
> nothingC tau = dtCstr "Nothing" `appAll` tau

> justC :: Type -> Tm -> Tm
> justC tau t = dtCstr "Just" `appAll` tau `appDyn` t


> {-
> appendPars = [(s2n "a", (All, star)),
>               (s2n "m", (All, intgr)),
>               (s2n "n", (All, intgr)),
>               (s2n "xs", (Dyn, vecTy (tvar "a") (tvar "m"))),
>               (s2n "ys", (Dyn, vecTy (tvar "a") (tvar "n")))]

> appendTy = forallTy "a" star $ forallTy "m" intgr $ forallTy "n" intgr $ 
>                vecTy (tvar "a") (tvar "m") --> vecTy (tvar "a") (tvar "n") -->
>                    vecTy (tvar "a") (tvar "m" + tvar "n")
> append = _Lam "a" All star $ _Lam "m" All intgr $ _Lam "n" All intgr $
>              _Lam "xs" Dyn (vecTy (tvar "a") (tvar "m")) $
>              _Lam "ys" Dyn (vecTy (tvar "a") (tvar "n")) $ appendBody

> appendBody = Case (tvar "xs")
>   [ (MkDtCstr "Nil", bnd "q" Prf (eq intgr intgr (tvar "m") 0) $  BEnd $
>     tvar "ys" `Cast` (Rfl (Cstr (TyCstr (MkTyCstr "Vec")) `appAll` tvar "a") `CongApp`
>       (Ring (tvar "n") (0 + tvar "n") `Trans` congOp Plus (Sym (tvar "q")) (Rfl (tvar "n")))))
>   , (MkDtCstr "Cons",
>     bnd "m'" All intgr $
>     bnd "q" Prf (eq intgr intgr (tvar "m") (1 + tvar "m'")) $
>     bnd "x" Dyn (tvar "a") $
>     bnd "xs'" Dyn (vecTy (tvar "a") (tvar "m'")) $ BEnd $
>       (consC (tvar "a") (tvar "m'" + tvar "n") (tvar "x") $
>         Fun (MkFun "append") [tvar "a", tvar "m'", tvar "n", tvar "xs'", tvar "ys"])
>         `Cast` (Rfl (Cstr (TyCstr (MkTyCstr "Vec")) `appAll` tvar "a") `CongApp`
>           (Ring (1 + (tvar "m'" + tvar "n")) ((1 + tvar "m'") + tvar "n")
>              `Trans` congOp Plus (Sym (tvar "q")) (Rfl (tvar "n")))))
>  ]
> -}


> {-
> tyCstrSig  :: Map TyCstr (Binds ())
> dtCstrSig  :: Map DtCstr (Phase, (TyCstr, Binds (Binds ())))

> (tyCstrSig, dtCstrSig) =
>     ( Map.fromList $ map (\ (sD, _Tel) -> (MkTyCstr sD, bindsAt All _Tel ())) ds
>     , Map.fromList $ map (\ (sK, ph, sD, _Tel) -> (MkDtCstr sK, (ph, (MkTyCstr sD, bindsAt All (fromJust $ lookup sD ds) (binds _Tel ()))))) ks)
>   where
>     ds = 
>       [ ("Integer", [])
>       , ("Bool", [])
>       , ("Maybe", [(a, star)])
>       , ("Vec", [(a, star), (m, intgr)])
>       ]
>     ks = 
>       [ ("True",     Pi, "Bool",   [])
>       , ("False",    Pi, "Bool",   [])
>       , ("Nothing",  Pi, "Maybe",  [])
>       , ("Just",     Pi, "Maybe",  [(x, (Dyn, Var a))])
>       , ("Nil",      Pi, "Vec",    [(q, (Prf, eq intgr intgr (Var m) 0))])
>       , ("Cons",     Pi, "Vec",    [
>             (n,   (All,  intgr)),
>             (q,   (Prf,  eq intgr intgr (Var m) (1 + Var n))),
>             (x,   (Dyn,  Var a)),
>             (xs,  (Dyn,  vecTy (Var a) (Var n)))])
>       ] 
>
>     a = s2n "a"
>     m = s2n "m"
>     n = s2n "n"
>     q = s2n "q"
>     x = s2n "x"
>     xs = s2n "xs"

> funSig :: Map FunName (Phase, Binds (Type, Maybe Thing))
> funSig = Map.fromList $ map (\ (sf, ph, _Tel, tau, rho) -> 
>                                  (MkFun sf, (ph, binds _Tel (tau, Just rho))))
>     [ ("twice", Pi, [(s2n "m", (Dyn, intgr))], intgr, Var (s2n "m") + Var (s2n "m"))
>     , ("append", Pi, appendPars, vecTy (tvar "a") (tvar "m" + tvar "n"), appendBody)
>     ]
> -}


> type IDec = (Phase, Binds (Phase, Type) (Kind, Decl Type))
> type Sig = Bwd SigEnt
> type Metacontext = MCxL IDec Type
> type Contextual a = StateT (Sig, Map Nom ProblemState) (ContextualM IDec MSubs Type (Phase, Scheme) Tm) a
> type Suffix = [(Name Type, IDec)]

> type DtConBinds = Binds Imp (Binds Imp ())

< type ProbData =  (Name Ev, (Problem, ProblemState))


> data SigEnt = SigTyCon TyCstr  (Binds Imp ())
>             | SigDtCon DtCstr  Phase TyCstr DtConBinds
>             | SigFnTy  FunName Phase (Binds Imp Type)
>             | SigFnDef FunName (Binds Imp Thing)
>   deriving Show

> instance Pretty SigEnt where
>     pretty (SigTyCon _D bs) = do
>         _D'  <- pretty _D
>         s    <- pretty $ tyConScheme bs
>         return $ _D' <+> colon <+> s
>     pretty (SigDtCon _K ph _D bs) = do
>         _K' <- pretty _K
>         s   <- pretty $ dtConScheme (_D, bs)
>         return $ _K' <+> colon <+> s
>     pretty t = return . text . show $ t


> initialSig :: Sig
> initialSig = B0 :< SigTyCon (MkTyCstr "Integer") (BEnd ())

> testSig :: Sig
> testSig = B0 :< SigTyCon (MkTyCstr "Integer") (BEnd ())
>              :< SigTyCon (MkTyCstr "Bool") (BEnd ())
>              :< SigDtCon (MkDtCstr "True") Pi (MkTyCstr "Bool") (BEnd (BEnd ()))


> getSig :: Contextual Sig
> getSig = gets fst

> putSig :: Sig -> Contextual ()
> putSig a = modify (\ (_, b) -> (a, b))

> modifySig :: (Sig -> Sig) -> Contextual ()
> modifySig f = putSig =<< f <$> getSig


> type Probs = Map Nom ProblemState

> getProbs :: Contextual Probs
> getProbs = gets snd

> putProbs :: Probs -> Contextual ()
> putProbs b = modify (\ (a, _) -> (a, b))

> modifyProbs :: (Probs -> Probs) -> Contextual ()
> modifyProbs f = putProbs =<< f <$> getProbs


> (<><|) :: Sig -> [SigEnt] -> Sig
> sig <><| (e : es)  = (sig :< e) <><| es
> sig <><| []        = sig

> (<><) :: Metacontext -> Suffix -> Metacontext
> mcx <>< ((alpha, d) : es)  = (mcx :< E alpha d) <>< es
> mcx <>< []                 = mcx






> lookupTyCon :: TyCstr -> Contextual (Binds Imp ())
> lookupTyCon _D = do
>     _Sig <- getSig
>     help _Sig
>   where
>     help (_Sig :< SigTyCon _D' bs) | _D == _D' = return bs
>     help (_Sig :< _) = help _Sig
>     help B0 = throwError $ "Missing type constructor " ++ pp _D

> telToThing :: Alpha a => (a -> Thing) -> Binds (Phase, Type) a -> Thing
> telToThing f (BEnd t) = f t
> telToThing f (BKind (ph, kap) b) =  Bind ph kap (bind x (telToThing f b'))
>                                      where (x, b') = unsafeUnbind b

> tyConScheme :: Binds Imp () -> Scheme
> tyConScheme = Sch . mapBinds id (const star)

> lookupDtCon :: DtCstr -> Contextual (Phase, (TyCstr, DtConBinds))
> lookupDtCon _K = do
>     _Sig <- getSig
>     help _Sig
>   where
>     help (_Sig :< SigDtCon _K' ph _D bs) | _K == _K' = return (ph, (_D, bs))
>     help (_Sig :< _) = help _Sig
>     help B0 = throwError $ "Missing data constructor " ++ pp _K

> dtConScheme :: (TyCstr, DtConBinds) -> Scheme
> dtConScheme (_D, bs) = help B0 bs
>   where
>     help :: Bwd (Phase, Nom) -> DtConBinds -> Scheme
>     help as (BEnd ds) = Sch (mapBinds id (const (Cstr (TyCstr _D) $*$ as)) ds)
>     help as (BKind (ph, kap) b) = Sch (BKind (ph, kap) (bind a s))
>                                   where (a, bs) = unsafeUnbind b
>                                         Sch s = help (as :< (ph, a)) bs
>     ($*$) = F.foldl (\ f (ph, a) -> App f ph (Var a))

> dtConType :: (TyCstr, DtConBinds) -> Type
> dtConType = schemeToType . dtConScheme

> dtConTels :: (TyCstr, DtConBinds) -> Contextual (Bwd (Param (Either Scheme Type)), Bwd (Param (Either Scheme Type)))
> dtConTels (_, bs) = do
>     (_Gam, cs) <- unbinds bs
>     (_Tel, ()) <- unbinds cs
>     return (bwd _Gam, bwd _Tel)

> guardPhase :: (Pretty a, Pretty b) => b -> Phase -> (Phase, a) -> Contextual a
> guardPhase b ph (ph', x)
>     | ph' <<= ph  = return x
>     | otherwise   = throwError $ pp b ++ " :" ++ pp ph' ++ " " ++ pp x ++
>                         " not accessible at phase " ++ pp ph

> lookupDtConAt :: Phase -> DtCstr -> Contextual (TyCstr, DtConBinds)
> lookupDtConAt ph _K = guardPhase _K ph =<< lookupDtCon _K

> lookupCon :: String -> Contextual (Either TyCstr DtCstr)
> lookupCon x = do
>     _Sig <- getSig
>     help _Sig
>   where
>     help (_Sig :< SigTyCon (MkTyCstr _D) _) | x == _D = return $ Left $ MkTyCstr _D
>     help (_Sig :< SigDtCon (MkDtCstr _K) _ _ _) | x == _K = return $ Right $ MkDtCstr _K
>     help (_Sig :< _) = help _Sig
>     help B0 = throwError $ "Missing constructor " ++ x

> lookupFun :: FunName -> Contextual (Phase, Binds Imp Type)
> lookupFun f = do
>     _Sig <- getSig
>     help _Sig
>   where
>     help (_Sig :< SigFnTy f' ph bs) | f == f' = return (ph, bs)
>     help (_Sig :< _) = help _Sig
>     help B0 = throwError $ "Missing function " ++ pp f

> lookupFunDef :: FunName -> Contextual (Binds Imp Thing)
> lookupFunDef f = do
>     _Sig <- getSig
>     help _Sig
>   where
>     help (_Sig :< SigFnDef f' bs) | f == f' = return bs
>     help (_Sig :< _) = help _Sig
>     help B0 = throwError $ "Missing function definition " ++ pp f

> lookupVar :: Nom -> Contextual (Phase, Scheme)
> lookupVar = find

> lookupVarAt :: Phase -> Nom -> Contextual Scheme
> lookupVarAt ph x = guardPhase x ph =<< lookupVar x

> lookupVarFun :: String -> Contextual (Phase, (Either (Nom, Scheme) (FunName, Binds Imp Type)))
> lookupVarFun x = do
>     m <- optional (lookupVar (s2n x))
>     case m of
>         Just (ph, tau) -> return (ph, Left (s2n x, tau))
>         Nothing -> do
>             _Sig <- getSig
>             help _Sig
>   where
>     help (_Sig :< SigFnTy (MkFun f) ph bt) | x == f = return (ph, Right (MkFun f, bt))
>     help (_Sig :< _) = help _Sig
>     help B0 = throwError $ "Missing varlike " ++ x

> lookupVarFunAt :: Phase -> String -> Contextual (Either (Nom, Scheme) (FunName, Binds Imp Type))
> lookupVarFunAt ph x = guardPhase (s2n x :: Nom) ph =<< lookupVarFun x


> inScope' :: Nom -> (Phase, Type) -> Contextual a -> Contextual a
> inScope' x (ph, t) = inScope x (ph, Sch (BEnd t))

> inScopeTys :: [Param Type] -> Contextual a -> Contextual a
> inScopeTys [] m = m
> inScopeTys ((a, b) : aks) m = inScope' a b (inScopeTys aks m)

> idSubs :: Functor f => f (Nom, p) -> f Thing
> idSubs = fmap (\ (a, _) -> Var a)


< tyParams :: Params -> [(Name Type, (Phase, Kind))]
< tyParams = foldMap f
<   where
<     f (a, (ph, k)) | ph <<= All  = [(a, (ph, k))]
<                    | otherwise  = []

< idTySubs :: Params -> [Type]
< idTySubs = foldMap f . fwd
<   where
<     f (a, (ph, _)) | ph <<= All = [Var a]
<                    | otherwise = []


> lookupMetaAt :: Phase -> Nom -> Contextual (Binds (Phase, Type) (Kind, Decl Type))
> lookupMetaAt ph alpha = do
>     (ph', tau) <- lookupMeta alpha
>     unless (ph' <<= ph) $ throwError "meta phase access error"
>     return tau
>     

> askParams :: Contextual [Param Type]
> askParams = (map toPlain . fwd) <$> ask

> freshLocalMeta :: Phase -> String -> Type -> Contextual Ev
> freshLocalMeta ph x tau = do
>     _Gam  <- suits ph <$> askParams
>     zeta  <- fresh (s2n x)
>     modifyL (:< E zeta (ph, binds _Gam (tau, HOLE)))
>     when (ph == Prf) $ setProbState zeta Active
>     return (Meta zeta (idSubs _Gam))


> suits :: Phase -> [Param Type] -> [Param Type]
> suits All = filter (\ p -> fst (snd p) == All)
> suits Prf = filter (\ p -> fst (snd p) `elem` [All, Pi, Prf])
> suits _   = id


> type Problem = Binds (Phase, Type) (Kind, Decl Type)

< data Problem where
<     ProbTy    :: Type -> Problem
<     ProbBind  :: Phase -> Kind -> Bind (Name Type) Problem -> Problem
<   deriving Show

< instance Alpha Problem
< instance Subst Thing Problem

< instance Eq Problem where
<     (==) = aeq

< instance MSubst Problem where
<     msubsts th (ProbTy tau) = ProbTy (msubsts th tau)
<     msubsts th (ProbBind b k u) = ProbBind b (msubsts th k) (msubsts th u)

< instance Occurs Type Problem where
<     a <? (ProbTy tau) = a <? tau
<     a <? (ProbBind _ _ b) = a <? b
<
<     frees isMeta (ProbTy tau) = frees isMeta tau
<     frees isMeta (ProbBind _ b t) = frees isMeta (b, t)

< instance Pretty Problem where
<     pretty (ProbTy tau) = pretty tau
<     pretty (ProbBind b k u) = do
<         k' <- pretty k
<         b' <- pretty b
<         lubpretty AppSize u $ \ x p ->
<             return $ b' <+> x <+> colon <+> k' <+> text "." <+> p

< unProb :: [Type] -> Problem -> Contextual Type
< unProb [] (ProbTy t) = return t
< unProb (tau:sigma) (ProbBind _ _ b) = do
<     (a, p) <- unbind b
<     unProb sigma (subst a tau p)

< allTyProb :: Name Type -> Kind -> Problem -> Problem
< allTyProb a k p = ProbBind All k (bind a p)

< wrapProb :: Params -> Problem -> Problem
< wrapProb B0 p = p
< wrapProb (_Gam :< (a, (ph, tau)))  p
<     | ph <<= All  = wrapProb _Gam (ProbBind ph tau (bind a p))
<     | otherwise  = wrapProb _Gam p

< dropProb :: Name Ev -> Contextual ()
< dropProb k = modifyProbs (filter (\ (k', _) -> k /= k'))

< pickProb :: Contextual (Maybe (Name Ev, Problem))
< pickProb = do
<     zs <- filter (\ (_, (_, s)) -> s == Active) <$> getProbs
<     case zs of
<         ((k, (p, _)):_)  -> dropProb k >> return (Just (k, p))
<         []               -> return Nothing

< msubstsProbs :: MSubs -> Contextual ()
< msubstsProbs theta = modifyProbs (map f)
<   where
<     f :: ProbData -> ProbData
<     f d@(zeta, (p, s)) | p == p'    = d
<                        | otherwise  = (zeta, (p', s'))
<       where p' = msubsts theta p
<             s' = if s == Blocked then Active else s


> storeProb :: Name Ev -> Problem -> ProblemState -> Contextual ()
> storeProb zeta p s = pushR (Right (E zeta (Prf, p))) >> setProbState zeta s

> setProbState :: Nom -> ProblemState -> Contextual ()
> setProbState zeta s = modifyProbs (Map.insert zeta s)

> getProbState :: Nom -> Contextual (Maybe ProblemState)
> getProbState zeta = Map.lookup zeta <$> getProbs



> metaUnbind :: (Alpha t, Subst Type t) =>
>               Kind -> Bind (Name Type) t -> Contextual (Type, t)
> metaUnbind k b = do
>     (a, t)  <- unbind b
>     alpha   <- freshLocalMeta All (name2String a) k
>     return (alpha, subst a alpha t)


> class MetaToVar t where
>     metaToVar :: Name Type -> [Type] -> t -> Maybe t

> metaBind :: (Alpha t, MetaToVar t) => Name Type -> [Type] -> t -> Maybe (Bind (Name Type) t)
> metaBind alpha xs t = bind alpha <$> metaToVar alpha xs t

> instance (MetaToVar s, MetaToVar t) => MetaToVar (s, t) where
>     metaToVar alpha xs (s, t) = (,) <$> metaToVar alpha xs s <*> metaToVar alpha xs t

> instance MetaToVar t => MetaToVar [t] where
>     metaToVar alpha xs = traverse (metaToVar alpha xs)

> instance MetaToVar t => MetaToVar (Bwd t) where
>     metaToVar alpha xs = traverse (metaToVar alpha xs)

> instance (MetaToVar s, MetaToVar t) => MetaToVar (Either s t) where
>     metaToVar alpha xs (Left s)   = Left <$> metaToVar alpha xs s
>     metaToVar alpha xs (Right t)  = Right <$> metaToVar alpha xs t

> instance MetaToVar DtCstr where
>     metaToVar _ _ t = return t

> instance MetaToVar Phase where
>     metaToVar _ _ t = return t

> instance MetaToVar Thing where
>     metaToVar alpha xs ups@(Meta beta ys)
>         | alpha == beta && xs == ys       = return $ Var alpha
>         | alpha == beta                   = Nothing
>         | otherwise                       = return ups
>     metaToVar _ _ ups@(Var _)             = return ups
>     metaToVar _ _ ups@(Cstr _)            = return ups
>     metaToVar alpha xs (App tau ph ups)   = flip App ph <$> metaToVar alpha xs tau <*> metaToVar alpha xs ups
>     metaToVar alpha xs  (Bind ph k b)     = Bind ph <$> metaToVar alpha xs k <*> metaToVar alpha xs b
>     metaToVar alpha xs (BinOp m o n)      = BinOp <$> metaToVar alpha xs m <*> pure o <*> metaToVar alpha xs n

>     metaToVar alpha xs (Lam ph tau b)     = Lam ph <$> metaToVar alpha xs tau <*> metaToVar alpha xs b
>     metaToVar alpha xs (Let ph tau s b)   = Let ph <$> metaToVar alpha xs tau
>                                                 <*> metaToVar alpha xs s
>                                                 <*> metaToVar alpha xs b
>     metaToVar alpha xs (Fun f as)         = Fun f <$> metaToVar alpha xs as
>     metaToVar alpha xs (Case e as)        = Case <$> metaToVar alpha xs e <*> metaToVar alpha xs as
>     metaToVar alpha xs (DCase rho as)     = DCase <$> metaToVar alpha xs rho <*> metaToVar alpha xs as
>     metaToVar alpha xs (t `Cast` gam)     = Cast <$> metaToVar alpha xs t <*> metaToVar alpha xs gam
>     metaToVar alpha xs (Resp bs telco)    = Resp <$> metaToVar alpha xs bs <*> metaToVar alpha xs telco
>     metaToVar alpha xs (Rfl tau)          = Rfl <$> metaToVar alpha xs tau
>     metaToVar alpha xs (Trans gam gam')   = Trans <$> metaToVar alpha xs gam <*> metaToVar alpha xs gam'
>     metaToVar alpha xs (Sym gam)          = Sym <$> metaToVar alpha xs gam
>     metaToVar alpha xs (Nth i gam)        = Nth i <$> metaToVar alpha xs gam
>     metaToVar alpha xs (CongApp gam gam')  = CongApp <$> metaToVar alpha xs gam <*> metaToVar alpha xs gam'
>     metaToVar alpha xs (CongBind ph eta gam) = CongBind ph <$> metaToVar alpha xs eta <*> metaToVar alpha xs gam
>     metaToVar alpha xs (CongBindPrf eta gam) = CongBindPrf <$> metaToVar alpha xs eta <*> metaToVar alpha xs gam
>     metaToVar alpha xs (eta `CongInst` gam)  = CongInst <$> metaToVar alpha xs eta <*> metaToVar alpha xs gam
>     metaToVar alpha xs (eta `CongInstPrf` (gam, gam'))  = CongInstPrf <$> metaToVar alpha xs eta <*> metaToVar alpha xs (gam, gam')
>     metaToVar alpha xs (Coh eta gam)       = Coh <$> metaToVar alpha xs eta <*> metaToVar alpha xs gam
>     metaToVar alpha xs (Step tau)          = Step <$> metaToVar alpha xs tau
>     metaToVar alpha xs (Ring ups tau)      = Ring <$> metaToVar alpha xs ups <*> metaToVar alpha xs tau

> instance (Alpha x, Alpha t, MetaToVar t) => MetaToVar (Bind x t) where
>     metaToVar alpha xs b = bind x <$> metaToVar alpha xs t
>       where (x, t) = unsafeUnbind b

> instance (Alpha t, Alpha p, MetaToVar p, MetaToVar t) => MetaToVar (Binds p t) where
>     metaToVar alpha xs (BEnd t) = BEnd <$> metaToVar alpha xs t
>     metaToVar alpha xs (BKind k b) = BKind <$> metaToVar alpha xs k <*> metaToVar alpha xs b

> instance MetaToVar Scheme where
>     metaToVar alpha xs (Sch b) = Sch <$> metaToVar alpha xs b

< instance MetaToVar Problem where
<     metaToVar alpha xs (ProbTy tau) = ProbTy <$> metaToVar alpha xs tau
<     metaToVar alpha xs (ProbBind b k (B x p)) = ProbBind b <$> metaToVar alpha xs k <*> (B x <$> metaToVar alpha xs p)







> kindAt :: Int -> Type -> [Thing] -> Contextual Kind
> kindAt 0 (Bind _ kap _) _ = return kap
> kindAt i (Bind _ _ b) (a:as) = do
>     (x, t) <- unbind b
>     kindAt (i-1) (subst x a t) as
> kindAt _ _ _ = throwError "kindAt: bad and wrong"


> matchBinds :: (Alpha a, Alpha b, Alpha p, Eq p) => Binds p a -> Binds p b -> Contextual (Binds p (a, b))
> matchBinds (BEnd a) (BEnd b) = return $ BEnd (a, b)
> matchBinds (BKind tau as) (BKind ups bs)
>     | tau == ups = do
>       Just (x, as', _, bs') <- unbind2 as bs
>       (BKind tau . bind x) <$> matchBinds as' bs'
> matchBinds _ _ = throwError $ "matchBinds: unmatched!"

> intros :: Alpha a => Binds (Phase, Scheme) a -> ([Param Scheme] -> a -> Contextual b) -> Contextual b
> intros (BEnd a) f = f [] a
> intros (BKind kap b) f = do
>     (x, bs) <- unbind b
>     inScope x kap $ intros bs (\ _Tel -> f ((x, kap) : _Tel))


> matchTels :: [Param Type] -> [Param Type] -> Contextual ()
> matchTels [] [] = return ()
> matchTels ((a, (ph, tau)) : _Gam) ((b, (ph', ups)) : _Tel)
>     | ph == ph' && tau == ups = matchTels _Gam (subst b (Var a) _Tel)
> matchTels _Gam _Tel = throwError $ "matchTels: unmatched:\n  " ++ pp _Gam ++ "\n  " ++ pp _Tel







> splitArr :: Type -> Contextual (Type, Type)
> splitArr (Bind Dyn tau upsilon) = do
>     upsilon' <- snd <$> unbind upsilon
>     return (tau, upsilon')
> splitArr _  = throwError "Not arrow type"



> tcext :: Bwd (Param Type) -> Telco -> Bwd (Param Type) -> Bwd Thing -> Telco
> tcext _Gam telco B0 B0 = telco
> tcext _Gam telco (_Tel :< (_, (ph, kap))) (subs :< rho) = telco' :< x
>   where
>     telco' = tcext _Gam telco _Tel subs
>     gam = resp (_Gam <.> _Tel) kap telco'
>     eta = case gam of
>             Rfl _    -> Rfl rho
>             _        -> Sym $ Coh (Rfl rho) gam
>     x = if ph `elem` [Dyn, Prf] then Right (rho, rho |> gam) else Left eta
> tcext _Gam telco _Tel subs = error $ unlines ["tcext: bad", pp _Gam, pp telco, pp _Tel, pp subs]


> splitDtConParams :: DtCstr -> [Thing] -> Contextual ([Thing], [Thing])
> splitDtConParams _K as = do
>     bs <- snd <$> snd <$> lookupDtCon _K
>     (_Gam, _) <- unbinds bs
>     return $ splitAt (length _Gam) as

> splitTyCon' :: Type -> Contextual (TyCstr, [Thing])
> splitTyCon' tau = maybe (throwError $ "not ty con: " ++ pp tau) return $
>                       splitTyCon tau

> tyConArgs :: TyCstr -> Type -> Contextual [Thing]
> tyConArgs _D tau = do
>     (_D', taus) <- splitTyCon' tau
>     if _D == _D' then return taus
>                  else throwError "wrong ty con"

> splitEq :: Type -> Contextual (Kind, Kind, Type, Type)
> splitEq tau = case headSpine tau of
>                   (Cstr Eq, [k1, k2, tau, ups]) -> return (k1, k2, tau, ups)
>                   _ -> throwError $ "not equality: " ++ pp tau

> unMaybe :: String -> Maybe a -> Contextual a
> unMaybe s  Nothing   = throwError s
> unMaybe _  (Just x)  = return x




> runOn :: Sig -> Contextual a -> Either String (a, StData IDec Type MSubs)
> runOn s m = (\ ((a, _), d) -> (a, d)) <$>
>                 (runContextual B0 B0 $ runStateT m (s, Map.empty))

> runOnEmpty :: Contextual a -> Either String (a, StData IDec Type MSubs)
> runOnEmpty = runOn initialSig



> getContextMSubs :: Contextual MSubs
> getContextMSubs = concat <$> (traverse f =<< fwd <$> getL)
>   where
>     f :: Ent IDec Type -> Contextual [(Nom, ([Nom], Thing))]
>     f (E x (_, bs)) = do
>         (_Gam, (k, d)) <- unbinds bs
>         case d of
>           DEFN v -> return [(x, (map fst _Gam, v))]
>           HOLE -> return []
>     f Mark = return []

> expand :: MSubst t => t -> Contextual t
> expand t = do
>     th <- getContextMSubs
>     return $ msubsts th t