%if False

> {-# LANGUAGE GADTs, TemplateHaskell, FlexibleInstances,
>              FlexibleContexts, MultiParamTypeClasses,
>              UndecidableInstances, ScopedTypeVariables,
>              PatternGuards, TypeFamilies #-}

> module Inch.Type where

> import Prelude hiding (foldr)
> import Data.Foldable as F
> import Data.Function (on)
> import Data.List (unionBy)
> import Data.Traversable (traverse)

> import Control.Applicative
> import Control.Monad.Reader

> import Common.BwdFwd
> import Common.Names
> import Common.PrettyPrint
> import Common.Context

> import Inch.Syntax hiding (B, rScheme)

%endif


> type Param s = (Nom, (Phase, s))
> type Params s = Bwd (Param s)
> type Imp = (Phase, Either Scheme Type)


> (<<=) :: Phase -> Phase -> Bool
> Pi  <<= All  = True
> Pi  <<= Dyn  = True
> ph  <<= ph'  = ph == ph'

> (<%>) :: Phase -> Phase -> Phase
> Prf  <%> _    = Prf
> Dyn  <%> Prf  = Dyn
> Dyn  <%> Dyn  = Dyn
> Dyn  <%> Pi   = Pi
> Dyn  <%> All  = All
> Pi   <%> All  = All
> Pi   <%> _    = Pi
> All  <%> _    = All


%if False

> instance MSubst Phase where
>     msubsts _ ph = ph

%endif


> newtype FunName = MkFun String
>   deriving (Eq, Ord, Show)

%if False

> instance Alpha FunName
> instance Subst a FunName
> instance Occurs a FunName where
>     frees _ = []

> instance Pretty FunName where
>     pretty (MkFun s) = return $ text s

%endif



> newtype TyCstr = MkTyCstr String
>   deriving (Eq, Ord, Show)

%if False

> instance Alpha TyCstr
> instance Subst a TyCstr
> instance Occurs a TyCstr where
>     frees _ = []

> instance Pretty TyCstr where
>     pretty (MkTyCstr s) = return $ text s

%endif


> newtype DtCstr = MkDtCstr String
>   deriving (Eq, Ord, Show)

%if False

> instance Alpha DtCstr
> instance Subst a DtCstr
> instance Occurs a DtCstr where
>     frees _ = []
> instance MSubst DtCstr where
>     msubsts _ _K = _K

> instance Pretty DtCstr where
>     pretty (MkDtCstr s) = return $ text s

%endif


> data Cstr where
>     Star     :: Cstr
>     Eq       :: Cstr
>     Lit      :: Integer -> Cstr
>     Comp     :: Comparator -> Cstr
>     TyCstr   :: TyCstr -> Cstr
>     DtCstr   :: DtCstr -> Cstr
>   deriving (Eq, Show)

%if False

> instance Alpha Cstr
> instance Subst a Cstr

> instance Pretty Cstr where
>     pretty Star         = return $ text "*"
>     pretty Eq           = return $ text "(~)"
>     pretty (Lit k)      = wrapDoc (if k < 0 then PiSize else minBound) $
>                                 pretty k
>     pretty (Comp c)     = pretty c
>     pretty (TyCstr _T)  = pretty _T
>     pretty (DtCstr _K)  = pretty _K

%endif



> data Binds p b = BEnd b | BKind p (Bind Nom (Binds p b))
>   deriving Show

%if False

> instance (Alpha p, Alpha b) => Eq (Binds p b) where
>     (==) = aeq

> instance (Alpha p, Alpha b) => Alpha (Binds p b)
> instance (Alpha b, Alpha p, Subst t p, Subst t b) => Subst t (Binds p b)

> instance (MSubst p, MSubst b) => MSubst (Binds p b) where
>     msubsts th (BEnd b) = BEnd (msubsts th b)
>     msubsts th (BKind k u) = BKind (msubsts th k) (msubsts th u)

> instance (Occurs a b, Occurs a p) => Occurs a (Binds p b) where
>     frees (BEnd b) = frees b
>     frees (BKind k b) = frees (k, b)

> instance (Alpha b, Pretty b, Alpha p, Pretty p) => Pretty (Binds p b) where
>     pretty (BEnd b) = pretty b
>     pretty (BKind k b) = do
>           k' <- pretty k
>           lunbind b $ \ (x, t) -> do
>             x' <- pretty x
>             t' <- pretty t
>             return $ parens (x' <+> colon <+> k') <+> text "." <+> t'

> prettyTel :: (Alpha b, Alpha p, Pretty p, LFresh m, MonadReader Size m, Applicative m) => Binds p b -> (b -> m Doc) -> m Doc
> prettyTel (BEnd t) f = f t
> prettyTel (BKind kap b) f = do
>     kap' <- pretty kap
>     lunbind b $ \ (x, _Tel) -> do
>       x' <- pretty x
>       _Tel' <- prettyTel _Tel f
>       return $ parens (x' <+> colon <+> kap') <+> _Tel'

%endif


> typeParams :: [Param (Either Scheme Type)] -> [Param Type]
> typeParams = map (mapParam (either schemeToType id))

> schemeParams :: [Param Type] -> [Param (Either Scheme Type)]
> schemeParams = map (mapParam (Left . typeToScheme))


> bindsBinds :: Binds p (Binds p t) -> Binds p t
> bindsBinds (BEnd xs) = xs
> bindsBinds (BKind p (B x bs)) = BKind p (B x (bindsBinds bs))

> bindsToType :: Binds (Phase, Type) Type -> Type
> bindsToType (BEnd tau) = tau
> bindsToType (BKind (ph, kap) b) = Bind ph kap (bind x (bindsToType bs))
>   where (x, bs) = unsafeUnbind b

> mapBinds :: (Alpha p, Alpha q, Alpha b, Alpha c) => (p -> q) -> (b -> c) -> Binds p b -> Binds q c
> mapBinds f g (BEnd b)    = BEnd (g b)
> mapBinds f g (BKind k b) = BKind (f k) (bind x (mapBinds f g bs))
>   where (x, bs) = unsafeUnbind b

> typeBinds :: Alpha t => Binds (Phase, Either Scheme Type) t -> Binds (Phase, Type) t
> typeBinds = mapBinds (\ (ph, k) -> (ph, either schemeToType id k)) id

> schemeBinds :: Alpha t => Binds (Phase, Type) t -> Binds (Phase, Either Scheme Type) t
> schemeBinds = mapBinds (\ (ph, k) -> (ph, Left (typeToScheme k))) id

> dataTypeBinds :: Alpha t => Binds (Either Scheme Type) t -> Binds (Phase, Type) t
> dataTypeBinds = mapBinds (\ k -> (All, either schemeToType id k)) id

> binds :: (Foldable f, Alpha b, Alpha p) => f (Nom, p) -> b -> Binds p b
> binds xks b = foldr f (BEnd b) xks
>   where
>     f (a, k) x = BKind k (bind a x)

> bindsAt :: (Functor f, Foldable f, Alpha b, Alpha p, Alpha x) => x -> f (Nom, p) -> b -> Binds (x, p) b
> bindsAt ph = binds . fmap (\ (a, t) -> (a, (ph, t)))

> unbinds :: (Alpha b, Alpha p, Fresh m) => Binds p b -> m ([(Nom, p)], b)
> unbinds (BEnd b) = return ([], b)
> unbinds (BKind k b) = do
>     (x, t) <- unbind b
>     (xks, r) <- unbinds t
>     return ((x, k) : xks, r)

> lunbinds :: (Alpha b, Alpha p, LFresh m) => Binds p b -> (([(Nom, p)], b) -> m c) -> m c
> lunbinds (BEnd b) f = f ([], b)
> lunbinds (BKind k b) f = lunbind b $ \ (x, t) ->
>     lunbinds t $ \ (xks, r) -> f ((x, k) : xks, r)

> unsafeUnbinds :: (Alpha b, Alpha p) => Binds p b -> ([(Nom, p)], b)
> unsafeUnbinds (BEnd b) = ([], b)
> unsafeUnbinds (BKind k b) = ((x, k) : xks, r)
>   where
>     (x, t) = unsafeUnbind b
>     (xks, r) = unsafeUnbinds t

> numBinds :: (Alpha b, Alpha p) => Binds p b -> Int
> numBinds = length . fst . unsafeUnbinds


> data Thing where
>     Var    :: Nom                                      -> Thing
>     Meta   :: Nom -> [Thing]                           -> Thing
>     App    :: Thing -> Phase -> Thing                  -> Thing
>     Cstr   :: Cstr                                     -> Thing
>     Bind   :: Phase -> Kind -> Bind Nom Thing          -> Thing
>     Lam    :: Phase -> Kind -> Bind Nom Tm             -> Tm
>     Let    :: Phase -> Type -> Thing -> Bind Nom Thing -> Thing
>     Fun    :: FunName -> [Thing]                       -> Thing
>     Case   :: Thing -> [Alt]                           -> Thing
>     DCase  :: Sht -> [DAlt]                            -> Thing
>     BinOp  :: Thing -> BinOp -> Thing                  -> Thing
>     Cast   :: Thing -> Ev -> Thing
>     Resp   :: Binds (Phase, Type) Thing -> Telco       -> Thing
>     Rfl    :: Ev -> Ev
>     Trans  :: Ev -> Ev -> Ev
>     Sym    :: Ev -> Ev
>     Nth    :: Int -> Ev -> Ev
>     CongApp      :: Ev -> Ev -> Ev
>     CongBind     :: Phase -> Ev -> Bind (Nom, Nom, Nom) Ev -> Ev
>     CongBindPrf  :: Ev -> Bind (Nom, Nom) Ev -> Ev
>     CongInst     :: Ev -> Ev -> Ev
>     CongInstPrf  :: Ev -> (Ev, Ev) -> Ev
>     Coh          :: Ev -> Ev -> Ev
>     Step         :: Thing -> Ev
>     Ring         :: Type -> Type -> Ev
>   deriving Show

> type Nom  = Name Thing
> type Sht  = Thing
> type Type = Thing
> type Kind = Thing
> type Ev   = Thing
> type Tm   = Thing

> type Alt  = (DtCstr, Binds (Phase, Type) Thing)
> type DAlt = (DtCstr, Binds (Phase, Type) (Bind Nom Thing))

> type TelcoEnt  = Either Ev (Thing, Thing)
> type Telco     = Bwd TelcoEnt


> resp :: Bwd (Param Type) -> Thing -> Telco -> Ev
> resp _Tel u telco' = help [] [] _Tel u telco'
>   where
>     help :: [Param Type] -> [TelcoEnt] -> Bwd (Param Type) -> Thing -> Telco -> Ev
>     help [] [] B0 t B0 = Rfl t
>     help [(a, _)] [Left gam] B0 (Var a') B0 | a == a' = gam
>     help ps xs B0 t B0 = Resp (binds ps t) (bwd xs)
>     help ps xs (ys :< (a, (ph, kap))) t (telco :< x) = case (ph, x) of
>         _ | not (a <? (t, ps)) -> help ps xs ys t telco
>         (Prf, Right (eta, eta')) -> help ((a, (Prf, kap)) : ps) (Right (eta, eta') : xs) ys t telco
>         (Dyn, Right (e, e')) -> help ((a, (Dyn, kap)) : ps) (Right (e, e') : xs) ys t telco
>         (ph, Right _) -> error $ "resp: missing coercion for phase " ++ pp ph
>         (_, Left (Rfl tau))  -> help (subst a tau ps) xs ys (subst a tau t) telco 
>         (_, Left gam)        -> help ((a, (ph, kap)) : ps) (Left gam : xs) ys t telco
>     help _ _ _ _ _ = error "resp: misaligned"


> congBindDyn :: Ev -> Ev -> Ev
> congBindDyn eta gam = CongBind Dyn eta (bind (s2n "_", s2n "__", s2n "___") gam)

> congApp :: Phase -> Kind -> Bind Nom Kind -> Ev -> Ev -> Ev
> congApp ph kap1 kap2 gam eta =
>     resp (B0 :< (a, (All, (Bind ph kap1 kap2))) :< (b, (All, kap1)))
>            (App (Var a) ph (Var b))
>            (B0 :< Left gam :< Left eta)
>   where a = s2n "a"
>         b = s2n "b"

> congOp :: BinOp -> Ev -> Ev -> Ev
> congOp o gam eta = resp (B0 :< (m, (All, intgr)) :< (n, (All, intgr)))
>                           (BinOp (Var m) o (Var n))
>                           (B0 :< Left gam :< Left eta)
>   where m = s2n "m"
>         n = s2n "n"



%if False

> instance Alpha Thing

> instance Subst Thing Thing where
>     isvar (Var a)  = Just (SubstName a)
>     isvar _        = Nothing

<     substs s (Var a)        = case lookup a s of
<                                 Just t   -> t
<                                 Nothing  -> Var a
<     substs s (Meta a k s')  = Meta a (substs s k) (substs s s')
<     substs s (Cstr c)       = Cstr c
<     substs s (App t ph u)   = App (substs s t) ph (substs s u)
<     substs s (Bind ph k u)  = Bind ph (substs s k) (substs s u)
<
<     subst a v t = substs [(a, v)] t

> instance MSubst Thing where
>     msubsts _  (Var a)       = Var a
>     msubsts th (Meta a s)    = case lookup a th of
>         Just (xs, v)  -> substs (zip xs (msubsts th s)) v
>         Nothing       -> Meta a (msubsts th s)
>     msubsts th (App t ph u)  = App (msubsts th t) ph (msubsts th u)
>     msubsts _  (Cstr c)      = Cstr c
>     msubsts th (Bind b k u)  = Bind b (msubsts th k) (msubsts th u)
>     msubsts th (Lam ph tau b)       = Lam ph (msubsts th tau) (msubsts th b)
>     msubsts th (Let ph tau t b)     = Let ph (msubsts th tau) (msubsts th t) (msubsts th b)
>     msubsts th (Fun f as)           = Fun f (msubsts th as)
>     msubsts th (Case e as)           = Case (msubsts th e) (msubsts th as)
>     msubsts th (DCase e as)          = DCase (msubsts th e) (msubsts th as)
>     msubsts th (BinOp m o n)        = BinOp (msubsts th m) o (msubsts th n)
>     msubsts th (t `Cast` gam)       = msubsts th t `Cast` msubsts th gam
>     msubsts th (Resp b telco)       = Resp (msubsts th b) (msubsts th telco)
>     msubsts th (Rfl tau)            = Rfl (msubsts th tau)
>     msubsts th (Trans gam1 gam2)    = Trans (msubsts th gam1) (msubsts th gam2)
>     msubsts th (Sym gam)            = Sym (msubsts th gam)
>     msubsts th (Nth i gam)          = Nth i (msubsts th gam)
>     msubsts th (CongApp gam1 gam2)  = CongApp (msubsts th gam1) (msubsts th gam2)
>     msubsts th (CongBind ph eta b)  = CongBind ph (msubsts th eta) (msubsts th b)
>     msubsts th (CongBindPrf eta b)  = CongBindPrf (msubsts th eta) (msubsts th b)
>     msubsts th (gam `CongInst` tau)   = CongInst (msubsts th gam) (msubsts th tau)
>     msubsts th (eta `CongInstPrf` (gam, gam')) = msubsts th eta `CongInstPrf` (msubsts th gam, msubsts th gam')
>     msubsts th (Coh eta gam)              = Coh (msubsts th eta) (msubsts th gam)
>     msubsts th (Step tau)                 = Step (msubsts th tau)
>     msubsts th (Ring tau1 tau2)     = Ring (msubsts th tau1) (msubsts th tau2)

> instance Eq Thing where
>     (==) = aeq

> instance Ord Thing where
>     compare = acompare

> instance Pretty Thing where
>     pretty (Var v)       = pretty v
>     pretty (Meta m s)    = (<>) <$> pretty m <*> (braces <$> pretty s)
>     pretty (Cstr c)      = pretty c
>     pretty (App (App (App (App (Cstr Eq) _ k1) _ k2) _ t1) _ t2) = do
>         k1' <- pretty k1
>         k2' <- pretty k2
>         t1' <- pretty t1
>         t2' <- pretty t2
>         return $ parens (t1' <+> colon <+> k1') <+> text "~" <+> parens (t2' <+> colon <+> k2')
>     pretty (App (App f _ s) _ t)
>       | Just fx <- infixName f = wrapDoc PiSize $ 
>         between (text fx) <$> prettyAt AppSize s <*> prettyAt AppSize t
>     pretty (App f _ s)   = wrapDoc AppSize $ 
>         (<+>) <$> prettyAt AppSize f <*> prettyAt ArgSize s
>     pretty (Bind Dyn tau b) = lunbind b $ \ (_, ups) ->
>                                  wrapDoc PiSize $ between (text "->") <$> pretty tau <*> pretty ups
>     pretty (Bind b k u)    = lunbind u $ \ (a, t) ->
>                                  prettyBind b (B0 :< (a, k)) t
>     pretty (Lam Dyn tau b) = wrapDoc LamSize $ do
>         tau' <- prettyAt AppSize tau
>         lubpretty LamSize b $ \ x t ->
>             return $ text "\\" <+> x <+> colon <+> tau' <+> text "." <+> t
>     pretty (Lam ph tau b) = wrapDoc LamSize $ do
>         tau' <- prettyAt AppSize tau
>         ph' <- pretty ph
>         lubpretty LamSize b $ \ x t ->
>             return $ text "/\\" <+> x <+> colon <> ph' <+> tau' <+> text "." <+> t
>     pretty (Let _ tau w b) = do
>         tau' <- pretty tau
>         w' <- pretty w
>         lubpretty LamSize b $ \ x t ->
>             return $ text "let" <+> x <+> colon <+> tau' <+>
>                          text "=" <+> w' <+> text "in" <+> t
>     pretty (Fun f as) = wrapDoc AppSize $ (<+>) <$> pretty f <*> (hsep <$> traverse (prettyAt ArgSize) as)
>     pretty (Case e as) = do
>         e' <- pretty e
>         as' <- mapM (\ (_K, bs) -> (<+>) <$> pretty _K <*> prettyTel bs (\ v -> (text "->" <+>) <$> pretty v)) as
>         return $ text "case" <+> e' <+> text "of" <+> braces (semiSep as')
>     pretty (DCase e as) = do
>         e' <- pretty e
>         as' <- mapM (\ (_K, bs) -> (<+>) <$> pretty _K <*> prettyTel bs (\ b -> lunbind b $ \ (c, v) -> between (text "->") <$> pretty c <*> pretty v)) as
>         return $ text "dcase" <+> e' <+> text "of" <+> braces (semiSep as')
>     pretty (t `Cast` gam) = wrapDoc LamSize $ between (text "|>") <$>
>                                   prettyAt AppSize t <*> prettyAt AppSize gam
>     pretty (BinOp m o n) = wrapDoc AppSize $ do
>         m' <- prettyAt ArgSize m
>         o' <- pretty o
>         n' <- prettyAt ArgSize n
>         return $ m' <+> o' <+> n'
>     pretty (Resp b telco) = wrapDoc AppSize $ do
>         b' <- prettyTel b (\ t -> (text "." <+>) <$> pretty t)
>         telco' <- pretty telco
>         return $ text "resp" <+> parens b' <+> parens telco'
>     pretty (Rfl tau) = angles <$> prettyHigh tau
>     pretty (Trans gam1 gam2) = wrapDoc AppSize $ between semi <$> prettyAt ArgSize gam1 <*> prettyAt ArgSize gam2
>     pretty (Sym gam) = wrapDoc AppSize $ (text "sym" <+>) <$> prettyAt ArgSize gam
>     pretty (CongApp gam1 gam2) = wrapDoc AppSize $ between (text "(cong-app)") <$> prettyAt ArgSize gam1 <*> prettyAt ArgSize gam2
>     pretty (CongBind Dyn eta (B _ gam)) = do
>         eta' <- pretty eta
>         gam' <- pretty gam
>         return $ text "cong-arr" <+> eta' <+> gam'
>     pretty (CongBind ph eta gam) = do
>         ph' <- pretty ph
>         eta' <- pretty eta
>         lubpretty LamSize gam $ \ x gam' ->
>             return $ text "cong" <+> ph' <+> eta' <+> x <+> gam'
>     pretty (CongBindPrf eta gam) = do
>         eta' <- pretty eta
>         lubpretty LamSize gam $ \ x gam' ->
>             return $ text "congprf" <+> eta' <+> x <+> gam'
>     pretty (gam `CongInst` eta) = wrapDoc AppSize $ do
>         gam' <- prettyAt ArgSize gam
>         eta' <- prettyAt ArgSize eta
>         return $ parens gam' <+> text "@" <+> parens eta'
>     pretty (eta `CongInstPrf` (gam, gam')) = wrapDoc AppSize $ do
>         eta' <- prettyAt ArgSize eta
>         gams <- prettyHigh (gam, gam')
>         return $ eta' <+> text "@" <+> parens gams
>     pretty (Nth i gam) = wrapDoc AppSize $ do
>         i' <- pretty i
>         gam' <- prettyAt ArgSize gam
>         return $ text "nth" <+> i' <+> gam'
>     pretty (Coh gam eta) = wrapDoc AppSize $ do
>         gam' <- prettyAt ArgSize gam
>         eta' <- prettyAt ArgSize eta
>         return $ text "coh" <+> gam' <+> eta'
>     pretty (Step tau) = wrapDoc AppSize $ (text "step" <+>) <$> prettyAt ArgSize tau
>     pretty (Ring m n) = wrapDoc AppSize $ do
>         m' <- prettyAt ArgSize m
>         n' <- prettyAt ArgSize n
>         return $ text "ring" <+> m' <+> n'

> instance (a ~ Thing) => Occurs a Thing where
>     frees (Var v)                     = [(v, (FVar, Rigid Strong))]
>     frees (Meta m s)                  = (m, (FMeta, Rigid Strong)) : flexibly (frees s)
>     frees (App f _ s)                 = frees (f, s)
>     frees (Cstr _)                    = []
>     frees (Bind _ tau b)              = frees (tau, b)
>     frees (Lam _ tau b)               = frees (tau, b)      
>     frees (Let _ tau rho b)           = frees (tau, rho, b)
>     frees (Fun _ as)                  = frees as 
>     frees (Case rho as)               = frees (rho, as)
>     frees (DCase t as)                = frees (t, as)
>     frees (BinOp m _ n)               = frees (m, n)
>     frees (rho `Cast` gam)            = frees (rho, gam)
>     frees (Resp b telco)              = frees (b, telco)
>     frees (Rfl tau)                   = frees tau
>     frees (Trans gam gam')            = frees (gam, gam')
>     frees (Sym gam)                   = frees gam
>     frees (Nth _ gam)                 = frees gam
>     frees (CongApp gam gam')          = frees (gam, gam')
>     frees (CongBind _ gam b)          = frees (gam, b)
>     frees (CongBindPrf gam b)         = frees (gam, b)
>     frees (gam `CongInst` gam')         = frees (gam, gam')
>     frees (eta `CongInstPrf` (gam, gam'))  = frees (eta, gam, gam')
>     frees (Coh eta gam)               = frees (eta, gam)
>     frees (Step tau)                  = frees tau
>     frees (Ring tau ups)              = frees (tau, ups)


> instance Num Type where
>     fromInteger = Cstr . Lit
>     x + y = BinOp x Plus y
>     x - y = BinOp x Minus y
>     x * y = BinOp x Times y
>     abs = error "instance Num Type: abs not implemented"
>     signum = error "instance Num Type: signum not implemented"

> infixName :: Type -> Maybe String
> infixName (Cstr c) = infixConName c
> infixName _ = Nothing

> infixConName :: Cstr -> Maybe String
> infixConName (TyCstr (MkTyCstr ('(':s)))  = Just (init s)
> infixConName (Comp c)          = Just (compStringTy c)
> infixConName _                 = Nothing

> prettyBind :: (Applicative m, LFresh m, MonadReader Size m) => Phase -> Bwd (Name Type, Kind) -> Type -> m Doc
> prettyBind b bs (Bind b' k u) | b == b' = lunbind u $ \ (a, t) ->
>                                               prettyBind b (bs :< (a, k)) t
> prettyBind b bs t = wrapDoc LamSize $ do
>     b'   <- prettyHigh b
>     bs'  <- prettyBits (fwd bs)
>     t'   <- prettyAt PiSize t
>     return $ b' <+> bs' <+> text "." <+> t'
>   where
>     prettyBits []                 = return Common.PrettyPrint.empty
>     prettyBits ((a, Cstr Star) : aks)  = (<+>) <$> pretty a <*> prettyBits aks
>     prettyBits ((a, k) : aks)     = do
>         a'    <- pretty a
>         k'    <- pretty k
>         aks'  <- prettyBits aks
>         return $ parens (a' <+> text "::" <+> k') <+> aks'

%endif



> appPi :: Sht -> Sht -> Sht
> appPi = flip App Pi

> appAll :: Type -> Type -> Type
> appAll = flip App All

> appDyn :: Tm -> Tm -> Tm
> appDyn = flip App Dyn

> appPrf :: Tm -> Ev -> Tm
> appPrf = flip App Prf

> ($$) :: Foldable f => Thing -> f Type -> Thing
> ($$) = F.foldl appAll

> ($$$) :: Foldable f => Tm -> f (Param s) -> Tm
> ($$$) = F.foldl (\ t (x, (ph, _)) -> App t ph (Var x))

> ($$$$) :: Foldable f => Tm -> f (Phase, Thing) -> Tm
> ($$$$) = F.foldl (\ t (ph, a) -> App t ph a)


> eq :: Kind -> Kind -> Type -> Type -> Type
> eq k1 k2 s t = Cstr Eq `appAll` k1 `appAll` k2 `appDyn` s `appDyn` t

> (-->) :: Type -> Type -> Type
> s --> t = Bind Dyn s (bind (s2n "_arr") t)
> infixr 5 -->

> allTy :: Nom -> Kind -> Type -> Type
> allTy a k t = Bind All k (bind a t)

> piTy :: Nom -> Kind -> Type -> Type
> piTy a k t = Bind Pi k (bind a t)

> prfTy :: Nom -> Kind -> Type -> Type
> prfTy a k t = Bind Prf k (bind a t)

> star, intgr :: Kind
> star = Cstr Star
> intgr = Cstr (TyCstr (MkTyCstr "Integer"))



> (|>) :: Tm -> Ev -> Tm
> t |> Rfl _  = t
> t |> gam    = t `Cast` gam

> sym :: Ev -> Ev
> sym (Rfl tau)  = Rfl tau
> sym gam        = Sym gam

> bigLam :: Nom -> Kind -> Tm -> Tm
> bigLam a k t = Lam All k (bind a t)




> headSpine :: Thing -> (Thing, [Thing])
> headSpine (App f _ a) = (h, s ++ [a])
>                           where (h, s) = headSpine f
> headSpine t = (t, [])

> headSpinePhase :: Thing -> (Thing, [(Phase, Thing)])
> headSpinePhase (App f ph a) = (h, s ++ [(ph, a)])
>                           where (h, s) = headSpinePhase f
> headSpinePhase t = (t, [])

> splitCstr :: Thing -> Maybe (Cstr, [Thing])
> splitCstr t = case headSpine t of
>                    (Cstr c, s)  -> Just (c, s)
>                    _            -> Nothing

> splitDtCon :: Thing -> Maybe (DtCstr, [Thing])
> splitDtCon t = case headSpine t of
>                    (Cstr (DtCstr _K), s)  -> Just (_K, s)
>                    _                      -> Nothing

> splitTyCon :: Thing -> Maybe (TyCstr, [Thing])
> splitTyCon t = case headSpine t of
>                    (Cstr (TyCstr _D), s)  -> Just (_D, s)
>                    _                      -> Nothing



> isVal :: Thing -> Bool
> isVal tau = case headSpine tau of
>                  (Var _, _)              -> True
>                  (Meta _ _, _)           -> True
>                  (App _ _ _, _)          -> error "isVal: headSpine gave back an app"
>                  (Cstr _, _)             -> True
>                  (Bind _ _ _, _)         -> True
>                  (Lam _ _ _, e)          -> null e
>                  (Let _ _ _ _, _)        -> False
>                  (Fun _ _, _)            -> False
>                  (Case _ _, _)           -> False
>                  (DCase _ _, _)          -> False
>                  (BinOp _ _ _, _)        -> False
>                  (Cast _ _, _)           -> False
>                  (Resp _ _, _)           -> True
>                  (Rfl _, _)              -> True
>                  (Trans _ _, _)          -> True
>                  (Sym _, _)              -> True
>                  (Nth _ _, _)            -> True
>                  (CongApp _ _, _)        -> True
>                  (CongBind _ _ _, _)     -> True
>                  (CongBindPrf _ _, _)    -> True
>                  (CongInst _ _, _)       -> True
>                  (CongInstPrf _ _, _)    -> True
>                  (Coh _ _, _)            -> True
>                  (Step _, _)             -> True
>                  (Ring _ _ , _)          -> True   

> isCoeVal :: Thing -> Bool
> isCoeVal (t `Cast` _)  = isVal t
> isCoeVal t             = isVal t



< data Ev  =  EvVar (Name Ev)
<          |  EvMeta (Name Ev) [Type]
<          |  Rfl Type
<          |  Trans Ev Ev
<          |  Sym Ev
<          |  Nth Int Ev
<          |  CongApp Ev Ev
<          |  CongAll Kind (Bind (Name Type) Ev)
<          |  CongInst Ev Type
<          |  Ring Type Type
<   deriving Show




> type DataCon = (DtCstr, Binds (Phase, Either Scheme Type) ())

> data ProgDecl = DataDecl TyCstr (Binds (Phase, Either Scheme Type) [DataCon])
>               | LetDecl FunName Phase (Binds (Phase, Either Scheme Type) (Type, Thing))
>   deriving Show





> newtype Scheme = Sch {unSch :: Binds (Phase, Either Scheme Type) Type}
>   deriving Show

> instance Alpha Scheme
> instance Subst t Thing => Subst t Scheme

> instance Eq Scheme where
>     (==) = aeq

> instance Pretty Scheme where
>     pretty = pretty . schemeToType

> instance MSubst Scheme where
>     msubsts ss (Sch b) = Sch (msubsts ss b)

> schEx :: Nom -> Phase -> Scheme -> Scheme -> Scheme
> schEx x ph s (Sch bs) = Sch (BKind (ph, Left s) (bind x bs))

> schIm :: Nom -> Phase -> Type -> Scheme -> Scheme
> schIm x ph t (Sch bs) = Sch (BKind (ph, Right t) (bind x bs))

> schTy = typeToScheme


> schemeToType :: Scheme -> Type
> schemeToType = bindsToType . mapBinds f id . unSch
>   where
>     f :: (Phase, Either Scheme Type) -> (Phase, Type)
>     f (ph, Left s) = (ph, schemeToType s)
>     f (ph, Right tau) = (ph, tau)

> typeToScheme :: Type -> Scheme
> typeToScheme = Sch . BEnd

> mapParam :: (s -> t) -> Param s -> Param t
> mapParam f (x, (ph, s)) = (x, (ph, f s))

> toPlain :: Param Scheme -> Param Type
> toPlain = mapParam schemeToType

> toPlain' :: Param (Either Scheme Type) -> Param Type
> toPlain' = mapParam (either schemeToType id)





> type MSubs = [(Nom, ([Nom], Thing))]

This has a horrible hack to combine evidence metasubstitutions,
because at the moment the implementation does not preserve order, but
does guarantee to substitute for evidence metavariables at most once.

> compMSubs :: MSubs -> MSubs -> MSubs
> compMSubs new old = unionBy ((==) `on` fst) new (msubsts new old)

> class Alpha t => MSubst t where
>     msubsts :: MSubs -> t -> t
>     msubst :: Nom -> [Nom] -> Thing -> t -> t
>     msubst alpha xs v = msubsts [(alpha, (xs, v))]


%if False

> instance MSubst t => MSubst [t] where
>     msubsts ss = map (msubsts ss)

> instance MSubst t => MSubst (Bwd t) where
>     msubsts ss = fmap (msubsts ss)

> instance (Alpha a, MSubst t) => MSubst (Bind a t) where
>     msubsts ss b = bind x (msubsts ss t)
>       where (x, t) = unsafeUnbind b

> instance (MSubst a, MSubst b) => MSubst (a, b) where
>     msubsts th (a, b) = (msubsts th a, msubsts th b)

> instance (MSubst a, MSubst b, MSubst c) => MSubst (a, b, c) where
>     msubsts th (a, b, c) = (msubsts th a, msubsts th b, msubsts th c)

> instance MSubst t => MSubst (Maybe t) where
>     msubsts th = fmap (msubsts th)

> instance (MSubst a, MSubst b) => MSubst (Either a b) where
>     msubsts th (Left a)   = Left $ msubsts th a
>     msubsts th (Right b)  = Right $ msubsts th b

> instance Rep a => MSubst (Name a) where
>     msubsts _ x = x

> instance (Alpha ty, MSubst dec) => MSubst (Ent dec ty) where
>     msubsts th (E a d) = E a (msubsts th d)
>     msubsts _ Mark = Mark

> instance MSubst t => MSubst (Decl t) where
>     msubsts _ HOLE = HOLE
>     msubsts th (DEFN v) = DEFN (msubsts th v)

%endif




> class ToConcrete t where
>     type Conc t :: *
>     toConcrete :: (Applicative m, LFresh m) => t -> m (Conc t)


> instance ToConcrete a => ToConcrete [a] where
>     type Conc [a] = [Conc a]
>     toConcrete = traverse toConcrete

> concrete :: ToConcrete t => t -> Conc t
> concrete = runLFreshM . toConcrete


> instance ToConcrete Cstr where
>     type Conc Cstr = CCstr
>     toConcrete Star     = return CStar
>     toConcrete Eq       = return CEq
>     toConcrete (Comp c) = return $ CComp c
>     toConcrete (Lit k)  = return $ CLit k
>     toConcrete (TyCstr (MkTyCstr _D)) = return $ CCon (ConTok _D)
>     toConcrete (DtCstr (MkDtCstr _K)) = return $ CCon (ConTok _K)


> instance ToConcrete Thing where
>     type Conc Thing = CTm
>     toConcrete (Meta _ _)      = return CMeta
>     toConcrete (Var x)         = return $ CVar (VarTok (name2String x))
>     toConcrete (App (App (App (App (Cstr Eq) _ _) _ _) _ tau1) _ tau2) = CEquals <$> toConcrete tau1 <*> toConcrete tau2
>     toConcrete (App (App (Cstr (Comp c)) _ m) _ n) = CCompare <$> toConcrete m <*> pure c <*> toConcrete n
>     toConcrete (App f _ s)     = CApp <$> toConcrete f <*> toConcrete s
>     toConcrete (Cstr c)        = CCstr <$> toConcrete c
>     toConcrete (Bind Dyn tau b) = lunbind b $ \ (_, ups) ->
>                                       CArr <$> toConcrete tau <*> toConcrete ups
>     toConcrete (Bind ph tau b) = lunbind b $ \ (x, t) ->
>         CBind ph <$> pure (VarTok (name2String x)) <*> toConcrete tau <*> toConcrete t
>     toConcrete (Lam Dyn tau b)  = lunbind b $ \ (x, t) ->
>         CDynLam <$> toConcrete x <*> toConcrete tau <*> toConcrete t
>     toConcrete (Lam ph tau b)  = lunbind b $ \ (x, t) ->
>         CLam <$> toConcrete x <*> pure ph <*> toConcrete tau <*> toConcrete t
>     toConcrete (Case t as) = CCase <$> toConcrete t <*> traverse toConcrete as
>     toConcrete (Fun f as) = capps <$> (CVar <$> toConcrete f) <*> traverse toConcrete as 
>         where capps = F.foldl CApp
>     toConcrete (DCase t as) = CDCase <$> toConcrete t <*> traverse toConcrete as
>     toConcrete (BinOp m o n)  = CBinOp <$> toConcrete m <*> pure o <*> toConcrete n
>     toConcrete (rho `Cast` gam)  = CCast <$> toConcrete rho <*> toConcrete gam
>     toConcrete (Rfl tau)         = CRefl <$> toConcrete tau
>     toConcrete (Trans eta gam)   = CTrans <$> toConcrete eta <*> toConcrete gam
>     toConcrete (Sym gam)         = CSym <$> toConcrete gam
>     toConcrete (CongApp eta gam) = CCongApp <$> toConcrete eta <*> toConcrete gam
>     toConcrete (Resp bs telco)   = lunbinds bs $ \ (_Tel, t) ->
>                                    CResp <$> toConcrete (fwd telco) <*> (CTel <$> toConcrete _Tel) <*> toConcrete t
>     toConcrete (Ring tau ups)    = CRing <$> toConcrete tau <*> toConcrete ups
>     toConcrete (Step tau)        = CStep <$> toConcrete tau
>     toConcrete thing             = error $ "toConcrete: " ++ show thing

> instance ToConcrete Nom where
>     type Conc Nom = VarTok
>     toConcrete = return . VarTok . name2String

> instance ToConcrete Alt where
>     type Conc Alt = CAlt
>     toConcrete (_D, bs) = lunbinds bs $ \ (_Tel, t) ->
>          CAlt <$> toConcrete _D <*> (CTel <$> toConcrete _Tel) <*> toConcrete t

> instance ToConcrete DAlt where
>     type Conc DAlt = CDAlt
>     toConcrete (_D, bs) = lunbinds bs $ \ (_Tel, b) -> lunbind b $ \ (c, t) ->
>          CDAlt <$> toConcrete _D <*> (CTel <$> toConcrete _Tel) <*> toConcrete c <*> toConcrete t

> instance ToConcrete (Param Thing) where
>     type Conc (Param Thing) = CBnd
>     toConcrete (x, (ph, tau)) = CBnd <$> toConcrete x <*> pure ph <*> toConcrete tau

> instance ToConcrete (Param (Either Scheme Type)) where
>     type Conc (Param (Either Scheme Type)) = CBnd
>     toConcrete (x, (ph, tau)) = CBnd <$> toConcrete x <*> pure ph <*> toConcrete (either schemeToType id tau)

> instance ToConcrete ProgDecl where
>     type Conc ProgDecl = CProgDecl
>     toConcrete (DataDecl _D _Ks) = lunbinds _Ks $ \ (_Tel, cs) ->
>         CData <$> toConcrete _D <*> (CTel <$> toConcrete _Tel) <*> traverse toConcrete cs
>     toConcrete (LetDecl f ph bs) = lunbinds bs $ \ (_Tel, (tau, t)) ->
>         CLet ph (if ph == Prf then NonRec else Rec) <$> toConcrete f <*> (CTel <$> toConcrete _Tel) <*> (Annot <$> toConcrete tau) <*> toConcrete t

> instance ToConcrete FunName where
>     type Conc FunName = VarTok
>     toConcrete = return . VarTok . pp

> instance ToConcrete TyCstr where
>     type Conc TyCstr = ConTok
>     toConcrete = return . ConTok . pp

> instance ToConcrete DtCstr where
>     type Conc DtCstr = ConTok
>     toConcrete = return . ConTok . pp

> instance ToConcrete DataCon where
>     type Conc DataCon = CDataCon
>     toConcrete (_K, bs) = lunbinds bs $ \ (_Tel, _) ->
>                               CDataCon <$> toConcrete _K <*> (CTel <$> toConcrete _Tel)

> instance ToConcrete TelcoEnt where
>     type Conc TelcoEnt    = CTm
>     toConcrete (Left gam) = toConcrete gam
>     toConcrete (Right _)  = error "toConcrete TelcoEnt: right not supported"




%if False

> $(derive[''Cstr, ''Thing, ''Scheme, ''Binds, ''DtCstr, ''TyCstr, ''FunName])

%endif