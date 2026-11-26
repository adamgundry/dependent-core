> {-# LANGUAGE FlexibleContexts, PatternGuards #-}

> module Inch.Check where

> import Prelude hiding (elem)

> import Control.Applicative
> import Control.Monad.Error
> import Data.Foldable (elem, find)
> import Data.Traversable

> import Common.BwdFwd hiding ((<><))
> import Common.Context hiding (find)
> import Common.Names
> import Common.PrettyPrint

> import Inch.Syntax hiding (B)
> import Inch.Type
> import Inch.Evidence
> import Inch.Context
> import Inch.Numeric



> class Elaborated t where
>     elInfer :: Phase -> t -> Contextual (Thing, Type)
>
>     elCheck :: Phase -> Type -> t -> Contextual Thing
>     elCheck ph tau t = do
>         (e, tau') <- elInfer ph t
>         ups <- expand tau
>         ups' <- expand tau'
>         unless (ups == ups') $ throwError $ "elCheck: term " ++ pp e ++
>                                   " has type " ++ pp ups' ++ " not " ++ pp ups 
>         return e

> instance Elaborated Thing where
>     elInfer ph t = do
>         tau <- infer ph t
>         return (t, tau)


> afirst :: Applicative m => (a -> m b) -> (a, c) -> m (b, c)
> afirst f (x, y) = flip (,) y <$> f x

> asecond :: Applicative m => (a -> m b) -> (c, a) -> m (c, b)
> asecond f (x, y) = (,) x <$> f y

> eqPrf :: Elaborated t => t -> Contextual (Ev, (Kind, Kind, Type, Type))
> eqPrf gam = asecond splitEq =<< elInfer Prf gam

> kindedEqPrf :: Elaborated t => Kind -> Kind -> t -> Contextual (Ev, (Type, Type))
> kindedEqPrf kap1 kap2 gam = do
>     (gam', (kap1', kap2', tau1, tau2)) <- eqPrf gam
>     unless (kap1 == kap1' && kap2 == kap2') $ throwError $ "checkEqPrf: " ++
>         pp gam' ++ " of type " ++ pp (eq kap1' kap2' tau1 tau2) ++
>         " does not have kinds " ++ pp kap1 ++ " and " ++ pp kap2
>     return (gam', (tau1, tau2))


> mkBind :: Elaborated t => Phase -> t -> Nom -> t -> Contextual (Type, Kind)
> mkBind ph kap a t = do
>     kap' <- elCheck All star kap
>     t' <- inScope' a (ph, kap') $ elCheck All star t
>     return (Bind ph kap' (bind a t'), star)

> mkLam :: Elaborated t => Phase -> t -> Nom -> t -> Contextual (Tm, Type)
> mkLam ph kap x t = do
>     kap' <- elCheck All star kap
>     (t', ups) <- inScope' x (ph, kap') $ elInfer Dyn t
>     return (Lam ph kap' (bind x t'), Bind ph kap' (bind x ups))

> mkBinOp :: Elaborated t => Phase -> BinOp -> t -> t -> Contextual (Thing, Type)
> mkBinOp ph o m n = do
>     m' <- elCheck ph intgr m
>     n' <- elCheck ph intgr n
>     return (BinOp m' o n', intgr)

> mkCase :: Elaborated t => Phase -> t -> [(DtCstr, [Param Type], t)] -> Contextual (Thing, Type)
> mkCase ph t as = do
>     (e, (_D, ts)) <- asecond splitTyCon' =<< elInfer ph t
>     (as', tau:taus) <- unzip <$> traverse (elAlt ph _D ts) as
>     unless (all (tau ==) taus) $
>         throwError $ "bad case: types " ++ pp taus
>     return (Case e as', tau)

> mkDCase :: Elaborated t => Phase -> t -> [(DtCstr, [Param Type], Nom, t)] -> Contextual (Thing, Type)
> mkDCase ph t as = do
>     (e, (_D, ts)) <- asecond splitTyCon' =<< elInfer Pi t
>     (as', tau:taus) <- unzip <$> traverse (elDAlt ph _D ts e) as
>     unless (all (tau ==) taus) $
>         throwError $ "bad dcase: types " ++ pp taus
>     return (DCase e as', tau)


> mkCast :: Elaborated t => Phase -> t -> t -> Contextual (Thing, Type)
> mkCast ph t gam = do
>     (gam', (tau, upsilon)) <- kindedEqPrf star star gam
>     t' <- elCheck ph tau t
>     return (t' `Cast` gam', upsilon)
         
> mkRefl :: Elaborated t => t -> Contextual (Ev, Type)
> mkRefl t = do
>     (e, kap) <- elInfer All t
>     return (Rfl e, eq kap kap e e)

> mkResp :: Elaborated t => [Param Type] -> t -> Bwd (Either t (t, t)) -> Contextual (Ev, Type)
> mkResp _Tel rho telco = do
>     (rho', kap) <- inScopeTys _Tel $ elInfer All rho
>     (telco', (subs1, subs2)) <- elTelco All (bwd _Tel) telco
>     return (Resp (binds _Tel rho') telco', eq (substs subs1 kap) (substs subs2 kap) (substs subs1 rho') (substs subs2 rho'))


> mkTrans :: Elaborated t => t -> t -> Contextual (Ev, Type)
> mkTrans m n = do
>     (gam, (kap1, _, tau1, tau2)) <- eqPrf m
>     (eta, (_, kap3, tau2', tau3)) <- eqPrf n
>     unless (tau2 == tau2') $ throwError $ unlines ["intransitive:",
>                                 "gam = " ++ pp gam, "of type " ++
>                                 pp tau1 ++ " ~ " ++ pp tau2, show tau2,
>                                 "eta = " ++ pp eta, " of type " ++
>                                 pp tau2'++ " ~ " ++ pp tau3, show tau2']
>     return (gam `Trans` eta, eq kap1 kap3 tau1 tau3)

> mkSym :: Elaborated t => t -> Contextual (Ev, Type)
> mkSym m = do
>     (gam, (kap1, kap2, tau1, tau2)) <- eqPrf m
>     return (Sym gam, eq kap2 kap1 tau2 tau1)

> mkCoh :: Elaborated t => t -> t -> Contextual (Ev, Type)
> mkCoh gam eta = do
>     (gam', (kap1, kap2, tau1, tau2)) <- eqPrf gam
>     (eta', (ups1, ups2)) <- kindedEqPrf star star eta
>     unless (kap1 == ups1) $ throwError "bad coh"
>     return (Coh gam' eta', eq ups2 kap2 (tau1 `Cast` eta') tau2)

> mkCongApp :: Elaborated t => t -> t -> Contextual (Ev, Type)
> mkCongApp gam1 gam2 = do
>     (gam1', (k1, k1', tau1, upsilon1)) <- eqPrf gam1
>     (gam2', (k2, k2', tau2, upsilon2)) <- eqPrf gam2
>     case (k1, k1') of
>         (Bind ph rho b, Bind ph' rho' b') | ph == ph', rho == k2, rho' == k2' -> do
>             (a, k3) <- unbind b
>             (a', k3') <- unbind b'
>             return (CongApp gam1' gam2', eq (subst a tau2 k3) (subst a' upsilon2 k3') (App tau1 ph tau2) (App upsilon1 ph upsilon2))
>         _ -> throwError "bad congapp"

> mkRing :: Elaborated t => t -> t -> Contextual (Ev, Type)
> mkRing s t = do
>     m <- elCheck All intgr s
>     n <- elCheck All intgr t
>     m' <- normaliseNum m
>     n' <- normaliseNum n
>     unless (m' == n') $ throwError $ "ring: " ++ pp m ++
>                             " not equivalent to " ++ pp n
>     return (Ring m n, eq intgr intgr m n)

> mkStep :: Elaborated t => t -> Contextual (Ev, Type)
> mkStep = mkSteps 1

> mkSteps :: Elaborated t => Integer -> t -> Contextual (Ev, Type)
> mkSteps k m = steps k =<< elInfer All m

> steps :: Integer -> (Thing, Type) -> Contextual (Ev, Type)
> steps 0 (thing, kap) = return (Rfl thing, eq kap kap thing thing)
> steps 1 (thing, kap) = do
>     thing' <- step thing
>     return (Step thing, eq kap kap thing thing')
> steps k (thing, kap) = do
>     thing' <- step thing
>     (gam, phi) <- steps (k-1) (thing', kap)
>     (_, _, _, thing'') <- splitEq phi
>     return (Step thing `Trans` gam, eq kap kap thing thing'')




> cstrScheme :: Cstr -> Contextual (Phase, Scheme)
> cstrScheme Star         = return (All, schTy star)
> cstrScheme Eq           = return (All, schIm a All star $ schIm b All star $
>                                      schTy $ Var a --> Var b --> star)
>                            where a = s2n "a"
>                                  b = s2n "b"
> cstrScheme (Lit _)      = return (Pi, schTy intgr)
> cstrScheme (Comp _)     = return (All, schTy $ intgr --> intgr --> star)
> cstrScheme (TyCstr _T)  = (,) All <$> (tyConScheme <$> lookupTyCon _T)
> cstrScheme (DtCstr _K)  = do
>     (ph, bs) <- lookupDtCon _K
>     return (ph, dtConScheme bs)

> cstrTypeAt :: Phase -> Cstr -> Contextual Type
> cstrTypeAt ph c = schemeToType <$> cstrSchemeAt ph c

> cstrSchemeAt :: Phase -> Cstr -> Contextual Scheme
> cstrSchemeAt ph c = guardPhase c ph =<< cstrScheme c


> infer :: Phase -> Thing -> Contextual Type
> infer ph  (Var a)         = schemeToType <$> lookupVarAt ph a
> infer ph  (Meta a s)      = fst <$> (flip (checkInstBinds ph) s =<< lookupMetaAt ph a)
> infer ph  (Cstr c)        = cstrTypeAt ph c
> infer ph  (App f ph' s)   = do
>     tau <- infer ph f
>     case tau of
>         Bind ph'' kap upsilon | ph' == ph'' -> do
>             _ <- elCheck (ph' <%> ph) kap s
>             (a, upsilon') <- unbind upsilon
>             return $ subst a s upsilon'
>         _ -> throwError $  "bad application: " ++ pp f ++
>                            " has type " ++ pp tau ++
>                            " and cannot be applied at phase " ++ pp ph' ++
>                            " to " ++ pp s
> infer ph  (BinOp m o n)    = snd <$> mkBinOp ph o m n
> infer All (Bind ph k u)    = snd <$> (unbind u >>= uncurry (mkBind ph k))
> infer Dyn (Lam ph tau b)   = snd <$> (unbind b >>= uncurry (mkLam ph tau))
> infer ph (Let ph' tau w b) = do
>     check All star tau
>     check ph' tau w
>     (x, t) <- unbind b
>     ups <- inScope' x (ph', tau) $ infer ph t
>     when (x `elem` fvs ups) $ throwError $ "let scope error: " ++ pp x ++ " occurs in type " ++ pp ups ++ " of " ++ pp t
>     return ups
> infer ph (Fun f as) = do
>     bs <- guardPhase f ph =<< lookupFun f
>     inLocation ("when checking arguments of " ++ pp f) $
>         checkInstBinds ph (typeBinds bs) as
> infer ph (Case e as) = snd <$> (mkCase ph e =<< traverse f as)
>   where
>     f (_K, zs) = (\ (_Tel, t) -> (_K, _Tel, t)) <$> unbinds zs
> infer ph (DCase e as) = snd <$> (mkDCase ph e =<< traverse f as)
>   where
>     f (_K, zs) = do
>         (_Tel, b) <- unbinds zs
>         (c, t) <- unbind b
>         return (_K, _Tel, c, t)
> infer ph (t `Cast` gam) = snd <$> mkCast ph t gam

> infer Prf (Resp b telco) = do
>     (_Tel, rho) <- unbinds b
>     snd <$> mkResp _Tel rho telco

> infer Prf (Rfl tau)          = snd <$> mkRefl tau
> infer Prf (gam `Trans` eta)  = snd <$> (gam `mkTrans` eta)
> infer Prf (Sym gam)          = snd <$> mkSym gam

> infer Prf (Nth i gam)       = do
>     (_, _, tau1, tau2) <- inferEqPrf gam
>     case (tau1, tau2) of
>         (Bind ph1 kap1 _, Bind ph2 kap2 _)
>             | ph1 == ph2 && i == 0 -> return $ eq star star kap1 kap2
>         (Bind Dyn _ b1, Bind Dyn _ b2)
>             | i == 1 -> return $ eq star star ups1 ups2
>               where (_, ups1) = unsafeUnbind b1
>                     (_, ups2) = unsafeUnbind b2
>         _   | Just (c, as) <- splitCstr tau1,
>                 Just (c', bs) <- splitCstr tau2, c == c' -> do
>             sigma <- cstrTypeAt All c
>             kap1 <- kindAt i sigma as
>             kap2 <- kindAt i sigma bs
>             return $ eq kap1 kap2 (as !! i) (bs !! i)
>         _ -> throwError "bad nth"

> infer Prf (CongBind ph eta b) = do
>     (kap1, kap2) <- checkEqPrf star star eta
>     ((a1, a2, c), gam) <- unbind b
>     (tau1, tau2) <- inScope' a1 (ph, kap1) $ inScope' a2 (ph, kap2) $
>         inScope' c (Prf, eq kap1 kap2 (Var a1) (Var a2)) $
>             checkEqPrf star star gam
>     inScope' a1 (ph, kap1) $ check All star tau1
>     inScope' a2 (ph, kap2) $ check All star tau2
>     return $ eq star star (Bind ph kap1 (bind a1 tau1)) (Bind ph kap2 (bind a2 tau2))

> infer Prf (CongBindPrf eta b) = do
>     (phi1, phi2) <- checkEqPrf star star eta
>     ((c1, c2), gam) <- unbind b
>     (tau1, tau2) <-  inScope' c1 (Prf, phi1) $ inScope' c2 (Prf, phi2) $
>                          checkEqPrf star star gam
>     inScope' c1 (Prf, phi1) $ check All star tau1
>     inScope' c2 (Prf, phi2) $ check All star tau2
>     return $ eq star star (Bind Prf phi1 (bind c1 tau1)) (Bind Prf phi2 (bind c2 tau2))

> infer Prf (gam1 `CongApp` gam2)   = snd <$> (gam1 `mkCongApp` gam2)

> infer Prf (gam `CongInst` eta) = do
>     (_, _, sigma1, sigma2) <- inferEqPrf gam
>     case (sigma1, sigma2) of
>         (Bind ph1 kap1 b1, Bind ph2 kap2 b2) | ph1 == ph2 -> do
>             (a1, tau1) <- unbind b1
>             (a2, tau2) <- unbind b2
>             (ups1, ups2) <- checkEqPrf kap1 kap2 eta
>             return $ eq star star (subst a1 ups1 tau1) (subst a2 ups2 tau2)
>         _ -> throwError $ unlines ["conginst bad:", "sigma1: " ++ pp sigma1,
>                                    "sigma2: " ++ pp sigma2, "gam: " ++ pp gam,
>                                    "eta: " ++ pp eta]

> infer Prf (gam `CongInstPrf` (eta1, eta2)) = do
>     (_, _, sigma1, sigma2) <- inferEqPrf gam
>     case (sigma1, sigma2) of
>         (Bind Prf phi1 b1, Bind Prf phi2 b2) -> do
>             (c1, tau1) <- unbind b1
>             (c2, tau2) <- unbind b2
>             check Prf phi1 eta1
>             check Prf phi2 eta2
>             return $ eq star star (subst c1 eta1 tau1) (subst c2 eta2 tau2)
>         _ -> throwError $ unlines ["conginstprf bad:", "sigma1: " ++ pp sigma1,
>                                    "sigma2: " ++ pp sigma2, "gam: " ++ pp gam]

> infer Prf (Coh gam eta)  = snd <$> mkCoh gam eta
> infer Prf (Step rho)     = snd <$> mkStep rho
> infer Prf (Ring m n)     = snd <$> mkRing m n

> infer ph t = throwError $ "infer: can't cope with " ++ pp t ++ " at phase " ++ pp ph


> inferEqPrf :: Ev -> Contextual (Kind, Kind, Type, Type)
> inferEqPrf gam = snd <$> eqPrf gam

> checkEqPrf :: Kind -> Kind -> Ev -> Contextual (Type, Type)
> checkEqPrf kap1 kap2 gam = snd <$> kindedEqPrf kap1 kap2 gam

> elAlt :: Elaborated t => Phase -> TyCstr -> [Thing] ->
>                          (DtCstr, [Param Type], t) -> Contextual (Alt, Type)
> elAlt ph _D ts (_K, _Tel, t) = do
>     (_D', bs) <- lookupDtConAt ph _K
>     unless (_D == _D') $ throwError "elAlt: wrong constructor"
>     (_Gam, ()) <- (unbinds . typeBinds) =<< checkInstBinds All (typeBinds bs) ts
>     (t', tau) <- inLocation (unlines ["in alternative " ++ pp _K,
>                          "    with " ++  pp _Tel,
>                          "    and " ++ pp _Gam, "    at phase " ++ pp ph]) $ do
>         matchTels (_Tel `atPhaseTel` ph) (_Gam `atPhaseTel` ph)
>         inScopeTys (_Tel `atPhaseTel` ph) $ elInfer ph t
>     inLocation ("when scope-checking type " ++ pp tau ++
>                 " of alternative " ++ pp _K) $ 
>         check All star tau
>     return ((_K, binds _Tel t'), tau)

> inferDAlt :: Phase -> TyCstr -> [Thing] -> Sht -> DAlt -> Contextual Type
> inferDAlt ph _D ts sht (_K, zs) = do
>     (_Tel, b) <- unbinds zs
>     (c, t) <- unbind b
>     snd <$> elDAlt ph _D ts sht (_K, _Tel, c, t)

> elDAlt :: Elaborated t => Phase -> TyCstr -> [Thing] -> Sht ->
>                          (DtCstr, [Param Type], Nom, t) -> Contextual (DAlt, Type)
> elDAlt ph _D ts sht (_K, _Tel, c, t) = do
>     (_D', bs) <- lookupDtConAt ph _K
>     unless (_D == _D') $ throwError "elDAlt: wrong constructor"
>     (_Gam, ()) <- (unbinds . typeBinds) =<< checkInstBinds All (typeBinds bs) ts
>     (t', tau) <- inLocation (unlines ["in alternative " ++ pp _K, "    with " ++  pp _Tel,
>                          "    and " ++ pp _Gam, "    at phase " ++ pp ph]) $ do
>         matchTels (_Tel `atPhaseTel` ph) (_Gam `atPhaseTel` ph)
>         inScopeTys (_Tel `atPhaseTel` ph) $
>             inScope' c (Prf, eq (Cstr (TyCstr _D) $$ ts) (Cstr (TyCstr _D) $$ ts)
>                             sht (Cstr (DtCstr _K) $$ ts $$$ _Tel)) $
>                 elInfer ph t
>     inLocation ("when scope-checking type " ++ pp tau ++
>                 " of alternative " ++ pp _K) $ 
>         check All star tau
>     return ((_K, binds _Tel (bind c t')), tau)


> atPhase :: (Alpha t, Alpha x) => Binds (Phase, x) t -> Phase -> Binds (Phase, x) t
> atPhase bs ph = mapBinds (\ (ph', x) -> (ph' <%> ph, x)) id bs

> atPhaseTel :: Functor f => f (n, (Phase, x)) -> Phase -> f (n, (Phase, x))
> atPhaseTel xs ph = fmap (\ (a, (ph', kap)) -> (a, (ph' <%> ph, kap))) xs

> check :: Phase -> Type -> Thing -> Contextual ()
> check ph tau t = void (elCheck ph tau t)

> checkTelco :: Phase -> Bwd (Param Type) -> Telco ->
>                   Contextual (Subs, Subs)
> checkTelco ph _Tel telco = snd <$> elTelco ph _Tel telco

> elTelco :: Elaborated t => Phase -> Bwd (Param Type) -> Bwd (Either t (t, t)) ->
>                   Contextual (Telco, (Subs, Subs))
> elTelco _ B0 B0 = return (B0, ([], []))
> elTelco ph (_Tel :< (a, (Dyn, kap))) (vs :< Right (s, t)) = do
>     (telco, (subs1, subs2)) <- elTelco ph _Tel vs
>     e   <- elCheck Dyn (substs subs1 kap) s
>     e'  <- elCheck Dyn (substs subs2 kap) t
>     return (telco :< Right (e, e'), (subs1 ++ [(a, e)], subs2 ++ [(a, e')]))
> elTelco ph (_Tel :< (a, (Prf, phi))) (vs :< Right (eta, gam)) = do
>     (telco, (subs1, subs2)) <- elTelco ph _Tel vs
>     eta' <- elCheck Prf (substs subs1 phi) eta
>     gam' <- elCheck Prf (substs subs2 phi) gam
>     return (telco :< Right (eta', gam'), (subs1 ++ [(a, eta')], subs2 ++ [(a, gam')]))
> elTelco ph (_Tel :< (a, (_, kap))) (vs :< Left gam) = do
>     (telco, (subs1, subs2)) <- elTelco ph _Tel vs
>     (gam', (tau1, tau2)) <- kindedEqPrf (substs subs1 kap) (substs subs2 kap) gam
>     return (telco :< Left gam', (subs1 ++ [(a, tau1)], subs2 ++ [(a, tau2)]))
> elTelco _ _Tel _ = throwError $ unlines ["elTelco: failed", "Tel: " ++ pp _Tel]



> checkInstBinds :: (Alpha b, Subst Type b) => Phase -> Binds (Phase, Type) b -> [Type] -> Contextual b
> checkInstBinds ph bs ts = snd <$> instBinds ph bs ts

> instBinds :: (Alpha b, Subst Type b, Elaborated t) =>
>                  Phase -> Binds (Phase, Type) b -> [t] -> Contextual ([Thing], b)
> instBinds _ (BEnd b)     []         = return ([], b)
> instBinds _ (BEnd _)     (_:_)      = throwError "instBinds: too many types"
> instBinds _ (BKind _ _)  []       = throwError "instBinds: too few types"
> instBinds ph (BKind (ph', k) b)  (t:ts)  = do
>     t' <- elCheck (ph' <%> ph) k t
>     (x, b') <- unbind b
>     (vs, r) <- instBinds ph' (subst x t' b') ts
>     return (t':vs, r)





> step :: Thing -> Contextual Thing
> step tau@(App (Lam ph _ b) ph' e)
>   | ph == ph' = do
>     (x, t) <- unbind b
>     return $ subst x e t
>   | otherwise = throwError $ "step: ill-phased application " ++ pp tau
> step (App (v `Cast` gam) ph rho) | isVal v = do
>     let gam0 = Sym (Nth 0 gam)
>         gam1 = gam `CongInst` Coh (Rfl rho) gam0
>     return $ (App v ph (rho `Cast` gam0)) `Cast` gam1
> step (App f ph e) = (\ f' -> App f' ph e) <$> step f
> step (BinOp (Cstr (Lit m)) o (Cstr (Lit n))) = return $ Cstr $ Lit $ binOpFun o m n
> step (BinOp m o n) | isVal m    = BinOp m o <$> step n
>                    | otherwise  = (\ m' -> BinOp m' o n) <$> step m
> step (Fun f as) = do
>     bs <- lookupFunDef f
>     checkInstBinds All (typeBinds bs) as
> step (Case e as)
>   | Just (_K, es) <- splitDtCon e = do
>     (_, ys) <- splitDtConParams _K es
>     case find ((_K ==) . fst) as of
>         Nothing -> throwError "step: missing case alternative"
>         Just (_, be) -> checkInstBinds All be ys
>   | otherwise = flip Case as <$> stepKPush e
> step (DCase e as)
>   | Just (_K, es) <- splitDtCon e = do
>     (_, ys) <- splitDtConParams _K es
>     case find ((_K ==) . fst) as of
>         Nothing -> throwError "step: missing dcase alternative"
>         Just (_, be) -> do
>             (c, v) <- unbind =<< checkInstBinds All be ys
>             return $ subst c (Rfl e) v
>   | otherwise = flip DCase as <$> stepKPush e
> step ((v `Cast` gam) `Cast` gam') | isVal v = return $ v `Cast` (gam `Trans` gam')
> step (rho `Cast` gam) = (`Cast` gam) <$> step rho
> step tau = throwError $ "does not step: " ++ pp tau ++ "\n" ++ show tau


> stepKPush :: Thing -> Contextual Thing
> stepKPush (t `Cast` gam) | Just (_K, as) <- splitDtCon t = do
>     -- whine $ "kpush " ++ pp t ++ " by " ++ pp gam
>     (_Gam, _Tel) <- dtConTels . snd =<< lookupDtCon _K
>     (_, ys) <- splitDtConParams _K as
>     let  _Gam' = fmap toPlain' _Gam
>          _Tel' = fmap toPlain' _Tel
>          telco   = bwd $ map (Left . flip Nth gam) [0..lengthBwd _Gam-1]
>          telco'  = tcext _Gam' telco _Tel' (bwd ys)
>     (_, subs2) <- checkTelco All (_Gam' <.> _Tel') telco'
>     -- whine $ "kpush2 " ++ pp subs2
>     return $ Cstr (DtCstr _K) $$ map snd subs2
> stepKPush e = step e



> whnf :: Thing -> Contextual Thing
> whnf t | isCoeVal t  = return t
>        | otherwise   = whnf =<< step t


> nf :: Thing -> Contextual Thing
> nf t = case headSpinePhase t of
>     (Cstr c,    as)  -> (Cstr c $$$$) <$> traverse nfDyn as
>     (t `Cast` gam, []) -> (`Cast` gam) <$> nf t
>     (Lam _ _ _, [])  -> return t
>     _                -> nf =<< whnf t
>   where
>     nfDyn (ph, t) | ph <<= Dyn = (,) ph <$> nf t
>                   | otherwise  = return (ph, t)



> congApp' :: Ev -> Ev -> Contextual Ev
> congApp' gam eta = do
>     (Bind ph1 kap1 tau1, Bind ph2 kap2 tau2, _, _) <- inferEqPrf gam
>     unless (ph1 == ph2 && kap1 == kap2 && tau1 `aeq` tau2) $ throwError
>            "congApp': bad"
>     return $ congApp ph1 kap1 tau1 gam eta


> checkTel :: [Param Type] -> Contextual a -> Contextual a
> checkTel [] m = m
> checkTel ((x, (ph, tau)) : ps) m = do
>     inLocation ("when checking type of parameter " ++ pp x) $
>         check All star tau
>     inScope' x (ph, tau) $ checkTel ps m


> checkProg :: [ProgDecl] -> Contextual ()
> checkProg ds = putSig initialSig >> mapM_ checkAddProgDecl ds
>
> checkProgDecl :: ProgDecl -> Contextual [SigEnt]
> checkProgDecl (LetDecl f ph b) = do
>     (_Tel, (tau, t)) <- unbinds b
>     inLocation ("when checking type of " ++ pp f) $
>         checkTel (typeParams _Tel) $ check All star tau
>     modifySig (:< SigFnTy f ph (binds _Tel tau))
>     inLocation ("when checking declaration of " ++ pp f) $
>         inScopeTys (typeParams _Tel) $ check ph tau t
>     return [SigFnDef f (binds _Tel t)]
> checkProgDecl (DataDecl _D b) = do
>     (_Tel, _Ks) <- unbinds b
>     (SigTyCon _D (binds _Tel ()) :) <$> traverse (checkDtCon _Tel) _Ks
>   where
>     checkDtCon _Tel (_K, bs) = do
>         (_Gam, ()) <- unbinds bs
>         return $ SigDtCon _K Pi _D (binds _Tel (binds _Gam ()))

> checkAddProgDecl :: ProgDecl -> Contextual ()
> checkAddProgDecl d = do
>     es <- checkProgDecl d
>     modifySig (<><| es)