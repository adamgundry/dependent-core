> {-# LANGUAGE TemplateHaskell, MultiParamTypeClasses,
>              FlexibleInstances, FlexibleContexts,
>              UndecidableInstances, TypeFamilies #-}

> module Inch.Elaborator where

> import Control.Applicative
> import Control.Monad.Error
> import Control.Monad.Reader
> import Data.Traversable

> import Language.LBNF.Runtime

> import Common.BwdFwd
> import Common.Context
> import Common.Names
> import Common.PrettyPrint

> import Inch.Syntax hiding (B)
> import Inch.Type
> import Inch.Context
> import Inch.Unify
> import Inch.Check


> arrowType :: Type -> Contextual (Type, Type, Ev)

> arrowType (Bind Dyn tau (B _ ups)) = return (tau, ups, Rfl (tau --> ups))

> arrowType tau = do
>     alpha  <- freshLocalMeta All "alpha" star
>     beta   <- freshLocalMeta All "beta" star
>     zeta   <- wantEq star star tau (alpha --> beta)
>     return (alpha, beta, zeta)


> wantEq :: Kind -> Kind -> Type -> Type -> Contextual Ev
> wantEq k1 k2 tau upsilon
>     | tau == upsilon  = return (Rfl tau)
>     | otherwise       = freshLocalMeta Prf "zeta" (eq k1 k2 tau upsilon)


> generaliseOver :: Contextual (Tm, Scheme) -> Contextual (Tm, Scheme)
> generaliseOver m = do
>     modifyL (:< Mark)
>     (t, tau) <- m
>     -- ctrace $ unlines ["generalising", pp t, pp tau]
>     (_Del, t', tau') <- help t tau =<< getL
>     putL _Del
>     -- ctrace $ unlines ["generalised", pp t', pp tau']
>     return (t', tau')
>   where
>     help :: Tm -> Scheme -> Metacontext ->
>                 Contextual (Metacontext, Tm, Scheme)
>     help t  tau  (_Del :< Mark)            = return (_Del, t, tau)

>     help t  (Sch tau)  (_Del :< E alpha (ph, bk)) = do
>         (xks, (k, d)) <- unbinds bk
>         let xs = map fst xks
>         case d of
>             DEFN v -> help (msubst alpha xs v t) (msubst alpha xs v (Sch tau)) _Del
>             HOLE -> do
>                 s <- (idSubs . suits ph) <$> askParams
>                 t'    <- maybe (throwError "erk") (return . Lam ph k) $
>                              metaBind alpha s t
>                 tau'  <- maybe (throwError "erk") (return . Sch . BKind (ph, Right k)) $
>                              metaBind alpha s tau
>                 help t' tau' _Del

>     help t  tau _Del = error $ unlines ["disaster when generalising", pp t, pp tau, pp _Del]



> {-
> liftProbs :: Name Type -> Kind -> Contextual ()
> liftProbs a k = modifyProbs (map
>     (\ (zeta, (p, s)) -> (zeta, if a <? p then (allTyProb a k p, s) else (p, s))))
> -}

> specialise :: Tm -> Scheme -> Contextual (Tm, Scheme)
> specialise t (Sch (BKind (ph, Right k) b)) = do
>     (alpha, s) <- metaUnbind k b
>     specialise (App t ph alpha) (Sch s)
> specialise t s = return (t, s)


> elabInfer :: Phase -> RTm -> Contextual (Tm, Scheme)
> elabInfer psi (RVar (VarTok x)) = do
>     r <- lookupVarFunAt psi x
>     case r of
>       Left (x, sch) -> return (Var x, sch)
>       Right (fn, bs) -> error "woop"
> elabInfer psi (f `RApp` s) = do
>     (f', sch) <- uncurry specialise =<< elabInfer psi f
>     case sch of
>         Sch (BKind (ph, Left sch') b) -> do
>              s' <- elabCheck (ph <%> psi) sch' s
>              (x, sch'') <- unbind b
>              return (App f' ph s', Sch (subst x s' sch''))
>         Sch (BEnd tau) -> do
>             (tau0, tau1, gam) <- arrowType tau
>             s' <- elabCheck (Dyn <%> psi) (schTy tau0) s
>             return ((f' |> gam) `appDyn` s', schTy tau1)
> elabInfer Dyn (RLam (VarTok x) t) = do
>     alpha      <- freshLocalMeta All "alpha" star
>     let x' = s2n x
>     (t', sch)  <- inScope' x' (Dyn, alpha) $ elabInfer Dyn t
>     return (Lam Dyn alpha (bind x' t'), schEx x' Dyn (schTy alpha) sch)
> elabInfer Dyn (RLet (VarTok x) s t) = do
>     (s', tau) <- generaliseOver $ elabInfer Dyn s
>     let x' = s2n x
>     (t', upsilon) <- inScope x' (Dyn, tau) $ elabInfer Dyn t
>     return (Let Dyn (schemeToType tau) s' (bind x' t'), upsilon)
> elabInfer All (RArr t u) = elabInfer All (RBind Dyn (VarTok "_x") t u)
> elabInfer All (RBind ph (VarTok x) t u) = do
>     t' <- elabCheck All (schTy star) t
>     let x' = s2n x
>     u' <- inScope' x' (ph, t') $ elabCheck All (schTy star) u
>     return (Bind ph t' (bind x' u'), schTy star)
> elabInfer psi (RCstr h) = do
>     h' <- ccstr h
>     (,) (Cstr h') <$> cstrSchemeAt psi h'
> elabInfer psi (RBinOp m o n) = do
>     m' <- elabCheck psi (schTy intgr) m
>     n' <- elabCheck psi (schTy intgr) n
>     return (BinOp m' o n', schTy intgr)
> elabInfer psi (t `RAsc` s) = do
>     s' <- elabScheme s
>     t' <- elabCheck psi s' t
>     return (t', s')
> elabInfer psi t = throwError $ "elabInfer: can't cope with " ++ pp t ++ " at phase " ++ pp psi


> elabCheck :: Phase -> Scheme -> RTm -> Contextual Tm
> elabCheck Dyn (Sch (BKind (ph, Right k) b)) t = do
>     (a, sch) <- unbind b
>     t' <- inScope' a (ph, k) $ elabCheck Dyn (Sch sch) t
>     solveConstraintsIn $ return $ Lam ph k (bind a t')
> elabCheck Dyn (Sch (BKind (ph, Left s) b)) (RLam (VarTok x) t) = do
>     (a, sch) <- unbind b
>     let x' = s2n x
>     t' <- inScope x' (ph, s) $ elabCheck Dyn (Sch (subst a (Var x') sch)) t
>     return $ Lam ph (schemeToType s) (bind x' t')
> elabCheck Dyn sch (RLam (VarTok x) t) = do
>     let x' = s2n x
>     (tau0, tau1, gam) <- arrowType (schemeToType sch)
>     t' <- inScope' x' (Dyn, tau0) $ elabCheck Dyn (schTy tau1) t
>     return (Lam Dyn tau0 (bind x' t') |> sym gam)
> elabCheck psi sch t = do
>     (t', upsilon) <- elabInfer psi t
>     subsume psi t' upsilon sch


> elabScheme :: RScheme -> Contextual Scheme
> elabScheme (RSchTy u) = schTy <$> elabCheck All (schTy star) u
> elabScheme (RSchEx ph (VarTok x) c s) = do
>     c' <- elabScheme c
>     let x' = s2n x
>     s' <- inScope x' (ph, c') $ elabScheme s
>     return $ schEx x' ph c' s'
> elabScheme (RSchIm ph (VarTok a) k s) = do
>     k' <- elabCheck All (schTy star) k
>     let a' = s2n a
>     s' <- inScope' a' (ph, k') $ elabScheme s
>     return $ schIm a' ph k' s'


> subsume :: Phase -> Tm -> Scheme -> Scheme -> Contextual Tm
> subsume psi t (Sch (BKind (ph, Right k) b)) sch' = do
>     (alpha, sch) <- metaUnbind k b
>     subsume psi (App t ph alpha) (Sch sch) sch'
> subsume psi t sch sch' = do
>     zeta <- wantEq star star (schemeToType sch) (schemeToType sch')
>     return $ t |> zeta


> {-
> instance Elaborated RTm where
>     elInfer = const elabInfer
>     elCheck = const elabCheck
> -}


> safeInfer :: Phase -> RTm -> Contextual (Tm, Scheme)
> safeInfer psi t = do
>     whine $ unlines ["safeInfer: elaborating", pp t]
>     (t', tau) <- solveConstraintsIn $ elabInfer psi t
>     ctrace $ unlines ["safeInfer: elaborated to", pp t', "of scheme", pp tau]
>     check Dyn (schemeToType tau) t'
>     whine $ "infer success!"
>     return (t', tau)

> safeCheck :: Phase -> RScheme -> RTm -> Contextual Tm
> safeCheck psi sch t = do
>     whine $ unlines ["safeCheck: elaborating ", pp t, "at scheme", pp sch]
>     (sch', t') <- solveConstraintsIn $ do
>                     sch' <- elabScheme sch
>                     t' <- elabCheck psi sch' t
>                     return (sch', t')
>     ctrace $ unlines ["safeCheck: elaborated to", pp t']
>     check Dyn (schemeToType sch') t'
>     whine $ "check success!"
>     return t'


> solveConstraintsIn :: MSubst a => Contextual a -> Contextual a
> solveConstraintsIn m = do  x <- m
>                            _ <- many goLeft
>                            -- ctrace "about to solve"
>                            theta <- solveConstraints
>                            -- ctrace $ "solved with: " ++ pp theta
>                            return $ msubsts theta x





> ccstr :: CCstr -> Contextual Cstr
> ccstr CStar              = return Star
> ccstr CEq                = return Eq
> ccstr (CComp c)          = return $ Comp c
> ccstr (CLit k)           = return $ Lit k
> ccstr (CCon (ConTok x))  = either TyCstr DtCstr <$> lookupCon x

> instance Elaborated CTm where
>     elInfer = renamer
>     elCheck = reCheck




> mkCongPlus :: Contextual (Ev, Type) -> Contextual (Ev, Type) -> Contextual (Ev, Type)
> mkCongPlus m n = do
>     (gam, tau) <- m
>     (eta, ups) <- n
>     (_, _, tau1, tau2) <- splitEq tau
>     (_, _, ups1, ups2) <- splitEq ups
>     return (congOp Plus gam eta, eq intgr intgr (tau1 + ups1) (tau2 + ups2))



> renameProg :: CProg -> Contextual [ProgDecl]
> renameProg (CProg ds) = traverse (\ d -> inLocation ("when renaming " ++ printTree d) $ renameDecl d) ds
>   where
>     renameDecl :: CProgDecl -> Contextual ProgDecl
>     renameDecl (CLet _ Rec _ _ NoAnnot _) = throwError "Recursive let requires a type annotation"
>     renameDecl (CLet Prf Rec _ _ _ _) = throwError "No recursive let at phase prf"
>     renameDecl (CLet ph Rec (VarTok x) (CTel _Tel) (Annot tau) t) = do
>         let x' = MkFun x
>         _Tel' <- renameTel _Tel B0
>         let _Tel'' = typeParams (fwd _Tel')
>         tau' <- inScopeTys _Tel'' $ elCheck All star tau
>         modifySig (:< SigFnTy x' ph (binds _Tel' tau'))
>         t' <- inScopeTys _Tel'' $ elCheck ph tau' t
>         modifySig (:< SigFnDef x' (binds _Tel' t'))
>         return $ LetDecl x' ph (binds _Tel' (tau', t'))
>     renameDecl (CLet ph NonRec (VarTok x) (CTel _Tel) (Annot tau) t) = do
>         let x' = MkFun x
>         _Tel' <- renameTel _Tel B0
>         let _Tel'' = typeParams (fwd _Tel')
>         tau' <- inScopeTys _Tel'' $ elCheck All star tau
>         t' <- inScopeTys _Tel'' $ elCheck ph tau' t
>         modifySig (:< SigFnTy x' ph (binds _Tel' tau'))
>         modifySig (:< SigFnDef x' (binds _Tel' t'))
>         return $ LetDecl x' ph (binds _Tel' (tau', t'))
>     renameDecl (CLet ph NonRec (VarTok x) (CTel _Tel) NoAnnot t) = do
>         let x' = MkFun x
>         _Tel' <- renameTel _Tel B0
>         let _Tel'' = typeParams (fwd _Tel')
>         (t', tau) <- inScopeTys _Tel'' $ renamer ph t
>         modifySig (:< SigFnTy x' ph (binds _Tel' tau))
>         modifySig (:< SigFnDef x' (binds _Tel' t'))
>         return $ LetDecl x' ph (binds _Tel' (tau, t'))
>     renameDecl (CData (ConTok _D) (CTel _Tel) cs)  = do
>         _Tel' <- renameTel _Tel B0
>         let _Tel'' = typeParams (fwd _Tel')
>         modifySig (:< SigTyCon (MkTyCstr _D) (binds _Tel' ()))
>         (DataDecl (MkTyCstr _D) . binds _Tel') <$> (inScopeTys _Tel'' $ traverse (renameDataCon (MkTyCstr _D) _Tel') cs)
>
>     renameDataCon :: TyCstr -> Params (Either Scheme Type) -> CDataCon -> Contextual DataCon
>     renameDataCon _D _Tel' (CDataCon (ConTok _K) (CTel _Gam)) = do
>         _Gam' <- renameTel _Gam B0
>         modifySig (:< SigDtCon (MkDtCstr _K) Pi _D (binds _Tel' (binds _Gam' ())))
>         return $ (MkDtCstr _K, binds _Gam' ())


> reCheck :: Phase -> Type -> CTm -> Contextual Tm
> reCheck ph tau CMeta =  freshLocalMeta ph "alpha" tau
> reCheck ph tau t = do
>     (t', ups) <- renamer ph t
>     unless (tau == ups) $ throwError $ "reCheck: " ++ pp t ++
>         " has type " ++ pp ups ++ " not " ++ pp tau
>     return t'


> renamer :: Phase -> CTm -> Contextual (Tm, Type)
> renamer _ CMeta = throwError "Meta in unchecked context"
> renamer ph (CVar (VarTok x)) = lookupVarFunAt ph x >>= \ y -> case y of
>                                 Left (x, tau) -> return (Var x, schemeToType tau)
>                                 Right (f, BEnd tau) -> return (Fun f [], tau)
>                                 _ -> throwError $ "underapplied: " ++ x
> renamer ph (CApp f s) = case headSpineCTm (CApp f s) of
>     (h@(CVar (VarTok x)), as) -> do
>         r <- lookupVarFunAt ph x
>         case r of
>             Left _ -> do
>                 (h', tau) <- renamer ph h
>                 downSpine ph h' tau as
>             Right (fn, bs) -> do
>                 let (xs, ys) = splitAt (numBinds bs) as
>                 (xs', tau) <- inLocation ("fn = " ++ pp fn ++ "\n    bs = " ++ pp bs ++ "\n     xs = " ++ pp xs) $ 
>                                             instBinds ph (typeBinds bs) xs
>                 downSpine ph (Fun fn xs') tau ys
>     (h, as) -> do
>         (h', tau) <- renamer ph h
>         downSpine ph h' tau as
> renamer ph (CCstr c)  = do
>     c' <- ccstr c
>     (,) (Cstr c') <$> cstrTypeAt ph c'
> renamer All (CArr tau ups) = do
>     tau' <- elCheck All star tau
>     ups' <- elCheck All star ups
>     return (tau' --> ups', star)
> renamer All (CBind ph2 (VarTok x) tau t)  = mkBind ph2 tau (s2n x) t
> renamer Dyn (CDynLam (VarTok x) tau t)    = mkLam Dyn tau (s2n x) t 
> renamer Dyn (CLam (VarTok x) ph2 tau t)   = mkLam ph2 tau (s2n x) t
> renamer ph (CCase t as) = mkCase ph t =<< traverse f as
>   where
>     f (CAlt (ConTok _K) (CTel _Tel) t) = do
>         _Tel' <- (typeParams . fwd) <$> renameTel _Tel B0
>         return (MkDtCstr _K, _Tel', t)
> renamer ph (CDCase t as) = mkDCase ph t =<< traverse f as
>   where
>     f (CDAlt (ConTok _K) (CTel _Tel) (VarTok c) t) = do
>         _Tel' <- (typeParams . fwd) <$> renameTel _Tel B0
>         return (MkDtCstr _K, _Tel', s2n c, t)
> renamer ph (CEquals tau1 tau2) = do
>     (tau1', kap1) <- renamer ph tau1
>     (tau2', kap2) <- renamer ph tau2
>     return (eq kap1 kap2 tau1' tau2', star)
> renamer ph (CBinOp m o n)       = mkBinOp ph o m n
> renamer All (CCompare m c n)    = do
>     m' <- elCheck All intgr m
>     n' <- elCheck All intgr n
>     return (Cstr (Comp c) `appDyn` m' `appDyn` n', star)
> renamer ph (CCast e gam)        = mkCast ph e gam
> renamer Prf (CRefl tau)          = mkRefl tau
> renamer Prf (CTrans eta gam)     = mkTrans eta gam
> renamer Prf (CSym gam)           = mkSym gam
> renamer Prf (CCongApp eta gam)   = mkCongApp eta gam
> renamer Prf (CCongPlus eta gam)  = mkCongPlus (renamer Prf eta) (renamer Prf gam)
> renamer Prf (CRing tau ups)      = mkRing tau ups
> renamer Prf (CStep tau)          = mkStep tau
> renamer Prf (CSteps k tau)       = mkSteps k tau
> renamer Prf (CResp gams (CTel _Tel) t) = do
>     _Tel' <- renameTel _Tel B0
>     mkResp (typeParams $ fwd _Tel') t (bwd (map Left gams))
> renamer ph t = throwError $ pp t ++ " invalid at phase " ++ pp ph

> renameAlt :: Phase -> TyCstr -> [Thing] -> CAlt -> Contextual (Alt, Type)
> renameAlt ph _D as (CAlt (ConTok _K) (CTel _Tel) t) = do
>     _Tel' <- renameTel _Tel B0
>     elAlt ph _D as (MkDtCstr _K, typeParams (fwd _Tel'), t)

> renameDAlt :: Phase -> TyCstr -> [Thing] -> Sht -> CDAlt -> Contextual (DAlt, Type)
> renameDAlt ph _D as e (CDAlt (ConTok _K) (CTel _Tel) (VarTok c) t) = do
>     let c' = s2n c
>         _K' = MkDtCstr _K
>     _Tel' <- renameTel _Tel B0
>     elDAlt ph _D as e (_K', typeParams (fwd _Tel'), c', t)

> renameTel :: [CBnd] -> Params (Either Scheme Type) -> Contextual (Params (Either Scheme Type))
> renameTel [] _Tel  = return _Tel
> renameTel (CBnd (VarTok x) ph tau : bs) _Tel = do
>     let x'  = s2n x
>     tau' <- elCheck All star tau
>     inScope' x' (ph, tau') $ renameTel bs (_Tel :< (x', (ph, Left (typeToScheme tau'))))



> headSpineCTm :: CTm -> (CTm, [CTm])
> headSpineCTm (f `CApp` a) = (h, s ++ [a])
>     where (h, s) = headSpineCTm f
> headSpineCTm t = (t, [])

> downSpine :: Phase -> Thing -> Type -> [CTm] -> Contextual (Thing, Type)
> downSpine ph f (Bind ph' kap b) (a:as) = do
>     (x, bs) <- unbind b
>     a' <- elCheck (ph' <%> ph) kap a
>     downSpine ph (App f ph' a') (subst x a' bs) as
> downSpine _ f tau [] = return (f, tau)
> downSpine _ f tau as = throwError $ "overapplied " ++ pp f ++ " of type " ++ pp tau ++ " to arguments " ++ pp as




> spot :: Thing
> spot = Var (s2n "#")

> erase :: Tm -> Contextual Tm
> erase (Var a) = return $ Var a
> erase (Meta alpha s) = Meta alpha <$> traverse erase s
> erase (App rho ph rho')
>     | ph <<= Dyn  = App <$> erase rho <*> pure ph <*> erase rho'
>     | otherwise   = erase rho
> erase (Cstr c) = return $ Cstr c
> erase (Lam ph _ b)
>     | ph <<= Dyn = Lam ph spot <$> eraseBind b
>     | otherwise = (erase . snd) =<< unbind b
> erase (Let ph _ e b)
>     | ph <<= Dyn = Let ph spot <$> erase e <*> eraseBind b
>     | otherwise  = (erase . snd) =<< unbind b
> erase (Fun f as) = do
>     (_Tel, _) <- (unbinds . snd) =<< lookupFun f 
>     Fun f <$> traverse erase (map fst $ filter q $ zip as _Tel)
>   where
>     q (_, (_, (ph, _))) = ph <<= Dyn
> erase (Case e as) = error "erase case"
> erase (DCase e as) = error "erase dcase"
> erase (BinOp m o n) = BinOp <$> erase m <*> pure o <*> erase n
> erase (Cast e _)  = erase e
> erase e = throwError $ "erase: can't cope with " ++ pp e

> eraseBind :: Bind Nom Tm -> Contextual (Bind Nom Tm)
> eraseBind b = do
>     (x, t) <- unbind b
>     bind x <$> erase t
