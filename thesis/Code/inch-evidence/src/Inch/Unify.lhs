> {-# LANGUAGE GADTs #-}

> module Inch.Unify where

> import Prelude hiding (elem)

> import Control.Applicative
> import Control.Monad.Error
> import Control.Monad.Reader

> import Data.Foldable (elem)

> import Common.BwdFwd hiding ((<><))
> import Common.Context
> import Common.Names
> import Common.PrettyPrint

> import Inch.Syntax hiding (B)
> import Inch.Type
> import Inch.Context
> import Inch.Check


> type Equation = (Kind, Kind, Type, Type)

> eqnToType :: Equation -> Type
> eqnToType (k1, k2, tau, ups) = eq k1 k2 tau ups

> solved :: Name Ev -> Equation -> Ev -> Contextual ()
> solved zeta q gam = do
>     let phi = eqnToType q
>     check Prf phi gam
>     _Gam <- suits Prf <$> askParams
>     storeProb zeta (binds _Gam (phi, DEFN gam)) Solved
>     pushSubs [(zeta, (map fst _Gam, gam))]

> block :: Name Ev -> Equation -> Contextual ()
> block zeta q = do
>     let phi = eqnToType q
>     _Gam <- askParams
>     storeProb zeta (binds _Gam (phi, HOLE)) Blocked


> define :: [Param Type] -> Name Type -> Kind -> Type -> Contextual ()
> define xks alpha k v = do
>     inScopeTys xks $ check All k v
>     pushL $ E alpha (All, binds xks (k, DEFN v))
>     pushSubs [(alpha, (map fst xks, v))]

> hole    ::  [Param Type] -> Type ->
>                 (Type -> Contextual a) -> Contextual a

> hole _Gam _T f = do  inScopeTys _Gam $ check All star _T `catchError`
>                          (error . (++ "\nwhen creating hole of type " ++
>                                        pp _T))
>                      x <- fresh (s2n "bar")
>                      pushL $ E x (All, binds _Gam (_T, HOLE))
>                      a <- f (Meta x (map (Var . fst) _Gam))
>                      -- goLeft
>                      return a

> subgoal :: Type -> (Ev -> Contextual a) -> Contextual a
> subgoal phi f = do
>     gam <- freshLocalMeta Prf "zeta" phi
>     x <- f gam
>     goLeft
>     return x


TODO: need to get flex-flex unification working and fix flex-rigid

> unify :: Name Ev -> Equation -> Contextual ()
> unify zeta (k1, k2, m, n) | k1 == intgr && k2 == intgr = unifyInt zeta m n

> unify zeta q@(_, _, Bind Dyn tau b, Bind Dyn tau' b') = do
>     (_, ups) <- unbind b
>     (_, ups') <- unbind b'
>     subgoal (eq star star tau tau') $ \ gam1 ->
>         subgoal (eq star star ups ups') $ \ gam2 ->
>             solved zeta q (congBindDyn gam1 gam2)

> unify zeta q@(k1, k2, App f1 _ s1, App f2 _ s2) = do
>     k1'    <- infer All s1
>     k2'    <- infer All s2
>     subgoal (eq (k1' --> k1) (k2' --> k2) f1 f2) $ \ gam1 ->
>         subgoal (eq k1' k2' s1 s2) $ \ gam2 ->
>             solved zeta q =<< congApp' gam1 gam2

> unify zeta q@(_, _, Meta _ _, Meta _ _) = flexFlex zeta q
> unify zeta (k1, k2, Meta alpha s, tau) = flexTerm zeta k1 alpha s [] tau -- TODO: wrong
> unify zeta q@(k1, k2, tau, Meta alpha s) = 
>     subgoal (eq k2 k1 (Meta alpha s) tau) $ \ gam ->
>         solved zeta q (Sym gam)

> unify _ (_, _, tau, ups) = throwError $ "unify " ++ pp tau ++
>                                              " with " ++ pp ups


> flexTerm :: Name Ev -> Kind -> Name Type -> [Type] -> Suffix -> Type ->
>              Contextual ()
> flexTerm zeta k alpha s _Xi tau = popL >>= \ e -> case e of
>     Mark             -> pushR (Right e) >> flexTerm zeta k alpha s _Xi tau
>     E beta (ph, bk)  -> do
>         (xks, (_, d)) <- unbinds bk
>         case d of
>             HOLE 
>               | alpha == beta && beta <? (k, tau, _Xi) ->
>                   throwError $ "flexTerm: occur check failure when unifying " ++ pp alpha ++ " with " ++ pp tau
>               | alpha == beta     -> modifyL (<>< _Xi) >>
>                                       tryInvert zeta k alpha xks s tau
>                                       <|| error "oo"
>               | beta <? (k, tau, _Xi)  -> flexTerm zeta k alpha s ((beta, (ph, bk)) : _Xi) tau
>             _                     -> pushR (Right e) >> flexTerm zeta k alpha s _Xi tau



> tryInvert ::  Name Ev -> Kind -> Name Type -> [Param Type] -> [Type] -> Type ->
>                   Contextual Bool
> tryInvert zeta k alpha xks s tau  =
>     invert alpha s tau >>= \ m -> case m of
>         Nothing      ->  return False
>         Just (r, v)  ->  do  solved zeta (k, k, tau, tau) (Rfl tau)
>                              define xks alpha k (substs (renToSubs (zip r xks)) v)
>                              return True

> renToSubs :: [(Name Type, Param Type)] -> [(Name Type, Type)]
> renToSubs = map (\ (a, (b, _)) -> (a, Var b))

> invert ::  Name Type -> [Type] -> Type -> 
>                 Contextual (Maybe ([Name Type], Type))
> invert alpha s tau = do
>     let o = occurrence alpha tau
>     when (isStrongRigid o) $ throwError "occurrence"
>     case toVars s of
>         Just r | o == Nothing && linearOn tau r ->
>             return $ Just (r, tau)
>         _ -> return Nothing


> toVars :: [Type] -> Maybe [Name Type]
> toVars = mapM toVar
>   where
>     toVar (Var a)  = return a
>     toVar _          = Nothing

> linearOn :: Type -> [Name Type] -> Bool
> linearOn _  []      = True
> linearOn tau  (a:as)  = not (a <? tau && a `elem` as) && linearOn tau as





> flexFlex ::  Name Ev -> Equation -> Contextual ()
> flexFlex n q@(_, _, s@(Meta alpha ds), t@(Meta beta es)) = do
>   _Gam <- askParams
>   popL >>= \ e -> case e of
>     E gamma (ph, b) -> do
>       (_Phi, (k, d)) <- unbinds b
>       case d of
>         HOLE
>           | gamma == alpha && gamma == beta  ->  block n q >>
>                                                  flexFlexSame alpha _Phi k ds es
>           | gamma == alpha                   ->  tryInvert n k alpha _Phi ds t <||
>                                                    flexTerm n k alpha ds [(gamma, (ph, b))] t
>           | gamma == beta                    ->  tryInvert n k beta _Phi es s <||
>                                                    flexTerm n k beta es [(gamma, (ph, b))] s
>           | gamma `elem` fmvs (_Gam, q)      ->  pushL e >>
>                                                  block n q
>         _                                    ->  pushR (Right e) >> flexFlex n q
>     _                                        ->  pushR (Right e) >> flexFlex n q

%if False

> flexFlex _ q = error $ "flexFlex: " ++ show q

%endif


> flexFlexSame ::  Name Type -> [Param Type] -> Kind -> [Type] -> [Type] ->
>                      Contextual ()
> flexFlexSame alpha _Phi k ds es = case (toVars ds, toVars es) of
>     (Just xs, Just ys) -> intersect [] _Phi xs ys >>= \ m ->
>         case m of
>             Just _Psi  ->  hole _Psi k $ \ beta ->
>                            define _Phi alpha k beta
>             Nothing       ->  pushL (E alpha (All, binds _Phi (k, HOLE)))
>     _                     ->  pushL (E alpha (All, binds _Phi (k, HOLE)))



> intersect ::  Fresh m =>  [Param Type] -> 
>                               [Param Type] -> [Name Type] -> [Name Type] ->
>                               m (Maybe [Param Type])
> intersect _Psi [] [] [] = return $ Just _Psi
> intersect _Psi ((z, k):aks) (x:xs) (y:ys) = do
>     let _Psi' = _Psi ++ if x == y then [(z, k)] else []
>     intersect _Psi' aks xs ys

%if False

> intersect _ _ _ _     = error "intersect: ill-typed!"

%endif



> unifyInt :: Name Ev -> Type -> Type -> Contextual ()
> unifyInt zeta m n = block zeta (intgr, intgr, m, n)



> solve :: Name Ev -> Problem -> Contextual ()
> solve zeta (BEnd (_, DEFN _)) = error $ "solve: " ++ show zeta ++ " already defined"
> solve zeta p@(BEnd (tau, HOLE)) = do
>     m <- optional (splitEq tau)
>     case m of
>         Just q@(_, _, tau0, tau1)
>             | tau0 == tau1  -> solved zeta q (Rfl tau0)
>             | otherwise     -> unify zeta q
>         Nothing             -> storeProb zeta p Blocked
> solve zeta (BKind (ph, k) u) = do
>     (a, p) <- unbind u
>     inScope' a (ph, k) $ solve zeta p

> solveConstraints :: Contextual MSubs
> solveConstraints = local (const B0) $ ambulando []

> ambulando :: MSubs -> Contextual MSubs
> ambulando theta = -- ctrace ("ambulando " ++ pp theta) >>
>                   optional popR >>= \ x -> case x of
>                      -- if right context is empty, we are done
>  Nothing             -> return theta
>                      -- compose suspended substitutions   
>  Just (Left theta')  -> ambulando (compMSubs theta theta')
>                      -- work on active problems
>  Just (Right (E zeta (Prf, p))) -> do
>      let p' = msubsts theta p
>      s  <- getProbState zeta
>      if s == Just Active || p /= p' && isHole p
>          then do  pushSubs theta
>                   setProbState zeta Active
>                   -- whine $ "solve " ++ unlines [pp theta, show theta, pp p, show p, pp p', show p']
>                   solve zeta p'
>                   ambulando []
>          else do  pushL (E zeta (Prf, p'))
>                   ambulando theta
>                      -- process entries
>  Just (Right e)      -> pushL (msubsts theta e) >> ambulando theta

> isHole :: Binds p (a, Decl b) -> Bool
> isHole (BEnd (_, HOLE))    = True
> isHole (BEnd (_, DEFN _))  = False
> isHole (BKind _ (B _ b))   = isHole b