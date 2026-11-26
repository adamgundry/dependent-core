> module Inch.Test where

> import Control.Monad
> import Control.Monad.Error

> import Language.LBNF.Runtime

> import Common.Names
> import Common.PrettyPrint
> import Common.Context

> import Inch.Type
> import Inch.Context
> import Inch.Elaborator
> import Inch.Evidence
> import Inch.Check
> import Inch.Syntax

> var :: String -> RTm
> var = RVar . VarTok

> lam :: String -> RTm -> RTm
> lam x t = RLam (VarTok x) t

> letIn :: String -> RTm -> RTm -> RTm
> letIn x w t = RLet (VarTok x) w t


> boolElimTy = forallTy "P" (boolTy --> star) $
>              (tvar "P" `appDyn` dtCstr "False") -->
>              (tvar "P" `appDyn` dtCstr "True") -->
>              _Pi "x" boolTy (tvar "P" `appDyn` tvar "x")

> boolElim = _Lam "P" All (boolTy --> star) $
>            _Lam "ff" Dyn (tvar "P" `appDyn` falseC) $
>            _Lam "tt" Dyn (tvar "P" `appDyn` trueC) $
>            _Lam "x" Pi boolTy $
>            DCase (tvar "x") [
>                (MkDtCstr "True", BEnd $ bind (s2n "c") $
>                    tvar "tt" `Cast` CongApp (Rfl $ tvar "P") (Sym $ tvar "c")),
>                (MkDtCstr "False", BEnd $ bind (s2n "c") $
>                    tvar "ff" `Cast` CongApp (Rfl $ tvar "P") (Sym $ tvar "c"))]

> boolElimTy2 = forallTy "p" star $ _Pi "x" boolTy $ 
>              (eq boolTy boolTy (tvar "x") falseC =>> tvar "p") -->
>              (eq boolTy boolTy (tvar "x") trueC =>> tvar "p") -->
>              tvar "p"

> boolElim2 = _Lam "p" All star $
>             _Lam "x" Pi boolTy $
>             _Lam "ff" Dyn (eq boolTy boolTy (tvar "x") falseC =>> tvar "p") $
>             _Lam "tt" Dyn (eq boolTy boolTy (tvar "x") trueC =>> tvar "p") $
>             DCase (tvar "x") [
>                (MkDtCstr "True", BEnd $ bind (s2n "c") $
>                    tvar "tt" `appPrf` tvar "c"),
>                (MkDtCstr "False", BEnd $ bind (s2n "c") $
>                    tvar "ff" `appPrf` tvar "c")]

> notFn = _Lam "x" Dyn boolTy $
>          Case (tvar "x") [
>              (MkDtCstr "True", BEnd $ dtCstr "False"),
>              (MkDtCstr "False", BEnd $ dtCstr "True")]

> flatMaybe = _Lam "m" Dyn (maybeTy boolTy) $
>             Case (tvar "m") [
>              (MkDtCstr "Nothing", BEnd falseC),
>              (MkDtCstr "Just", BKind (Dyn, boolTy) (bind (s2n "x") (BEnd (tvar "x"))))]


> joinMaybeTy = forallTy "a" star $ maybeTy (maybeTy (tvar "a")) --> maybeTy (tvar "a")

> joinMaybe = _Lam "a" All star $
>             _Lam "m" Dyn (maybeTy (maybeTy (tvar "a"))) $
>             Case (tvar "m") [
>                 (MkDtCstr "Nothing", BEnd $ nothingC $ tvar "a"),
>                 (MkDtCstr "Just", BKind (Dyn, maybeTy (tvar "a")) $ bind (s2n "x") $ BEnd $ tvar "x")]


> boringEv = CongBindPrf (Rfl (eq star star boolTy boolTy)) (bind (s2n "c1", s2n "c2") (Rfl star))
> boringEq = eq star star (qualTy "c" (eq star star boolTy boolTy) star) (qualTy "c" (eq star star boolTy boolTy) star)

> twice x = Fun (MkFun "twice") [x]


> vec1 = consC boolTy 0 trueC (nilC boolTy) `Cast` (Rfl (Cstr (TyCstr (MkTyCstr "Vec")) `appAll` boolTy) `CongApp` Step (1 + 0))



> testTms :: [(Phase, Tm, Maybe Type)]
> testTms = 
>     (Dyn, notFn, Just (boolTy --> boolTy)) :
>     (Dyn, notFn `appDyn` trueC, Just boolTy) :
>     (Dyn, flatMaybe `appDyn` nothingC boolTy, Just boolTy) :
>     (Dyn, flatMaybe `appDyn` (justC boolTy trueC `Cast` Rfl (maybeTy boolTy)), Just boolTy) :
>     (Dyn, dtCstr "True" `appAll` boolTy, Nothing) :
>     (Dyn, boolElim, Just boolElimTy) :
>     (All, boolElim, Nothing) :
>     (Dyn, boolElim2, Just boolElimTy2) :
>     (Prf, congApp Dyn boolTy (bind (s2n "_") (maybeTy boolTy)) (Rfl $ dtCstr "Just" `appAll` boolTy) (Rfl trueC)
>     , Just (eq (maybeTy boolTy) (maybeTy boolTy) (justC boolTy trueC) (justC boolTy trueC))) :
>     (Dyn, notFn `appDyn` (trueC `Cast` Rfl boolTy), Just boolTy) :
>     (Dyn, ((dtCstr "Just" `appAll` boolTy) `Cast` Rfl (boolTy --> maybeTy boolTy)) `appDyn` falseC, Just (maybeTy boolTy)) :
>     (Prf, Nth 1 (Rfl boolTy), Nothing) :
>     (Prf, CongBind All (Rfl star) (bind (s2n "a1", s2n "a2", s2n "c") (tvar "c"))
>     , Just $ eq star star (forallTy "a" star (tvar "a")) (forallTy "a" star (tvar "a"))) :
>     (Prf, boringEv, Just boringEq) :
>     (Prf, boringEv `CongInstPrf` (Rfl boolTy, Rfl boolTy)
>     , Just (eq star star star star)) :
>     (Dyn, 2 + 2, Just intgr) :
>     (Prf, Step (2 + 2), Just (eq intgr intgr (2 + 2) 4)) :
>     (Prf, Step star, Nothing) :
>     (Dyn, joinMaybe, Just joinMaybeTy) :
>     (Dyn, joinMaybe `appAll` (intgr --> intgr) `appDyn` justC (maybeTy (intgr --> intgr)) (justC (intgr --> intgr) (_Lam "x" Dyn intgr $ tvar "x"))
>      , Just $ maybeTy $ intgr --> intgr) :
>     (Dyn, joinMaybe `appAll` (intgr --> intgr) `appDyn` (justC (maybeTy (intgr --> intgr)) (justC (intgr --> intgr) (_Lam "x" Dyn intgr $ tvar "x")) `Cast` Rfl (maybeTy (maybeTy (intgr --> intgr))))
>      , Just $ maybeTy $ intgr --> intgr) :
>     (Dyn, twice (twice 3), Just intgr) :
>     (All, nilC intgr, Just (vecTy intgr 0)) :
>     (All, vec1, Just (vecTy boolTy 1)) :

> {-
>     (Dyn, append, Just appendTy) :
>     (Dyn, append `appAll` boolTy `appAll` 1 `appAll` 1 `appDyn` vec1 `appDyn` vec1
>     , Just (vecTy boolTy (1 + 1))) :
> -}

>     []

> testRawTms :: [(RTm, RScheme)]
> testRawTms = map (\ (t, s) -> let Ok t' = pRTm (tokens t)
>                                   Ok s' = pRScheme (tokens s)
>                               in (t', s')) $
>     ( "\\ x . x"
>     , "all a | * .. a -> a" -- schIm (s2n "a") All star $ schTy $ tvar "a" --> tvar "a"
>     ) :
>     ( "\\ x . \\ y . y x"
>     , "all a | * . all b | * .. a -> (a -> b) -> b" -- schIm (s2n "a") All star $ schIm (s2n "b") All star $ schTy $ tvar "a" --> (tvar "a" --> tvar "b") --> tvar "b"
>     ) :
>     ( "let f = \\ x . x in f f"
>     , "all a | * .. a -> a" -- schIm (s2n "a") All star $ schTy $ tvar "a" --> tvar "a"
>     ) :
>     ( "\\ x . x"
>     , "all a | Integer -> * .. a 0 -> a (2 + 2)" -- schIm (s2n "a") All (intgr --> star) $ schTy $ (tvar "a" `appDyn` 0) --> tvar "a" `appDyn` (2 + 2)
>     ) :
>     ( "\\ a . \\ x . x"
>     , "all a :. * . dyn x :. a .. a" -- schEx (s2n "a") All (schTy star) $ schEx (s2n "x") Dyn (schTy $ tvar "a") $ schTy (tvar "a")
>     ) :
>     ( "\\ x . x : all a | * .. a -> a"
>     , "all a | * .. a -> a" -- schIm (s2n "a") All star $ schTy $ tvar "a" --> tvar "a"
>     ) :
>     ( "\\ x . (x : all a | * .. a -> a)"
>     , "all a | * .. a -> a" -- schIm (s2n "a") All star $ schTy $ tvar "a" --> tvar "a"
>     ) :

>     ( "(\\ f . f f : dyn x : (all a | * .. a -> a) .. Bool -> Bool) (\\ x . x)"
>     , ". Bool -> Bool" -- schTy (boolTy --> boolTy)
>     ) :
>     []


> testStrings :: [String]
> testStrings =
>       "\\ x : Bool . case x of { True -> False ; False -> True }"
>     : unlines [ "LAM a :forall * . LAM m :forall Integer . LAM n :forall Integer ."
>               , "\\ xs : Vec a m . \\ ys : Vec a n . case xs of {"
>               , "Nil (q :prf (~) Integer Integer m 0) -> Nil a m q;"
>               , "Cons -> Nil }"]
>     : []


> doInferTest :: Phase -> Tm -> Type -> Contextual ()
> doInferTest ph t tau = do
>     whine $ "TEST: " ++ pp t
>     ups <- infer ph t
>     whine $ "type: " ++ pp ups
>     when (tau /= ups) $ throwError $ "wrong type: not " ++ pp tau
>     v <- inLocation "whnf" $ whnf t
>     when (v /= t) $ do 
>         whine $ "whnf: " ++ pp v
>         ups' <- inLocation "subject reduction" $ infer ph v 
>         when (tau /= ups') $ throwError $ "subject reduction changed type: " ++ pp ups'
>     let w = simplify v
>     when (w /= v) $ do
>         whine $ "simplify: " ++ pp w
>         ups'' <- infer ph w
>         when (tau /= ups'') $ throwError $ "simplify changed type"
>     

> inferTest :: (Phase, Tm, Maybe Type) -> IO ()
> inferTest (ph, t, Just tau) = putStrLn $ unlines $
>     case runOn testSig (doInferTest ph t tau) of
>         Left x         -> ["FAIL: " ++ x]
>         Right _        -> ["OKAY"]
> inferTest (ph, t, Nothing) = putStrLn $ unlines $
>     case runOn testSig (whine ("TEST: " ++ pp t) >> infer ph t) of
>         Left x -> [x, "OKAY"]
>         Right (tau, _) -> ["FAIL",
>                            "well-typed: " ++ pp tau]

> elabCheckTest :: RTm -> RScheme -> IO ()
> elabCheckTest t sch = do
>     case runOn testSig (safeCheck Dyn sch t) of
>         Left x         -> putStrLn $ "FAIL: " ++ x ++ "\n"
>         Right (s, cx)  -> putStrLn $ unlines ["OKAY", "tm: " ++ pp s,
>                                               "cx: " ++ pp cx]

> elabInferTest :: RTm -> IO ()
> elabInferTest t = do
>     case runOn testSig (safeInfer Dyn t) of
>         Left x         -> putStrLn $ "FAIL: " ++ x ++ "\n"
>         Right ((t, tau), cx)  -> putStrLn $ unlines ["OKAY", "tm: " ++ pp t,
>                                                      "ty: " ++ pp tau,
>                                                      "cx: " ++ pp cx]

> synTest :: String -> IO ()
> synTest x = case pCProg (tokens x) of
>     Ok t -> putStrLn $ case runOn testSig (doSynTest t) of
>                 Left x   -> "FAIL: " ++ x
>                 Right _  -> "OKAY"
>     Bad x -> putStrLn $ "FAIL: parse error: " ++ x
>   where
>     doSynTest :: CProg -> Contextual ()
>     doSynTest c = do
>         whine $ "TEST: " ++ pp c
>         p <- renameProg c
>         checkProg p
>         whine $ "prog: " ++ pp (CProg (concrete p))

> synTestFile :: FilePath -> IO ()
> synTestFile x = synTest =<< readFile x


> inferTests, elabCheckTests, elabInferTests, inch :: IO ()
> inferTests = mapM_ inferTest testTms
> elabCheckTests = mapM_ (uncurry elabCheckTest) testRawTms
> elabInferTests = mapM_ (elabInferTest . fst) testRawTms
> synTests = mapM_ synTest testStrings
> inch = inferTests >> elabCheckTests >> elabInferTests >> synTests


> printWHNF :: Thing -> IO ()
> printWHNF = putStrLn . either id (pp . fst) . runOn testSig . whnf
