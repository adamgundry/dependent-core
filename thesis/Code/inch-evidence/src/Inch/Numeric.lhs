> {-# LANGUAGE GADTs, TypeOperators, TypeSynonymInstances, FlexibleInstances,
>              MultiParamTypeClasses, TypeFamilies, StandaloneDeriving,
>              PatternGuards, TemplateHaskell, FlexibleContexts, UndecidableInstances #-}

> module Inch.Numeric where

> import Prelude hiding (all, any, foldr, elem)
> import Control.Applicative
> import Control.Monad.Error
> import Data.Foldable as F

> import Data.MultiSet (MultiSet)
> import qualified Data.MultiSet as M

> import Data.SignedMultiset (SignedMultiset)
> import qualified Data.SignedMultiset as SM

> import Unbound.LocallyNameless hiding (Multiset, toList)

> import Common.Names
> import Common.PrettyPrint

> import Inch.Syntax
> import Inch.Type
> import Inch.Context

> type Monomial  = MultiSet Factor

> newtype NormalNum = NN {elimNN :: SignedMultiset Monomial}
>   deriving (Eq, Ord, Show)

> instance Occurs Thing NormalNum where
>   frees = frees . elimNN


> data Factor where
>     MetaFac :: Nom -> [Thing] -> Factor
>     VarFac  :: Nom -> Factor
>     -- AppFac  :: Factor -> NormalNum -> Factor
>     -- AptFac  :: Factor -> Type -> Factor
>     -- UnFac   :: UnOp -> Factor
>     BinFac  :: NormalNum -> BinOp -> NormalNum -> Factor
>   deriving (Eq, Ord, Show)

> instance Occurs Thing Factor where
>     frees (MetaFac alpha xs) = (alpha, (FMeta, Rigid Strong)) : flexibly (frees xs)
>     frees (VarFac x)         = [(x, (FVar, Rigid Strong))]
>     frees (BinFac m _ n)     = frees (m, n)

> monoMeta :: Nom -> [Thing] -> Monomial
> monoMeta alpha p = M.singleton (MetaFac alpha p)

> singleMono :: Monomial -> NormalNum
> singleMono x = NN (SM.singleton x)

> singleFac :: Factor -> NormalNum
> singleFac x = singleMono (M.singleton x)

> mkMeta :: Nom -> [Thing] -> NormalNum
> mkMeta alpha p = singleMono (monoMeta alpha p)


> instance Num NormalNum where
>     fromInteger i   | i == 0     = NN SM.empty
>                     | otherwise  = NN $ SM.insertMany M.empty (fromInteger i) SM.empty
>     (+)     = nbinOp Plus
>     (-)     = nbinOp Minus
>     (*)     = nbinOp Times
>     abs     = error "instance Num NormalNum: unsupported abs"
>     signum  = error "instance Num NormalNum: unsupported signum"


> (*~) :: Int -> NormalNum -> NormalNum
> 0 *~ _      = 0
> 1 *~ n      = n
> i *~ NN xs  = NN $ SM.multiply i xs

> getSingleton :: SignedMultiset a -> Maybe (a, Int)
> getSingleton xs = case SM.toList xs of
>                     [kt]  -> Just kt
>                     _     -> Nothing

> getConstant :: NormalNum -> Maybe Int
> getConstant (NN xs)  | SM.null xs                                   = Just 0
>                      | Just (ys, k) <- getSingleton xs, M.null ys  = Just k
>                      | otherwise                                     = Nothing

> isZero :: NormalNum -> Bool
> isZero = SM.null . elimNN



> data SolveResult t where
>     Absent    :: SolveResult t
>     Solve     :: t -> SolveResult t
>     Simplify  :: t -> SolveResult t
>     Stuck     :: SolveResult t
>   deriving Show

> solveFor :: Name Thing -> NormalNum -> SolveResult NormalNum
> solveFor a n =
>   let (NN ys, NN zs) = partitionNum [a] n 
>   in case SM.toList ys of
>     []                                                    -> Absent
>     [(m, k)]  | isMono && all (k `divides`) zs'            -> Solve t
>               | isMono && any (\ j -> abs k <= abs j) zs'  -> Simplify t
>       where
>         zs' = map snd $ SM.toList zs
>         isMono         = m == monoMeta a [] -- TODO
>         t              = NN $ mapSignedMultiplicities q zs
>         q x            = x `quot` (-k)
>         x `divides` y  = y `mod` x == 0
>     _ -> Stuck

> maybeSolveFor :: Name Thing -> NormalNum -> Maybe NormalNum
> maybeSolveFor a n = case solveFor a n of
>                         Solve t  -> Just t
>                         _        -> Nothing

> mapSignedMultiplicities :: Ord a => (Int -> Int) -> SignedMultiset a -> SignedMultiset a
> mapSignedMultiplicities f = SM.fromList . map (\ (a, k) -> (a, f k)) . SM.toList

> solveForAny :: NormalNum -> Maybe (Name Thing, NormalNum)
> solveForAny n = F.msum $ fmap (\ a -> (\ x -> (a, x)) <$> maybeSolveFor a n) $ toList $ fvs n

> partitionNum :: [Name Thing] -> NormalNum -> (NormalNum, NormalNum)
> partitionNum vs (NN xs) = (NN ls, NN rs)
>   where (ls, rs) = SM.partition (const . (vs <<?)) xs

> {-
> getLinear :: NormNum a -> Maybe (Integer, [(NVar a, Integer)])
> getLinear (NN xs) = lin (Map.toList xs)
>   where
>     lin :: [(Mono a, Integer)] -> Maybe (Integer, [(NVar a, Integer)])
>     lin []            = Just (0, [])
>     lin ((ys, k):xs)  = do
>         l <- getLinearMono ys
>         (j, zs) <- lin xs
>         return $ case l of
>             Left ()  -> (j + k, zs)
>             Right a  -> (j, (a,k):zs)
> -}

> getLinearMono :: Monomial -> Maybe (Either () Factor)
> getLinearMono xs = case M.toOccurList xs of
>     []        -> Just (Left ())
>     [(f, 1)]  -> Just (Right f)
>     _         -> Nothing


> reifyNum :: NormalNum -> Thing
> reifyNum (NN xs) = tySum pos -~ tySum neg
>   where
>     tySum :: [(Monomial, Int)] -> Thing
>     tySum = foldr (\ (t, k) u -> (k *** reifyMono t) +++ u) 0

>     pos  = SM.toList posXs
>     neg  = SM.toList (SM.shadow negXs)
>     (posXs, negXs) = SM.split 0 xs
>     
>     (+++) :: Thing -> Thing -> Thing
>     Cstr (Lit i)  +++ Cstr (Lit j)  = Cstr (Lit (i + j))
>     Cstr (Lit 0)  +++ t        = t
>     t        +++ Cstr (Lit 0)  = t
>     t        +++ t'       = t + t'

>     (***) :: Int -> Thing -> Thing
>     i        *** Cstr (Lit j)  = Cstr $ Lit $ toInteger i * j
>     0        *** _        = 0
>     1        *** t        = t
>     k        *** t        = Cstr (Lit $ toInteger k) * t

>     (-~) :: Thing -> Thing -> Thing
>     Cstr (Lit i)  -~ Cstr (Lit j)   = Cstr (Lit (i - j))
>     t        -~ Cstr (Lit 0)   = t
>     t        -~ t'        = t - t'

>     reifyMono :: Monomial -> Thing
>     reifyMono = M.foldOccur (\ f k t -> pow (reifyFac f) k **** t) 1

>     (****) :: Thing -> Thing -> Thing
>     Cstr (Lit i)  **** Cstr (Lit j)  = Cstr (Lit (i * j))
>     Cstr (Lit 0)  **** _        = Cstr (Lit 0)
>     _        **** Cstr (Lit 0)  = Cstr (Lit 0)
>     Cstr (Lit 1)  **** t        = t
>     t        **** Cstr (Lit 1)  = t
>     s        **** t             = s * t

>     reifyFac :: Factor -> Type
>     reifyFac (MetaFac a p) = Meta a p
>     reifyFac (VarFac a)    = Var a
>     -- reifyFac (AppFac f m)  = App (reifyFac f) (reifyNum m)
>     -- reifyFac (AptFac f t)  = App (reifyFac f) t
>     -- reifyFac (UnFac o)     = UnOp o
>     reifyFac (BinFac m o n)    = BinOp (reifyNum m) o (reifyNum n)

>     pow :: Thing -> Int -> Thing
>     pow _  0  = 1
>     pow t  1  = t
>     pow t  k  = BinOp t Pow (Cstr $ Lit $ toInteger k)


\TODO{What other casts might |normaliseNum| encounter?}

> normaliseNum :: Thing -> Contextual NormalNum
> normaliseNum (Cstr (Lit i))  = return $ fromInteger i
> normaliseNum (Cstr (Lit i) `Cast` _)  = return $ fromInteger i
> normaliseNum t               = facToNum <$> factorise t
>   where
>     factorise :: Thing -> Contextual Factor
>     factorise (Meta a p) = return $ MetaFac a p
>     factorise (Var a)    = return $ VarFac a
>     -- factorise (UnOp o)     = UnFac o
>     factorise (BinOp m o n)  = BinFac <$> normaliseNum m <*> pure o <*> normaliseNum n
>     factorise x = throwError $ "normaliseNum: can't factorise " ++ pp x
>
>     facToNum :: Factor -> NormalNum
>     -- facToNum (UnFac o `AppFac` m)              = nunOp o m
>     facToNum (BinFac m o n)  = nbinOp o m n
>     facToNum f                                 = singleFac f


> {-
> nunOp :: UnOp -> NormalNum -> NormalNum
> nunOp o m = case getConstant m of
>                 Just i   -> fromInteger (unOpFun o i)
>                 Nothing  -> singleFac (UnFac o `AppFac` m)
> -}

> nbinOp :: BinOp -> NormalNum -> NormalNum -> NormalNum
> nbinOp Pow m n = case (getConstant m, getConstant n) of
>                    (Just i,   Just j)  | j >= 0     -> fromInteger $ toInteger (i ^ j)
>                    (_,        Just j)  | j >= 0     -> m ^ j
>                                        | otherwise  -> singleFac (BinFac m Pow n)
>                    (Just 1,   _)                    -> 1
>                    _                                -> foldr foo 1 (SM.toList $ elimNN n)
>  where
>      foo (x, k) t | M.null x    = t * (m ^ k)
>                   | otherwise   = t * singleFac (BinFac m Pow (singleMono x ^ k))

> nbinOp o m n = case (o, getConstant m, getConstant n) of
>         (_,      Just i,   Just j)  -> fromInteger $ toInteger $ binOpFun o i j
>         (Plus,   _,        _)       -> NN $ SM.additiveUnion (elimNN m) (elimNN n)
>         (Minus,  _,        _)       -> NN $ SM.additiveUnion (elimNN m) (SM.shadow $ elimNN n)
>         (Times,  Just i,   _)       -> i *~ n
>         (Times,  _,        Just j)  -> j *~ m
>         (Times,  _,        _)       -> NN . SM.fromList $ 
>             [(M.union xs ys, i*j)
>                 | (xs, i) <- SM.toList (elimNN m), (ys, j) <- SM.toList (elimNN n)]

>         _                           -> singleFac (BinFac m o n)


Note that we cannot rewrite 0 ^ n to 0 because n might turn out to be 0 later!

> {-
> $(derive [''NormalNum, ''Factor])

> instance Alpha NormalNum

> instance Alpha Factor
> -}