> {-# LANGUAGE TemplateHaskell, MultiParamTypeClasses,
>              FlexibleInstances, FlexibleContexts,
>              UndecidableInstances, PatternGuards #-}

> module Inch.Evidence where

> import Common.BwdFwd
> import Common.Names

> import Inch.Syntax hiding (B)
> import Inch.Type

> type Subs    = [(Nom, Thing)]


> {-
> data Tm  =  TmVar (Name Tm)
>          |  TmLam Type (Bind (Name Tm) Tm)
>          |  TmApp Tm Tm
>          |  TmBigLam Kind (Bind (Name Type) Tm)
>          |  TmBigApp Tm Type
>          |  TmLet Type Tm (Bind (Name Tm) Tm)
>          |  TmCast Tm Ev
>          |  TmEv Ev
>   deriving Show

> -}

\TODO{Simplify is a bit of a dodgy hack, because coercions might
appear in types, so removing (even reflexive) coercions might make a
term ill-typed.}

> class Simplify t where
>   simplify :: t -> t
>   simplify = id

> simplify1 :: Simplify a => (a -> b) -> a -> b
> simplify1 f x = f (simplify x)

> simplify2 :: (Simplify a, Simplify b) => (a -> b -> c) -> a -> b -> c
> simplify2 f x y = f (simplify x) (simplify y)

> simplify3 :: (Simplify a, Simplify b, Simplify c) => (a -> b -> c -> d) -> a -> b -> c -> d
> simplify3 f x y z = f (simplify x) (simplify y) (simplify z)

> instance Simplify a => Simplify [a] where
>   simplify = map simplify

> instance Simplify a => Simplify (Bwd a) where
>   simplify = fmap simplify

> instance (Simplify a, Simplify b) => Simplify (Either a b) where
>     simplify (Left x) = Left (simplify x)
>     simplify (Right y) = Right (simplify y)

> instance (Simplify a, Simplify b) => Simplify (a, b) where
>     simplify (x, y) = (simplify x, simplify y)

> instance Simplify (Name a) 
> instance Simplify DtCstr
> instance Simplify BinOp
> instance Simplify Phase

> instance Simplify Thing where
>     simplify (Var v)                     = Var v
>     simplify (Meta m s)                  = Meta m (simplify s)
>     simplify (App f ph s)                = simplify3 App f ph s
>     simplify (Cstr c)                    = Cstr c
>     simplify (Bind ph tau b)             = simplify2 (Bind ph) tau b
>     simplify (Fun f as)                  = simplify1 (Fun f) as
>     simplify (Lam ph tau b)              = simplify2 (Lam ph) tau b
>     simplify (Let ph tau rho b)          = simplify3 (Let ph) tau rho b
>     simplify (Case rho as)               = simplify2 Case rho as
>     simplify (DCase t as)                = simplify2 DCase t as
>     simplify (BinOp m o n)               = simplify3 BinOp m o n
>     simplify (rho `Cast` gam)            = case (simplify rho, simplify gam) of
>                                                -- (rho', Rfl _) -> rho'
>                                                -- (rho' `Cast` eta, gam') -> rho' `Cast` (Trans eta gam')
>                                                (rho', gam') -> rho' `Cast` gam'
>     simplify (Resp b telco)              = simplify2 Resp b telco
>     simplify (Rfl tau)                   = Rfl (simplify tau)
>     simplify (Trans eta gam)             = case (simplify eta, simplify gam) of
>                                                (eta', Rfl _) -> eta'
>                                                (Rfl _, gam') -> gam'
>                                                (eta', gam')  -> Trans eta' gam'
>     simplify (Sym gam)                   = case simplify gam of
>                                                Rfl tau  -> Rfl tau
>                                                gam'     -> Sym gam'
>     simplify (Nth i gam)                 = case simplify gam of
>                                                Rfl (Bind _ tau _) | i == 0 -> Rfl tau
>                                                Rfl (Bind Dyn _ ups) | i == 1 -> Rfl (snd (unsafeUnbind ups))
>                                                Rfl tau | Just (_, taus) <- splitCstr tau -> Rfl (taus !! i)
>                                                gam' -> Nth i gam'
>     simplify (CongApp gam gam')          = simplify2 CongApp gam gam'
>     simplify (CongBind ph gam b)         = simplify2 (CongBind ph) gam b
>     simplify (CongBindPrf gam b)         = simplify2 CongBindPrf gam b
>     simplify (eta `CongInst` gam)          = case (simplify eta, simplify gam) of
>                                                (Rfl (Bind Dyn _ ups), _) -> Rfl (snd (unsafeUnbind ups))
>                                                (eta', gam') -> eta' `CongInst` gam'
>     simplify (eta `CongInstPrf` (gam, gam'))  = simplify2 CongInstPrf eta (gam, gam')
>     simplify (Coh eta gam)               = simplify2 Coh eta gam
>     simplify (Step tau)                  = simplify1 Step tau
>     simplify (Ring tau ups) | tau == ups  = Rfl tau
>                             | otherwise   = simplify2 Ring tau ups

> instance Simplify t => Simplify (Bind a t) where
>     simplify (B x t) = B x (simplify t)

> instance (Simplify p, Simplify t) => Simplify (Binds p t) where
>     simplify (BEnd t) = BEnd (simplify t)
>     simplify (BKind kap b) = simplify2 BKind kap b