> {-# LANGUAGE MultiParamTypeClasses, FlexibleInstances, TypeSynonymInstances #-}

> module Common.Names (module Unbound.LocallyNameless, isFree,
>                      unsafeUnbind, GenBind(..), unions, fromList,
>                      transBind,
>                      Strength(..), Occurrence(..), isStrongRigid,
>                      isRigid, isFlexible, occursIf, freeIf, fvs,
>                      fmvs, fvrigs, vars, Occurs(..), occurrences, (<<?),
>                      notSubsetOf,
>                      Flavour(..), flexibly, weakly) where

> import Data.Foldable (Foldable, toList)

> import Data.Set (Set, isSubsetOf)
> import qualified Data.Set as Set (empty, singleton, union, map)

> import Data.MultiSet (MultiSet)
> import qualified Data.MultiSet as M

> import Data.SignedMultiset (SignedMultiset)
> import qualified Data.SignedMultiset as SM

> import Unbound.LocallyNameless hiding (empty, fv, Float, rUnit, toList)
> import Unbound.LocallyNameless.Name (isFree)
> import Unbound.LocallyNameless.Ops (unsafeUnbind)
> import Unbound.LocallyNameless.Types (GenBind(..))
> import Unbound.Util (unions, fromList)

> import Common.BwdFwd


> transBind :: Rep b => Bind (Name a) t -> Bind (Name b) t
> transBind (B x t) = B (translate x) t


> data Strength   = Weak | Strong
>   deriving (Eq, Ord, Show)

> data Occurrence  = Flexible | Rigid Strength
>   deriving (Eq, Ord, Show)

> isStrongRigid :: Maybe Occurrence -> Bool
> isStrongRigid (Just (Rigid Strong))  = True
> isStrongRigid _                      = False

> isRigid :: Occurrence -> Bool
> isRigid (Rigid _)  = True
> isRigid Flexible   = False

> isFlexible :: Maybe Occurrence -> Bool
> isFlexible (Just Flexible)  = True
> isFlexible _                = False

> data Flavour = FVar | FMeta | FUnknown
>   deriving (Eq, Ord, Show)

> occursIf :: Bool -> Maybe Occurrence
> occursIf True   = Just (Rigid Strong)
> occursIf False  = Nothing

> freeIf :: Collection c => Name a -> Bool -> c (Name a)
> x  `freeIf` True   = fromList [x]
> _  `freeIf` False  = emptyC


> flexibly :: [(Name a, (Flavour, Occurrence))] -> [(Name a, (Flavour, Occurrence))]
> flexibly = map (\ (a, (fl, _)) -> (a, (fl, Flexible)))

> weakly :: [(Name a, (Flavour, Occurrence))] -> [(Name a, (Flavour, Occurrence))]
> weakly = map (\ (a, (fl, o)) -> (a, (fl, g o)))
>   where
>     g (Rigid _)  = Rigid Weak
>     g Flexible   = Flexible


> class Occurs a t where
>     frees :: t -> [(Name a, (Flavour, Occurrence))]

>     (<?) :: Name a -> t -> Bool
>     (<?) x = not . null . filter ((x ==) . fst) . frees

>     occurrence  :: Name a -> t -> Maybe Occurrence
>     occurrence x = maximum . (Nothing:) . map (Just . snd . snd) . filter ((x ==) .fst) . frees


\TODO{What is the right thing to do about name flavours?}

> instance Occurs a (Name a) where
>     frees x = singleton (x, (FUnknown, Rigid Strong))

> instance (Occurs a s, Occurs a t) => Occurs a (s, t) where
>     frees (s, t) = frees s `union` frees t

> instance (Occurs a s, Occurs a t, Occurs a u) => Occurs a (s, t, u) where
>     frees (s, t, u) = unions [frees s, frees t, frees u]

> instance (Occurs a s, Occurs a t, Occurs a u, Occurs a v) => Occurs a (s, t, u, v) where
>     frees (s, t, u, v) = unions [frees s, frees t, frees u, frees v]

> instance Occurs a t => Occurs a (Maybe t) where
>     frees Nothing   = []
>     frees (Just t)  = frees t

> instance (Occurs a s, Occurs a t) => Occurs a (Either s t) where
>     frees (Left x)   = frees x
>     frees (Right y)  = frees y

> instance Occurs a t => Occurs a [t] where
>     frees = unions . map frees

> instance Occurs a t => Occurs a (Bwd t) where
>     frees = frees . toList

> instance Occurs a t => Occurs a (Bind p t) where
>     frees (B _ t) = frees t

> instance Occurs a t => Occurs a (MultiSet t) where
>     frees = frees . M.toList

> instance Occurs a t => Occurs a (SignedMultiset t) where
>     frees = frees . map fst . SM.toList

> fvs :: Occurs a t => t -> Set (Name a)
> fvs = fromList . map fst . filter ((FMeta /=) . fst . snd) . frees

> fmvs :: Occurs a t => t -> Set (Name a)
> fmvs = fromList . map fst . filter ((FVar /=) . fst . snd) . frees

> fvrigs :: Occurs a t => t -> Set (Name a)
> fvrigs = fromList . map fst . filter (\ (_, (fl, o)) -> (FMeta /= fl) && isRigid o) . frees

> vars :: (Ord a, Collection c, Foldable f) => f (a, b) -> c a
> vars = fromList . map fst . toList

> occurrences :: Occurs a t => [Name a] -> t -> Maybe Occurrence
> occurrences []  _  = Nothing
> occurrences xs  t  = maximum (map (flip occurrence t) xs)

> (<<?) :: Occurs a t => [Name a] -> t -> Bool
> xs <<? t = any (<? t) xs

> notSubsetOf :: Ord a => Set a -> Set a -> Bool
> a `notSubsetOf` b = not (a `isSubsetOf` b) 


Why do I need to give this instance here? It is defined in Unbound.Util

> instance Collection Set where
>    emptyC    = Set.empty
>    singleton = Set.singleton
>    union     = Set.union
>    cmap      = Set.map
