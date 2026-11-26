> {-# LANGUAGE FlexibleContexts, FlexibleInstances,
>              GeneralizedNewtypeDeriving, MultiParamTypeClasses, TemplateHaskell,
>              ScopedTypeVariables, UndecidableInstances, TypeFamilies #-}

> module Common.Context where

> import Control.Applicative
> import Control.Monad.Identity
> import Control.Monad.Error
> import Control.Monad.Reader
> import Control.Monad.State

> import Data.Traversable

> import Debug.Trace

> import Common.BwdFwd
> import Common.Names
> import Common.PrettyPrint


> inLocation :: MonadError String m => String -> m a -> m a
> inLocation x m = m `catchError` (\ s -> throwError (s ++ "\n    " ++ x))



> data Decl v = HOLE | DEFN v
>   deriving (Eq, Show)

> instance Alpha v => Alpha (Decl v)
> instance Subst t v => Subst t (Decl v)

> instance Pretty v => Pretty (Decl v) where
>     pretty HOLE     = return $ text "HOLE"
>     pretty (DEFN t) = pretty t

> instance Occurs a v => Occurs a (Decl v) where
>     frees HOLE      = []
>     frees (DEFN t)  = frees t


> data Ent dec ty = E (Name ty) dec | Mark
>   deriving (Eq, Show)

> instance (Alpha ki, Alpha ty) => Alpha (Ent ki ty)
> instance (Subst t ki, Subst t ty) => Subst t (Ent ki ty)

> instance (Pretty ki, Pretty ty) => Pretty (Ent ki ty) where
>     pretty (E alpha d)  = (<+>) <$> pretty alpha <*> pretty d
>     pretty Mark         = return $ text "Mark"

> instance (Occurs a ki, Occurs a ty) => Occurs a (Ent ki ty) where
>     frees (E _ d)  = frees d
>     frees Mark     = []


> type MCxL dec ty  = Bwd (Ent dec ty)
> type SubsFor ty   = [(Name ty, ty)]
> type EntR dec ss ty  = Either ss (Ent dec ty)
> type MCxR dec ss ty = [EntR dec ss ty]
> type Par sc tm    = (Name tm, sc)
> type Pars sc tm   = Bwd (Par sc tm)
> type StData dec ty ss = (MCxL dec ty, MCxR dec ss ty)

> newtype ContextualM dec ss ty sc tm a = Contextual { unContextual ::
>     ReaderT (Pars sc tm) (StateT (StData dec ty ss) (FreshMT (ErrorT String Identity))) a }
>   deriving (Functor, Applicative, Monad,
>                 Fresh, MonadError String,
>                 MonadState (StData dec ty ss), MonadReader (Pars sc tm),
>                 MonadPlus, Alternative)

> ctrace :: (Cx m, Pretty (CxDec m), Pretty (CxSs m), Pretty (CxTy m), Pretty (CxSc m), Pretty (CxTm m)) => String -> m ()
> ctrace s = do
>     cxL   <- getL
>     cxR   <- getR
>     trace (s ++ "\n--- CxL:\n" ++ ppWith prettyVert cxL
>              ++ "\n--- CxR:\n" ++ ppWith prettyVert cxR)
>           (return ()) >>= \ () -> return ()

> whine :: Monad m => String -> m ()
> whine s = trace s (return ()) >>= \ () -> return ()

> runContextual :: MCxL dec ty -> Pars sc tm -> ContextualM dec ss ty sc tm a ->
>                  Either String (a, StData dec ty ss)
> runContextual cx pars = runIdentity . runErrorT . runFreshMT .
>     flip runStateT (cx, []) . flip runReaderT pars . unContextual


> type MCxLCx m = MCxL (CxDec m) (CxTy m)
> type MCxRCx m = MCxR (CxDec m) (CxSs m) (CxTy m)
> type CxEnt m = Ent (CxDec m) (CxTy m)
> type CxEntR m  = Either (CxSs m) (CxEnt m)

> class (Functor m, Applicative m, Monad m, MonadError String m) => Cx m where
>     type CxDec m
>     type CxSs m
>     type CxTy m 
>     type CxSc m
>     type CxTm m
>     getL :: m (MCxL (CxDec m) (CxTy m))
>     getR :: m (MCxR (CxDec m) (CxSs m) (CxTy m))
>     putL :: MCxL (CxDec m) (CxTy m) -> m ()
>     putR :: MCxR (CxDec m) (CxSs m) (CxTy m) -> m ()


> instance Cx (ContextualM dec ss ty sc tm) where
>     type CxDec (ContextualM dec ss ty sc tm) = dec
>     type CxSs  (ContextualM dec ss ty sc tm) = ss
>     type CxTy  (ContextualM dec ss ty sc tm) = ty
>     type CxSc  (ContextualM dec ss ty sc tm) = sc
>     type CxTm  (ContextualM dec ss ty sc tm) = tm
>     getL = gets (\ (a, _) -> a)
>     getR = gets (\ (_, b) -> b)
>     putL a = modify (\ (_, b) -> (a, b))
>     putR b = modify (\ (a, _) -> (a, b))

> instance Cx m => Cx (StateT s m) where
>     type CxDec (StateT s m) = CxDec m
>     type CxSs (StateT s m) = CxSs m
>     type CxTy (StateT s m) = CxTy m
>     type CxSc (StateT s m) = CxSc m
>     type CxTm (StateT s m) = CxTm m
>     getL = lift getL
>     getR = lift getR
>     putL = lift . putL
>     putR = lift . putR



> modifyL :: Cx m => (MCxLCx m -> MCxLCx m) -> m ()
> modifyL f = putL =<< f <$> getL

> modifyR :: Cx m => (MCxRCx m -> MCxRCx m) -> m ()
> modifyR f = putR =<< f <$> getR


> pushL :: Cx m => CxEnt m -> m ()
> pushL e = modifyL (:< e)

> pushR :: Cx m => Either (CxSs m) (CxEnt m) -> m ()
> pushR (Left s)   = pushSubs s
> pushR (Right e)  = modifyR (Right e :)

> pushSubs :: Cx m => CxSs m -> m ()
> pushSubs n   = modifyR (Left n :)

> pushLs :: (Traversable f, Cx m) => f (CxEnt m) -> m ()
> pushLs es = traverse pushL es >> return ()


> popL :: Cx m => m (CxEnt m)
> popL = do
>     cx <- getL
>     case cx of
>         (cx' :< e)  -> putL cx' >> return e
>         B0          -> throwError "popL ran out of context"

> popR :: Cx m => m (CxEntR m)
> popR = do
>     cx <- getR
>     case cx of
>         (x  : cx')  -> putR cx' >> return x
>         []          -> throwError "popR ran out of context"


> freshMeta :: (Cx m, Rep (CxTy m), Fresh m) => String -> CxDec m -> m (Name (CxTy m))
> freshMeta x d = do
>     alpha <- fresh (s2n x)
>     modifyL (:< E alpha d)
>     return alpha


> lookupMeta :: (MonadError String m, Cx m) => Name (CxTy m) -> m (CxDec m)
> lookupMeta x = look =<< getL
>   where
>     look B0 = throwError $ "lookupMeta: missing " ++ show x
>     look (cx  :< E y d)  | x == y     = return d
>                          | otherwise  = look cx 
>     look (cx  :< Mark) = look cx

> inScope :: MonadReader (Pars sc tm) m => Name tm -> sc -> m a -> m a
> inScope x p = local (:< (x, p))


> find ::  (MonadError String m, MonadReader (Pars sc tm) m) =>
>              Name tm -> m sc
> find x =  asks (lookupBwd x) >>=
>           maybe (throwError $ "Out of scope: " ++ show x) return




> newtype ProbId = ProbId (Name ProblemState)
>   deriving (Eq, Show, Pretty)

> instance Alpha ProbId
> instance Subst t ProbId


> freshProbId :: (Functor m, Fresh m) => m ProbId
> freshProbId = ProbId <$> fresh (s2n "p") 


> data ProblemState  =  Blocked
>                    |  Active
>                    |  Pending [ProbId]
>                    |  Solved
>                    |  Failed String
>   deriving (Eq, Show)

> instance Alpha ProblemState
> instance Subst t ProblemState

> instance Pretty ProblemState where
>     pretty Blocked       = return $ text "BLOCKED"
>     pretty Active        = return $ text "ACTIVE"
>     pretty (Pending xs)  = return $ text $ "PENDING " ++ show xs
>     pretty Solved        = return $ text "SOLVED"
>     pretty (Failed e)    = return $ text $ "FAILED: " ++ e




> (<||>) :: Monad m => m Bool -> m Bool -> m Bool
> ma <||> mb = do
>     a <- ma
>     if a then return True
>          else mb

> (<||) :: Monad m => m Bool -> m () -> m ()
> ma <|| mb = do
>     a <- ma
>     if a then return ()
>          else mb


> goLeft :: Cx m => m ()
> goLeft = popL >>= pushR . Right



> $(derive[''Decl, ''Ent, ''ProblemState, ''ProbId])