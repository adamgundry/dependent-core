> module Main where

> import System.Exit

> import qualified Data.Map as Map
> import Control.Monad.State
> import Language.LBNF.Runtime

> import Common.BwdFwd
> import Common.Context

> import Inch.Syntax
> import Inch.Type
> import Inch.Context
> import Inch.Check
> import Inch.Elaborator


> main :: IO ()
> main = go =<< getContents

> go :: String -> IO ()
> go s = case pCProg (tokens s) of
>     Bad x -> bork $ "Parse error: " ++ x
>     Ok p -> do
>         (p', st) <- cxIO stEmpty (renameProg p)
>         putStrLn "Typechecking successful!"
>         putStrLn $ printTree $ concrete p'
>         putStrLn "Weak-head normalising main:"
>         (w, st) <- cxIO st $ whnf theMain
>         putStrLn $ printTree $ concrete w
>         putStrLn "Normalising main:"
>         (n, st) <- cxIO st $ nf theMain
>         putStrLn $ printTree $ concrete n
>         putStrLn "Erasing whnf of main:"
>         (w', st) <- cxIO st (erase w)
>         putStrLn $ printTree $ concrete w'
>         putStrLn "Erasing nf of main:"
>         (n', st) <- cxIO st (erase n)
>         putStrLn $ printTree $ concrete n'
>   where
>     theMain = Fun (MkFun "main") []
>     stEmpty = ((B0, []), (initialSig, Map.empty))                             
> 
>     bork :: String -> IO a
>     bork er = putStrLn er >> exitFailure
>    
>     cxIO ((cxL, []), (sig, ps)) m = case runContextual cxL B0 $ runStateT m (sig, ps) of
>         Left er    -> bork er
>         Right ((a, (sig', ps')), (cxL', []))  -> return (a, ((cxL', []), (sig', ps')))
> 
>