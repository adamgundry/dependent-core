> {-# LANGUAGE QuasiQuotes, TemplateHaskell, TypeFamilies, TypeSynonymInstances, FlexibleInstances, MultiParamTypeClasses #-}
> {-# OPTIONS_GHC -fno-warn-unused-matches -fno-warn-unused-binds -fno-warn-incomplete-patterns -fno-warn-overlapping-patterns -fno-warn-missing-signatures #-}

> module Inch.Syntax where

> import Language.LBNF

> import Unbound.LocallyNameless

> import Common.Names hiding (B)
> import Common.PrettyPrint

> bnfc [lbnf|
> comment "--" ;
> comment "{-" "-}" ;

> entrypoints CProg, CTm, RTm, RScheme ;

> token VarTok (lower (letter | digit | '_' | '\'')*) ;
> token ConTok (upper (letter | digit | '_' | '\'')*) ;

> CProg. CProg ::= [CProgDecl] ;

> CData. CProgDecl ::= "data" ConTok CTel ":" "*" "where" "{" [CDataCon] "}" ;
> CLet.     CProgDecl ::= "let" Phase RecFlag VarTok CTel OptAnnot CTm ;
> separator CProgDecl ";" ;

> Rec.      RecFlag ::= "rec" ;
> NonRec.   RecFlag ::= ;

> Annot.    OptAnnot ::= ":" CTm "=" ;
> NoAnnot.  OptAnnot ::= "=" ;

> CDataCon. CDataCon ::= ConTok CTel ;
> separator CDataCon ";" ;

> CMeta.     CTm6 ::= "_" ;
> CVar.      CTm6 ::= VarTok ;
> CApp.      CTm2 ::= CTm2 CTm5 ;
> CCstr.     CTm6 ::= CCstr ; 
> CArr.      CTm2 ::= CTm2 "->" CTm3 ;
> CBind.     CTm1 ::= Phase VarTok ":" CTm2 "." CTm1 ;
> CDynLam.   CTm1 ::= "\\" VarTok ":" CTm2 "." CTm1 ;
> CLam.      CTm1 ::= "LAM" VarTok ":" Phase CTm "." CTm ;
> CCase.     CTm1 ::= "case" CTm2 "of" "{" [CAlt] "}" ;
> CDCase.    CTm1 ::= "dcase" CTm2 "of" "{" [CDAlt] "}" ;
> CEquals.   CTm2 ::= CTm3 "~" CTm3 ;
> CBinOp.    CTm3 ::= CTm3 BinOp CTm4 ;
> CCompare.  CTm3 ::= CTm3 Comparator CTm4 ;
> CCast.     CTm2 ::= CTm2 "|>" CTm5 ;
> CRefl.     CTm6 ::= "refl" CTm6 ;
> CTrans.    CTm3 ::= CTm3 ";;" CTm4 ;
> CSym.      CTm5 ::= "sym" CTm6 ;
> CCongApp.  CTm5 ::= "cong$" CTm6 CTm6 ;
> CCongPlus. CTm5 ::= "cong+" CTm6 CTm6 ;
> CResp.     CTm5 ::= "resp" "[" [CTm] "]" "[" CTel "]" CTm6 ; 
> CRing.     CTm5 ::= "ring" CTm6 CTm6 ;
> CStep.     CTm5 ::= "step" CTm6 ;
> CSteps.    CTm5 ::= "steps" Integer CTm6 ;
> coercions CTm 6 ; 
> separator CTm "," ;
>
> CAlt.  CAlt ::= ConTok CTel "->" CTm ;
> separator CAlt ";" ;
>
> CDAlt.  CDAlt ::= ConTok CTel VarTok "->" CTm ;
> separator CDAlt ";" ;
>
> CStar. CCstr ::= "*" ;
> CEq.   CCstr ::= "(~)" ;
> CComp. CCstr ::= "(" Comparator ")" ;
> CLit.  CCstr ::= Integer ;
> CCon.  CCstr ::= ConTok ;
>
> All.  Phase ::= "all" ;
> Pi.   Phase ::= "pi" ;
> Dyn.  Phase ::= "dyn" ;
> Prf.  Phase ::= "prf" ;
>
> CTel. CTel ::= [CBnd] ;
> CBnd . CBnd ::= "(" VarTok ":" Phase CTm ")" ;
> terminator CBnd "" ;

> Plus.  BinOp ::= "+" ;
> Minus. BinOp ::= "-" ;
> Times. BinOp ::= "*'" ;
> Pow.   BinOp ::= "^" ;
> Min.   BinOp ::= "`min`" ;
> Max.   BinOp ::= "`max`" ;

> LE.    Comparator ::= "<=" ;
> LS.    Comparator ::= "<" ;
> GE.    Comparator ::= ">=" ;
> GR.    Comparator ::= ">" ;


> RMeta.     RTm6 ::= "_" ;
> RVar.      RTm6 ::= VarTok ;
> RApp.      RTm3 ::= RTm3 RTm5 ;
> RLet.      RTm1 ::= "let" VarTok "=" RTm1 "in" RTm1 ;
> RCstr.     RTm6 ::= CCstr ; 
> RArr.      RTm2 ::= RTm3 "->" RTm2 ;
> RBind.     RTm1 ::= Phase VarTok ":" RTm2 "." RTm1 ;
> RLam.      RTm2 ::= "\\" VarTok "." RTm2 ;
> RCase.     RTm1 ::= "case" RTm2 "of" "{" [RAlt] "}" ;
> RDCase.    RTm1 ::= "dcase" RTm2 "of" "{" [RAlt] "}" ;
> REquals.   RTm2 ::= RTm3 "~" RTm3 ;
> RBinOp.    RTm3 ::= RTm3 BinOp RTm4 ;
> RCompare.  RTm3 ::= RTm3 Comparator RTm4 ;
> RAsc.      RTm1 ::= RTm2 ":" RScheme ;
> coercions RTm 6 ;

> RAlt. RAlt ::= ConTok [VarTok] "->" RTm ;
> separator RAlt ";" ;
> separator VarTok "," ;

> RSchTy.   RScheme ::= "." RTm ;
> RSchEx.   RScheme ::= Phase VarTok ":" RScheme "." RScheme ;
> RSchIm.   RScheme ::= Phase VarTok "|" RTm "." RScheme ;
> _.        RScheme ::= "(" RScheme ")" ;

> |]



> instance Alpha Phase
> instance Subst t Phase

> instance Pretty Phase where
>     pretty Pi   = return $ text "pi"
>     pretty All  = return $ text "forall"
>     pretty Dyn  = return $ text "dyn"
>     pretty Prf  = return $ text "prf"

> instance Occurs t Phase where
>     frees _ = []



> instance Pretty CTm where
>     pretty x = return $ text $ printTree x

> instance Pretty CProg where
>     pretty x = return $ text $ printTree x

> instance Pretty RTm where
>     pretty x = return $ text $ printTree x

> instance Pretty RScheme where
>     pretty x = return $ text $ printTree x




> instance Alpha BinOp
> instance Subst t BinOp

> instance Pretty BinOp where
>     pretty o = return $ text $ binOpString o

> binOpFun :: Integral n => BinOp -> n -> n -> n
> binOpFun Plus   = (+)
> binOpFun Minus  = (-)
> binOpFun Times  = (*)
> binOpFun Pow    = (^)
> binOpFun Min    = min
> binOpFun Max    = max

> binOpString :: BinOp -> String
> binOpString Plus   = "+"
> binOpString Minus  = "-"
> binOpString Times  = "*"
> binOpString Pow    = "^"
> binOpString Min    = "min"
> binOpString Max    = "max"

> binOpInfix :: BinOp -> Bool
> binOpInfix Plus   = True
> binOpInfix Minus  = True
> binOpInfix Times  = True
> binOpInfix Pow    = True
> binOpInfix Min    = False
> binOpInfix Max    = False

> binOpPrefixString :: BinOp -> String
> binOpPrefixString b | binOpInfix b  = '(' : binOpString b ++ ")"
>                     | otherwise     = binOpString b


> instance Alpha Comparator
> instance Subst t Comparator

> instance Pretty Comparator where
>     pretty o = return $ text $ compStringTm o

> compFun :: Comparator -> Integer -> Integer -> Bool
> compFun LE = (<=)
> compFun LS = (<)
> compFun GE = (>=)
> compFun GR = (>)

> compStringTm :: Comparator -> String
> compStringTm LE = "<="
> compStringTm LS = "<"
> compStringTm GE = ">="
> compStringTm GR = ">"

> compStringTy :: Comparator -> String
> compStringTy LE = "<="
> compStringTy LS = "<"
> compStringTy GE = ">="
> compStringTy GR = ">"


> $(derive[''Phase, ''BinOp, ''Comparator])
