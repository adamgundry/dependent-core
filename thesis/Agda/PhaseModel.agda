module PhaseModel where

data Zero : Set where

magic : {A : Set} -> Zero -> A
magic ()

NOT : Set -> Set
NOT X = X -> Zero

record One : Set where
  constructor tt

data _==_ {A : Set}(a : A) : A -> Set where
  refl : a == a

infix 10 _==_


record Σ (A : Set) (B : A -> Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ

_×_ : Set -> Set -> Set
A × B = Σ A \ _ -> B



data Phase : Set where
  prf all pi dyn : Phase

phaseElim : {P : Phase -> Set} -> P prf -> P all -> P pi -> P dyn ->
            (p : Phase) -> P p
phaseElim pprf pall ppi pdyn prf = pprf
phaseElim pprf pall ppi pdyn all = pall
phaseElim pprf pall ppi pdyn pi = ppi
phaseElim pprf pall ppi pdyn dyn = pdyn


data Prp : Set where
  TT FF      : Prp
  _&&_ _=>_  : Prp -> Prp -> Prp
  allP exP   : (Phase -> Prp) -> Prp

infixr 4 _=>_ _&&_

[_] : Prp -> Set
[ TT ] = One
[ FF ] = Zero
[ p && q ] = [ p ] × [ q ] 
[ p => q ] = [ p ] -> [ q ] 
[ allP f ] = (p : Phase) -> [ f p ]
[ exP f ]  = Σ Phase \ p -> [ f p ]

data Decide (X : Set) : Set where
  yes : X -> Decide X
  no  : NOT X -> Decide X

decide : (P : Prp) -> Decide [ P ]
decide TT = yes _
decide FF = no (\ x -> x)
decide (P && Q) with decide P | decide Q
... | yes x | yes y = yes (x , y)
... | no x  | _     = no (λ z → x (fst z))
... | _     | no y  = no (λ z → y (snd z))
decide (P => Q) with decide P | decide Q
... | yes x | yes y = yes (λ _ → y)
... | yes x | no  z = no (λ z₁ → z (z₁ x))
... | no  q | _     = yes (\ p -> magic (q p))
decide (allP f) with decide (f prf) | decide (f all) | decide (f pi) | decide (f dyn)
... | yes a | yes b | yes c | yes d = yes (phaseElim a b c d)
... | no a  | _     | _     | _     = no (λ z → a (z prf))
... | _     | no b  | _     | _     = no (λ z → b (z all))
... | _     | _     | no c  | _     = no (λ z → c (z pi))
... | _     | _     | _     | no d  = no (λ z → d (z dyn))
decide (exP f) with decide (f prf) | decide (f all) | decide (f pi) | decide (f dyn)
... | yes a | _     | _     | _     = yes (prf , a)
... | _     | yes b | _     | _     = yes (all , b)
... | _     | _     | yes c | _     = yes (pi , c)
... | _     | _     | _     | yes d = yes (dyn , d)
... | no a  | no b  | no c  | no d  = no (\ { (p , x) -> phaseElim {\ p -> [ f p ] -> Zero} a b c d p x})


not : Prp -> Prp
not p = p => FF

allP2 : ((p q : Phase) -> Prp) -> Prp
allP2 f = allP \ p -> allP \ q -> f p q

allP3 : ((p q r : Phase) -> Prp) -> Prp
allP3 f = allP \ p -> allP \ q -> allP \ r -> f p q r


_=?=_ : Phase -> Phase -> Prp
prf =?= prf = TT
prf =?= all = FF
prf =?= pi  = FF
prf =?= dyn = FF
all =?= prf = FF
all =?= all = TT
all =?= pi  = FF
all =?= dyn = FF
pi  =?= prf = FF
pi  =?= all = FF
pi  =?= pi  = TT
pi  =?= dyn = FF
dyn =?= prf = FF
dyn =?= all = FF
dyn =?= pi  = FF
dyn =?= dyn = TT

infix 5 _<<_ _=?=_


_cares4_ : Phase -> Phase -> Prp
prf cares4 prf = TT
prf cares4 all = TT
prf cares4 pi  = FF
prf cares4 dyn = FF
all cares4 prf = TT
all cares4 all = TT
all cares4 pi  = FF
all cares4 dyn = FF
pi  cares4 prf = TT
pi  cares4 all = TT
pi  cares4 pi  = TT
pi  cares4 dyn = FF
dyn cares4 prf = TT
dyn cares4 all = TT
dyn cares4 pi  = TT
dyn cares4 psi = TT



module Props (_for_ : Phase -> Phase -> Phase)(_<<_ : Phase -> Phase -> Prp) where

  _<=<_ : Phase -> Phase -> Prp
  p <=< q = allP \ r -> (r for p) << (r for q)
  infix 5 _<=<_

  refl-prop        = allP  \ p     -> p << p
  trans-prop       = allP3 \ p q r -> p << q => q << r => p << r
  left-mono-prop   = allP3 \ p q r -> p << q => (p for r) << (q for r)
  right-mono-prop  = allP3 \ p q r -> p << q => (r for p) << (r for q)
  idempotent-prop  = allP  \ p     -> p for p =?= p 
  assoc-prop       = allP3 \ p q r -> p for (q for r) =?= (p for q) for r
  for-dyn-id-prop  = allP  \ p     -> p for dyn =?= p
  all-top-prop     = allP  \ p     -> all << p => all =?= p
  not-absorbs-prop = not (allP2 \ p q -> p <=< q for p)
  absorbs2-prop    = allP2 \ p q   -> not (p =?= dyn) => p <=< q for p
  not-absorbs2b-prop = not (allP2 \ p q   -> not (p =?= dyn) => p << (q for p))
  absorbs3-prop    = allP2 \ p q   -> not (p =?= dyn) => p << (p for q)
  absorbs4-prop    = allP  \ p     -> not (p =?= dyn) => p <=< (p for pi)
  comm-square-prop = allP3 \ p q r -> ((p for q) << q) => q << r => ((p for r) << r)
  not-foo-prop     = not (allP2 \ p q -> not (q =?= dyn) => q << (p for q))
  right-comm-prop  = allP3 \ p q r -> p for (q for r) =?= p for (r for q)
  some-prop        = allP2 \ p q -> p << q => (p for q) << q

  care-static      = allP \ p -> p cares4 all
  care-refl        = allP \ p -> p cares4 p 
  care-for         = allP3 \ p q r -> p cares4 q => p cares4 (r for q)
  caring           = allP3 \ p q r -> p cares4 q => r << q => (r for p) << q
  strong-caring    = allP3 \ p q r -> p cares4 q => r << q => r for p =?= r

  all-props = refl-prop && trans-prop && left-mono-prop && right-mono-prop && idempotent-prop && assoc-prop && for-dyn-id-prop && all-top-prop && absorbs2-prop && absorbs3-prop && absorbs4-prop && comm-square-prop && not-foo-prop && not-absorbs-prop && right-comm-prop && some-prop

  funny = exP \ p -> exP \ q -> not (q =?= prf) && not (p << q) && p <=< q


_for_ : Phase -> Phase -> Phase
prf for _   = prf
all for _   = all
pi  for prf = all
pi  for all = all
pi  for pi  = pi
pi  for dyn = pi
dyn for prf = all
dyn for all = all
dyn for pi  = pi
dyn for dyn = dyn


-- Does not satisfy absorbs2 and absorbs3
_for2_ : Phase -> Phase -> Phase
prf for2 _   = prf
all for2 prf = prf
all for2 all = all
all for2 pi  = all
all for2 dyn = all
pi  for2 prf = prf
pi  for2 all = all
pi  for2 pi  = pi
pi  for2 dyn = pi
dyn for2 prf = prf
dyn for2 all = all
dyn for2 pi  = pi
dyn for2 dyn = dyn


_<<_ : Phase -> Phase -> Prp
prf << prf = TT
prf << all = TT
prf << pi = FF
prf << dyn = FF
all << prf = FF
all << all = TT
all << pi = FF
all << dyn = FF
pi << prf = FF
pi << all = TT
pi << pi = TT
pi << dyn = TT
dyn << prf = FF
dyn << all = FF
dyn << pi = FF
dyn << dyn = TT


open Props _for_ _<<_





