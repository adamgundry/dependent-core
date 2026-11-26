module Evidence where

open import Data.Empty
open import Data.Fin as Fin hiding (_+_)
open import Data.Maybe
open import Data.Nat as Nat hiding (_*_)
open import Data.Unit
open import Data.Product

open import Relation.Nullary
open import Relation.Binary
open import Relation.Binary.PropositionalEquality


comm0 : (k : ℕ) -> k + 0 ≡ 0 + k
comm0 k = {!!}

commsuc : (k n : ℕ) -> k + suc n ≡ suc k + n
commsuc k n = {!!}


_==Fin_ : {n : ℕ} -> Decidable (_≡_ {A = Fin n})
zero ==Fin zero = yes refl
zero ==Fin suc j = no \ ()
suc i ==Fin zero = no \ ()
suc i ==Fin suc j with i ==Fin j
... | yes p = yes (cong suc p)
... | no  q = no {!!}



data Const : Set where
  star : Const
  twiddles : Const

data Phase : Set where
  all pi prf dyn : Phase

_==Phase_ : Decidable (_≡_ {A = Phase})
all ==Phase all = yes refl
all ==Phase pi = no (λ ())
all ==Phase prf = no (λ ())
all ==Phase dyn = no (λ ())
pi ==Phase all = no (λ ())
pi ==Phase pi = yes refl
pi ==Phase prf = no (λ ())
pi ==Phase dyn = no (λ ())
prf ==Phase all = no (λ ())
prf ==Phase pi = no (λ ())
prf ==Phase prf = yes refl
prf ==Phase dyn = no (λ ())
dyn ==Phase all = no (λ ())
dyn ==Phase pi = no (λ ())
dyn ==Phase prf = no (λ ())
dyn ==Phase dyn = yes refl

_<<_ : Phase -> Phase -> Set
all << all = ⊤
pi  << all = ⊤
pi  << pi  = ⊤
pi  << dyn = ⊤
prf << prf = ⊤
dyn << dyn = ⊤
_   << _   = ⊥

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


refl-<< : (p : Phase) -> p << p
refl-<< all = _
refl-<< pi  = _
refl-<< prf = _
refl-<< dyn = _

trans-<< : (p q r : Phase) -> p << q -> q << r -> p << r
trans-<< all all r x y = y
trans-<< all pi all x y = tt
trans-<< all pi pi x y = x
trans-<< all pi prf x y = y
trans-<< all pi dyn x y = x
trans-<< all prf all x y = tt
trans-<< all prf pi x y = y
trans-<< all prf prf x y = x
trans-<< all prf dyn x y = y
trans-<< all dyn all x y = tt
trans-<< all dyn pi x y = y
trans-<< all dyn prf x y = y
trans-<< all dyn dyn x y = x
trans-<< pi all all x y = tt
trans-<< pi all pi x y = tt
trans-<< pi all prf x y = y
trans-<< pi all dyn x y = tt
trans-<< pi pi r x y = y
trans-<< pi prf all x y = tt
trans-<< pi prf pi x y = tt
trans-<< pi prf prf x y = x
trans-<< pi prf dyn x y = tt
trans-<< pi dyn all x y = tt
trans-<< pi dyn pi x y = tt
trans-<< pi dyn prf x y = y
trans-<< pi dyn dyn x y = tt
trans-<< prf all all x y = x
trans-<< prf all pi x y = y
trans-<< prf all prf x y = tt
trans-<< prf all dyn x y = y
trans-<< prf pi all x y = x
trans-<< prf pi pi x y = x
trans-<< prf pi prf x y = tt
trans-<< prf pi dyn x y = x
trans-<< prf prf r x y = y
trans-<< prf dyn all x y = y
trans-<< prf dyn pi x y = y
trans-<< prf dyn prf x y = tt
trans-<< prf dyn dyn x y = x
trans-<< dyn all all x y = x
trans-<< dyn all pi x y = y
trans-<< dyn all prf x y = y
trans-<< dyn all dyn x y = tt
trans-<< dyn pi all x y = x
trans-<< dyn pi pi x y = x
trans-<< dyn pi prf x y = y
trans-<< dyn pi dyn x y = tt
trans-<< dyn prf all x y = y
trans-<< dyn prf pi x y = y
trans-<< dyn prf prf x y = x
trans-<< dyn prf dyn x y = tt
trans-<< dyn dyn r x y = y

left-mono : (p q r : Phase) -> p << q -> (r for p) << (r for q)
left-mono all all all = λ _ → tt
left-mono all all pi = λ _ → tt
left-mono all all prf = λ _ → tt
left-mono all all dyn = λ _ → tt
left-mono all pi r = λ ()
left-mono all prf r = λ ()
left-mono all dyn r = λ ()
left-mono pi all all = λ _ → tt
left-mono pi all pi = λ _ → tt
left-mono pi all prf = λ _ → tt
left-mono pi all dyn = λ _ → tt
left-mono pi pi all = λ _ → tt
left-mono pi pi pi = λ _ → tt
left-mono pi pi prf = λ _ → tt
left-mono pi pi dyn = λ _ → tt
left-mono pi prf r = λ ()
left-mono pi dyn all = λ _ → tt
left-mono pi dyn pi = λ _ → tt
left-mono pi dyn prf = λ _ → tt
left-mono pi dyn dyn = λ _ → tt
left-mono prf all r = λ ()
left-mono prf pi r = λ ()
left-mono prf prf all = λ _ → tt
left-mono prf prf pi = λ _ → tt
left-mono prf prf prf = λ _ → tt
left-mono prf prf dyn = λ _ → tt
left-mono prf dyn r = λ ()
left-mono dyn all r = λ ()
left-mono dyn pi r = λ ()
left-mono dyn prf r = λ ()
left-mono dyn dyn all = λ _ → tt
left-mono dyn dyn pi = λ _ → tt
left-mono dyn dyn prf = λ _ → tt
left-mono dyn dyn dyn = λ _ → tt

_<<?_ : Decidable _<<_
all <<? all = yes _
all <<? pi = no (\ ())
all <<? prf = no (\ ())
all <<? dyn = no (\ ())
pi <<? all = yes tt
pi <<? pi = yes tt
pi <<? prf = no (λ z → z)
pi <<? dyn = yes tt
prf <<? all = no (λ z → z)
prf <<? pi = no (λ z → z)
prf <<? prf = yes tt
prf <<? dyn = no (λ z → z)
dyn <<? all = no (λ z → z)
dyn <<? pi = no (λ z → z)
dyn <<? prf = no (λ z → z)
dyn <<? dyn = yes tt



data Exp (n : ℕ) : Set where
  var  : (i : Fin n) -> Exp n
  app  : (p : Phase)(f : Exp n)(s : Exp n) -> Exp n
  qua  : (p : Phase)(k : Exp n)(b : Exp (suc n)) -> Exp n
  con  : (h : Const) -> Exp n
  cast : (e : Exp n)(g : Exp n) -> Exp n
  lam  : (p : Phase)(k : Exp n)(b : Exp (suc n)) -> Exp n
  rfl  : (t : Exp n) -> Exp n
  kind : (g : Exp n) -> Exp n

  
data Cx (m : ℕ) : ℕ -> Set where
  nil    : Cx m m
  _,_at_ : {n : ℕ} -> Cx m n -> Exp n -> Phase -> Cx m (suc n)

_++_ : {m n p : ℕ} -> Cx m n -> Cx n p -> Cx m p
G ++ nil = G
G ++ D , k at p = (G ++ D) , k at p 

infixl 5 _++_


_==Exp_ : {n : ℕ} -> Decidable (_≡_ {A = Exp n})
t ==Exp e = {!-c!}



wkR : {m n : ℕ} -> (Fin m -> Fin n) -> Fin (suc m) -> Fin (suc n)
wkR = lift 1 

ren : {m n : ℕ} -> (Fin m -> Fin n) -> Exp m -> Exp n
ren r (var i) = var (r i)
ren r (app p f s) = app p (ren r f) (ren r s)
ren r (qua p k b) = qua p (ren r k) (ren (wkR r) b)
ren r (con h) = con h
ren r (cast e g) = cast (ren r e) (ren r g)
ren r (lam p k b) = lam p (ren r k) (ren (wkR r) b)
ren r (rfl e) = rfl (ren r e)
ren r (kind g) = kind (ren r g)

wk : {n : ℕ} -> Exp n -> Exp (suc n)
wk = ren suc



data Subs (n : ℕ) : ℕ -> Set where
  nil : Subs n n
  _,_ : {m : ℕ} -> Subs n m -> Exp n -> Subs n (suc m)


subsVar : {n m : ℕ} -> Subs n m -> Fin m -> Exp n
subsVar nil i = var i
subsVar (v , x) zero = x
subsVar (v , x) (suc i) = subsVar v i

{-
renSubs : {n n' m : ℕ} -> (r : Fin n -> Fin n') -> Subs n m -> Subs n' m
renSubs r nil = {!!}
renSubs r (v , x) = renSubs r v , ren r x
-}

wkSubs : {n m : ℕ}(k : ℕ) -> Subs n m -> Subs (k + n) (k + m)
wkSubs k nil = nil
wkSubs {n} {suc m} k (v , x) rewrite commsuc k m = wkSubs k v , ren (raise k) x

subsExp : {n m : ℕ} -> Subs n m -> Exp m -> Exp n
subsExp v (var i) = subsVar v i
subsExp v (app p e e₁) = app p (subsExp v e) (subsExp v e₁)
subsExp v (qua p e e₁) = qua p (subsExp v e) (subsExp (wkSubs 1 v) e₁)
subsExp v (con h) = con h
subsExp v (cast e e₁) = cast (subsExp v e) (subsExp v e₁)
subsExp v (lam p e e₁) = lam p (subsExp v e) (subsExp (wkSubs 1 v) e₁)
subsExp v (rfl e) = rfl (subsExp v e)
subsExp v (kind e) = kind (subsExp v e)

{-
subsCx : {m m' m'' p : ℕ} -> Subs m m' -> Cx m' m'' -> m'' ≡ p + m' -> Cx m (p + m)
subsCx nil G refl = G
subsCx {m} {suc m'} {p = p} (v , e) nil x = subsCx {p = p} v nil (cong Nat.pred (trans x (commsuc p m')))
subsCx {m} {suc m'} {p = l} (v , e) (G , k at p) x = {!? , ? at p!}
-}

cxLen : {m m' : ℕ} -> Cx m m' -> ℕ
cxLen nil = 0
cxLen (G , x at x₁) = suc (cxLen G)


wkSubsByCx : {m m' n : ℕ} -> Subs m m' -> (G : Cx m' n) -> Subs (cxLen G + m) n
wkSubsByCx v nil = v
wkSubsByCx v (G , k at p) = wkSubs 1 (wkSubsByCx v G)

subsCx : {m m' m'' : ℕ} -> Subs m m' -> (G : Cx m' m'') -> Cx m (cxLen G + m)
subsCx v nil = nil
subsCx v (G , k at p) = subsCx v G , subsExp (wkSubsByCx v G) k at p


{-
subsCx {m} {suc m'} {suc .m'} {p} (v , e) nil x = subsCx {p = p} v nil (cong Nat.pred (trans x (commsuc p m')))
subsCx (v , e) (G , x at x₁) x₂ = {!!}
-}

{-
subsCx {k = zero} v nil = {!!}
subsCx {k = suc l} v (G , k at p) = {!subsCx v G , subsExp (wkRSubs _ v) k at p!}
-}







substExp : {m n : ℕ} -> Exp m -> Fin n -> (Fin n -> Fin m) -> Exp n -> Exp m
substExp s i r (var j) with i ==Fin j
substExp s .j r (var j) | yes refl = s
substExp s i r (var j)  | no ¬p = var (r j)
substExp s i r (app p f t) = app p (substExp s i r f) (substExp s i r t)
substExp s i r (qua p k b) = qua p (substExp s i r k) (substExp (wk s) (suc i) (wkR r) b)
substExp s i r (con h) = con h
substExp s i r (cast t g) = cast (substExp s i r t) (substExp s i r g)
substExp s i r (lam p k b) = lam p (substExp s i r k) (substExp (wk s) (suc i) (wkR r) b )
substExp s i r (rfl e) = rfl (substExp s i r e)
substExp s i r (kind g) = kind (substExp s i r g)

[_/0] : {n : ℕ} -> Exp n -> Exp (suc n) -> Exp n
[ s /0] e = subsExp (nil , s) e

pattern * = con star
pattern eq k1 k2 t1 t2 = app dyn (app dyn (app all (app all (con twiddles) k1) k2) t1) t2


phaseOf : Const -> Phase
phaseOf star = all
phaseOf twiddles = all

typeOfConst : {n : ℕ} -> Const -> Exp n
typeOfConst star = con star
typeOfConst twiddles = qua all * (qua all * (qua dyn (var (suc zero)) (qua dyn (var (suc zero)) (con star))))

lookup : {n : ℕ} -> Cx 0 n -> Phase -> Fin n -> Maybe (Exp n)
lookup (G , t at ph) ps zero with ph <<? ps
... | yes _ = just (wk t)
... | no _ = nothing
lookup (G , t at ph) ps (suc i) with lookup G ps i
... | just u = just (wk u)
... | nothing = nothing

typeOf : {n : ℕ} -> Cx 0 n -> Phase -> Exp n -> Maybe (Exp n)
typeOf G ps (var i) = lookup G ps i
typeOf G ps (app ph f s) with typeOf G ps f | typeOf G (ph for ps) s
typeOf G ps (app ph f s) | just (qua ph' t u) | just t' with ph ==Phase ph' | t ==Exp t'
typeOf G ps (app ph f s) | just (qua ph' t u) | just t' | yes _ | yes _ = just ([ s /0] u)
typeOf G ps (app ph f s) | just (qua ph' t u) | just t' | _ | _ = nothing
typeOf G ps (app ph f s) | _ | _ = nothing
typeOf G all (qua ph t u) with typeOf G all t | typeOf (G , t at ph) all u
... | just * | just * = just *
... | _ | _ = nothing
typeOf G ps (qua ph t u) = nothing
typeOf G ps (con h) = just (typeOfConst h)
typeOf G ps (cast e g) with typeOf G ps e | typeOf G prf g
typeOf G ps (cast e g) | just t | just (eq * * t' u) with t ==Exp t'
typeOf G ps (cast e g) | just t | just (eq * * t' u) | yes _ = just u
typeOf G ps (cast e g) | just t | just (eq * * t' u) | no _ = nothing
typeOf G ps (cast e g) | _ | _ = nothing
typeOf G dyn (lam ph t e) with typeOf G all t | typeOf (G , t at ph) dyn e
... | just * | just u = just (qua ph t u)
... | _ | _ = nothing
typeOf G ps (lam ph t e) = nothing
typeOf G prf (rfl t) with typeOf G all t
... | just k = just (eq k k t t)
... | nothing = nothing
typeOf G ps  (rfl t) = nothing
typeOf G prf (kind g) with typeOf G prf g
... | just (eq k1 k2 _ _) = just (eq * * k1 k2)
... | _ = nothing
typeOf G ps  (kind g) = nothing


data _∋_:<_>_ : {n : ℕ} -> Cx 0 n -> Fin n -> Phase -> Exp n -> Set where
  top : forall {n}{G : Cx 0 n}{p k} -> (G , k at p) ∋ zero :< p > wk k
  pop : forall {n}{G : Cx 0 n}{p k p' k' i} -> G ∋ i :< p > k -> (G , k' at p') ∋ suc i :< p > wk k 

data _⊢_:<_>_ {n : ℕ} : Cx 0 n -> Exp n -> Phase -> Exp n -> Set where
  var : forall {G i p p' k} -> G ∋ i :< p > k -> p << p' -> G ⊢ var i :< p' > k
  app : forall {G p p' f s k b} ->
         G ⊢ f :< p' > qua p k b  ->  G ⊢ s :< p for p' > k  ->
         G ⊢ app p f s :< p' > [ s /0] b
  qua : forall {G k p b} -> 
         (G , k at p) ⊢ b :< all > *  ->
         G ⊢ qua p k b :< all > *
  con : forall {G h p k} ->
         phaseOf h << p -> typeOfConst h ≡ k ->
         G ⊢ con h :< p > k
  cast : forall {G e p g k k'} -> 
         G ⊢ e :< p > k  ->  G ⊢ g :< prf > eq * * k k'  ->
         G ⊢ cast e g :< p > k'
  lam : forall {G k p b t} -> 
         (G , k at p) ⊢ b :< dyn > t  ->
         G ⊢ lam p k b :< dyn > qua p k t

  kind : forall {G p gam k1 k2 t1 t2} ->
           G ⊢ gam :< prf > eq k1 k2 t1 t2  ->
           prf << p ->
           G ⊢ kind gam :< p > eq * * k1 k2


data _⊢_:s_ {m : ℕ}(G : Cx 0 m) : {n : ℕ} -> Subs m n -> Cx m n -> Set where
  nil : G ⊢ nil :s nil
  _,_ : forall {D v e p k} -> G ⊢ v :s D -> G ⊢ e :< p > k -> G ⊢ (v , e) :s (D , k at p)


subsExp-nil : {n : ℕ}(t : Exp n) -> subsExp nil t ≡ t
subsExp-nil {t} = {!!}



phase-weakening : forall {m}{G : Cx 0 m}{t k} p p' -> p << p'  ->
    G ⊢ t :< p > k  -> G ⊢ t :< p' > k
phase-weakening p p' p<<p' (var {p = p''} x y) = var x (trans-<< p'' p p' y p<<p')
phase-weakening p p' p<<p' (app {p = p''} P Q) = app (phase-weakening p p' p<<p' P) (phase-weakening (p'' for p) (p'' for p') (left-mono p p' p'' p<<p') Q)
phase-weakening .all all _ (qua P) = qua P
phase-weakening .all pi () (qua P)
phase-weakening .all prf () (qua P)
phase-weakening .all dyn () (qua P)
phase-weakening p p' p<<p' (con {h = h} x y) = con (trans-<< (phaseOf h) p p' x p<<p' ) y
phase-weakening p p' p<<p' (cast P Q) = cast (phase-weakening p p' p<<p' P) Q
phase-weakening .dyn all () (lam P)
phase-weakening .dyn pi () (lam P)
phase-weakening .dyn prf () (lam P)
phase-weakening .dyn dyn _ (lam P) = lam P
phase-weakening p p' p<<p' (kind P prf<<p) = kind P (trans-<< prf p p' prf<<p p<<p')


substitution-var : forall {m m' m''}{G : Cx 0 m}{D : Cx m m'}(G' : Cx m' m''){i p t v} ->
                G ⊢ v :s D  ->  (G ++ D ++ G') ∋ i :< p > t  -> 
                (G ++ subsCx v G') ⊢ subsVar (wkSubsByCx v G') i :< p > subsExp (wkSubsByCx v G') t
substitution-var {.m''} {.m''} {m''} {G} {nil} nil {p = p} {t = t} nil Q rewrite subsExp-nil t = var Q (refl-<< p)
substitution-var {n} {.(suc n)} {.(suc n)} {G} {D , k at p} nil (P , x) top = {!!}
substitution-var {n} {.(suc n)} {.(suc n)} {G} {D , k at p} nil (P , x) (pop Q) = {!substitution-var nil P Q!}
substitution-var (G' , x at .p) {.zero} {p} P top = {!!}
substitution-var (G' , x at x₁) P (pop Q) = {!!}


substitution : forall {m m' m''}{G : Cx 0 m}{D : Cx m m'}(G' : Cx m' m''){e p t v} ->
                G ⊢ v :s D  ->  (G ++ D ++ G') ⊢ e :< p > t  -> 
                (G ++ subsCx v G') ⊢ subsExp (wkSubsByCx v G') e :< p > subsExp (wkSubsByCx v G') t
substitution G' P (var Q le) = {!substitution-var G' P Q!}
substitution G' P (app Q R) = app {!substitution G' P Q!} {!!}
substitution G' P (qua Q) = qua (substitution (G' , _ at _) P Q)
substitution G' P (con to le) = con to {!!}
substitution G' P (cast Q R) = cast (substitution G' P Q) (substitution G' P R)
substitution G' P (lam Q) = lam (substitution (G' , _ at _) P Q)
substitution G' P (kind Q x) = kind (substitution G' P Q) {!!}
                

single-substitution : forall {m}{G : Cx 0 m}{p p' k e t r} ->
                      G ⊢ r :< p' > k ->
                      (G , k at p') ⊢ e :< p > t ->
                      G ⊢ subsExp (nil , r) e :< p > subsExp (nil , r) t 
single-substitution P = substitution nil (nil , P)


sanity : forall {n}{G : Cx 0 n}{e p k} -> G ⊢ e :< p > k -> G ⊢ k :< all > *
sanity (var P inj) = {!!}
sanity (app P Q) = {!!}
sanity (qua P) = con _ refl
sanity (con {h = star} p refl) = con _ refl
sanity (con {h = twiddles} p refl) = qua (qua (qua (qua (con _ refl))))
sanity (cast P Q) = {!!}
sanity (lam P) = qua (sanity P)
sanity (kind P x) = {!sanity P!}
-- = app (app (app (app (con _ refl) (con _ refl)) (con _ refl)) {!!}) {!!}


Alive : ℕ -> (phi : Exp 0)(gam : Exp 0) -> nil ⊢ gam :< prf > phi  -> Set
Alive 0 phi gam P = ⊤
Alive (suc k) (eq k1 k2 (con h) (con h')) gam P = h ≡ h'
Alive (suc k) (eq k1 k2 (app p1 f1 s1) (app p2 f2 s2)) gam P = p1 ≡ p2 × Alive k (eq * * k1 k2) (kind gam) (kind P {!!}) × {!!} × {!!} 
-- Alive k (eq * * k1 k2) × Alive (suc k) (eq {!!} {!!} f1 f2) × Alive (suc k) (eq {!!} {!!} s1 s2) 
Alive (suc k) (eq * * (qua dyn k1 b1) (qua dyn k2 b2)) gam P = Alive (suc k) (eq * * k1 k2) {!!} {!!} × {!!}
Alive (suc k) phi gam P = {!e!}


AlEq : ℕ -> Exp 0 -> Exp 0 -> Set
AlEq k t e = {!!}

Al : ℕ -> Exp 0 -> Set
Al 0 phi = ⊤
Al (suc k) (eq k1 k2 (con h) (con h')) = h ≡ h'
Al (suc k) (eq k1 k2 (app prf t1 e1) (app prf t2 e2)) = Al k (eq * * k1 k2) × AlEq (suc k) t1 t2 × {! !}
Al (suc k) (eq k1 k2 (app ph1 t1 u1) (app ph2 t2 u2)) = ph1 ≡ ph2 × Al k (eq * * k1 k2) × AlEq (suc k) t1 t2 × AlEq (suc k) u1 u2 
Al (suc k) (eq * * (qua dyn t1 u1) (qua dyn t2 u2)) = Al k (eq * * t1 t2) × Al k (eq * * ([ * /0] u1) ([ * /0] u2) )
Al (suc k) (eq * * (qua prf t1 u1) (qua prf t2 u2)) = {!!}
Al (suc k) (eq * * (qua pi t1 u1) (qua pi t2 u2)) = {!!}
Al (suc k) (eq * * (qua all t1 u1) (qua all t2 u2)) = {!!}
Al (suc k) (eq k1 k2 t1 t2) = {!!}
Al (suc k) phi = {!!}

AlFor : ℕ -> Exp 0 -> Exp 0 -> Set
AlFor k phi g = typeOf nil prf g ≡ just phi × Al k phi