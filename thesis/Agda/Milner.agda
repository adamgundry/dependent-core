module Milner where

open import Data.Maybe
open import Data.Nat
open import Data.Product
open import Data.Unit
open import Data.Empty

open import Function

open import Level

open import Relation.Binary.PropositionalEquality
open import Relation.Nullary


Nom = ℕ
One = ⊤



data Type : Set where
  _>>_ : (t u : Type) -> Type
  nat : Type

⟦_⟧Type : Type -> Set
⟦ t >> u ⟧Type = ⟦ t ⟧Type -> ⟦ u ⟧Type
⟦ nat ⟧Type = ℕ


data Scheme : Set where
  ty  : Type -> Scheme
  all : (Type -> Scheme) -> Scheme

⟦_⟧Scheme : Scheme -> Set
⟦ ty t ⟧Scheme  = ⟦ t ⟧Type
⟦ all f ⟧Scheme = (a : Type) -> ⟦ f a ⟧Scheme




data Cx : Set
data Ent (G : Cx) : Set
data TyVar : Cx -> Set
data Ty (G : Cx) : Set
data Sch (G : Cx) : Set

data Cx where
  nil : Cx
  _,_ : (G : Cx)(e : Ent G) -> Cx

data Ent G where
  ty : Ent G
  tm : (s : Sch G) -> Ent G
  semi : Ent G

data TyVar where
  top : forall {G} -> TyVar (G , ty)
  pop : forall {G e} -> TyVar G -> TyVar (G , e)

data Ty G where
  var  : (a : TyVar G) -> Ty G
  _>>_ : (t u : Ty G) -> Ty G
  nat  : Ty G

data Sch G where
  ty  : (t : Ty G) -> Sch G
  all : (s : Sch (G , ty)) -> Sch G


⟦_⟧Cx : Cx -> Set
⟦_⟧Ent : {G : Cx} -> Ent G -> ⟦ G ⟧Cx -> Set
⟦_⟧TyVar : {G : Cx} -> TyVar G -> ⟦ G ⟧Cx -> Type
⟦_⟧Ty : {G : Cx} -> Ty G -> ⟦ G ⟧Cx -> Type
⟦_⟧Sch : {G : Cx} -> Sch G -> ⟦ G ⟧Cx -> Scheme

⟦ nil ⟧Cx = One
⟦ G , e ⟧Cx = Σ ⟦ G ⟧Cx \ g -> ⟦ e ⟧Ent g

⟦ ty   ⟧Ent g = Type
⟦ tm s ⟧Ent g = ⟦ ⟦ s ⟧Sch g ⟧Scheme
⟦ semi ⟧Ent g = One

⟦ top   ⟧TyVar (g , A) = A
⟦ pop a ⟧TyVar (g , A) = ⟦ a ⟧TyVar g

⟦ var a  ⟧Ty g = ⟦ a ⟧TyVar g
⟦ t >> u ⟧Ty g = ⟦ t ⟧Ty g >> ⟦ u ⟧Ty g
⟦ nat    ⟧Ty g = nat

⟦ ty t  ⟧Sch g = ty (⟦ t ⟧Ty g)
⟦ all s ⟧Sch g = all \ a -> ⟦ s ⟧Sch (g , a)


data TmVar : (G : Cx) -> (⟦ G ⟧Cx -> Scheme) -> Set where
  top : forall {G s} -> TmVar (G , tm s) (⟦ s ⟧Sch ∘ proj₁)
  pop : forall {G s e} -> TmVar G s -> TmVar (G , e) (s ∘ proj₁)


data Tm (G : Cx) : (⟦ G ⟧Cx -> Scheme) -> Set where
  var : forall {s} -> 
            TmVar G s ->
            Tm G s
  lam : (t u : Ty G) -> 
            Tm (G , tm (ty t)) (Scheme.ty ∘ ⟦ u ⟧Ty ∘ proj₁) ->
            Tm G (\ g -> ty (⟦ t ⟧Ty g >> ⟦ u ⟧Ty g))
  app : forall {t u} ->
            Tm G (\ g -> ty (t g >> u g)) ->
            Tm G (ty ∘ t) ->
            Tm G (ty ∘ u)
  abs : forall {t : ⟦ G ⟧Cx -> Type -> Scheme} ->
            Tm (G , ty) (\ { (g , a) -> t g a }) ->
            Tm G (\ g -> all \ a -> t g a)
  ins : forall {t : ⟦ G ⟧Cx -> Type -> Scheme} ->
            Tm G (\ g -> all \ a -> t g a) -> 
            (u : Ty G) -> 
            Tm G (\ g -> t g (⟦ u ⟧Ty g))
  leT : forall {t} ->
            (s : Sch G) ->
            Tm G ⟦ s ⟧Sch ->
            Tm (G , tm s) (t ∘ proj₁) ->
            Tm G t
  val : ℕ -> Tm G (\ _ -> ty nat)
  


[[_]] : Sch nil -> Set
[[ t ]] = Tm nil (\ _ -> ⟦ t ⟧Sch tt)


idd : [[ ty (nat >> nat) ]]
idd = lam nat nat (var top)


two : [[ ty nat ]]
two = app idd (val 2)

polyid : [[ all (ty (var top >> var top)) ]]
polyid = abs (lam (var top) (var top) (var top))

polyapp : [[ ty nat ]]
polyapp = app (ins polyid nat) two

morefun : [[ ty (nat >> nat) ]]
morefun = leT (all (ty (var top >> var top))) polyid
              (app (ins (var top) (nat >> nat)) (ins (var top) nat))



⟦_⟧TmVar : forall {G s} -> TmVar G s -> (g : ⟦ G ⟧Cx) -> ⟦ s g ⟧Scheme
⟦ top   ⟧TmVar (_ , v) = v
⟦ pop x ⟧TmVar (g , _) = ⟦ x ⟧TmVar g

⟦_⟧Tm : forall {G s} -> Tm G s -> (g : ⟦ G ⟧Cx) -> ⟦ s g ⟧Scheme
⟦ var x     ⟧Tm g = ⟦ x ⟧TmVar g
⟦ lam t u b ⟧Tm g = \ x -> ⟦ b ⟧Tm (g , x)
⟦ app f s   ⟧Tm g = ⟦ f ⟧Tm g (⟦ s ⟧Tm g)
⟦ abs b     ⟧Tm g = \ a -> ⟦ b ⟧Tm (g , a)
⟦ ins f u   ⟧Tm g = ⟦ f ⟧Tm g (⟦ u ⟧Ty g)
⟦ leT s t b ⟧Tm g = ⟦ b ⟧Tm (g , ⟦ t ⟧Tm g)
⟦ val v     ⟧Tm g = v



substTm : forall {G s u} -> Tm (G , tm s) (u ∘ proj₁) -> Tm G ⟦ s ⟧Sch -> Tm G u
substTm t v = {!!}


substTmTy : forall {G s} -> Tm (G , ty) s -> (u : Ty G) -> Tm G (\ g -> s (g , ⟦ u ⟧Ty g))
substTmTy t u = {!!}



cast : forall {s t} -> Tm nil (\ _ -> s) -> s ≡ t -> Tm nil (\ _ -> t)
cast x refl = x

unty : forall {s s' t t'} -> Scheme.ty (s >> s') ≡ ty (t >> t') ->
                             Scheme.ty s ≡ ty t × Scheme.ty s' ≡ ty t'
unty refl = refl , refl

unall : forall {a b} -> Scheme.all a ≡ all b -> a ≡ b
unall refl = refl

cong$ : forall {A : Set}{B : A -> Set}{f g : (a : A) -> B a}{x} -> f ≡ g -> f x ≡ g x
cong$ refl = refl


step : forall {s} -> Tm nil s -> Tm nil s

step-app : forall {s : One -> Scheme}{a b : One -> Type} ->
              Tm nil s -> Tm nil (ty ∘ a) -> s ≡ (\ g -> ty (a g >> b g)) ->
              Tm nil (\ g -> ty (b g))
step-app (lam t u b) r p =
  let p0 , p1 = unty (cong$ p)
  in cast (substTm {s = ty t} {u = \ _ -> ty (⟦ u ⟧Ty _)} b (cast r (sym p0))) p1
step-app t u p = app (cast (step t) (cong$ p)) u

step-ins : forall {s : One -> Scheme}{a : Type -> Scheme} ->
              Tm nil s -> (u : Ty nil) -> s ≡ (\ _ -> all a) ->
              Tm nil (\ _ -> a (⟦ u ⟧Ty _))
step-ins (abs b) u p = cast (substTmTy b u) (cong$ (unall (cong$ p)))
step-ins t u p = ins (cast t (cong (\ x -> x tt) p)) u

step (app f s) = step-app f s refl
step (ins f u) = step-ins f u refl
step t = t