module Chapter5Examples where

data Nat : Set where
  Zero  : Nat
  Suc   : Nat -> Nat

_+_ : Nat -> Nat -> Nat
Zero   + n = n
Suc m  + n = Suc (m + n)

data Vec (A : Set) : Nat -> Set where
  Nil   : Vec A Zero
  Cons  : forall {n} -> A -> Vec A n -> Vec A (Suc n)

_++_ : forall {A m n} -> Vec A m -> Vec A n -> Vec A (m + n)
Nil        ++ ys = ys
Cons x xs  ++ ys = Cons x (xs ++ ys)



reverse : forall {A m} -> Vec A m -> Vec A m
reverse xs = {!help xs Nil!}
  where
    help : forall {A m n} -> Vec A m -> Vec A n -> Vec A (m + n)
    help Nil          ys = ys
    help (Cons x xs)  ys = {!help xs (Cons x ys)!}
