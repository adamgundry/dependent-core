module Chapter1Examples where


comp : (A : Set)(B : A -> Set)(C : (a : A) -> B a -> Set)
     (g : (a : A)(b : B a) -> C a b)
     (f : (a : A) -> B a)
     (a : A) -> C a (f a)
comp A B C g f x = g x (f x)