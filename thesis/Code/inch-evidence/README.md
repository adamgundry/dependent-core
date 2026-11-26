inch-evidence
=============

This is a simple type-checker for the Inch evidence language, which extends System FC (the core language at the heart of GHC) with Π-types and integer constraints.  It is very simple: the program reads an evidence language file from standard input, type-checks and pretty-prints it.  Error reporting is mostly awful. 

Like FC, the definitional equality of the Inch evidence language is just alpha-equivalence, so explicit casts are required when changing the type of a term.  


Extensions to System FC
-----------------------

* Kinds and types are identified (with `* : *`) like in [Down with kinds](http://www.seas.upenn.edu/%7Esweirich/papers/nokinds-extended.pdf)

* Rather than separating quantification, abstraction and application forms for terms, types, kinds and coercions, the common notion of "phase" is factored out; similarly, instead of many typing/kinding judgments there is a single typing judgment annotated with its phase

* Π-types are added as a new "shared" phase, being the intersection of the static "forall" phase (things that may appear in types) with the dynamic "arrow" phase (things that may be computed at runtime)

* Case analysis may occur at the type level, but lambda-abstractions may not, so the language of types is still essentially first-order; normal type application is injective

* Recursive parameterised definitions are supported, but must be fully applied

* A coercion constructor `step e` proves `e ~ e'` if `e` reduces to `e'` in one step; this allows the computational behaviour of shared terms to be reflected at the type level

* A new kind `Integer` for type-level integers, with addition, subtraction, multiplication and exponentiation operations

* A coercion constructor `ring m n` which proves `m ~ n` provided they are equivalent up to the ring axioms


Example
-------

Here is the traditional example of vector append:

    data Vec (a :all *)(m :all Integer) : * where
        { Nil  (q :prf m ~ 0)
        ; Cons (m' :all Integer)(q :prf m ~ 1 + m')(x :dyn a)(xs :dyn Vec a m')
        }     
    ;
    let pi rec append (a :all *)(m :all Integer)(n :all Integer)
                      (xs :pi Vec a m)(ys :pi Vec a n) : Vec a (m + n) = 
        case xs of
            { Nil (q :prf m ~ 0) ->
                ys |> (cong$ (refl (Vec a)) (ring n (0 + n) ;; (cong+ (sym q) (refl n))))
            ; Cons (m' :all Integer)(q :prf m ~ 1 + m')(x :pi a)(xs' :pi Vec a m') ->
                (Cons a (m + n) (m' + n) (cong+ q (refl n) ;; ring ((1 + m') + n) (1 + (m' + n)))
                    x (append a m' n xs' ys))
            }

Note that every variable binding is annotated with its phase:

* `all` for static stuff, including types 

* `prf` for proofs (coercions), which are guaranteed to be consistent

* `dyn` for dynamic runtime data

* `pi` for shared data that may appear in types but is available at runtime

Things at phases `all` and `prf` can be erased at runtime, whereas `dyn` and `pi` are kept around.


Contact
-------

Adam Gundry, adam.gundry@strath.ac.uk