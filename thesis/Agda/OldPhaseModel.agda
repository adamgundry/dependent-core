data Phase : Set where
  prf all pi dyn : Phase

phaseElim : {P : Phase -> Set} -> P prf -> P all -> P pi -> P dyn ->
            (p : Phase) -> P p
phaseElim pprf pall ppi pdyn prf = pprf
phaseElim pprf pall ppi pdyn all = pall
phaseElim pprf pall ppi pdyn pi = ppi
phaseElim pprf pall ppi pdyn dyn = pdyn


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

_<_ : Phase -> Phase -> Set
prf < prf = One
prf < all = One
prf < pi = Zero
prf < dyn = Zero
all < prf = Zero
all < all = One
all < pi = Zero
all < dyn = Zero
pi < prf = Zero
pi < all = One
pi < pi = One
pi < dyn = One
dyn < prf = Zero
dyn < all = Zero
dyn < pi = Zero
dyn < dyn = One

_===_ : Phase -> Phase -> Set
prf === prf = One
prf === all = Zero
prf === pi  = Zero
prf === dyn = Zero
all === prf = Zero
all === all = One
all === pi  = Zero
all === dyn = Zero
pi  === prf = Zero
pi  === all = Zero
pi  === pi  = One
pi  === dyn = Zero
dyn === prf = Zero
dyn === all = Zero
dyn === pi  = Zero
dyn === dyn = One

_/==_ : Phase -> Phase -> Set
prf /== prf = Zero
prf /== all = One
prf /== pi  = One
prf /== dyn = One
all /== prf = One
all /== all = Zero
all /== pi  = One
all /== dyn = One
pi  /== prf = One
pi  /== all = One
pi  /== pi  = Zero
pi  /== dyn = One
dyn /== prf = One
dyn /== all = One
dyn /== pi  = One
dyn /== dyn = Zero


infix 5 _<_ _===_ _/==_


reflexive  : (p : Phase)     -> p < p
transitive : (p q r : Phase) -> p < q -> q < r -> p < r
left-mono  : (p q r : Phase) -> p < q -> (p for r) < (q for r)
right-mono : (p q r : Phase) -> p < q -> (r for p) < (r for q)
idempotent : (p : Phase)     -> p for p == p 
assoc      : (p q r : Phase) -> p for (q for r) == (p for q) for r
for-dyn-id : (p : Phase)     -> p for dyn == p
all-top    : (p : Phase)     -> all < p -> all === p
absorbs2   : (p q r : Phase) -> q /== dyn -> p for q < p for (r for q)

not-foo : NOT ((p q : Phase) -> q /== dyn -> q < p for q)
not-foo f = f prf all tt

not-absorbs : NOT ((p q r : Phase) -> p for q < p for (r for q))
not-absorbs f = f dyn dyn prf

{-
reflexive p = {!-c!}
transitive p q r x y = {!-c!}
left-mono p q r x = {!-c!}
right-mono p q r x = {!-c!}
idempotent p = {!-c!}
assoc p q r = {!-c!}
for-dyn-id p = {!-c!}
all-top p x = {!-c!}
absorbs2 p q r x = {!-c!}
-}

reflexive prf = tt
reflexive all = tt
reflexive pi = tt
reflexive dyn = tt
transitive prf prf r x y = y
transitive prf all prf x y = tt
transitive prf all all x y = tt
transitive prf all pi x y = y
transitive prf all dyn x y = y
transitive prf pi prf x y = tt
transitive prf pi all x y = tt
transitive prf pi pi x y = x
transitive prf pi dyn x y = x
transitive prf dyn prf x y = tt
transitive prf dyn all x y = tt
transitive prf dyn pi x y = y
transitive prf dyn dyn x y = x
transitive all prf prf x y = x
transitive all prf all x y = tt
transitive all prf pi x y = y
transitive all prf dyn x y = y
transitive all all r x y = y
transitive all pi prf x y = y
transitive all pi all x y = tt
transitive all pi pi x y = x
transitive all pi dyn x y = x
transitive all dyn prf x y = y
transitive all dyn all x y = tt
transitive all dyn pi x y = y
transitive all dyn dyn x y = x
transitive pi prf prf x y = x
transitive pi prf all x y = tt
transitive pi prf pi x y = tt
transitive pi prf dyn x y = tt
transitive pi all prf x y = y
transitive pi all all x y = tt
transitive pi all pi x y = tt
transitive pi all dyn x y = tt
transitive pi pi r x y = y
transitive pi dyn prf x y = y
transitive pi dyn all x y = tt
transitive pi dyn pi x y = tt
transitive pi dyn dyn x y = tt
transitive dyn prf prf x y = x
transitive dyn prf all x y = x
transitive dyn prf pi x y = y
transitive dyn prf dyn x y = tt
transitive dyn all prf x y = y
transitive dyn all all x y = x
transitive dyn all pi x y = y
transitive dyn all dyn x y = tt
transitive dyn pi prf x y = y
transitive dyn pi all x y = x
transitive dyn pi pi x y = x
transitive dyn pi dyn x y = tt
transitive dyn dyn r x y = y
left-mono prf prf r x = tt
left-mono prf all r x = tt
left-mono prf pi prf x = tt
left-mono prf pi all x = tt
left-mono prf pi pi x = x
left-mono prf pi dyn x = x
left-mono prf dyn prf x = tt
left-mono prf dyn all x = tt
left-mono prf dyn pi x = x
left-mono prf dyn dyn x = x
left-mono all prf r x = x
left-mono all all r x = tt
left-mono all pi prf x = tt
left-mono all pi all x = tt
left-mono all pi pi x = x
left-mono all pi dyn x = x
left-mono all dyn prf x = tt
left-mono all dyn all x = tt
left-mono all dyn pi x = x
left-mono all dyn dyn x = x
left-mono pi prf prf x = x
left-mono pi all prf x = tt
left-mono pi pi prf x = tt
left-mono pi dyn prf x = tt
left-mono pi prf all x = x
left-mono pi all all x = tt
left-mono pi pi all x = tt
left-mono pi dyn all x = tt
left-mono pi prf pi x = x
left-mono pi all pi x = tt
left-mono pi pi pi x = tt
left-mono pi dyn pi x = tt
left-mono pi prf dyn x = x
left-mono pi all dyn x = tt
left-mono pi pi dyn x = tt
left-mono pi dyn dyn x = tt
left-mono dyn prf prf x = x
left-mono dyn all prf x = tt
left-mono dyn pi prf x = tt
left-mono dyn dyn prf x = tt
left-mono dyn prf all x = x
left-mono dyn all all x = tt
left-mono dyn pi all x = tt
left-mono dyn dyn all x = tt
left-mono dyn prf pi x = x
left-mono dyn all pi x = tt
left-mono dyn pi pi x = tt
left-mono dyn dyn pi x = tt
left-mono dyn prf dyn x = x
left-mono dyn all dyn x = x
left-mono dyn pi dyn x = x
left-mono dyn dyn dyn x = tt
right-mono p q prf x = tt
right-mono p q all x = tt
right-mono prf prf pi x = tt
right-mono prf all pi x = tt
right-mono prf pi pi x = x
right-mono prf dyn pi x = x
right-mono all prf pi x = tt
right-mono all all pi x = tt
right-mono all pi pi x = x
right-mono all dyn pi x = x
right-mono pi prf pi x = tt
right-mono pi all pi x = tt
right-mono pi pi pi x = tt
right-mono pi dyn pi x = tt
right-mono dyn prf pi x = tt
right-mono dyn all pi x = tt
right-mono dyn pi pi x = tt
right-mono dyn dyn pi x = tt
right-mono prf prf dyn x = tt
right-mono prf all dyn x = tt
right-mono prf pi dyn x = x
right-mono prf dyn dyn x = x
right-mono all prf dyn x = tt
right-mono all all dyn x = tt
right-mono all pi dyn x = x
right-mono all dyn dyn x = x
right-mono pi prf dyn x = tt
right-mono pi all dyn x = tt
right-mono pi pi dyn x = tt
right-mono pi dyn dyn x = tt
right-mono dyn prf dyn x = x
right-mono dyn all dyn x = x
right-mono dyn pi dyn x = x
right-mono dyn dyn dyn x = tt
idempotent prf = refl
idempotent all = refl
idempotent pi = refl
idempotent dyn = refl
assoc prf q r = refl
assoc all q r = refl
assoc pi prf r = refl
assoc pi all r = refl
assoc pi pi prf = refl
assoc pi pi all = refl
assoc pi pi pi = refl
assoc pi pi dyn = refl
assoc pi dyn prf = refl
assoc pi dyn all = refl
assoc pi dyn pi = refl
assoc pi dyn dyn = refl
assoc dyn prf r = refl
assoc dyn all r = refl
assoc dyn pi prf = refl
assoc dyn pi all = refl
assoc dyn pi pi = refl
assoc dyn pi dyn = refl
assoc dyn dyn prf = refl
assoc dyn dyn all = refl
assoc dyn dyn pi = refl
assoc dyn dyn dyn = refl
for-dyn-id prf = refl
for-dyn-id all = refl
for-dyn-id pi = refl
for-dyn-id dyn = refl
all-top prf x = x
all-top all x = tt
all-top pi x = x
all-top dyn x = x
absorbs2 prf q r x = tt
absorbs2 all q r x = tt
absorbs2 pi prf prf x = tt
absorbs2 pi prf all x = tt
absorbs2 pi prf pi x = tt
absorbs2 pi prf dyn x = tt
absorbs2 pi all prf x = tt
absorbs2 pi all all x = tt
absorbs2 pi all pi x = tt
absorbs2 pi all dyn x = tt
absorbs2 pi pi prf x = tt
absorbs2 pi pi all x = tt
absorbs2 pi pi pi x = tt
absorbs2 pi pi dyn x = tt
absorbs2 pi dyn prf x = tt
absorbs2 pi dyn all x = tt
absorbs2 pi dyn pi x = tt
absorbs2 pi dyn dyn x = tt
absorbs2 dyn prf prf x = tt
absorbs2 dyn prf all x = tt
absorbs2 dyn prf pi x = tt
absorbs2 dyn prf dyn x = tt
absorbs2 dyn all prf x = tt
absorbs2 dyn all all x = tt
absorbs2 dyn all pi x = tt
absorbs2 dyn all dyn x = tt
absorbs2 dyn pi prf x = tt
absorbs2 dyn pi all x = tt
absorbs2 dyn pi pi x = tt
absorbs2 dyn pi dyn x = tt
absorbs2 dyn dyn prf x = x
absorbs2 dyn dyn all x = x
absorbs2 dyn dyn pi x = x
absorbs2 dyn dyn dyn x = tt
