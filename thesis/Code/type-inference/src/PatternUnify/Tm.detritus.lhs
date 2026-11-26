> fvrigs :: Tm -> Set Nom
> fvrigs (L (B _ t))        = fvrigs t
> fvrigs (C c)              = foldMap fvrigs c
> fvrigs (Pi _S (B _ _T))   = fvrigs _S `union` fvrigs _T
> fvrigs (Sig _S (B _ _T))  = fvrigs _S `union` fvrigs _T
> fvrigs (N (V x _) e)      = singleton x `union` foldMap (foldMapElim fvrigs) e
> fvrigs (N (M _) _)        = Set.empty

> fmvsrigs :: Tm -> Set Nom
> fmvsrigs (L (B _ t))        = fmvsrigs t
> fmvsrigs (C c)              = foldMap fmvsrigs c
> fmvsrigs (Pi _S (B _ _T))   = fmvsrigs _S `union` fmvsrigs _T
> fmvsrigs (Sig _S (B _ _T))  = fmvsrigs _S `union` fmvsrigs _T
> fmvsrigs (N (V _ _) _)      = Set.empty
> fmvsrigs (N (M alpha) _)    = singleton alpha
