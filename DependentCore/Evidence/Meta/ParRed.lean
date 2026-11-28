import DependentCore.Evidence.Meta.Erase

/-!
# Parallel reduction of erased types

Parallel reduction `t ⇒ t'` on erased expressions (`Erased`): reduction under
all constructors, contraction of `case` and `dcase` on applied data constructors,
and unfolding of function definitions (the first definition of the function in
the signature).  It is confluent (by the method of complete developments), so
joinability (`Join`) is an equivalence relation.

There is no β-rule: abstractions cannot occur in types, so it is not needed to
simulate reduction of types.
-/

namespace DependentCore.Evidence

/-! ## Auxiliary definitions -/

/-- The first definition of the function `F` in the signature. -/
def Sig.fndef? : Sig → Name → Option (Tele × Tm)
  | [], _ => none
  | .fndef _ F' Δ _ t :: S, F => if F' = F then some (Δ, t) else Sig.fndef? S F
  | _ :: S, F => Sig.fndef? S F

/-- The substitution `[δ/Δ]` for a closed body: variables beyond `δ` are mapped
to `□`. -/
def Vec.toSubstC : Vec → Nat → Tm
  | .nil, _ => .hole
  | .snoc _ t, 0 => t
  | .snoc v _, i + 1 => v.toSubstC i

/-- A telescope all of whose types are `□`. -/
def Tele.IsShape : Tele → Prop
  | .nil => True
  | .snoc Δ _ κ => Δ.IsShape ∧ κ = .hole

/-! ## Erased expressions -/

mutual

/-- Expressions in the image of erasure: no casts or coercion evidence, and
abstractions and case branches are annotated with `□`. -/
inductive Erased : Tm → Prop
  | var (i : Nat) : Erased (.var i)
  | rigid (h : Head) : Erased (.rigid h)
  | app {f s : Tm} (p : Phase) : Erased f → Erased s → Erased (.app f p s)
  | quant {κ τ : Tm} (p : Phase) : Erased κ → Erased τ → Erased (.quant p κ τ)
  | lam {b : Tm} (p : Phase) : Erased b → Erased (.lam p .hole b)
  | fn {δ : Vec} (F : Name) : ErasedVec δ → Erased (.fn F δ)
  | case {s : Tm} {as : Alts} (d : CaseKind) : Erased s → ErasedAlts as → Erased (.case d s as)

inductive ErasedVec : Vec → Prop
  | nil : ErasedVec .nil
  | snoc {v : Vec} {t : Tm} : ErasedVec v → Erased t → ErasedVec (.snoc v t)

inductive ErasedAlts : Alts → Prop
  | nil : ErasedAlts .nil
  | cons {K : Name} {Δ : Tele} {b : Tm} {as : Alts} :
      Δ.IsShape → Erased b → ErasedAlts as → ErasedAlts (.cons (.mk K Δ b) as)

end

/-! ## Parallel reduction -/

mutual

/-- Parallel reduction `t ⇒ t'`. -/
inductive PR (S : Sig) : Tm → Tm → Prop
  | var (i : Nat) : PR S (.var i) (.var i)
  | rigid (h : Head) : PR S (.rigid h) (.rigid h)
  | app {f f' s s' : Tm} (p : Phase) : PR S f f' → PR S s s' → PR S (.app f p s) (.app f' p s')
  | quant {κ κ' τ τ' : Tm} (p : Phase) :
      PR S κ κ' → PR S τ τ' → PR S (.quant p κ τ) (.quant p κ' τ')
  | lam {b b' : Tm} (p : Phase) (κ : Tm) : PR S b b' → PR S (.lam p κ b) (.lam p κ b')
  | fn {δ δ' : Vec} (F : Name) : PRVec S δ δ' → PR S (.fn F δ) (.fn F δ')
  | case {s s' : Tm} {as as' : Alts} (d : CaseKind) :
      PR S s s' → PRAlts S as as' → PR S (.case d s as) (.case d s' as')
  | caseR {s : Tm} {as : Alts} {K : Name} {l : List (Phase × Tm)} {Δ : Tele} {b b' : Tm}
      {δ' : Vec} :
      s.headArgs = (.rigid (.con K), l) → as.find? K = some (Δ, b) → Δ.length ≤ l.length →
      PR S b b' → PRVec S (Vec.ofList ((l.drop (l.length - Δ.length)).map Prod.snd)) δ' →
      PR S (.case .case s as) (b'.subst δ'.toSubst)
  | dcaseR {s : Tm} {as : Alts} {K : Name} {l : List (Phase × Tm)} {Δ : Tele} {b b' : Tm}
      {δ' : Vec} :
      s.headArgs = (.rigid (.con K), l) → as.find? K = some (Δ, b) →
      1 ≤ Δ.length → Δ.length ≤ l.length + 1 →
      PR S b b' → PRVec S (Vec.ofList ((l.drop (l.length + 1 - Δ.length)).map Prod.snd)) δ' →
      PR S (.case .dcase s as) (b'.subst (Vec.snoc δ' .hole).toSubst)
  | defn {F : Name} {δ δ' : Vec} {Δ : Tele} {t : Tm} :
      S.fndef? F = some (Δ, t) → δ.length = Δ.length → PRVec S δ δ' →
      PR S (.fn F δ) ((t.erase S).subst δ'.toSubstC)

inductive PRVec (S : Sig) : Vec → Vec → Prop
  | nil : PRVec S .nil .nil
  | snoc {v v' : Vec} {t t' : Tm} : PRVec S v v' → PR S t t' → PRVec S (.snoc v t) (.snoc v' t')

inductive PRAlts (S : Sig) : Alts → Alts → Prop
  | nil : PRAlts S .nil .nil
  | cons {K : Name} {Δ : Tele} {b b' : Tm} {as as' : Alts} :
      PR S b b' → PRAlts S as as' → PRAlts S (.cons (.mk K Δ b) as) (.cons (.mk K Δ b') as')

end

/-- Pointwise parallel reduction of the arguments of an application spine. -/
inductive ArgsPR (S : Sig) : List (Phase × Tm) → List (Phase × Tm) → Prop
  | nil : ArgsPR S [] []
  | cons {p : Phase} {a a' : Tm} {l l' : List (Phase × Tm)} :
      PR S a a' → ArgsPR S l l' → ArgsPR S ((p, a) :: l) ((p, a') :: l')

/-! ## Syntactic lemmas -/

theorem Tm.apps_headArgs : ∀ t : Tm, Tm.apps t.headArgs.1 t.headArgs.2 = t
  | .app f p s => by
    simp only [Tm.headArgs, Tm.apps_concat]
    rw [Tm.apps_headArgs f]
  | .var _ => rfl
  | .quant .. => rfl
  | .rigid _ => rfl
  | .fn .. => rfl
  | .cast .. => rfl
  | .lam .. => rfl
  | .case .. => rfl
  | .ax _ => rfl
  | .resp .. => rfl
  | .left _ => rfl
  | .right _ => rfl
  | .congApp .. => rfl
  | .congAppPrf .. => rfl
  | .congQuant .. => rfl
  | .congCase .. => rfl
  | .inst .. => rfl
  | .instPrf .. => rfl
  | .coh .. => rfl
  | .kind _ => rfl
  | .step _ => rfl

theorem Tm.headArgs_rigid {t : Tm} {h : Head} {l : List (Phase × Tm)}
    (e : t.headArgs = (.rigid h, l)) : t = Tm.apps (.rigid h) l := by
  rw [← Tm.apps_headArgs t, e]

theorem Tm.headArgs_apps_rigid (h : Head) (l : List (Phase × Tm)) :
    (Tm.apps (.rigid h) l).headArgs = (.rigid h, l) := by
  simp [Tm.headArgs_apps, Tm.headArgs]

theorem Tm.headArgs_subst_rigid {t : Tm} {h : Head} {l : List (Phase × Tm)} (σ : Nat → Tm)
    (e : t.headArgs = (.rigid h, l)) :
    (t.subst σ).headArgs = (.rigid h, l.map fun a => (a.1, a.2.subst σ)) := by
  rw [Tm.headArgs_rigid e, Tm.apps_subst]; exact Tm.headArgs_apps_rigid _ _

theorem Tm.headArgs_ren_rigid {t : Tm} {h : Head} {l : List (Phase × Tm)} (ρ : Nat → Nat)
    (e : t.headArgs = (.rigid h, l)) :
    (t.ren ρ).headArgs = (.rigid h, l.map fun a => (a.1, a.2.ren ρ)) := by
  rw [Tm.headArgs_rigid e, Tm.apps_ren]; exact Tm.headArgs_apps_rigid _ _

theorem Vec.ofList_ren (ρ : Nat → Nat) (l : List Tm) :
    (Vec.ofList l).ren ρ = Vec.ofList (l.map (Tm.ren ρ)) := by
  rw [Vec.ren_eq_subst, Vec.ofList_subst]
  congr 1; apply List.map_congr_left; intro t _; rw [Tm.ren_eq_subst]

theorem Tm.toSubst_ren (t : Tm) (δ : Vec) (ρ : Nat → Nat) :
    (t.subst δ.toSubst).ren ρ = (t.ren (upRenN δ.length ρ)).subst (δ.ren ρ).toSubst := by
  rw [Tm.ren_eq_subst, Tm.toSubst_subst, upSubN_varRen, ← Tm.ren_eq_subst, ← Vec.ren_eq_subst]

theorem Vec.toSubstC_subst_at (σ : Nat → Tm) : ∀ (δ : Vec) (i : Nat),
    (δ.toSubstC i).subst σ = (δ.subst σ).toSubstC i
  | .nil, _ => rfl
  | .snoc _ _, 0 => rfl
  | .snoc δ _, i + 1 => Vec.toSubstC_subst_at σ δ i

theorem Vec.toSubstC_subst (δ : Vec) (σ : Nat → Tm) :
    Tm.subst σ ∘ δ.toSubstC = (δ.subst σ).toSubstC :=
  funext fun i => Vec.toSubstC_subst_at σ δ i

theorem Tm.toSubstC_subst (t : Tm) (δ : Vec) (σ : Nat → Tm) :
    (t.subst δ.toSubstC).subst σ = t.subst (δ.subst σ).toSubstC := by
  rw [Tm.subst_subst, Vec.toSubstC_subst]

theorem Tm.toSubstC_ren (t : Tm) (δ : Vec) (ρ : Nat → Nat) :
    (t.subst δ.toSubstC).ren ρ = t.subst (δ.ren ρ).toSubstC := by
  rw [Tm.ren_eq_subst, Tm.toSubstC_subst, ← Vec.ren_eq_subst]

theorem Alts.find?_ren (ρ : Nat → Nat) (K : Name) {as : Alts} {Δ : Tele} {b : Tm}
    (h : as.find? K = some (Δ, b)) :
    (as.ren ρ).find? K = some (Δ.ren ρ, b.ren (upRenN Δ.length ρ)) := by
  have := Alts.find?_subst (Tm.var ∘ ρ) K as h
  rw [Alts.ren_eq_subst, this, ← Tele.ren_eq_subst, upSubN_varRen, ← Tm.ren_eq_subst]

theorem Vec.ofList_drop_ren (ρ : Nat → Nat) (l : List (Phase × Tm)) (k : Nat) :
    (Vec.ofList ((l.drop k).map Prod.snd)).ren ρ =
      Vec.ofList (((l.map fun a => (a.1, a.2.ren ρ)).drop k).map Prod.snd) := by
  rw [Vec.ofList_ren]; congr 1; simp [List.map_drop, List.map_map, Function.comp_def]

theorem Vec.ofList_drop_subst (σ : Nat → Tm) (l : List (Phase × Tm)) (k : Nat) :
    (Vec.ofList ((l.drop k).map Prod.snd)).subst σ =
      Vec.ofList (((l.map fun a => (a.1, a.2.subst σ)).drop k).map Prod.snd) := by
  rw [Vec.ofList_subst]; congr 1; simp [List.map_drop, List.map_map, Function.comp_def]

/-! ## Renaming -/

theorem PRVec.length {S : Sig} : ∀ {v v' : Vec}, PRVec S v v' → v'.length = v.length
  | _, _, .nil => rfl
  | _, _, .snoc h₁ _ => by simp [Vec.length, PRVec.length h₁]

theorem Vec.length_ren' (ρ : Nat → Nat) (v : Vec) : (v.ren ρ).length = v.length := by
  rw [Vec.ren_eq_subst, Vec.length_subst]

theorem drop_length_eq {l : List (Phase × Tm)} {n : Nat} (h : n ≤ l.length) :
    (Vec.ofList ((l.drop (l.length - n)).map Prod.snd)).length = n := by
  simp; omega

mutual

theorem PR.ren {S : Sig} : ∀ {t t' : Tm}, PR S t t' → ∀ ρ : Nat → Nat, PR S (t.ren ρ) (t'.ren ρ)
  | _, _, .var _, _ => .var _
  | _, _, .rigid h, _ => .rigid h
  | _, _, .app p h₁ h₂, ρ => .app p (h₁.ren ρ) (h₂.ren ρ)
  | _, _, .quant p h₁ h₂, ρ => .quant p (h₁.ren ρ) (h₂.ren (upRen ρ))
  | _, _, .lam p _ h, ρ => .lam p _ (h.ren (upRen ρ))
  | _, _, .fn F h, ρ => .fn F (h.ren ρ)
  | _, _, .case d h₁ h₂, ρ => .case d (h₁.ren ρ) (h₂.ren ρ)
  | _, _, .caseR (K := K) (l := l) (Δ := Δ) (δ' := δ') e hf hl hb hv, ρ => by
    have hδ : δ'.length = Δ.length := by rw [hv.length]; exact drop_length_eq hl
    rw [Tm.toSubst_ren, hδ]
    have hv' := hv.ren ρ
    rw [Vec.ofList_drop_ren] at hv'
    refine .caseR (Tm.headArgs_ren_rigid ρ e) (Alts.find?_ren ρ K hf) (by simpa using hl)
      (hb.ren _) ?_
    simpa using hv'
  | _, _, .dcaseR (K := K) (l := l) (Δ := Δ) (δ' := δ') e hf h₁ hl hb hv, ρ => by
    have hδ : (Vec.snoc δ' Tm.hole).length = Δ.length := by
      rw [Vec.length, hv.length, Vec.length_ofList]; simp; omega
    rw [Tm.toSubst_ren, hδ]
    have hv' := hv.ren ρ
    rw [Vec.ofList_drop_ren] at hv'
    refine .dcaseR (Tm.headArgs_ren_rigid ρ e) (Alts.find?_ren ρ K hf) (by simpa using h₁)
      (by simpa using hl) (hb.ren _) ?_
    simpa using hv'
  | _, _, .defn hf hl hv, ρ => by
    rw [Tm.toSubstC_ren]
    exact .defn hf (by rw [Vec.length_ren', hl]) (hv.ren ρ)

theorem PRVec.ren {S : Sig} : ∀ {v v' : Vec}, PRVec S v v' → ∀ ρ : Nat → Nat,
    PRVec S (v.ren ρ) (v'.ren ρ)
  | _, _, .nil, _ => .nil
  | _, _, .snoc h₁ h₂, ρ => .snoc (h₁.ren ρ) (h₂.ren ρ)

theorem PRAlts.ren {S : Sig} : ∀ {as as' : Alts}, PRAlts S as as' → ∀ ρ : Nat → Nat,
    PRAlts S (as.ren ρ) (as'.ren ρ)
  | _, _, .nil, _ => .nil
  | _, _, .cons h₁ h₂, ρ => .cons (h₁.ren _) (h₂.ren ρ)

end

/-! ## Erased expressions -/

theorem Tele.IsShape.subst : ∀ {Δ : Tele}, Δ.IsShape → ∀ σ : Nat → Tm, Δ.subst σ = Δ
  | .nil, _, _ => rfl
  | .snoc _ _ _, ⟨h₁, rfl⟩, σ => by simp [Tele.subst, Tele.IsShape.subst h₁, Tm.subst]

theorem Tele.IsShape.ren {Δ : Tele} (h : Δ.IsShape) (ρ : Nat → Nat) : Δ.ren ρ = Δ := by
  rw [Tele.ren_eq_subst, h.subst]

theorem Tele.shape_isShape : ∀ Δ : Tele, Δ.shape.IsShape
  | .nil => trivial
  | .snoc Δ _ _ => ⟨Tele.shape_isShape Δ, rfl⟩

theorem ErasedVec.ofList_aux : ∀ (l : List Tm) (v : Vec), ErasedVec v → (∀ t ∈ l, Erased t) →
    ErasedVec (l.foldl Vec.snoc v)
  | [], _, hv, _ => hv
  | t :: l, v, hv, h => ErasedVec.ofList_aux l _ (.snoc hv (h t (by simp)))
      (fun t' ht' => h t' (by simp [ht']))

theorem ErasedVec.ofList {l : List Tm} (h : ∀ t ∈ l, Erased t) : ErasedVec (Vec.ofList l) :=
  ErasedVec.ofList_aux l .nil .nil h

theorem Erased.spine : ∀ {t : Tm} {hd : Tm} {l : List (Phase × Tm)}, Erased t →
    t.headArgs = (hd, l) → ∀ a ∈ l, Erased a.2
  | .app f p s, hd, l, .app _ hf hs, e, a, ha => by
    simp only [Tm.headArgs, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    rcases List.mem_append.1 ha with ha | ha
    · exact Erased.spine hf rfl a ha
    · simp at ha; subst ha; exact hs
  | .var _, _, _, _, e, a, ha => by simp [Tm.headArgs] at e; rw [e.2] at ha; simp at ha
  | .rigid _, _, _, _, e, a, ha => by simp [Tm.headArgs] at e; rw [e.2] at ha; simp at ha
  | .quant .., _, _, _, e, a, ha => by simp [Tm.headArgs] at e; rw [e.2] at ha; simp at ha
  | .fn .., _, _, _, e, a, ha => by simp [Tm.headArgs] at e; rw [e.2] at ha; simp at ha
  | .lam .., _, _, _, e, a, ha => by simp [Tm.headArgs] at e; rw [e.2] at ha; simp at ha
  | .case .., _, _, _, e, a, ha => by simp [Tm.headArgs] at e; rw [e.2] at ha; simp at ha

theorem Erased.args {t : Tm} {hd : Tm} {l : List (Phase × Tm)} (h : Erased t)
    (e : t.headArgs = (hd, l)) (k : Nat) : ErasedVec (Vec.ofList ((l.drop k).map Prod.snd)) :=
  ErasedVec.ofList fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h.spine e a (List.mem_of_mem_drop ha)

theorem ErasedAlts.find? {K : Name} : ∀ {as : Alts} {Δ : Tele} {b : Tm}, ErasedAlts as →
    as.find? K = some (Δ, b) → Δ.IsShape ∧ Erased b
  | .nil, _, _, _, h => nomatch h
  | .cons (.mk K' Δ' b') as, Δ, b, .cons hΔ hb has, h => by
    simp only [Alts.find?] at h
    split at h
    · cases h; exact ⟨hΔ, hb⟩
    · exact ErasedAlts.find? has h

mutual

theorem Erased.ren : ∀ {t : Tm}, Erased t → ∀ ρ : Nat → Nat, Erased (t.ren ρ)
  | _, .var _, _ => .var _
  | _, .rigid _, _ => .rigid _
  | _, .app p h₁ h₂, ρ => .app p (h₁.ren ρ) (h₂.ren ρ)
  | _, .quant p h₁ h₂, ρ => .quant p (h₁.ren ρ) (h₂.ren _)
  | _, .lam p h, _ => .lam p (h.ren _)
  | _, .fn F h, ρ => .fn F (h.ren ρ)
  | _, .case d h₁ h₂, ρ => .case d (h₁.ren ρ) (h₂.ren ρ)

theorem ErasedVec.ren : ∀ {v : Vec}, ErasedVec v → ∀ ρ : Nat → Nat, ErasedVec (v.ren ρ)
  | _, .nil, _ => .nil
  | _, .snoc h₁ h₂, ρ => .snoc (h₁.ren ρ) (h₂.ren ρ)

theorem ErasedAlts.ren : ∀ {as : Alts}, ErasedAlts as → ∀ ρ : Nat → Nat, ErasedAlts (as.ren ρ)
  | _, .nil, _ => .nil
  | _, .cons hΔ hb h, ρ => by
    simp only [Alts.ren, Alt.ren]
    rw [hΔ.ren]; exact .cons hΔ (hb.ren _) (h.ren ρ)

end

theorem Erased.up {σ : Nat → Tm} (h : ∀ i, Erased (σ i)) : ∀ i, Erased (upSub σ i)
  | 0 => .var 0
  | i + 1 => (h i).ren _

theorem Erased.upN {σ : Nat → Tm} (h : ∀ i, Erased (σ i)) : ∀ n i, Erased (upSubN n σ i)
  | 0, i => h i
  | n + 1, i => Erased.up (Erased.upN h n) i

mutual

theorem Erased.subst : ∀ {t : Tm}, Erased t → ∀ {σ : Nat → Tm}, (∀ i, Erased (σ i)) →
    Erased (t.subst σ)
  | _, .var i, _, hσ => hσ i
  | _, .rigid _, _, _ => .rigid _
  | _, .app p h₁ h₂, _, hσ => .app p (h₁.subst hσ) (h₂.subst hσ)
  | _, .quant p h₁ h₂, _, hσ => .quant p (h₁.subst hσ) (h₂.subst (Erased.up hσ))
  | _, .lam p h, _, hσ => .lam p (h.subst (Erased.up hσ))
  | _, .fn F h, _, hσ => .fn F (h.subst hσ)
  | _, .case d h₁ h₂, _, hσ => .case d (h₁.subst hσ) (h₂.subst hσ)

theorem ErasedVec.subst : ∀ {v : Vec}, ErasedVec v → ∀ {σ : Nat → Tm}, (∀ i, Erased (σ i)) →
    ErasedVec (v.subst σ)
  | _, .nil, _, _ => .nil
  | _, .snoc h₁ h₂, _, hσ => .snoc (h₁.subst hσ) (h₂.subst hσ)

theorem ErasedAlts.subst : ∀ {as : Alts}, ErasedAlts as → ∀ {σ : Nat → Tm}, (∀ i, Erased (σ i)) →
    ErasedAlts (as.subst σ)
  | _, .nil, _, _ => .nil
  | _, .cons hΔ hb h, _, hσ => by
    simp only [Alts.subst, Alt.subst]
    rw [hΔ.subst]; exact .cons hΔ (hb.subst (Erased.upN hσ _)) (h.subst hσ)

end

theorem ErasedVec.toSubst : ∀ {v : Vec}, ErasedVec v → ∀ i, Erased (v.toSubst i)
  | _, .nil, _ => .var _
  | _, .snoc _ ht, 0 => ht
  | _, .snoc h _, i + 1 => ErasedVec.toSubst h i

theorem ErasedVec.toSubstC : ∀ {v : Vec}, ErasedVec v → ∀ i, Erased (v.toSubstC i)
  | _, .nil, _ => .rigid _
  | _, .snoc _ ht, 0 => ht
  | _, .snoc h _, i + 1 => ErasedVec.toSubstC h i

mutual

theorem Tm.erased_erase (S : Sig) : ∀ t : Tm, Erased (t.erase S)
  | .var _ => .var _
  | .app f p s => by
    simp only [Tm.erase]
    split
    · exact .app p (Tm.erased_erase S f) (.rigid _)
    · exact .app p (Tm.erased_erase S f) (Tm.erased_erase S s)
  | .quant _ κ τ => .quant _ (Tm.erased_erase S κ) (Tm.erased_erase S τ)
  | .rigid _ => .rigid _
  | .fn F δ => .fn F (Vec.erased_erase S _ δ)
  | .cast t _ => Tm.erased_erase S t
  | .lam _ _ b => .lam _ (Tm.erased_erase S b)
  | .case _ s as => .case _ (Tm.erased_erase S s) (Alts.erased_erase S as)
  | .ax _ => .rigid _
  | .resp .. => .rigid _
  | .left _ => .rigid _
  | .right _ => .rigid _
  | .congApp .. => .rigid _
  | .congAppPrf .. => .rigid _
  | .congQuant .. => .rigid _
  | .congCase .. => .rigid _
  | .inst .. => .rigid _
  | .instPrf .. => .rigid _
  | .coh .. => .rigid _
  | .kind _ => .rigid _
  | .step _ => .rigid _

theorem Vec.erased_erase (S : Sig) : ∀ (ps : List Phase) (v : Vec), ErasedVec (Vec.erase S ps v)
  | _, .nil => .nil
  | ps, .snoc v t => by
    simp only [Vec.erase]
    refine .snoc (Vec.erased_erase S _ v) ?_
    rcases ps with _ | ⟨p, ps⟩
    · exact Tm.erased_erase S t
    · simp only; split
      · exact .rigid _
      · exact Tm.erased_erase S t

theorem Alts.erased_erase (S : Sig) : ∀ as : Alts, ErasedAlts (Alts.erase S as)
  | .nil => .nil
  | .cons (.mk _ Δ b) as => .cons (Tele.shape_isShape Δ) (Tm.erased_erase S b)
      (Alts.erased_erase S as)

end

/-! ## Reflexivity -/

mutual

theorem PR.refl {S : Sig} : ∀ {t : Tm}, Erased t → PR S t t
  | _, .var _ => .var _
  | _, .rigid _ => .rigid _
  | _, .app p h₁ h₂ => .app p (PR.refl h₁) (PR.refl h₂)
  | _, .quant p h₁ h₂ => .quant p (PR.refl h₁) (PR.refl h₂)
  | _, .lam p h => .lam p _ (PR.refl h)
  | _, .fn F h => .fn F (PRVec.refl h)
  | _, .case d h₁ h₂ => .case d (PR.refl h₁) (PRAlts.refl h₂)

theorem PRVec.refl {S : Sig} : ∀ {v : Vec}, ErasedVec v → PRVec S v v
  | _, .nil => .nil
  | _, .snoc h₁ h₂ => .snoc (PRVec.refl h₁) (PR.refl h₂)

theorem PRAlts.refl {S : Sig} : ∀ {as : Alts}, ErasedAlts as → PRAlts S as as
  | _, .nil => .nil
  | _, .cons _ hb h => .cons (PR.refl hb) (PRAlts.refl h)

end

/-! ## Substitution -/

theorem PR.up {S : Sig} {σ σ' : Nat → Tm} (h : ∀ i, PR S (σ i) (σ' i)) :
    ∀ i, PR S (upSub σ i) (upSub σ' i)
  | 0 => .var 0
  | i + 1 => (h i).ren _

theorem PR.upN {S : Sig} {σ σ' : Nat → Tm} (h : ∀ i, PR S (σ i) (σ' i)) :
    ∀ n i, PR S (upSubN n σ i) (upSubN n σ' i)
  | 0, i => h i
  | n + 1, i => PR.up (PR.upN h n) i

mutual

theorem PR.subst {S : Sig} : ∀ {t t' : Tm}, PR S t t' → Erased t → ∀ {σ σ' : Nat → Tm},
    (∀ i, PR S (σ i) (σ' i)) → PR S (t.subst σ) (t'.subst σ')
  | _, _, .var i, _, _, _, hσ => hσ i
  | _, _, .rigid _, _, _, _, _ => .rigid _
  | _, _, .app p h₁ h₂, .app _ e₁ e₂, _, _, hσ => .app p (h₁.subst e₁ hσ) (h₂.subst e₂ hσ)
  | _, _, .quant p h₁ h₂, .quant _ e₁ e₂, _, _, hσ =>
    .quant p (h₁.subst e₁ hσ) (h₂.subst e₂ (PR.up hσ))
  | _, _, .lam p _ h, .lam _ e, _, _, hσ => .lam p _ (h.subst e (PR.up hσ))
  | _, _, .fn F h, .fn _ e, _, _, hσ => .fn F (h.subst e hσ)
  | _, _, .case d h₁ h₂, .case _ e₁ e₂, _, _, hσ => .case d (h₁.subst e₁ hσ) (h₂.subst e₂ hσ)
  | _, _, .caseR (K := K) (l := l) (Δ := Δ) (δ' := δ') e hf hl hb hv, .case _ es eas, σ, _, hσ => by
    obtain ⟨-, eb⟩ := eas.find? hf
    have hδ : δ'.length = Δ.length := by rw [hv.length]; exact drop_length_eq hl
    rw [Tm.toSubst_subst, hδ]
    have hv' := hv.subst (es.args e _) hσ
    rw [Vec.ofList_drop_subst] at hv'
    refine .caseR (Tm.headArgs_subst_rigid σ e) (Alts.find?_subst σ K _ hf) (by simpa using hl)
      (hb.subst eb (PR.upN hσ _)) ?_
    simpa using hv'
  | _, _, .dcaseR (K := K) (l := l) (Δ := Δ) (δ' := δ') e hf h₁ hl hb hv, .case _ es eas, σ, _,
      hσ => by
    obtain ⟨-, eb⟩ := eas.find? hf
    have hδ : (Vec.snoc δ' Tm.hole).length = Δ.length := by
      rw [Vec.length, hv.length, Vec.length_ofList]; simp; omega
    rw [Tm.toSubst_subst, hδ]
    have hv' := hv.subst (es.args e _) hσ
    rw [Vec.ofList_drop_subst] at hv'
    refine .dcaseR (Tm.headArgs_subst_rigid σ e) (Alts.find?_subst σ K _ hf) (by simpa using h₁)
      (by simpa using hl) (hb.subst eb (PR.upN hσ _)) ?_
    simpa using hv'
  | _, _, .defn hf hl hv, .fn _ e, _, _, hσ => by
    rw [Tm.toSubstC_subst]
    exact .defn hf (by rw [Vec.length_subst, hl]) (hv.subst e hσ)

theorem PRVec.subst {S : Sig} : ∀ {v v' : Vec}, PRVec S v v' → ErasedVec v →
    ∀ {σ σ' : Nat → Tm}, (∀ i, PR S (σ i) (σ' i)) → PRVec S (v.subst σ) (v'.subst σ')
  | _, _, .nil, _, _, _, _ => .nil
  | _, _, .snoc h₁ h₂, .snoc e₁ e₂, _, _, hσ => .snoc (h₁.subst e₁ hσ) (h₂.subst e₂ hσ)

theorem PRAlts.subst {S : Sig} : ∀ {as as' : Alts}, PRAlts S as as' → ErasedAlts as →
    ∀ {σ σ' : Nat → Tm}, (∀ i, PR S (σ i) (σ' i)) → PRAlts S (as.subst σ) (as'.subst σ')
  | _, _, .nil, _, _, _, _ => .nil
  | _, _, .cons h₁ h₂, .cons hΔ e₁ e₂, σ, σ', hσ => by
    simp only [Alts.subst, Alt.subst]
    rw [hΔ.subst σ, hΔ.subst σ']
    exact .cons (h₁.subst e₁ (PR.upN hσ _)) (h₂.subst e₂ hσ)

end

/-! ## Preservation of erasedness -/

mutual

theorem PR.erased {S : Sig} : ∀ {t t' : Tm}, PR S t t' → Erased t → Erased t'
  | _, _, .var _, h => h
  | _, _, .rigid _, h => h
  | _, _, .app p h₁ h₂, .app _ e₁ e₂ => .app p (h₁.erased e₁) (h₂.erased e₂)
  | _, _, .quant p h₁ h₂, .quant _ e₁ e₂ => .quant p (h₁.erased e₁) (h₂.erased e₂)
  | _, _, .lam p _ h, .lam _ e => .lam p (h.erased e)
  | _, _, .fn F h, .fn _ e => .fn F (h.erased e)
  | _, _, .case d h₁ h₂, .case _ e₁ e₂ => .case d (h₁.erased e₁) (h₂.erased e₂)
  | _, _, .caseR e hf _ hb hv, .case _ es eas =>
    (hb.erased (eas.find? hf).2).subst ((hv.erased (es.args e _)).toSubst)
  | _, _, .dcaseR e hf _ _ hb hv, .case _ es eas =>
    (hb.erased (eas.find? hf).2).subst (ErasedVec.toSubst (.snoc (hv.erased (es.args e _)) (.rigid _)))
  | _, _, .defn _ _ hv, .fn _ e => (Tm.erased_erase _ _).subst (hv.erased e).toSubstC

theorem PRVec.erased {S : Sig} : ∀ {v v' : Vec}, PRVec S v v' → ErasedVec v → ErasedVec v'
  | _, _, .nil, _ => .nil
  | _, _, .snoc h₁ h₂, .snoc e₁ e₂ => .snoc (h₁.erased e₁) (h₂.erased e₂)

theorem PRAlts.erased {S : Sig} : ∀ {as as' : Alts}, PRAlts S as as' → ErasedAlts as →
    ErasedAlts as'
  | _, _, .nil, _ => .nil
  | _, _, .cons h₁ h₂, .cons hΔ e₁ e₂ => .cons hΔ (h₁.erased e₁) (h₂.erased e₂)

end

/-! ## Application spines -/

theorem ArgsPR.append {S : Sig} : ∀ {l l' : List (Phase × Tm)}, ArgsPR S l l' →
    ∀ {p : Phase} {a a' : Tm}, PR S a a' → ArgsPR S (l ++ [(p, a)]) (l' ++ [(p, a')])
  | _, _, .nil, _, _, _, h => .cons h .nil
  | _, _, .cons h₁ h₂, _, _, _, h => .cons h₁ (h₂.append h)

theorem ArgsPR.length {S : Sig} : ∀ {l l' : List (Phase × Tm)}, ArgsPR S l l' → l'.length = l.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.length]

theorem ArgsPR.drop {S : Sig} : ∀ {l l' : List (Phase × Tm)}, ArgsPR S l l' → ∀ k,
    ArgsPR S (l.drop k) (l'.drop k)
  | _, _, .nil, _ => by simp; exact .nil
  | _, _, .cons h₁ h₂, 0 => by simpa using ArgsPR.cons h₁ h₂
  | _, _, .cons _ h, k + 1 => by simpa using h.drop k

theorem PRVec.foldl {S : Sig} : ∀ {l l' : List (Phase × Tm)}, ArgsPR S l l' → ∀ {v v' : Vec},
    PRVec S v v' → PRVec S ((l.map Prod.snd).foldl Vec.snoc v) ((l'.map Prod.snd).foldl Vec.snoc v')
  | _, _, .nil, _, _, h => h
  | _, _, .cons h₁ h₂, _, _, h => PRVec.foldl h₂ (.snoc h h₁)

theorem ArgsPR.vec {S : Sig} {l l' : List (Phase × Tm)} (h : ArgsPR S l l') :
    PRVec S (Vec.ofList (l.map Prod.snd)) (Vec.ofList (l'.map Prod.snd)) :=
  PRVec.foldl h .nil

theorem PR.spine {S : Sig} : ∀ {t t' : Tm} {h : Head} {l : List (Phase × Tm)}, PR S t t' →
    t.headArgs = (.rigid h, l) → ∃ l', t'.headArgs = (.rigid h, l') ∧ ArgsPR S l l'
  | .app f p s, _, h, l, .app _ hf hs, e => by
    simp only [Tm.headArgs, Prod.mk.injEq] at e
    obtain ⟨e₁, rfl⟩ := e
    obtain ⟨l', e', hl⟩ := PR.spine hf (by rw [← e₁])
    exact ⟨l' ++ [(p, _)], by simp [Tm.headArgs, e'], hl.append hs⟩
  | .rigid _, _, _, _, .rigid _, e => by
    simp only [Tm.headArgs, Prod.mk.injEq, Tm.rigid.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨[], rfl, .nil⟩
  | .var _, _, _, _, _, e => by simp [Tm.headArgs] at e
  | .quant .., _, _, _, _, e => by simp [Tm.headArgs] at e
  | .fn .., _, _, _, _, e => by simp [Tm.headArgs] at e
  | .lam .., _, _, _, _, e => by simp [Tm.headArgs] at e
  | .case .., _, _, _, _, e => by simp [Tm.headArgs] at e

theorem PRVec.toSubst {S : Sig} : ∀ {v v' : Vec}, PRVec S v v' → ∀ i, PR S (v.toSubst i) (v'.toSubst i)
  | _, _, .nil, _ => .var _
  | _, _, .snoc _ h, 0 => h
  | _, _, .snoc h _, i + 1 => PRVec.toSubst h i

theorem PRVec.toSubstC {S : Sig} : ∀ {v v' : Vec}, PRVec S v v' →
    ∀ i, PR S (v.toSubstC i) (v'.toSubstC i)
  | _, _, .nil, _ => .rigid _
  | _, _, .snoc _ h, 0 => h
  | _, _, .snoc h _, i + 1 => PRVec.toSubstC h i

theorem PRAlts.find? {S : Sig} {K : Name} : ∀ {as as' : Alts} {Δ : Tele} {b : Tm},
    PRAlts S as as' → as.find? K = some (Δ, b) → ∃ b', as'.find? K = some (Δ, b') ∧ PR S b b'
  | .nil, _, _, _, _, h => nomatch h
  | .cons (.mk K' Δ' b') as, _, Δ, b, .cons hb h, e => by
    simp only [Alts.find?] at e ⊢
    split at e
    · cases e; rename_i hK; simp only [hK, if_true]; exact ⟨_, rfl, hb⟩
    · rename_i hK; simp only [hK, if_false]; exact PRAlts.find? h e

theorem PRAlts.find?_none {S : Sig} {K : Name} : ∀ {as as' : Alts},
    PRAlts S as as' → as.find? K = none → as'.find? K = none
  | .nil, _, .nil, _ => rfl
  | .cons (.mk K' _ _) _, _, .cons _ h, e => by
    simp only [Alts.find?] at e ⊢
    split at e
    · cases e
    · rename_i hK; simp only [hK, if_false]; exact PRAlts.find?_none h e

/-! ## Complete development -/

/-- Development of a function call: unfold the definition if there is one. -/
def Tm.devFn (S : Sig) (F : Name) (δ δd : Vec) : Tm :=
  match S.fndef? F with
  | some (Δ, t) => if δ.length = Δ.length then (t.erase S).subst δd.toSubstC else .fn F δd
  | none => .fn F δd

/-- Development of a case expression on scrutinee `s`, given the developments of
the scrutinee and of the branches. -/
def Tm.devCase (d : CaseKind) (s sd : Tm) (asd : Alts) : Tm :=
  match s.headArgs with
  | (.rigid (.con K), l) =>
    match asd.find? K with
    | some (Δ, bd) =>
      match d with
      | .case =>
        if Δ.length ≤ l.length then
          bd.subst (Vec.ofList ((sd.headArgs.2.drop (l.length - Δ.length)).map Prod.snd)).toSubst
        else .case .case sd asd
      | .dcase =>
        if 1 ≤ Δ.length ∧ Δ.length ≤ l.length + 1 then
          bd.subst (Vec.snoc (Vec.ofList ((sd.headArgs.2.drop (l.length + 1 - Δ.length)).map
            Prod.snd)) .hole).toSubst
        else .case .dcase sd asd
    | none => .case d sd asd
  | _ => .case d sd asd

mutual

/-- The complete development: contract every redex present. -/
def Tm.dev (S : Sig) : Tm → Tm
  | .var i => .var i
  | .app f p s => .app (Tm.dev S f) p (Tm.dev S s)
  | .quant p κ τ => .quant p (Tm.dev S κ) (Tm.dev S τ)
  | .rigid h => .rigid h
  | .fn F δ => Tm.devFn S F δ (Vec.dev S δ)
  | .lam p κ b => .lam p κ (Tm.dev S b)
  | .case d s as => Tm.devCase d s (Tm.dev S s) (Alts.dev S as)
  | t => t

def Vec.dev (S : Sig) : Vec → Vec
  | .nil => .nil
  | .snoc v t => .snoc (Vec.dev S v) (Tm.dev S t)

def Alts.dev (S : Sig) : Alts → Alts
  | .nil => .nil
  | .cons (.mk K Δ b) as => .cons (.mk K Δ (Tm.dev S b)) (Alts.dev S as)

end

theorem Tm.dev_spine (S : Sig) : ∀ {t : Tm} {h : Head} {l : List (Phase × Tm)},
    t.headArgs = (.rigid h, l) → (Tm.dev S t).headArgs = (.rigid h, l.map fun a => (a.1, Tm.dev S a.2))
  | .app f p s, _, l, e => by
    simp only [Tm.headArgs, Prod.mk.injEq] at e
    obtain ⟨e₁, rfl⟩ := e
    have := Tm.dev_spine S (t := f) (by rw [← e₁])
    simp [Tm.dev, Tm.headArgs, this]
  | .rigid _, _, _, e => by
    simp only [Tm.headArgs, Prod.mk.injEq, Tm.rigid.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl
  | .var _, _, _, e => by simp [Tm.headArgs] at e
  | .quant .., _, _, e => by simp [Tm.headArgs] at e
  | .fn .., _, _, e => by simp [Tm.headArgs] at e
  | .lam .., _, _, e => by simp [Tm.headArgs] at e
  | .case .., _, _, e => by simp [Tm.headArgs] at e

theorem Alts.find?_dev (S : Sig) {K : Name} : ∀ (as : Alts),
    (Alts.dev S as).find? K = (as.find? K).map fun r => (r.1, Tm.dev S r.2)
  | .nil => rfl
  | .cons (.mk K' Δ b) as => by
    simp only [Alts.dev, Alts.find?]
    split
    · rfl
    · exact Alts.find?_dev S as

theorem Vec.dev_foldl (S : Sig) : ∀ (l : List Tm) (v : Vec),
    Vec.dev S (l.foldl Vec.snoc v) = (l.map (Tm.dev S)).foldl Vec.snoc (Vec.dev S v)
  | [], _ => rfl
  | t :: l, v => by simp only [List.foldl, List.map]; rw [Vec.dev_foldl S l]; rfl

theorem Vec.dev_ofList (S : Sig) (l : List Tm) :
    Vec.dev S (Vec.ofList l) = Vec.ofList (l.map (Tm.dev S)) :=
  Vec.dev_foldl S l .nil

theorem Vec.dev_args (S : Sig) (l : List (Phase × Tm)) (k : Nat) :
    Vec.dev S (Vec.ofList ((l.drop k).map Prod.snd)) =
      Vec.ofList (((l.map fun a => (a.1, Tm.dev S a.2)).drop k).map Prod.snd) := by
  rw [Vec.dev_ofList]; congr 1; simp [List.map_drop, List.map_map, Function.comp_def]

theorem Tm.devCase_case {s sd : Tm} {asd : Alts} {K : Name} {l : List (Phase × Tm)} {Δ : Tele}
    {bd : Tm} (e : s.headArgs = (.rigid (.con K), l)) (hf : asd.find? K = some (Δ, bd))
    (hl : Δ.length ≤ l.length) :
    Tm.devCase .case s sd asd =
      bd.subst (Vec.ofList ((sd.headArgs.2.drop (l.length - Δ.length)).map Prod.snd)).toSubst := by
  unfold Tm.devCase; rw [e]; simp only [hf, hl, if_true]

theorem Tm.devCase_dcase {s sd : Tm} {asd : Alts} {K : Name} {l : List (Phase × Tm)} {Δ : Tele}
    {bd : Tm} (e : s.headArgs = (.rigid (.con K), l)) (hf : asd.find? K = some (Δ, bd))
    (h₁ : 1 ≤ Δ.length) (hl : Δ.length ≤ l.length + 1) :
    Tm.devCase .dcase s sd asd =
      bd.subst (Vec.snoc (Vec.ofList ((sd.headArgs.2.drop (l.length + 1 - Δ.length)).map
        Prod.snd)) .hole).toSubst := by
  unfold Tm.devCase; rw [e]; simp only [hf, h₁, hl, and_self, if_true]

/-- Either the development of a case expression develops its parts, or the case
expression is a redex. -/
theorem Tm.devCase_view (d : CaseKind) (s sd : Tm) (asd : Alts) :
    Tm.devCase d s sd asd = .case d sd asd ∨
    ∃ K l Δ bd, s.headArgs = (.rigid (.con K), l) ∧ asd.find? K = some (Δ, bd) ∧
      ((d = .case ∧ Δ.length ≤ l.length) ∨
       (d = .dcase ∧ 1 ≤ Δ.length ∧ Δ.length ≤ l.length + 1)) := by
  unfold Tm.devCase
  split
  · rename_i K l e
    split
    · rename_i Δ bd hf
      cases d with
      | case =>
        simp only
        split
        · rename_i hl; exact .inr ⟨K, l, Δ, bd, e, hf, .inl ⟨trivial, hl⟩⟩
        · exact .inl rfl
      | dcase =>
        simp only
        split
        · rename_i hl; exact .inr ⟨K, l, Δ, bd, e, hf, .inr ⟨trivial, hl⟩⟩
        · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

theorem Alts.find?_dev_inv (S : Sig) {K : Name} {as : Alts} {Δ : Tele} {bd : Tm}
    (h : (Alts.dev S as).find? K = some (Δ, bd)) : ∃ b, as.find? K = some (Δ, b) ∧ bd = Tm.dev S b := by
  rw [Alts.find?_dev] at h
  cases hf : as.find? K with
  | none => rw [hf] at h; nomatch h
  | some r =>
    rw [hf] at h
    simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨r.2, rfl, rfl⟩

/-! ## The triangle property -/

mutual

theorem PR.tri {S : Sig} : ∀ {t t' : Tm}, PR S t t' → Erased t → PR S t' (Tm.dev S t)
  | _, _, .var _, _ => .var _
  | _, _, .rigid _, _ => .rigid _
  | _, _, .app p h₁ h₂, .app _ e₁ e₂ => .app p (h₁.tri e₁) (h₂.tri e₂)
  | _, _, .quant p h₁ h₂, .quant _ e₁ e₂ => .quant p (h₁.tri e₁) (h₂.tri e₂)
  | _, _, .lam p _ h, .lam _ e => .lam p _ (h.tri e)
  | _, _, .fn F h, .fn _ e => by
    have ih := h.tri e
    show PR S _ (Tm.devFn S F _ (Vec.dev S _))
    unfold Tm.devFn
    split
    · rename_i Δ t hf
      split
      · rename_i hl
        exact .defn hf (by rw [h.length, hl]) ih
      · exact .fn F ih
    · exact .fn F ih
  | _, _, .defn hf hl hv, .fn _ e => by
    have ih := hv.tri e
    show PR S _ (Tm.devFn S _ _ (Vec.dev S _))
    unfold Tm.devFn
    rw [hf]; simp only [hl, if_true]
    exact PR.subst (PR.refl (Tm.erased_erase _ _)) (Tm.erased_erase _ _) (PRVec.toSubstC ih)
  | _, _, .case d hs has, .case _ es eas => by
    have ihs := hs.tri es
    have ihas := has.tri eas
    show PR S _ (Tm.devCase d _ (Tm.dev S _) (Alts.dev S _))
    rcases Tm.devCase_view d _ (Tm.dev S _) (Alts.dev S _) with h | ⟨K, l, Δ, bd, e, hf, hc⟩
    · rw [h]; exact .case d ihs ihas
    obtain ⟨b, hfb, rfl⟩ := Alts.find?_dev_inv S hf
    obtain ⟨l', e', hl'⟩ := hs.spine e
    obtain ⟨l'', e'', hl''⟩ := ihs.spine e'
    obtain ⟨b', hf', hb'⟩ := has.find? hfb
    obtain ⟨b'', hf'', hb''⟩ := ihas.find? hf'
    rw [hf] at hf''
    simp only [Option.some.injEq, Prod.mk.injEq] at hf''
    obtain ⟨-, rfl⟩ := hf''
    have hlen : l'.length = l.length := hl'.length
    rcases hc with ⟨rfl, hl⟩ | ⟨rfl, h₁, hl⟩
    · rw [Tm.devCase_case e hf hl, e'']
      have hv := (hl''.drop (l.length - Δ.length)).vec
      rw [← hlen] at hv ⊢
      exact .caseR e' hf' (by omega) hb'' hv
    · rw [Tm.devCase_dcase e hf h₁ hl, e'']
      have hv := (hl''.drop (l.length + 1 - Δ.length)).vec
      rw [← hlen] at hv ⊢
      exact .dcaseR e' hf' h₁ (by omega) hb'' hv
  | _, _, .caseR (as := as) (K := K) (l := l) (Δ := Δ) (b := b) e hf hl hb hv, .case _ es eas => by
    obtain ⟨-, eb⟩ := eas.find? hf
    have ihb := hb.tri eb
    have ihv := hv.tri (es.args e _)
    show PR S _ (Tm.devCase .case _ (Tm.dev S _) (Alts.dev S _))
    have hfd : (Alts.dev S as).find? K = some (Δ, Tm.dev S b) := by rw [Alts.find?_dev, hf]; rfl
    rw [Tm.devCase_case e hfd hl, Tm.dev_spine S e]
    rw [Vec.dev_args] at ihv
    exact PR.subst ihb (hb.erased eb) (PRVec.toSubst (by simpa using ihv))
  | _, _, .dcaseR (as := as) (K := K) (l := l) (Δ := Δ) (b := b) e hf h₁ hl hb hv, .case _ es eas =>
    by
    obtain ⟨-, eb⟩ := eas.find? hf
    have ihb := hb.tri eb
    have ihv := hv.tri (es.args e _)
    show PR S _ (Tm.devCase .dcase _ (Tm.dev S _) (Alts.dev S _))
    have hfd : (Alts.dev S as).find? K = some (Δ, Tm.dev S b) := by rw [Alts.find?_dev, hf]; rfl
    rw [Tm.devCase_dcase e hfd h₁ hl, Tm.dev_spine S e]
    rw [Vec.dev_args] at ihv
    exact PR.subst ihb (hb.erased eb) (PRVec.toSubst (.snoc (by simpa using ihv) (.rigid _)))

theorem PRVec.tri {S : Sig} : ∀ {v v' : Vec}, PRVec S v v' → ErasedVec v → PRVec S v' (Vec.dev S v)
  | _, _, .nil, _ => .nil
  | _, _, .snoc h₁ h₂, .snoc e₁ e₂ => .snoc (h₁.tri e₁) (h₂.tri e₂)

theorem PRAlts.tri {S : Sig} : ∀ {as as' : Alts}, PRAlts S as as' → ErasedAlts as →
    PRAlts S as' (Alts.dev S as)
  | _, _, .nil, _ => .nil
  | _, _, .cons h₁ h₂, .cons _ e₁ e₂ => .cons (h₁.tri e₁) (h₂.tri e₂)

end

/-! ## Confluence -/

/-- Many-step parallel reduction `t ⇒* t'`. -/
inductive PRs (S : Sig) : Tm → Tm → Prop
  | refl (t : Tm) : PRs S t t
  | step {a b c : Tm} : PR S a b → PRs S b c → PRs S a c

theorem PRs.single {S : Sig} {a b : Tm} (h : PR S a b) : PRs S a b := .step h (.refl _)

theorem PRs.trans {S : Sig} {a b c : Tm} (h₁ : PRs S a b) (h₂ : PRs S b c) : PRs S a c := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

theorem PRs.erased {S : Sig} {a b : Tm} (h : PRs S a b) (e : Erased a) : Erased b := by
  induction h with
  | refl => exact e
  | step h _ ih => exact ih (h.erased e)

theorem PR.diamond {S : Sig} {t a b : Tm} (h₁ : PR S t a) (h₂ : PR S t b) (e : Erased t) :
    PR S a (Tm.dev S t) ∧ PR S b (Tm.dev S t) :=
  ⟨h₁.tri e, h₂.tri e⟩

theorem PR.strip {S : Sig} {t a b : Tm} (h₁ : PR S t a) (h₂ : PRs S t b) (e : Erased t) :
    ∃ u, PRs S a u ∧ PR S b u := by
  induction h₂ generalizing a with
  | refl => exact ⟨a, .refl _, h₁⟩
  | step hc _ ih =>
    obtain ⟨u, hu, hbu⟩ := ih (hc.tri e) (hc.erased e)
    exact ⟨u, .step (h₁.tri e) hu, hbu⟩

theorem PRs.confluent {S : Sig} {t a b : Tm} (h₁ : PRs S t a) (h₂ : PRs S t b) (e : Erased t) :
    ∃ u, PRs S a u ∧ PRs S b u := by
  induction h₁ generalizing b with
  | refl => exact ⟨b, h₂, .refl _⟩
  | step hc _ ih =>
    obtain ⟨v, hcv, hbv⟩ := hc.strip h₂ e
    obtain ⟨u, hau, hvu⟩ := ih hcv (hc.erased e)
    exact ⟨u, hau, .step hbv hvu⟩

/-- Joinability `a ↓ b`. -/
def Join (S : Sig) (a b : Tm) : Prop := ∃ u, PRs S a u ∧ PRs S b u

theorem Join.refl {S : Sig} (a : Tm) : Join S a a := ⟨a, .refl _, .refl _⟩

theorem Join.symm {S : Sig} {a b : Tm} (h : Join S a b) : Join S b a :=
  let ⟨u, h₁, h₂⟩ := h; ⟨u, h₂, h₁⟩

theorem Join.trans {S : Sig} {a b c : Tm} (h₁ : Join S a b) (h₂ : Join S b c) (e : Erased b) :
    Join S a c := by
  obtain ⟨u, hau, hbu⟩ := h₁
  obtain ⟨v, hbv, hcv⟩ := h₂
  obtain ⟨w, huw, hvw⟩ := hbu.confluent hbv e
  exact ⟨w, hau.trans huw, hcv.trans hvw⟩

theorem Join.of_PRs {S : Sig} {a b : Tm} (h : PRs S a b) : Join S a b := ⟨b, h, .refl _⟩

/-! ## Congruence -/

theorem PRs.ren {S : Sig} {a b : Tm} (h : PRs S a b) (ρ : Nat → Nat) : PRs S (a.ren ρ) (b.ren ρ) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (h.ren ρ) ih

theorem Join.ren {S : Sig} {a b : Tm} (h : Join S a b) (ρ : Nat → Nat) : Join S (a.ren ρ) (b.ren ρ) :=
  let ⟨u, h₁, h₂⟩ := h; ⟨u.ren ρ, h₁.ren ρ, h₂.ren ρ⟩

/-- One-sided substitution of many-step reduction. -/
theorem PRs.subst {S : Sig} {a b : Tm} (h : PRs S a b) (e : Erased a) {σ : Nat → Tm}
    (hσ : ∀ i, Erased (σ i)) : PRs S (a.subst σ) (b.subst σ) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (h.subst e fun i => PR.refl (hσ i)) (ih (h.erased e))

theorem PRs.app {S : Sig} {f f' s s' : Tm} (p : Phase) (hf : PRs S f f') (hs : PRs S s s')
    (ef : Erased f) (es : Erased s) : PRs S (.app f p s) (.app f' p s') := by
  have h₁ : PRs S (.app f p s) (.app f' p s) := by
    clear hs
    induction hf with
    | refl => exact .refl _
    | step h _ ih => exact .step (.app p h (PR.refl es)) (ih (h.erased ef))
  have ef' := hf.erased ef
  refine h₁.trans ?_
  clear h₁ hf
  induction hs with
  | refl => exact .refl _
  | step h _ ih => exact .step (.app p (PR.refl ef') h) (ih (h.erased es))

theorem PRs.quant {S : Sig} {κ κ' τ τ' : Tm} (p : Phase) (hκ : PRs S κ κ') (hτ : PRs S τ τ')
    (eκ : Erased κ) (eτ : Erased τ) : PRs S (.quant p κ τ) (.quant p κ' τ') := by
  have h₁ : PRs S (.quant p κ τ) (.quant p κ' τ) := by
    clear hτ
    induction hκ with
    | refl => exact .refl _
    | step h _ ih => exact .step (.quant p h (PR.refl eτ)) (ih (h.erased eκ))
  have eκ' := hκ.erased eκ
  refine h₁.trans ?_
  clear h₁ hκ
  induction hτ with
  | refl => exact .refl _
  | step h _ ih => exact .step (.quant p (PR.refl eκ') h) (ih (h.erased eτ))

theorem PRs.lam {S : Sig} {b b' : Tm} (p : Phase) (κ : Tm) (hb : PRs S b b') :
    PRs S (.lam p κ b) (.lam p κ b') := by
  induction hb with
  | refl => exact .refl _
  | step h _ ih => exact .step (.lam p κ h) ih

theorem Join.app {S : Sig} {f f' s s' : Tm} (p : Phase) (hf : Join S f f') (hs : Join S s s')
    (ef : Erased f) (ef' : Erased f') (es : Erased s) (es' : Erased s') :
    Join S (.app f p s) (.app f' p s') := by
  obtain ⟨u, h₁, h₂⟩ := hf
  obtain ⟨v, h₃, h₄⟩ := hs
  exact ⟨.app u p v, PRs.app p h₁ h₃ ef es, PRs.app p h₂ h₄ ef' es'⟩

theorem Join.quant {S : Sig} {κ κ' τ τ' : Tm} (p : Phase) (hκ : Join S κ κ') (hτ : Join S τ τ')
    (eκ : Erased κ) (eκ' : Erased κ') (eτ : Erased τ) (eτ' : Erased τ') :
    Join S (.quant p κ τ) (.quant p κ' τ') := by
  obtain ⟨u, h₁, h₂⟩ := hκ
  obtain ⟨v, h₃, h₄⟩ := hτ
  exact ⟨.quant p u v, PRs.quant p h₁ h₃ eκ eτ, PRs.quant p h₂ h₄ eκ' eτ'⟩

theorem Join.lam {S : Sig} {b b' : Tm} (p : Phase) (κ : Tm) (hb : Join S b b') :
    Join S (.lam p κ b) (.lam p κ b') :=
  let ⟨u, h₁, h₂⟩ := hb; ⟨.lam p κ u, PRs.lam p κ h₁, PRs.lam p κ h₂⟩

/-! ### Vectors and branches -/

/-- Many-step reduction of vectors. -/
inductive PRsV (S : Sig) : Vec → Vec → Prop
  | refl (v : Vec) : PRsV S v v
  | step {a b c : Vec} : PRVec S a b → PRsV S b c → PRsV S a c

/-- Many-step reduction of branches. -/
inductive PRsA (S : Sig) : Alts → Alts → Prop
  | refl (as : Alts) : PRsA S as as
  | step {a b c : Alts} : PRAlts S a b → PRsA S b c → PRsA S a c

theorem PRsV.trans {S : Sig} {a b c : Vec} (h₁ : PRsV S a b) (h₂ : PRsV S b c) : PRsV S a c := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

theorem PRsA.trans {S : Sig} {a b c : Alts} (h₁ : PRsA S a b) (h₂ : PRsA S b c) : PRsA S a c := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

theorem PRsV.erased {S : Sig} {a b : Vec} (h : PRsV S a b) (e : ErasedVec a) : ErasedVec b := by
  induction h with
  | refl => exact e
  | step h _ ih => exact ih (h.erased e)

theorem PRsA.erased {S : Sig} {a b : Alts} (h : PRsA S a b) (e : ErasedAlts a) : ErasedAlts b := by
  induction h with
  | refl => exact e
  | step h _ ih => exact ih (h.erased e)

theorem PRsV.snoc {S : Sig} {v v' : Vec} {t t' : Tm} (hv : PRsV S v v') (ht : PRs S t t')
    (ev : ErasedVec v) (et : Erased t) : PRsV S (.snoc v t) (.snoc v' t') := by
  have h₁ : PRsV S (.snoc v t) (.snoc v' t) := by
    clear ht
    induction hv with
    | refl => exact .refl _
    | step h _ ih => exact .step (.snoc h (PR.refl et)) (ih (h.erased ev))
  have ev' := hv.erased ev
  refine h₁.trans ?_
  clear h₁ hv
  induction ht with
  | refl => exact .refl _
  | step h _ ih => exact .step (.snoc (PRVec.refl ev') h) (ih (h.erased et))

theorem PRsA.cons {S : Sig} {K : Name} {Δ : Tele} {b b' : Tm} {as as' : Alts} (hb : PRs S b b')
    (has : PRsA S as as') (eb : Erased b) (eas : ErasedAlts as) :
    PRsA S (.cons (.mk K Δ b) as) (.cons (.mk K Δ b') as') := by
  have h₁ : PRsA S (.cons (.mk K Δ b) as) (.cons (.mk K Δ b') as) := by
    clear has
    induction hb with
    | refl => exact .refl _
    | step h _ ih => exact .step (.cons h (PRAlts.refl eas)) (ih (h.erased eb))
  have eb' := hb.erased eb
  refine h₁.trans ?_
  clear h₁ hb
  induction has with
  | refl => exact .refl _
  | step h _ ih => exact .step (.cons (PR.refl eb') h) (ih (h.erased eas))

theorem PRsV.fn {S : Sig} {δ δ' : Vec} (F : Name) (h : PRsV S δ δ') : PRs S (.fn F δ) (.fn F δ') := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.fn F h) ih

theorem PRs.case {S : Sig} {s s' : Tm} {as as' : Alts} (d : CaseKind) (hs : PRs S s s')
    (has : PRsA S as as') (es : Erased s) (eas : ErasedAlts as) :
    PRs S (.case d s as) (.case d s' as') := by
  have h₁ : PRs S (.case d s as) (.case d s' as) := by
    clear has
    induction hs with
    | refl => exact .refl _
    | step h _ ih => exact .step (.case d h (PRAlts.refl eas)) (ih (h.erased es))
  have es' := hs.erased es
  refine h₁.trans ?_
  clear h₁ hs
  induction has with
  | refl => exact .refl _
  | step h _ ih => exact .step (.case d (PR.refl es') h) (ih (h.erased eas))

/-! ### Substitution of joinable expressions -/

theorem Join.up {S : Sig} {σ σ' : Nat → Tm} (h : ∀ i, Join S (σ i) (σ' i)) :
    ∀ i, Join S (upSub σ i) (upSub σ' i)
  | 0 => Join.refl _
  | i + 1 => (h i).ren _

theorem Join.upN {S : Sig} {σ σ' : Nat → Tm} (h : ∀ i, Join S (σ i) (σ' i)) :
    ∀ n i, Join S (upSubN n σ i) (upSubN n σ' i)
  | 0, i => h i
  | n + 1, i => Join.up (Join.upN h n) i

mutual

theorem Join.subst {S : Sig} : ∀ {t : Tm}, Erased t → ∀ {σ σ' : Nat → Tm},
    (∀ i, Join S (σ i) (σ' i)) → (∀ i, Erased (σ i)) → (∀ i, Erased (σ' i)) →
    Join S (t.subst σ) (t.subst σ')
  | _, .var i, _, _, h, _, _ => h i
  | _, .rigid _, _, _, _, _, _ => Join.refl _
  | _, .app p e₁ e₂, _, _, h, he, he' =>
    Join.app p (Join.subst e₁ h he he') (Join.subst e₂ h he he') (e₁.subst he) (e₁.subst he')
      (e₂.subst he) (e₂.subst he')
  | _, .quant p e₁ e₂, _, _, h, he, he' =>
    Join.quant p (Join.subst e₁ h he he') (Join.subst e₂ (Join.up h) (Erased.up he) (Erased.up he'))
      (e₁.subst he) (e₁.subst he') (e₂.subst (Erased.up he)) (e₂.subst (Erased.up he'))
  | _, .lam p e, _, _, h, he, he' => Join.lam p _ (Join.subst e (Join.up h) (Erased.up he) (Erased.up he'))
  | _, .fn F e, _, _, h, he, he' => by
    obtain ⟨w, h₁, h₂⟩ := JoinVec.subst e h he he'
    exact ⟨_, h₁.fn F, h₂.fn F⟩
  | _, .case d es eas, _, _, h, he, he' => by
    obtain ⟨u, h₁, h₂⟩ := Join.subst es h he he'
    obtain ⟨w, h₃, h₄⟩ := JoinAlts.subst eas h he he'
    exact ⟨_, PRs.case d h₁ h₃ (es.subst he) (eas.subst he), PRs.case d h₂ h₄ (es.subst he')
      (eas.subst he')⟩

theorem JoinVec.subst {S : Sig} : ∀ {v : Vec}, ErasedVec v → ∀ {σ σ' : Nat → Tm},
    (∀ i, Join S (σ i) (σ' i)) → (∀ i, Erased (σ i)) → (∀ i, Erased (σ' i)) →
    ∃ w, PRsV S (v.subst σ) w ∧ PRsV S (v.subst σ') w
  | _, .nil, _, _, _, _, _ => ⟨.nil, .refl _, .refl _⟩
  | _, .snoc ev et, _, _, h, he, he' => by
    obtain ⟨w, h₁, h₂⟩ := JoinVec.subst ev h he he'
    obtain ⟨u, h₃, h₄⟩ := Join.subst et h he he'
    exact ⟨.snoc w u, PRsV.snoc h₁ h₃ (ev.subst he) (et.subst he),
      PRsV.snoc h₂ h₄ (ev.subst he') (et.subst he')⟩

theorem JoinAlts.subst {S : Sig} : ∀ {as : Alts}, ErasedAlts as → ∀ {σ σ' : Nat → Tm},
    (∀ i, Join S (σ i) (σ' i)) → (∀ i, Erased (σ i)) → (∀ i, Erased (σ' i)) →
    ∃ w, PRsA S (as.subst σ) w ∧ PRsA S (as.subst σ') w
  | _, .nil, _, _, _, _, _ => ⟨.nil, .refl _, .refl _⟩
  | _, .cons (K := K) (Δ := Δ) hΔ eb eas, σ, σ', h, he, he' => by
    obtain ⟨w, h₁, h₂⟩ := JoinAlts.subst eas h he he'
    obtain ⟨u, h₃, h₄⟩ := Join.subst eb (Join.upN h Δ.length) (Erased.upN he _) (Erased.upN he' _)
    simp only [Alts.subst, Alt.subst]
    rw [hΔ.subst σ, hΔ.subst σ']
    exact ⟨.cons (.mk K Δ u) w, PRsA.cons h₃ h₁ (eb.subst (Erased.upN he _)) (eas.subst he),
      PRsA.cons h₄ h₂ (eb.subst (Erased.upN he' _)) (eas.subst he')⟩

end

/-! ## Injectivity -/

theorem PRs.quant_inv {S : Sig} {p : Phase} {κ τ u : Tm} (h : PRs S (.quant p κ τ) u) :
    ∃ κ' τ', u = .quant p κ' τ' ∧ PRs S κ κ' ∧ PRs S τ τ' := by
  generalize e : Tm.quant p κ τ = t at h
  induction h generalizing κ τ with
  | refl => subst e; exact ⟨κ, τ, rfl, .refl _, .refl _⟩
  | step h _ ih =>
    subst e
    cases h with
    | quant _ h₁ h₂ =>
      obtain ⟨κ', τ', rfl, h₃, h₄⟩ := ih rfl
      exact ⟨κ', τ', rfl, .step h₁ h₃, .step h₂ h₄⟩

theorem Join.quant_inv {S : Sig} {p p' : Phase} {κ τ κ' τ' : Tm}
    (h : Join S (.quant p κ τ) (.quant p' κ' τ')) : p = p' ∧ Join S κ κ' ∧ Join S τ τ' := by
  obtain ⟨u, h₁, h₂⟩ := h
  obtain ⟨a, b, rfl, h₃, h₄⟩ := h₁.quant_inv
  obtain ⟨a', b', e, h₅, h₆⟩ := h₂.quant_inv
  simp only [Tm.quant.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨rfl, ⟨a, h₃, h₅⟩, ⟨b, h₄, h₆⟩⟩

/-- Pointwise many-step reduction of the arguments of a spine. -/
inductive ArgsPRs (S : Sig) : List (Phase × Tm) → List (Phase × Tm) → Prop
  | nil : ArgsPRs S [] []
  | cons {p : Phase} {a a' : Tm} {l l' : List (Phase × Tm)} :
      PRs S a a' → ArgsPRs S l l' → ArgsPRs S ((p, a) :: l) ((p, a') :: l')

theorem ArgsPRs.refl {S : Sig} : ∀ l : List (Phase × Tm), ArgsPRs S l l
  | [] => .nil
  | _ :: l => .cons (.refl _) (ArgsPRs.refl l)

theorem ArgsPRs.step {S : Sig} : ∀ {l l' l'' : List (Phase × Tm)}, ArgsPR S l l' →
    ArgsPRs S l' l'' → ArgsPRs S l l''
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ h₂, .cons h₃ h₄ => .cons (.step h₁ h₃) (ArgsPRs.step h₂ h₄)

theorem PRs.spine {S : Sig} {t u : Tm} {h : Head} {l : List (Phase × Tm)} (hr : PRs S t u)
    (e : t.headArgs = (.rigid h, l)) : ∃ l', u.headArgs = (.rigid h, l') ∧ ArgsPRs S l l' := by
  induction hr generalizing l with
  | refl => exact ⟨l, e, ArgsPRs.refl l⟩
  | step h₁ _ ih =>
    obtain ⟨l₁, e₁, hl₁⟩ := h₁.spine e
    obtain ⟨l₂, e₂, hl₂⟩ := ih e₁
    exact ⟨l₂, e₂, ArgsPRs.step hl₁ hl₂⟩

/-- Pointwise joinability of the arguments of two spines. -/
inductive ArgsJoin (S : Sig) : List (Phase × Tm) → List (Phase × Tm) → Prop
  | nil : ArgsJoin S [] []
  | cons {p : Phase} {a a' : Tm} {l l' : List (Phase × Tm)} :
      Join S a a' → ArgsJoin S l l' → ArgsJoin S ((p, a) :: l) ((p, a') :: l')

theorem ArgsJoin.of_PRs {S : Sig} : ∀ {l l' m : List (Phase × Tm)}, ArgsPRs S l m →
    ArgsPRs S l' m → ArgsJoin S l l'
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ h₂, .cons h₃ h₄ => .cons ⟨_, h₁, h₃⟩ (ArgsJoin.of_PRs h₂ h₄)

theorem ArgsJoin.length {S : Sig} : ∀ {l l' : List (Phase × Tm)}, ArgsJoin S l l' →
    l'.length = l.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.length]

theorem Join.spine_inv {S : Sig} {t t' : Tm} {h h' : Head} {l l' : List (Phase × Tm)}
    (hj : Join S t t') (e : t.headArgs = (.rigid h, l)) (e' : t'.headArgs = (.rigid h', l')) :
    h = h' ∧ ArgsJoin S l l' := by
  obtain ⟨u, h₁, h₂⟩ := hj
  obtain ⟨m, em, hm⟩ := h₁.spine e
  obtain ⟨m', em', hm'⟩ := h₂.spine e'
  rw [em] at em'
  simp only [Prod.mk.injEq, Tm.rigid.injEq] at em'
  obtain ⟨rfl, rfl⟩ := em'
  exact ⟨rfl, ArgsJoin.of_PRs hm hm'⟩

theorem PRs.spine_ne_quant {S : Sig} {t : Tm} {h : Head} {l : List (Phase × Tm)} {p : Phase}
    {κ τ : Tm} (e : t.headArgs = (.rigid h, l)) (hr : PRs S t (.quant p κ τ)) : False := by
  obtain ⟨l', e', -⟩ := hr.spine e
  simp [Tm.headArgs] at e'

theorem Join.spine_quant {S : Sig} {t : Tm} {h : Head} {l : List (Phase × Tm)} {p : Phase}
    {κ τ : Tm} (e : t.headArgs = (.rigid h, l)) (hj : Join S t (.quant p κ τ)) : False := by
  obtain ⟨u, h₁, h₂⟩ := hj
  obtain ⟨κ', τ', rfl, -, -⟩ := h₂.quant_inv
  exact PRs.spine_ne_quant e h₁

end DependentCore.Evidence
