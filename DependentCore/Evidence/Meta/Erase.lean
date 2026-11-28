import DependentCore.Evidence.Meta.Progress

/-!
# Erasure of proofs

The consistency proof compares types up to reduction, ignoring the proofs they
contain.  The erasure `t.erase S` removes casts and replaces proofs by a
placeholder `□`: the arguments of proof applications, the proof arguments of
function calls (whose phases are found in the signature `S`), and coercion
evidence.  The type annotations of abstractions and case branches are also
replaced by `□`, since they do not take part in reduction.

Erasure commutes with renaming and substitution.
-/

namespace DependentCore.Evidence

/-- The placeholder `□` for erased proofs. -/
abbrev Tm.hole : Tm := .rigid .star

/-- The phases of a telescope, most recent first. -/
def Tele.revPhases : Tele → List Phase
  | .nil => []
  | .snoc Δ p _ => p :: Δ.revPhases

/-- The phases of the arguments of the function `F`, most recent first, as
declared in the signature. -/
def Sig.fnPhases : Sig → Name → List Phase
  | [], _ => []
  | .fn _ F' Δ _ :: S, F => if F' = F then Δ.revPhases else Sig.fnPhases S F
  | _ :: S, F => Sig.fnPhases S F

/-- The shape of a telescope: its bindings, with every type replaced by `□`. -/
def Tele.shape : Tele → Tele
  | .nil => .nil
  | .snoc Δ p _ => .snoc Δ.shape p .hole

mutual

/-- Erasure of proofs. -/
def Tm.erase (S : Sig) : Tm → Tm
  | .var i => .var i
  | .app f p s => .app (f.erase S) p (if p.IsPrf then .hole else s.erase S)
  | .quant p κ τ => .quant p (κ.erase S) (τ.erase S)
  | .rigid h => .rigid h
  | .fn F δ => .fn F (Vec.erase S (S.fnPhases F) δ)
  | .cast t _ => t.erase S
  | .lam p _ b => .lam p .hole (b.erase S)
  | .case d s as => .case d (s.erase S) (Alts.erase S as)
  | _ => .hole

/-- Erasure of the arguments of a function call, given the phases of the
arguments, most recent first. -/
def Vec.erase (S : Sig) : List Phase → Vec → Vec
  | _, .nil => .nil
  | ps, .snoc v t => .snoc (Vec.erase S ps.tail v)
      (match ps with
       | p :: _ => if p.IsPrf then .hole else t.erase S
       | [] => t.erase S)

def Alts.erase (S : Sig) : Alts → Alts
  | .nil => .nil
  | .cons (.mk K Δ b) as => .cons (.mk K Δ.shape (b.erase S)) (Alts.erase S as)

end

/-! ## Basic properties -/

@[simp] theorem Tele.length_shape : ∀ Δ : Tele, Δ.shape.length = Δ.length
  | .nil => rfl
  | .snoc Δ _ _ => by simp [Tele.shape, Tele.length, Tele.length_shape Δ]

@[simp] theorem Tele.shape_ren (ρ : Nat → Nat) : ∀ Δ : Tele, (Δ.ren ρ).shape = Δ.shape
  | .nil => rfl
  | .snoc Δ _ _ => by simp [Tele.ren, Tele.shape, Tele.shape_ren ρ Δ]

@[simp] theorem Tele.shape_subst (σ : Nat → Tm) : ∀ Δ : Tele, (Δ.subst σ).shape = Δ.shape
  | .nil => rfl
  | .snoc Δ _ _ => by simp [Tele.subst, Tele.shape, Tele.shape_subst σ Δ]

@[simp] theorem Tele.shape_ren' (ρ : Nat → Nat) : ∀ Δ : Tele, Δ.shape.ren ρ = Δ.shape
  | .nil => rfl
  | .snoc Δ _ _ => by simp [Tele.ren, Tele.shape, Tele.shape_ren' ρ Δ, Tm.ren]

@[simp] theorem Tele.shape_subst' (σ : Nat → Tm) : ∀ Δ : Tele, Δ.shape.subst σ = Δ.shape
  | .nil => rfl
  | .snoc Δ _ _ => by simp [Tele.subst, Tele.shape, Tele.shape_subst' σ Δ, Tm.subst]

@[simp] theorem Tele.shape_shape : ∀ Δ : Tele, Δ.shape.shape = Δ.shape
  | .nil => rfl
  | .snoc Δ _ _ => by simp [Tele.shape, Tele.shape_shape Δ]

@[simp] theorem Vec.length_erase (S : Sig) : ∀ (ps : List Phase) (v : Vec),
    (Vec.erase S ps v).length = v.length
  | _, .nil => rfl
  | ps, .snoc v _ => by simp [Vec.erase, Vec.length, Vec.length_erase S ps.tail v]

/-! ## Erasure commutes with renaming and substitution -/

mutual

theorem Tm.erase_ren (S : Sig) : ∀ (t : Tm) (ρ : Nat → Nat), (t.ren ρ).erase S = (t.erase S).ren ρ
  | .var _, _ => rfl
  | .app f p s, ρ => by
    simp only [Tm.ren, Tm.erase, Tm.erase_ren S f ρ]
    split <;> simp [Tm.erase_ren S s ρ, Tm.ren]
  | .quant _ κ τ, ρ => by simp only [Tm.ren, Tm.erase, Tm.erase_ren S κ, Tm.erase_ren S τ]
  | .rigid _, _ => rfl
  | .fn F δ, ρ => by simp only [Tm.ren, Tm.erase, Vec.erase_ren S _ δ ρ]
  | .cast t _, ρ => by simp only [Tm.ren, Tm.erase, Tm.erase_ren S t ρ]
  | .lam _ _ b, ρ => by simp only [Tm.ren, Tm.erase, Tm.erase_ren S b]
  | .case _ s as, ρ => by simp only [Tm.ren, Tm.erase, Tm.erase_ren S s ρ, Alts.erase_ren S as ρ]
  | .ax _, _ => rfl
  | .resp .., _ => rfl
  | .left _, _ => rfl
  | .right _, _ => rfl
  | .congApp .., _ => rfl
  | .congAppPrf .., _ => rfl
  | .congQuant .., _ => rfl
  | .congCase .., _ => rfl
  | .inst .., _ => rfl
  | .instPrf .., _ => rfl
  | .coh .., _ => rfl
  | .kind _, _ => rfl
  | .step _, _ => rfl

theorem Vec.erase_ren (S : Sig) : ∀ (ps : List Phase) (v : Vec) (ρ : Nat → Nat),
    Vec.erase S ps (v.ren ρ) = (Vec.erase S ps v).ren ρ
  | _, .nil, _ => rfl
  | ps, .snoc v t, ρ => by
    simp only [Vec.ren, Vec.erase, Vec.erase_ren S ps.tail v ρ]
    rcases ps with _ | ⟨p, ps⟩
    · simp [Tm.erase_ren S t ρ]
    · simp only; split <;> simp [Tm.erase_ren S t ρ, Tm.ren]

theorem Alts.erase_ren (S : Sig) : ∀ (as : Alts) (ρ : Nat → Nat),
    Alts.erase S (as.ren ρ) = (Alts.erase S as).ren ρ
  | .nil, _ => rfl
  | .cons (.mk _ Δ b) as, ρ => by
    simp only [Alts.ren, Alt.ren, Alts.erase, Tele.shape_ren, Tele.shape_ren', Tele.length_shape,
      Tm.erase_ren S b, Alts.erase_ren S as ρ]

end

theorem Tm.erase_shift (S : Sig) (t : Tm) (n : Nat) : (t.shift n).erase S = (t.erase S).shift n :=
  Tm.erase_ren S t _

/-- The erasure of a substitution. -/
def Tm.eraseSubst (S : Sig) (σ : Nat → Tm) : Nat → Tm := fun i => (σ i).erase S

theorem upSub_erase (S : Sig) (σ : Nat → Tm) :
    Tm.eraseSubst S (upSub σ) = upSub (Tm.eraseSubst S σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [Tm.eraseSubst, upSub, Tm.erase_shift]

theorem upSubN_erase (S : Sig) (σ : Nat → Tm) :
    ∀ n, Tm.eraseSubst S (upSubN n σ) = upSubN n (Tm.eraseSubst S σ)
  | 0 => rfl
  | n + 1 => by simp only [upSubN, upSub_erase, upSubN_erase S σ n]

mutual

theorem Tm.erase_subst (S : Sig) : ∀ (t : Tm) (σ : Nat → Tm),
    (t.subst σ).erase S = (t.erase S).subst (Tm.eraseSubst S σ)
  | .var _, _ => rfl
  | .app f p s, σ => by
    simp only [Tm.subst, Tm.erase, Tm.erase_subst S f σ]
    split <;> simp [Tm.erase_subst S s σ, Tm.subst]
  | .quant _ κ τ, σ => by
    simp only [Tm.subst, Tm.erase, Tm.erase_subst S κ, Tm.erase_subst S τ, upSub_erase]
  | .rigid _, _ => rfl
  | .fn F δ, σ => by simp only [Tm.subst, Tm.erase, Vec.erase_subst S _ δ σ]
  | .cast t _, σ => by simp only [Tm.subst, Tm.erase, Tm.erase_subst S t σ]
  | .lam _ _ b, σ => by simp only [Tm.subst, Tm.erase, Tm.erase_subst S b, upSub_erase]
  | .case _ s as, σ => by
    simp only [Tm.subst, Tm.erase, Tm.erase_subst S s σ, Alts.erase_subst S as σ]
  | .ax _, _ => rfl
  | .resp .., _ => rfl
  | .left _, _ => rfl
  | .right _, _ => rfl
  | .congApp .., _ => rfl
  | .congAppPrf .., _ => rfl
  | .congQuant .., _ => rfl
  | .congCase .., _ => rfl
  | .inst .., _ => rfl
  | .instPrf .., _ => rfl
  | .coh .., _ => rfl
  | .kind _, _ => rfl
  | .step _, _ => rfl

theorem Vec.erase_subst (S : Sig) : ∀ (ps : List Phase) (v : Vec) (σ : Nat → Tm),
    Vec.erase S ps (v.subst σ) = (Vec.erase S ps v).subst (Tm.eraseSubst S σ)
  | _, .nil, _ => rfl
  | ps, .snoc v t, σ => by
    simp only [Vec.subst, Vec.erase, Vec.erase_subst S ps.tail v σ]
    rcases ps with _ | ⟨p, ps⟩
    · simp [Tm.erase_subst S t σ]
    · simp only; split <;> simp [Tm.erase_subst S t σ, Tm.subst]

theorem Alts.erase_subst (S : Sig) : ∀ (as : Alts) (σ : Nat → Tm),
    Alts.erase S (as.subst σ) = (Alts.erase S as).subst (Tm.eraseSubst S σ)
  | .nil, _ => rfl
  | .cons (.mk _ Δ b) as, σ => by
    simp only [Alts.subst, Alt.subst, Alts.erase, Tele.shape_subst, Tele.shape_subst',
      Tele.length_shape, Tm.erase_subst S b, upSubN_erase, Alts.erase_subst S as σ]

end

end DependentCore.Evidence
