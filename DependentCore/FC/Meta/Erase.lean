import DependentCore.FC.Meta.Progress

/-!
# GHC Core: erasure of types

The erasure of a type drops its casts and replaces its coercion types by a
constant, keeping its structure otherwise.  Representational equality of erased
types (`RepEq`) is equality up to the arguments of type constructors at
phantom positions, and up to representational equality at representational
positions.  These are the model of coercions used to prove consistency.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

/-! ## Erasure -/

/-- The erasure of every coercion type. -/
def Tm.erasedCo : Tm := .coTy (.tyConApp .coKind .nil)

mutual

/-- The erasure of a type: casts are dropped and coercion types replaced by a
constant.  Other forms are left unchanged. -/
def Tm.erase : Tm → Tm
  | .appTy a b => .appTy a.erase b.erase
  | .tyConApp T ts => .tyConApp T ts.erase
  | .forAllTy s κ t => .forAllTy s κ.erase t.erase
  | .castTy t _ => t.erase
  | .coTy _ => Tm.erasedCo
  | t => t

def Tms.erase : Tms → Tms
  | .nil => .nil
  | .cons t ts => .cons t.erase ts.erase

end

mutual
theorem Tm.erase_ren : ∀ (t : Tm) (ρ : Nat → Nat), (t.ren ρ).erase = t.erase.ren ρ
  | .var .., _ => rfl
  | .lit .., _ => rfl
  | .appTy a b, ρ => by simp only [Tm.ren, Tm.erase, Tm.erase_ren a, Tm.erase_ren b]
  | .tyConApp T ts, ρ => by simp only [Tm.ren, Tm.erase, Tms.erase_ren ts]
  | .funTy .., _ => rfl
  | .forAllTy s κ t, ρ => by simp only [Tm.ren, Tm.erase, Tm.erase_ren κ, Tm.erase_ren t]
  | .castTy t γ, ρ => by simp only [Tm.ren, Tm.erase, Tm.erase_ren t]
  | .coTy γ, ρ => rfl
  | .refl .., _ => rfl
  | .grefl .., _ => rfl
  | .greflCo .., _ => rfl
  | .tyConAppCo .., _ => rfl
  | .funCo .., _ => rfl
  | .appCo .., _ => rfl
  | .forAllCo .., _ => rfl
  | .axiomInstCo .., _ => rfl
  | .univCo .., _ => rfl
  | .sym .., _ => rfl
  | .trans .., _ => rfl
  | .axiomRuleCo .., _ => rfl
  | .nth .., _ => rfl
  | .lr .., _ => rfl
  | .inst .., _ => rfl
  | .kind .., _ => rfl
  | .sub .., _ => rfl
  | .con .., _ => rfl
  | .app .., _ => rfl
  | .jump .., _ => rfl
  | .lam .., _ => rfl
  | .letNonRec .., _ => rfl
  | .letRec .., _ => rfl
  | .joinNonRec .., _ => rfl
  | .joinRec .., _ => rfl
  | .case .., _ => rfl
  | .cast .., _ => rfl
  | .tick .., _ => rfl
  | .type .., _ => rfl
  | .coercion .., _ => rfl
theorem Tms.erase_ren : ∀ (ts : Tms) (ρ : Nat → Nat), (ts.ren ρ).erase = ts.erase.ren ρ
  | .nil, _ => rfl
  | .cons t ts, ρ => by simp only [Tms.ren, Tms.erase, Tm.erase_ren t, Tms.erase_ren ts]
end

theorem Tm.erase_shift (t : Tm) (n : Nat) : (t.shift n).erase = t.erase.shift n :=
  Tm.erase_ren t _

/-! ## Types -/

/-- `P` extended with a new variable `0`, satisfying `b`. -/
def consP (b : Prop) (P : Nat → Prop) : Nat → Prop
  | 0 => b
  | i + 1 => P i

mutual

/-- `t` has the form of a type whose type variables satisfy `P` (coercions
inside it are arbitrary). -/
inductive IsTy : (Nat → Prop) → Tm → Prop where
  | var {P : Nat → Prop} {i : Nat} : P i → IsTy P (.var i)
  | lit {P : Nat → Prop} {l : Lit} : IsTy P (.lit l)
  | appTy {P : Nat → Prop} {a b : Tm} : IsTy P a → IsTy P b → IsTy P (.appTy a b)
  | tyConApp {P : Nat → Prop} {T : TyCon} {ts : Tms} : IsTys P ts → IsTy P (.tyConApp T ts)
  | forAllTy {P : Nat → Prop} {s : VarSort} {κ t : Tm} :
      IsTy P κ → IsTy (consP (s = .ty) P) t → IsTy P (.forAllTy s κ t)
  | castTy {P : Nat → Prop} {t γ : Tm} : IsTy P t → IsTy P (.castTy t γ)
  | coTy {P : Nat → Prop} {γ : Tm} : IsTy P (.coTy γ)

inductive IsTys : (Nat → Prop) → Tms → Prop where
  | nil {P : Nat → Prop} : IsTys P .nil
  | cons {P : Nat → Prop} {t : Tm} {ts : Tms} : IsTy P t → IsTys P ts → IsTys P (.cons t ts)

end

theorem consP_mono {b c : Prop} {P Q : Nat → Prop} (hb : b → c) (h : ∀ i, P i → Q i) :
    ∀ i, consP b P i → consP c Q i
  | 0, hi => hb hi
  | i + 1, hi => h i hi

mutual

theorem IsTy.mono {P Q : Nat → Prop} (h : ∀ i, P i → Q i) : ∀ {t : Tm}, IsTy P t → IsTy Q t
  | _, .var hi => .var (h _ hi)
  | _, .lit => .lit
  | _, .appTy h₁ h₂ => .appTy (h₁.mono h) (h₂.mono h)
  | _, .tyConApp hs => .tyConApp (hs.mono h)
  | _, .forAllTy h₁ h₂ => .forAllTy (h₁.mono h) (h₂.mono (consP_mono id h))
  | _, .castTy h₁ => .castTy (h₁.mono h)
  | _, .coTy => .coTy

theorem IsTys.mono {P Q : Nat → Prop} (h : ∀ i, P i → Q i) : ∀ {ts : Tms}, IsTys P ts → IsTys Q ts
  | _, .nil => .nil
  | _, .cons h₁ h₂ => .cons (h₁.mono h) (h₂.mono h)

end

theorem upSub_erase (σ : Nat → Tm) : Tm.erase ∘ upSub σ = upSub (Tm.erase ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [Function.comp, upSub]; exact Tm.erase_shift _ 1

mutual

/-- Erasure commutes with substitution into types. -/
theorem IsTy.erase_subst {P : Nat → Prop} : ∀ {t : Tm}, IsTy P t → ∀ σ : Nat → Tm,
    (t.subst σ).erase = t.erase.subst (Tm.erase ∘ σ)
  | _, .var _, _ => rfl
  | _, .lit, _ => rfl
  | _, .appTy h₁ h₂, σ => by simp only [Tm.subst, Tm.erase, h₁.erase_subst σ, h₂.erase_subst σ]
  | _, .tyConApp hs, σ => by simp only [Tm.subst, Tm.erase, hs.erase_subst σ]
  | _, .forAllTy h₁ h₂, σ => by
    simp only [Tm.subst, Tm.erase, h₁.erase_subst σ, h₂.erase_subst (upSub σ), upSub_erase]
  | _, .castTy h₁, σ => by simp only [Tm.subst, Tm.erase, h₁.erase_subst σ]
  | _, .coTy, _ => rfl

theorem IsTys.erase_subst {P : Nat → Prop} : ∀ {ts : Tms}, IsTys P ts → ∀ σ : Nat → Tm,
    (ts.subst σ).erase = ts.erase.subst (Tm.erase ∘ σ)
  | _, .nil, _ => rfl
  | _, .cons h₁ h₂, σ => by simp only [Tms.subst, Tms.erase, h₁.erase_subst σ, h₂.erase_subst σ]

end

theorem upSub_congr {P : Nat → Prop} {b : Prop} {σ τ : Nat → Tm} (h : ∀ i, P i → σ i = τ i) :
    ∀ i, consP b P i → upSub σ i = upSub τ i
  | 0, _ => rfl
  | i + 1, hi => by simp only [upSub]; rw [h i hi]

mutual

/-- The erasure of a type mentions only its type variables. -/
theorem IsTy.erase_subst_congr {P : Nat → Prop} : ∀ {t : Tm}, IsTy P t → ∀ {σ τ : Nat → Tm},
    (∀ i, P i → σ i = τ i) → t.erase.subst σ = t.erase.subst τ
  | _, .var hi, _, _, h => h _ hi
  | _, .lit, _, _, _ => rfl
  | _, .appTy h₁ h₂, _, _, h => by
    simp only [Tm.erase, Tm.subst, h₁.erase_subst_congr h, h₂.erase_subst_congr h]
  | _, .tyConApp hs, _, _, h => by simp only [Tm.erase, Tm.subst, hs.erase_subst_congr h]
  | _, .forAllTy h₁ h₂, _, _, h => by
    simp only [Tm.erase, Tm.subst, h₁.erase_subst_congr h, h₂.erase_subst_congr (upSub_congr h)]
  | _, .castTy h₁, _, _, h => by simp only [Tm.erase]; exact h₁.erase_subst_congr h
  | _, .coTy, _, _, _ => rfl

theorem IsTys.erase_subst_congr {P : Nat → Prop} : ∀ {ts : Tms}, IsTys P ts → ∀ {σ τ : Nat → Tm},
    (∀ i, P i → σ i = τ i) → ts.erase.subst σ = ts.erase.subst τ
  | _, .nil, _, _, _ => rfl
  | _, .cons h₁ h₂, _, _, h => by
    simp only [Tms.erase, Tms.subst, h₁.erase_subst_congr h, h₂.erase_subst_congr h]

end

/-- Substitutions agreeing up to erasure on the type variables of a type give
the same erasure. -/
theorem IsTy.erase_subst_eq {P : Nat → Prop} {t : Tm} (h : IsTy P t) {σ τ : Nat → Tm}
    (hστ : ∀ i, P i → (σ i).erase = (τ i).erase) : (t.subst σ).erase = (t.subst τ).erase := by
  rw [h.erase_subst, h.erase_subst]
  exact h.erase_subst_congr fun i hi => hστ i hi

mutual

theorem IsTy.ren {P Q : Nat → Prop} {ρ : Nat → Nat} (h : ∀ i, P i → Q (ρ i)) :
    ∀ {t : Tm}, IsTy P t → IsTy Q (t.ren ρ)
  | _, .var hi => .var (h _ hi)
  | _, .lit => .lit
  | _, .appTy h₁ h₂ => .appTy (h₁.ren h) (h₂.ren h)
  | _, .tyConApp hs => .tyConApp (hs.ren h)
  | _, .forAllTy h₁ h₂ => .forAllTy (h₁.ren h) (h₂.ren (fun i hi => by
      cases i with
      | zero => exact hi
      | succ i => exact h i hi))
  | _, .castTy h₁ => .castTy (h₁.ren h)
  | _, .coTy => .coTy

theorem IsTys.ren {P Q : Nat → Prop} {ρ : Nat → Nat} (h : ∀ i, P i → Q (ρ i)) :
    ∀ {ts : Tms}, IsTys P ts → IsTys Q (ts.ren ρ)
  | _, .nil => .nil
  | _, .cons h₁ h₂ => .cons (h₁.ren h) (h₂.ren h)

end

mutual

theorem IsTy.subst {P Q : Nat → Prop} {σ : Nat → Tm} (h : ∀ i, P i → IsTy Q (σ i)) :
    ∀ {t : Tm}, IsTy P t → IsTy Q (t.subst σ)
  | _, .var hi => h _ hi
  | _, .lit => .lit
  | _, .appTy h₁ h₂ => .appTy (h₁.subst h) (h₂.subst h)
  | _, .tyConApp hs => .tyConApp (hs.subst h)
  | _, .forAllTy h₁ h₂ => .forAllTy (h₁.subst h) (h₂.subst (fun i hi => by
      cases i with
      | zero => exact .var hi
      | succ i => exact (h i hi).ren (Q := consP _ Q) (ρ := (· + 1)) (fun j hj => hj)))
  | _, .castTy h₁ => .castTy (h₁.subst h)
  | _, .coTy => .coTy

theorem IsTys.subst {P Q : Nat → Prop} {σ : Nat → Tm} (h : ∀ i, P i → IsTy Q (σ i)) :
    ∀ {ts : Tms}, IsTys P ts → IsTys Q (ts.subst σ)
  | _, .nil => .nil
  | _, .cons h₁ h₂ => .cons (h₁.subst h) (h₂.subst h)

end

/-- The type variables of a context. -/
def Ctx.TyVar (Γ : Ctx) (i : Nat) : Prop := ∃ κ, Γ.varEntry i = some (.ty κ)

theorem Ctx.tyVar_cons (Γ : Ctx) (e : Entry) (b : Prop) (hb : (∃ κ, e = .ty κ) → b) :
    ∀ i, Ctx.TyVar (e :: Γ) i → consP b (Ctx.TyVar Γ) i
  | 0, ⟨κ, hκ⟩ => by
    simp only [Ctx.varEntry_cons_zero, Option.some.injEq] at hκ
    cases e <;> simp [Entry.shift_def] at hκ
    exact hb ⟨_, rfl⟩
  | i + 1, ⟨κ, hκ⟩ => by
    rw [Ctx.varEntry_cons_succ] at hκ
    obtain ⟨e₀, he₀, h⟩ := Option.map_eq_some_iff.1 hκ
    cases e₀ <;> simp [Entry.shift_def] at h
    exact ⟨_, he₀⟩

mutual

theorem TyK.isTy {Γ : Ctx} {t κ : Tm} : TyK S Γ t κ → IsTy (Ctx.TyVar Γ) t
  | .var h => .var ⟨_, h⟩
  | .appTy h₁ h₂ _ => .appTy h₁.isTy h₂.isTy
  | .tyConApp _ _ hs _ => .tyConApp hs.isTy
  | .forAllTy h₁ h₂ _ =>
    .forAllTy h₁.isTy (h₂.isTy.mono (Ctx.tyVar_cons _ _ _ (fun _ => rfl)))
  | .forAllTyCo _ h₁ h₂ _ =>
    .forAllTy h₁.isTy (h₂.isTy.mono (Ctx.tyVar_cons _ _ _ (fun ⟨_, h⟩ => by cases h)))
  | .lit => .lit
  | .castTy h₁ _ => .castTy h₁.isTy
  | .coTy _ _ _ => .coTy
  | .coTyRep _ _ _ => .coTy

theorem TysK.isTy {Γ : Ctx} {ts : Tms} {κs : List Tm} : TysK S Γ ts κs → IsTys (Ctx.TyVar Γ) ts
  | .nil => .nil
  | .cons h₁ h₂ => .cons h₁.isTy h₂.isTy

end

/-! ## Representational equality of erased types -/

mutual

/-- Representational equality of erased types: equality up to the arguments at
phantom positions of type constructors, and up to representational equality at
their representational positions (there are no newtype axioms). -/
inductive RepEq (S : Sig) : Tm → Tm → Prop where
  | refl (a : Tm) : RepEq S a a
  | tyConApp {T : TyCon} {ts ts' : Tms} : RepArgs S T 0 ts ts' → RepEq S (.tyConApp T ts) (.tyConApp T ts')
  | appTy {a a' b : Tm} : RepEq S a a' → RepEq S (.appTy a b) (.appTy a' b)
  | forAllTy {s : VarSort} {κ t t' : Tm} : RepEq S t t' → RepEq S (.forAllTy s κ t) (.forAllTy s κ t')

/-- The arguments of `T` from position `i`, related according to their roles. -/
inductive RepArgs (S : Sig) : TyCon → Nat → Tms → Tms → Prop where
  | nil {T : TyCon} {i : Nat} : RepArgs S T i .nil .nil
  | cons {T : TyCon} {i : Nat} {a a' : Tm} {ts ts' : Tms} :
      (S.roleAt .rep T i = .nom → a = a') → (S.roleAt .rep T i = .rep → RepEq S a a') →
      RepArgs S T (i + 1) ts ts' → RepArgs S T i (.cons a ts) (.cons a' ts')

end

theorem RepArgs.refl (T : TyCon) : ∀ (ts : Tms) (i : Nat), RepArgs S T i ts ts
  | .nil, _ => .nil
  | .cons _ ts, i => .cons (fun _ => rfl) (fun _ => .refl _) (RepArgs.refl T ts (i + 1))

mutual

theorem RepEq.symm {a b : Tm} : RepEq S a b → RepEq S b a
  | .refl _ => .refl _
  | .tyConApp h => .tyConApp h.symm
  | .appTy h => .appTy h.symm
  | .forAllTy h => .forAllTy h.symm

theorem RepArgs.symm {T : TyCon} {i : Nat} {ts ts' : Tms} : RepArgs S T i ts ts' → RepArgs S T i ts' ts
  | .nil => .nil
  | .cons h₁ h₂ h₃ => .cons (fun h => (h₁ h).symm) (fun h => (h₂ h).symm) h₃.symm

end

mutual

theorem RepEq.trans {a b c : Tm} : RepEq S a b → RepEq S b c → RepEq S a c
  | .refl _, h => h
  | h, .refl _ => h
  | .tyConApp h, .tyConApp h' => .tyConApp (h.trans h')
  | .appTy h, .appTy h' => .appTy (h.trans h')
  | .forAllTy h, .forAllTy h' => .forAllTy (h.trans h')

theorem RepArgs.trans {T : TyCon} {i : Nat} {ts ts' ts'' : Tms} :
    RepArgs S T i ts ts' → RepArgs S T i ts' ts'' → RepArgs S T i ts ts''
  | .nil, .nil => .nil
  | .cons h₁ h₂ h₃, .cons h₁' h₂' h₃' =>
    .cons (fun h => (h₁ h).trans (h₁' h)) (fun h => (h₂ h).trans (h₂' h)) (h₃.trans h₃')

end

mutual

theorem RepEq.subst {a b : Tm} (σ : Nat → Tm) : RepEq S a b → RepEq S (a.subst σ) (b.subst σ)
  | .refl _ => .refl _
  | .tyConApp h => .tyConApp (h.subst σ)
  | .appTy h => .appTy (h.subst σ)
  | .forAllTy h => .forAllTy (h.subst (upSub σ))

theorem RepArgs.subst {T : TyCon} {i : Nat} {ts ts' : Tms} (σ : Nat → Tm) :
    RepArgs S T i ts ts' → RepArgs S T i (ts.subst σ) (ts'.subst σ)
  | .nil => .nil
  | .cons h₁ h₂ h₃ => .cons (fun h => by rw [h₁ h]) (fun h => (h₂ h).subst σ) (h₃.subst σ)

end

theorem RepEq.rhead {a b : Tm} : RepEq S a b → a.rhead? = b.rhead?
  | .refl _ => rfl
  | .tyConApp (T := T) _ => by cases T <;> rfl
  | .appTy _ => rfl
  | .forAllTy _ => rfl

theorem RepEq.inv_forAllTy {s : VarSort} {κ t b : Tm} (h : RepEq S (.forAllTy s κ t) b) :
    ∃ t', b = .forAllTy s κ t' ∧ RepEq S t t' := by
  cases h with
  | refl => exact ⟨t, rfl, .refl _⟩
  | forAllTy h => exact ⟨_, rfl, h⟩

theorem RepEq.inv_tyConApp {T : TyCon} {ts : Tms} {b : Tm} (h : RepEq S (.tyConApp T ts) b) :
    ∃ ts', b = .tyConApp T ts' ∧ RepArgs S T 0 ts ts' := by
  cases h with
  | refl => exact ⟨ts, rfl, RepArgs.refl T ts 0⟩
  | tyConApp h => exact ⟨_, rfl, h⟩

theorem RepArgs.get {T : TyCon} : ∀ {i : Nat} {ts ts' : Tms}, RepArgs S T i ts ts' →
    ∀ {j : Nat} {a a' : Tm}, ts.get? j = some a → ts'.get? j = some a' →
    (S.roleAt .rep T (i + j) = .nom → a = a') ∧ (S.roleAt .rep T (i + j) = .rep → RepEq S a a')
  | _, _, _, .nil, _, _, _, h, _ => nomatch h
  | _, _, _, .cons h₁ h₂ _, 0, _, _, ha, ha' => by
    simp only [Tms.get?, Option.some.injEq] at ha ha'
    subst ha ha'
    exact ⟨h₁, h₂⟩
  | i, _, _, .cons _ _ h₃, j + 1, _, _, ha, ha' => by
    have := h₃.get (j := j) ha ha'
    rwa [show i + 1 + j = i + (j + 1) by omega] at this

end DependentCore.FC
