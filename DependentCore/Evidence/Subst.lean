import DependentCore.Evidence.Syntax

/-!
# The evidence language: renaming, substitution and meta-operations

Parallel renaming and substitution on de Bruijn syntax, the substitution
`[δ/Δ]` of a vector for a telescope, and the meta-level operations used by the
typing rules and operational semantics: the derivable coercions (figure "Derivable rules for coercions"),
telescoped coercion extension `ω : Γ ≪ δ : Δ`, the merge of telescopes
`Δ ⋈ Δ'` and branch equality `alt ≈ alt'` (figure "Evidence for equality of case branches"), and coercion of a
dependent case branch `alt ▷ γ`.
-/

namespace DependentCore.Evidence

/-! ## Renaming -/

/-- Lift a renaming under one binder. -/
def upRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

/-- Lift a renaming under `n` binders. -/
def upRenN : Nat → (Nat → Nat) → Nat → Nat
  | 0, ρ => ρ
  | n + 1, ρ => upRen (upRenN n ρ)

mutual

def Tm.ren (ρ : Nat → Nat) : Tm → Tm
  | .var i => .var (ρ i)
  | .app f p s => .app (f.ren ρ) p (s.ren ρ)
  | .quant p κ τ => .quant p (κ.ren ρ) (τ.ren (upRen ρ))
  | .rigid h => .rigid h
  | .fn F v => .fn F (v.ren ρ)
  | .cast t γ => .cast (t.ren ρ) (γ.ren ρ)
  | .lam p κ b => .lam p (κ.ren ρ) (b.ren (upRen ρ))
  | .case d s as => .case d (s.ren ρ) (as.ren ρ)
  | .ax C => .ax C
  | .resp ω Δ τ => .resp (ω.ren ρ) (Δ.ren ρ) (τ.ren (upRenN Δ.length ρ))
  | .left γ => .left (γ.ren ρ)
  | .right γ => .right (γ.ren ρ)
  | .congApp p γ η => .congApp p (γ.ren ρ) (η.ren ρ)
  | .congAppPrf γ η₁ η₂ => .congAppPrf (γ.ren ρ) (η₁.ren ρ) (η₂.ren ρ)
  | .congQuant p η γ => .congQuant p (η.ren ρ) (γ.ren ρ)
  | .congCase d γ as as' ηs => .congCase d (γ.ren ρ) (as.ren ρ) (as'.ren ρ) (ηs.ren ρ)
  | .inst γ η => .inst (γ.ren ρ) (η.ren ρ)
  | .instPrf γ η₁ η₂ => .instPrf (γ.ren ρ) (η₁.ren ρ) (η₂.ren ρ)
  | .coh γ η => .coh (γ.ren ρ) (η.ren ρ)
  | .kind γ => .kind (γ.ren ρ)
  | .step τ => .step (τ.ren ρ)

def Vec.ren (ρ : Nat → Nat) : Vec → Vec
  | .nil => .nil
  | .snoc v t => .snoc (v.ren ρ) (t.ren ρ)

/-- Renaming a telescope: each entry is renamed under the preceding bindings. -/
def Tele.ren (ρ : Nat → Nat) : Tele → Tele
  | .nil => .nil
  | .snoc Δ p κ => .snoc (Δ.ren ρ) p (κ.ren (upRenN Δ.length ρ))

def Telco.ren (ρ : Nat → Nat) : Telco → Telco
  | .nil => .nil
  | .snocTy ω τ υ γ => .snocTy (ω.ren ρ) (τ.ren ρ) (υ.ren ρ) (γ.ren ρ)
  | .snocNon ω t t' => .snocNon (ω.ren ρ) (t.ren ρ) (t'.ren ρ)
  | .snocDyn ω => .snocDyn (ω.ren ρ)

def Alt.ren (ρ : Nat → Nat) : Alt → Alt
  | .mk K Δ b => .mk K (Δ.ren ρ) (b.ren (upRenN Δ.length ρ))

def Alts.ren (ρ : Nat → Nat) : Alts → Alts
  | .nil => .nil
  | .cons a as => .cons (a.ren ρ) (as.ren ρ)

end

/-- Weakening by `n` binders. -/
def Tm.shift (n : Nat) (t : Tm) : Tm := t.ren (· + n)

/-! ## Substitution -/

/-- Lift a substitution under one binder. -/
def upSub (σ : Nat → Tm) : Nat → Tm
  | 0 => .var 0
  | i + 1 => (σ i).shift 1

/-- Lift a substitution under `n` binders. -/
def upSubN : Nat → (Nat → Tm) → Nat → Tm
  | 0, σ => σ
  | n + 1, σ => upSub (upSubN n σ)

mutual

def Tm.subst (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .app f p s => .app (f.subst σ) p (s.subst σ)
  | .quant p κ τ => .quant p (κ.subst σ) (τ.subst (upSub σ))
  | .rigid h => .rigid h
  | .fn F v => .fn F (v.subst σ)
  | .cast t γ => .cast (t.subst σ) (γ.subst σ)
  | .lam p κ b => .lam p (κ.subst σ) (b.subst (upSub σ))
  | .case d s as => .case d (s.subst σ) (as.subst σ)
  | .ax C => .ax C
  | .resp ω Δ τ => .resp (ω.subst σ) (Δ.subst σ) (τ.subst (upSubN Δ.length σ))
  | .left γ => .left (γ.subst σ)
  | .right γ => .right (γ.subst σ)
  | .congApp p γ η => .congApp p (γ.subst σ) (η.subst σ)
  | .congAppPrf γ η₁ η₂ => .congAppPrf (γ.subst σ) (η₁.subst σ) (η₂.subst σ)
  | .congQuant p η γ => .congQuant p (η.subst σ) (γ.subst σ)
  | .congCase d γ as as' ηs => .congCase d (γ.subst σ) (as.subst σ) (as'.subst σ) (ηs.subst σ)
  | .inst γ η => .inst (γ.subst σ) (η.subst σ)
  | .instPrf γ η₁ η₂ => .instPrf (γ.subst σ) (η₁.subst σ) (η₂.subst σ)
  | .coh γ η => .coh (γ.subst σ) (η.subst σ)
  | .kind γ => .kind (γ.subst σ)
  | .step τ => .step (τ.subst σ)

def Vec.subst (σ : Nat → Tm) : Vec → Vec
  | .nil => .nil
  | .snoc v t => .snoc (v.subst σ) (t.subst σ)

/-- Substitution in a telescope: each entry is substituted under the preceding
bindings. -/
def Tele.subst (σ : Nat → Tm) : Tele → Tele
  | .nil => .nil
  | .snoc Δ p κ => .snoc (Δ.subst σ) p (κ.subst (upSubN Δ.length σ))

def Telco.subst (σ : Nat → Tm) : Telco → Telco
  | .nil => .nil
  | .snocTy ω τ υ γ => .snocTy (ω.subst σ) (τ.subst σ) (υ.subst σ) (γ.subst σ)
  | .snocNon ω t t' => .snocNon (ω.subst σ) (t.subst σ) (t'.subst σ)
  | .snocDyn ω => .snocDyn (ω.subst σ)

def Alt.subst (σ : Nat → Tm) : Alt → Alt
  | .mk K Δ b => .mk K (Δ.subst σ) (b.subst (upSubN Δ.length σ))

def Alts.subst (σ : Nat → Tm) : Alts → Alts
  | .nil => .nil
  | .cons a as => .cons (a.subst σ) (as.subst σ)

end

/-- The substitution `[δ/Δ]` replacing the variables of a telescope `Δ` with the
elements of a vector `δ` of the same length: index `i < |δ|` is replaced by the
`i`th element from the right, and the remaining indices are lowered by `|δ|`. -/
def Vec.toSubst : Vec → Nat → Tm
  | .nil, i => .var i
  | .snoc _ t, 0 => t
  | .snoc v _, i + 1 => v.toSubst i

/-- Single substitution `[s/a] τ` for the most recently bound variable. -/
def Tm.subst1 (τ s : Tm) : Tm := τ.subst (Vec.toSubst (.snoc .nil s))

/-! ## Derivable coercions (figure "Derivable rules for coercions")

Reflexivity, symmetry and transitivity are not primitive coercion forms: they are
defined in terms of `resp`.  Since their expansions mention the types related by
their arguments, these must be supplied explicitly here. -/

namespace Tm

/-- Non-dependent function type `τ → υ`, i.e. `dyn x : τ . υ`. -/
def arr (τ υ : Tm) : Tm := quant .dyn τ (υ.shift 1)

/-- Reflexivity `⟨τ⟩ = resp nil nil τ`. -/
def refl (τ : Tm) : Tm := resp .nil .nil τ

/-- The telescope `(∀ a : *, ∀ b : a)` used in the expansions of `sym` and
`trans`. -/
def symTele : Tele := .snoc (.snoc .nil .all star) .all (var 0)

/-- Symmetry: if `γ : (τ₁ : κ₁) ~ (τ₂ : κ₂)` then
`sym γ = ⟨τ₁⟩ ▷ resp ((κ₁, κ₂, kind γ), (τ₁, τ₂, γ)) (∀ a : *, ∀ b : a) (b ~ τ₁)`
has type `(τ₂ : κ₂) ~ (τ₁ : κ₁)`. -/
def sym (κ₁ κ₂ τ₁ τ₂ γ : Tm) : Tm :=
  cast (refl τ₁)
    (resp (.snocTy (.snocTy .nil κ₁ κ₂ (kind γ)) τ₁ τ₂ γ) symTele
      (eqTy (var 1) (κ₁.shift 2) (var 0) (τ₁.shift 2)))

/-- Transitivity: if `γ₁ : (τ₁ : κ₁) ~ (τ₂ : κ₂)` and `γ₂ : (τ₂ : κ₂) ~ (τ₃ : κ₃)`
then `γ₁ ; γ₂ = γ₁ ▷ resp ((κ₂, κ₃, kind γ₂), (τ₂, τ₃, γ₂)) (∀ a : *, ∀ b : a) (τ₁ ~ b)`
has type `(τ₁ : κ₁) ~ (τ₃ : κ₃)`. -/
def trans (κ₁ τ₁ κ₂ τ₂ κ₃ τ₃ γ₁ γ₂ : Tm) : Tm :=
  cast γ₁
    (resp (.snocTy (.snocTy .nil κ₂ κ₃ (kind γ₂)) τ₂ τ₃ γ₂) symTele
      (eqTy (κ₁.shift 2) (var 1) (τ₁.shift 2) (var 0)))

/-- `left` iterated `k` times. -/
def lefts : Nat → Tm → Tm
  | 0, γ => γ
  | k + 1, γ => left (lefts k γ)

/-- Injectivity `nth^i γ = right (left^(n-i) γ)`, where `γ` relates two
applications of a head to `n` arguments.  Here `j` is the 0-based index
(so `j = i - 1`). -/
def nth (n j : Nat) (γ : Tm) : Tm := right (lefts (n - 1 - j) γ)

/-- Congruence for the runtime function space,
`cong^dyn η γ : (τ₁ → υ₁) ~ (τ₂ → υ₂)` where `η : τ₁ ~ τ₂` and `γ : υ₁ ~ υ₂`. -/
def congDyn (τ₁ τ₂ υ₁ υ₂ η γ : Tm) : Tm :=
  resp (.snocTy (.snocTy .nil τ₁ τ₂ η) υ₁ υ₂ γ)
    (.snoc (.snoc .nil .all star) .all star) (arr (var 1) (var 0))

end Tm

/-! ## Telescoped coercion extension

`ω : Γ ≪ δ : Δ` (Subsection "The push rule for scrutinees").  If `ω` is a
telescoped coercion in `Γ` and `δ` is a vector in `[lefts ω/Γ] Δ`, then the
result `ω'` is such that `ω, ω'` is a telescoped coercion in `Γ, Δ`.  Here `Γ`
and `Δ` are telescopes relative to the ambient context, while `ω` and `δ` live
in the ambient context.

In the repaired system telescoped coercions carry no runtime terms, so the
coerced runtime arguments cannot be read off `rights ω'`.
Instead the coerced arguments `δ'` are returned alongside `ω'`; for type and
proof bindings they coincide with `rights ω'`. -/
def tcext (ω : Telco) (Γ : Tele) : Vec → Tele → Telco × List Tm
  | .snoc δ τ, .snoc Δ p κ =>
    let r := tcext ω Γ δ Δ
    let γ := Tm.resp (ω.append r.1) (Γ.append Δ) κ
    match p with
    | .all | .pi =>
      -- `(τ, τ ▷ γ, sym (coh ⟨τ⟩ γ))`, where `coh ⟨τ⟩ γ : (τ ▷ γ) ~ τ`
      let κl := κ.subst (ω.append r.1).lefts.toSubst
      let κr := κ.subst (ω.append r.1).rights.toSubst
      (.snocTy r.1 τ (.cast τ γ) (Tm.sym κr κl (.cast τ γ) τ (.coh (Tm.refl τ) γ)),
       r.2 ++ [.cast τ γ])
    | .prf | .irr => (.snocNon r.1 τ (.cast τ γ), r.2 ++ [.cast τ γ])
    | .dyn => (.snocDyn r.1, r.2 ++ [.cast τ γ])
  | _, _ => (.nil, [])

/-! ## Equality of case branches (figure "Evidence for equality of case branches") -/

/-- The merge `Δ ⋈ Δ'` of two telescopes binding corresponding variables
(`Tel <~> Tel'` in ott).  Returns the merged telescope together with renamings
that map the variables of `Γ, Δ` (respectively `Γ, Δ'`) to those of `Γ, Δ ⋈ Δ'`.
Corresponding bindings must be at the same phase; type-phase bindings
additionally get a coercion relating the two variables, and proof bindings
are merged at phase `pp` (`prf` in the thesis; `irr` in the repaired rules, so
that the merged proof variables are unavailable as evidence).  Returns `none`
if the telescopes do not match. -/
def Tele.merge (pp : Phase) : Tele → Tele → Option (Tele × (Nat → Nat) × (Nat → Nat))
  | .nil, .nil => some (.nil, id, id)
  | .snoc Δ p κ, .snoc Δ' p' κ' =>
    if p = p' then
      (Tele.merge pp Δ Δ').map fun (M, ρ, ρ') =>
        match p with
        | .all | .pi =>
          -- `M, p a : κ, p a' : κ', prf c : a ~ a'`
          (.snoc (.snoc (.snoc M p (κ.ren ρ)) p ((κ'.ren ρ').shift 1)) .prf
              (Tm.eqTy ((κ.ren ρ).shift 2) ((κ'.ren ρ').shift 2) (.var 1) (.var 0)),
           fun | 0 => 2 | i + 1 => ρ i + 3,
           fun | 0 => 1 | i + 1 => ρ' i + 3)
        | .prf | .irr =>
          -- `M, pp x : τ, pp x' : τ'`
          (.snoc (.snoc M pp (κ.ren ρ)) pp ((κ'.ren ρ').shift 1),
           fun | 0 => 1 | i + 1 => ρ i + 2,
           fun | 0 => 0 | i + 1 => ρ' i + 2)
        | .dyn =>
          -- `M, dyn x : τ, dyn x' : τ'`
          (.snoc (.snoc M .dyn (κ.ren ρ)) .dyn ((κ'.ren ρ').shift 1),
           fun | 0 => 1 | i + 1 => ρ i + 2,
           fun | 0 => 0 | i + 1 => ρ' i + 2)
    else none
  | _, _ => none

/-! ## Coercion of dependent case branches

`alt ▷ γ`, where `γ : ε ~ ε'`:
`(K (Δ, prf c : ε ~ K δ) → ρ) ▷ γ = K (Δ, prf c' : ε' ~ K δ) → [γ ; c' / c] ρ`.
The new scrutinee `ε'` is supplied explicitly. -/
def Alt.dcast (γ s' : Tm) : Alt → Alt
  | a@(.mk K (.snoc Δ .prf φ) b) =>
    match φ.asEq? with
    | some (κ₁, κ₂, s, r) =>
      let n := Δ.length
      let σ : Nat → Tm
        | 0 => Tm.trans (κ₁.shift 1) (s.shift 1) (κ₁.shift 1) (s'.shift (n + 1))
                 (κ₂.shift 1) (r.shift 1) (γ.shift (n + 1)) (.var 0)
        | i + 1 => .var (i + 1)
      .mk K (.snoc Δ .prf (Tm.eqTy κ₁ κ₂ (s'.shift n) r)) (b.subst σ)
    | none => a
  | a => a

end DependentCore.Evidence
