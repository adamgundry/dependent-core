import DependentCore.FC.Syntax

/-!
# GHC Core: renaming and substitution

Parallel renaming and substitution on de Bruijn syntax.  A substitution maps
each variable to a term: a type for a type variable, a coercion for a coercion
variable, an expression for a term variable, and for a join-point label either
another label or an expression.  Substituting an expression `f` for a label
turns `jump l ē` into the application `f ē`.
-/

namespace DependentCore.FC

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
  | .lit x0 => .lit x0
  | .appTy x0 x1 => .appTy (x0.ren ρ) (x1.ren ρ)
  | .tyConApp x0 x1 => .tyConApp x0 (x1.ren ρ)
  | .funTy x0 x1 => .funTy (x0.ren ρ) (x1.ren ρ)
  | .forAllTy x0 x1 x2 => .forAllTy x0 (x1.ren ρ) (x2.ren (upRen ρ))
  | .castTy x0 x1 => .castTy (x0.ren ρ) (x1.ren ρ)
  | .coTy x0 => .coTy (x0.ren ρ)
  | .refl x0 => .refl (x0.ren ρ)
  | .grefl x0 x1 => .grefl x0 (x1.ren ρ)
  | .greflCo x0 x1 x2 => .greflCo x0 (x1.ren ρ) (x2.ren ρ)
  | .tyConAppCo x0 x1 x2 => .tyConAppCo x0 x1 (x2.ren ρ)
  | .funCo x0 x1 x2 => .funCo x0 (x1.ren ρ) (x2.ren ρ)
  | .appCo x0 x1 => .appCo (x0.ren ρ) (x1.ren ρ)
  | .forAllCo x0 x1 x2 => .forAllCo x0 (x1.ren ρ) (x2.ren (upRen ρ))
  | .axiomInstCo x0 x1 x2 => .axiomInstCo x0 x1 (x2.ren ρ)
  | .univCo x0 x1 x2 x3 x4 => .univCo x0 x1 (x2.ren ρ) (x3.ren ρ) (x4.ren ρ)
  | .sym x0 => .sym (x0.ren ρ)
  | .trans x0 x1 => .trans (x0.ren ρ) (x1.ren ρ)
  | .axiomRuleCo x0 x1 x2 => .axiomRuleCo x0 (x1.ren ρ) (x2.ren ρ)
  | .nth x0 x1 x2 => .nth x0 x1 (x2.ren ρ)
  | .lr x0 x1 => .lr x0 (x1.ren ρ)
  | .inst x0 x1 => .inst (x0.ren ρ) (x1.ren ρ)
  | .kind x0 => .kind (x0.ren ρ)
  | .sub x0 => .sub (x0.ren ρ)
  | .con x0 => .con x0
  | .app x0 x1 => .app (x0.ren ρ) (x1.ren ρ)
  | .jump l es => .jump (ρ l) (es.ren ρ)
  | .lam x0 x1 x2 => .lam x0 (x1.ren ρ) (x2.ren (upRen ρ))
  | .letNonRec x0 x1 x2 x3 => .letNonRec x0 (x1.ren ρ) (x2.ren ρ) (x3.ren (upRen ρ))
  | .letRec x0 x1 => .letRec (x0.ren ρ (upRenN x0.length ρ)) (x1.ren (upRenN x0.length ρ))
  | .joinNonRec x0 x1 x2 x3 => .joinNonRec x0 (x1.ren ρ) (x2.ren (upRenN x0 ρ)) (x3.ren (upRen ρ))
  | .joinRec x0 x1 => .joinRec (x0.ren ρ x0.length) (x1.ren (upRenN x0.length ρ))
  | .case x0 x1 x2 x3 => .case (x0.ren ρ) (x1.ren ρ) (x2.ren ρ) (x3.ren (upRen ρ))
  | .cast x0 x1 => .cast (x0.ren ρ) (x1.ren ρ)
  | .tick x0 x1 => .tick (x0.ren ρ) x1
  | .type x0 => .type (x0.ren ρ)
  | .coercion x0 => .coercion (x0.ren ρ)

def Tms.ren (ρ : Nat → Nat) : Tms → Tms
  | .nil => .nil
  | .cons t ts => .cons (t.ren ρ) (ts.ren ρ)

/-- Renaming a recursive group: `ρ` outside the group, `ρ'` under it. -/
def Binds.ren (ρ ρ' : Nat → Nat) : Binds → Binds
  | .nil => .nil
  | .cons s u bs => .cons (s.ren ρ) (u.ren ρ') (bs.ren ρ ρ')

/-- Renaming a recursive join group of `n` labels: each right-hand side lives under
its parameters and then the labels. -/
def JBinds.ren (ρ : Nat → Nat) (n : Nat) : JBinds → JBinds
  | .nil => .nil
  | .cons I s u bs => .cons I (s.ren ρ) (u.ren (upRenN n (upRenN I ρ))) (bs.ren ρ n)

def Alt.ren (ρ : Nat → Nat) : Alt → Alt
  | .dflt e => .dflt (e.ren ρ)
  | .litAlt l e => .litAlt l (e.ren ρ)
  | .dataAlt K n e => .dataAlt K n (e.ren (upRenN n ρ))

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

/-- The index of a variable. -/
def Tm.isVar? : Tm → Option Nat
  | .var i => some i
  | _ => none

/-- The result of substituting `f` for the label of a jump with arguments `ē`:
a jump to `f` if it is a label, and otherwise the application `f ē`. -/
def Tm.jumpOf (f : Tm) (es : Tms) : Tm :=
  match f.isVar? with
  | some j => .jump j es
  | none => es.apps f

mutual

def Tm.subst (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .lit x0 => .lit x0
  | .appTy x0 x1 => .appTy (x0.subst σ) (x1.subst σ)
  | .tyConApp x0 x1 => .tyConApp x0 (x1.subst σ)
  | .funTy x0 x1 => .funTy (x0.subst σ) (x1.subst σ)
  | .forAllTy x0 x1 x2 => .forAllTy x0 (x1.subst σ) (x2.subst (upSub σ))
  | .castTy x0 x1 => .castTy (x0.subst σ) (x1.subst σ)
  | .coTy x0 => .coTy (x0.subst σ)
  | .refl x0 => .refl (x0.subst σ)
  | .grefl x0 x1 => .grefl x0 (x1.subst σ)
  | .greflCo x0 x1 x2 => .greflCo x0 (x1.subst σ) (x2.subst σ)
  | .tyConAppCo x0 x1 x2 => .tyConAppCo x0 x1 (x2.subst σ)
  | .funCo x0 x1 x2 => .funCo x0 (x1.subst σ) (x2.subst σ)
  | .appCo x0 x1 => .appCo (x0.subst σ) (x1.subst σ)
  | .forAllCo x0 x1 x2 => .forAllCo x0 (x1.subst σ) (x2.subst (upSub σ))
  | .axiomInstCo x0 x1 x2 => .axiomInstCo x0 x1 (x2.subst σ)
  | .univCo x0 x1 x2 x3 x4 => .univCo x0 x1 (x2.subst σ) (x3.subst σ) (x4.subst σ)
  | .sym x0 => .sym (x0.subst σ)
  | .trans x0 x1 => .trans (x0.subst σ) (x1.subst σ)
  | .axiomRuleCo x0 x1 x2 => .axiomRuleCo x0 (x1.subst σ) (x2.subst σ)
  | .nth x0 x1 x2 => .nth x0 x1 (x2.subst σ)
  | .lr x0 x1 => .lr x0 (x1.subst σ)
  | .inst x0 x1 => .inst (x0.subst σ) (x1.subst σ)
  | .kind x0 => .kind (x0.subst σ)
  | .sub x0 => .sub (x0.subst σ)
  | .con x0 => .con x0
  | .app x0 x1 => .app (x0.subst σ) (x1.subst σ)
  | .jump l es => Tm.jumpOf (σ l) (es.subst σ)
  | .lam x0 x1 x2 => .lam x0 (x1.subst σ) (x2.subst (upSub σ))
  | .letNonRec x0 x1 x2 x3 => .letNonRec x0 (x1.subst σ) (x2.subst σ) (x3.subst (upSub σ))
  | .letRec x0 x1 => .letRec (x0.subst σ (upSubN x0.length σ)) (x1.subst (upSubN x0.length σ))
  | .joinNonRec x0 x1 x2 x3 => .joinNonRec x0 (x1.subst σ) (x2.subst (upSubN x0 σ)) (x3.subst (upSub σ))
  | .joinRec x0 x1 => .joinRec (x0.subst σ x0.length) (x1.subst (upSubN x0.length σ))
  | .case x0 x1 x2 x3 => .case (x0.subst σ) (x1.subst σ) (x2.subst σ) (x3.subst (upSub σ))
  | .cast x0 x1 => .cast (x0.subst σ) (x1.subst σ)
  | .tick x0 x1 => .tick (x0.subst σ) x1
  | .type x0 => .type (x0.subst σ)
  | .coercion x0 => .coercion (x0.subst σ)

def Tms.subst (σ : Nat → Tm) : Tms → Tms
  | .nil => .nil
  | .cons t ts => .cons (t.subst σ) (ts.subst σ)

/-- Substitution in a recursive group: `σ` outside the group, `σ'` under it. -/
def Binds.subst (σ σ' : Nat → Tm) : Binds → Binds
  | .nil => .nil
  | .cons s u bs => .cons (s.subst σ) (u.subst σ') (bs.subst σ σ')

/-- Substitution in a recursive join group of `n` labels: each right-hand side
lives under its parameters and then the labels. -/
def JBinds.subst (σ : Nat → Tm) (n : Nat) : JBinds → JBinds
  | .nil => .nil
  | .cons I s u bs => .cons I (s.subst σ) (u.subst (upSubN n (upSubN I σ))) (bs.subst σ n)

def Alt.subst (σ : Nat → Tm) : Alt → Alt
  | .dflt e => .dflt (e.subst σ)
  | .litAlt l e => .litAlt l (e.subst σ)
  | .dataAlt K n e => .dataAlt K n (e.subst (upSubN n σ))

def Alts.subst (σ : Nat → Tm) : Alts → Alts
  | .nil => .nil
  | .cons a as => .cons (a.subst σ) (as.subst σ)

end

/-- Single substitution `t[0 ↦ s]` for the most recently bound variable. -/
def Tm.subst1 (t s : Tm) : Tm := t.subst fun | 0 => s | i + 1 => .var i

/-- The substitution replacing the `n` most recently bound variables by the
terms `ss` (leftmost for the outermost binder, so the last element replaces
index `0`), and lowering the remaining indices by `n`. -/
def substOfList (ss : List Tm) (i : Nat) : Tm :=
  if h : i < ss.length then ss[ss.length - 1 - i] else .var (i - ss.length)

end DependentCore.FC
