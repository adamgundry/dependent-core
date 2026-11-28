import DependentCore.Evidence.Subst

/-!
# The evidence language: typing rules and operational semantics

The judgments of section "Type system", together with the small-step
operational semantics of section "Operational semantics", on which the `step`
coercion depends:

| Lean                         | thesis                                  |
|------------------------------|-----------------------------------------|
| `PhaseIn p q`                | access policy `φ ↪ ψ`                   |
| `Cares p q`                  | relevance `φ ∝ ψ`                      |
| `WfSig S`                    | `Σ ⊢ sig`                               |
| `WfCtx S Γ`                  | `Γ ⊢ ctx`                               |
| `HasType S Γ q t κ`          | `Γ ⊢ ρ :^ψ κ` (with `ψ` also `irr`)      |
| `AltTy S Γ q a υ τ`          | `Γ ⊢ alt :^ψ υ ⇒ τ`                     |
| `DAltTy S Γ q a s υ τ`       | `Γ ⊢ alt :^ψ (ε : υ) ⇒ τ`               |
| `VecTy S Γ δ Δ`              | `Γ ⊢ δ : Δ`                             |
| `TelcoTy S Γ ω Δ`            | `Γ ⊢tc ω : Δ`                           |
| `CongAlts S Γ η̄ ā ā'`        | premises `Γ ⊢ ηᵢ :^prf altᵢ ≈ alt'ᵢ`     |
| `Step S Γ t t'`              | `ρ ⟶ ρ'`                                |
| `KStep S Γ t t'`             | `ρ ⟶ᵏᵖᵘˢʰ ρ'`                           |

All judgments other than `WfSig` are implicitly parameterised by a signature in
the thesis; here the signature `S` is an explicit index.  Since well-formedness
of signatures refers to typing, and the `step` coercion refers to the
operational semantics (whose push rules refer to typing), all of these are
defined as a single mutual inductive family.

## Conventions and deviations

* The sugar `τ ~ υ` without kinds abbreviates `(τ : κ) ~ (υ : κ')` where
  `Γ ⊢ τ :^∀ κ` and `Γ ⊢ υ :^∀ κ'` (figure "Syntactic sugar").  Where the kinds are not
  determined by other premises they are made explicit: in premises they are
  left as free metavariables (sanity of the premise forces them to be the
  actual kinds), while in conclusions extra typing premises fix them.  Where
  both sides are types of kind `*` (e.g. `κ ~ κ'` in the cast rule) the
  kinds are written `*` directly.
* The access policy follows the Hasse diagram and footnote in the text
  (`prf` is "lonely") and the Agda development, rather than the extra rule
  `prf ↪ ∀` present in `inch.ott`, which is not rendered in the thesis.
* Metavariables and metacontexts (rules `mctx_*`, `ty_mvar`, `msubst_*`,
  `eq_*`) belong to the elaboration chapter and are omitted, as are the
  schematic telescopes `SchTel` (we use plain telescopes `Tel = ⌊SchTel⌋`).
* The `ev_extra_*` rules (variables, applications and abstractions at phase
  `prf`) are instances of the general rules; see `DependentCore.Evidence.Examples`.
* The derivable coercions `⟨τ⟩`, `sym`, `;` and `nth` are definitions (see
  `Subst.lean`).  Since their expansions mention the types involved, the `coe`
  reduction rule, whose result uses `;`, gets typing premises from which these
  types are recovered (just as the `tpush`, `cpush` and `push` rules already do).
* Case expressions are required to have at least one branch, following the
  thesis's `alt₀ … altₙ` notation.
* The reduction rules for `case` and function definitions require the vector
  lengths to match the telescope (implicit in the thesis's use of `[δ/Δ]`).
* The case congruence coercion records the branches of the two case
  expressions it relates (`cong^(d)case γ ā ā' η̄`); otherwise its type would
  not be determined by its syntax, as the names of the constructors are not
  determined by the types of the `η̄`.
* Coercion of dependent case branches `alt ▷ γ` is a relation (`DCastAlt`),
  since, as in the thesis, it is only defined for branches of a certain form.

## Repairs

Subject reduction fails for the rules as given in the thesis (see
`DependentCore.Evidence.Counterexample`; the rules exactly as in the thesis are
kept in `DependentCore.Evidence.Thesis`).  The rules below differ as follows.

1. *Telescoped coercions.*  In the thesis, an entry `(τ, υ, γ)` for a binding
   `φ a : κ` is checked at phase `φ`, and a runtime pair `(e, e')` is checked
   at phase `dyn`.  Hence `Π` and `dyn` variables may occur inside types and
   proofs (through `resp`), and substituting a promoted argument (checked only
   at `∀`) for them breaks typing.  Here type entries are checked at `∀` (that
   is, `ω : Δ ⊘ ∀`, as needed to substitute `lefts ω` into the body of `resp`)
   and runtime bindings carry no terms (`Telco.snocDyn`), so that runtime
   variables genuinely cannot occur in types, as the thesis intends.  Since
   telescoped coercions no longer carry the coerced runtime arguments, `kpush`
   computes the new runtime arguments directly (see `tcext`).
2. *The push rules.*  The typing premises of `tpush`, `cpush`, `push` and `coe`
   refer to the context in which the redex is typed, so the reduction
   relations are indexed by a context.
3. *Determinism.*  Subject reduction for the push rules needs types to be
   unique, and the type of `step τ` mentions the reduct of `τ`, so reduction
   must be deterministic: a signature may define a function at most once, and
   a case expression reduces using the first branch for the constructor.
4. *Data constructor parameters.*  A data constructor declares the same
   parameter telescope as its type constructor.  (In the thesis these are
   only required to be compatible, via the premise `ā : κ̄, Δ ⊢ D ā :^∀ *`.)
5. *Case congruence.*  The case congruence coercion records its branches (see
   above), so that types are unique.
6. *Exhaustiveness.*  The thesis does not check that case analysis is
   exhaustive, so progress fails (a case expression on a constructor with no
   branch is stuck).  Here a type constructor declaration lists the names of
   its constructors, the typing rules for `case` and `dcase` make the datatype
   of the scrutinee explicit, and they require a branch for each constructor.
7. *Unavailable assumptions.*  The rules of the thesis are inconsistent (see
   `DependentCore.Evidence.Inconsistency`): the body of a `quant_prf`
   congruence may use the coercion assumptions it binds, so a proposition
   equivalent to its own negation proves anything.  Following Weirich et al.,
   such assumptions are made unavailable as evidence.  Proofs are checked at
   one of two phases: `prf` for *relevant* proofs, whose types must hold, and
   the new phase `irr` for *irrelevant* proofs, whose types do not matter for
   consistency: those inside types (casts in types and proof arguments of
   types), the proof arguments of `app_prf` and `inst_prf`, the proof entries
   of telescoped coercions and the premises of the reduction rules.  Every
   coercion rule is available at both phases, with its relevant premises at
   the same phase and its irrelevant premises at `irr`.  The assumptions
   bound by `quant_prf` and the proof fields merged by case congruence are
   bound at phase `irr` (via the quantifier `irr c : φ`), so they can only be
   used irrelevantly.  Casts in runtime and shared expressions remain
   relevant, since they may block evaluation.
8. *Relevant steps.*  The coercion `step τ`, where `τ` is a cast, requires the
   coercion of the cast to be relevant: otherwise pushing an irrelevant
   coercion into a data constructor would relate unrelated type arguments.
9. *Injectivity of applications.*  The coercions `left` and `right` apply only
   to applications whose head is a rigid constructor (`RigidSpine`), as in
   Weirich et al.'s "path" condition.  Their conclusions mention the kinds of
   the function parts, which are not otherwise related; for rigid heads they
   are determined by the arguments.  (The coercions `nthⁱ` used by `kpush`
   only take apart applications of type constructors.)

The metatheory of these rules, including subject reduction and consistency, is
in `DependentCore.Evidence.Meta`.
-/

namespace DependentCore.Evidence

/-! ## Phases -/

/-- Access policy `φ ↪ ψ`: variables bound at phase `φ` may be used at phase
`ψ`.  The partial order with `Π ↪ ∀` and `Π ↪ dyn` (and `prf ↪ irr`). -/
inductive PhaseIn : Phase → Phase → Prop where
  | refl (p : Phase) : PhaseIn p p
  | pi_all : PhaseIn .pi .all
  | pi_dyn : PhaseIn .pi .dyn
  | prf_irr : PhaseIn .prf .irr

/-- Relevance `φ ∝ ψ`: checking types at phase `φ` may involve checking types
at phase `ψ`. -/
inductive Cares : Phase → Phase → Prop where
  | refl (p : Phase) : Cares p p
  | all (p : Phase) : Cares p .all
  | rel {p q : Phase} (p' : Phase) : Cares p q → Cares p (p'.rel q)

/-! ## Context lookup -/

/-- `Lookup Γ i p κ`: the variable with index `i` is bound in `Γ` at phase `p`
with type `κ` (weakened to live in `Γ`). -/
inductive Lookup : Tele → Nat → Phase → Tm → Prop where
  | here {Γ : Tele} {p : Phase} {κ : Tm} : Lookup (.snoc Γ p κ) 0 p (κ.shift 1)
  | there {Γ : Tele} {i : Nat} {p p' : Phase} {κ κ' : Tm} :
      Lookup Γ i p κ → Lookup (.snoc Γ p' κ') (i + 1) p (κ.shift 1)

/-! ## Auxiliary definitions used by the rules -/

/-- `D τ̄`, a type constructor applied to type arguments (at phase `∀`). -/
def dtApp (D : Name) (τs : List Tm) : Tm :=
  Tm.apps (.rigid (.tycon D)) (τs.map (.all, ·))

/-- The telescope bound by a dependent case branch for constructor `K` of
datatype `D` with field telescope `Δ`, at scrutinee `ε : D ῡ`:
`[ῡ/ā] Δ ⊘ Π, prf c : ε ~ K ῡ {Δ}` (rule `dalt`). -/
def daltTele (K D : Name) (fields : Tele) (υs : Vec) (s : Tm) : Tele :=
  let n := fields.length
  let υ := (dtApp D υs.toList).shift n
  let kυΔ := Tm.apps (.rigid (.con K))
    (υs.toList.map (fun u => (.all, u.shift n)) ++ fields.vars 0)
  .snoc ((fields.subst υs.toSubst).rel .pi) .prf (Tm.eqTy υ υ (s.shift n) kυΔ)

/-- The telescope `φ a₁ : κ₁, φ a₂ : κ₂, prf c : a₁ ~ a₂` of rule `quant_ty`
(relative to the ambient context). -/
def congQuantTele (p : Phase) (κ₁ κ₂ : Tm) : Tele :=
  .snoc (.snoc (.snoc .nil p κ₁) p (κ₂.shift 1)) .prf
    (Tm.eqTy (κ₁.shift 2) (κ₂.shift 2) (.var 1) (.var 0))

/-- Renamings used in rules `quant_ty` and `quant_prf` to place the bodies of two
quantifiers in the telescope binding both of their variables. -/
def quantRen₁ : Nat → Nat
  | 0 => 2
  | i + 1 => i + 3

@[inherit_doc quantRen₁]
def quantRen₂ : Nat → Nat
  | 0 => 1
  | i + 1 => i + 3

@[inherit_doc quantRen₁]
def quantPrfRen₁ : Nat → Nat
  | 0 => 1
  | i + 1 => i + 2

@[inherit_doc quantRen₁]
def quantPrfRen₂ : Nat → Nat
  | 0 => 0
  | i + 1 => i + 2

/-- The telescoped coercion `(τᵢ, υᵢ, nthⁱ γ)ᵢ` of rule `kpush`, where `n` is the
number of parameters. -/
def kpushTelcoV (n : Nat) (γ : Tm) : Vec → Vec → Telco
  | .snoc τs τ, .snoc υs υ => .snocTy (kpushTelcoV n γ τs υs) τ υ (Tm.nth n τs.length γ)
  | _, _ => .nil

@[inherit_doc kpushTelcoV]
def kpushTelco (γ : Tm) (τs υs : List Tm) : Telco :=
  kpushTelcoV τs.length γ (Vec.ofList τs) (Vec.ofList υs)

/-- The result `K ῡ δ'` of rule `kpush`, where `δ'` are the coerced arguments
computed by `(τᵢ, υᵢ, nthⁱ γ)ᵢ : (∀ aᵢ : κᵢ)ᵢ ≪ δ : Δ`.  The phase annotations of
the field arguments are preserved. -/
def kpushResult (K : Name) (params fields : Tele) (γ : Tm) (τs υs : List Tm)
    (args : List (Phase × Tm)) : Tm :=
  let r := tcext (kpushTelco γ τs υs) params (Vec.ofList (args.map Prod.snd)) fields
  Tm.apps (.rigid (.con K))
    (υs.map (.all, ·) ++ (args.map Prod.fst).zip r.2)

/-- The substitution `[γ ; c' / c]` used when coercing a dependent case branch
`K (Δ, prf c : ε ~ ρ) → ρ'` along `γ : ε ~ ε'` (here `n = |Δ|`, and the kinds of `ε`
and `ρ` are `κ₁` and `κ₂`). -/
def dcastSubst (n : Nat) (κ₁ κ₂ s s' r γ : Tm) : Nat → Tm
  | 0 => Tm.trans (κ₁.shift 1) (s.shift 1) (κ₁.shift 1) (s'.shift (n + 1)) (κ₂.shift 1)
      (r.shift 1) (γ.shift (n + 1)) (.var 0)
  | i + 1 => .var (i + 1)

/-- Coercion of a dependent case branch `alt ▷ γ`, where `γ : ε ~ ε'`:
`(K (Δ, prf c : ε ~ ρ) → ρ') ▷ γ = K (Δ, prf c' : ε' ~ ρ) → [γ ; c' / c] ρ'`.
As in the thesis, this is only defined on branches of this form. -/
inductive DCastAlt (γ s' : Tm) : Alt → Alt → Prop where
  | mk {K : Name} {Δ : Tele} {κ₁ κ₂ s r b : Tm} :
      DCastAlt γ s' (.mk K (.snoc Δ .prf (Tm.eqTy κ₁ κ₂ s r)) b)
        (.mk K (.snoc Δ .prf (Tm.eqTy κ₁ κ₂ (s'.shift Δ.length) r))
          (b.subst (dcastSubst Δ.length κ₁ κ₂ s s' r γ)))

/-- Pointwise coercion of a list of dependent case branches. -/
inductive DCastAlts (γ s' : Tm) : Alts → Alts → Prop where
  | nil : DCastAlts γ s' .nil .nil
  | cons {a a' : Alt} {as as' : Alts} :
      DCastAlt γ s' a a' → DCastAlts γ s' as as' → DCastAlts γ s' (.cons a as) (.cons a' as')

/-! ## The judgments -/

mutual

/-- `Σ ⊢ sig`: `Σ` is a valid signature (figure "Validity of signatures and contexts"). -/
inductive WfSig : Sig → Prop where
  | empty : WfSig []
  | tycon {S : Sig} {D : Name} {params : Tele} {Ks : List Name} :
      WfSig S → S.Fresh .tycon D →
      params.AllAt .all → WfCtx S params →
      WfSig (.tycon D params Ks :: S)
  | con {S : Sig} {p : Phase} {K D : Name} {params fields : Tele} {Ks : List Name} :
      WfSig S → S.Fresh .con K → ¬ p.IsPrf →
      params.AllAt .all → .tycon D params Ks ∈ S → K ∈ Ks →
      HasType S (params.append fields) .all
        (Tm.apps (.rigid (.tycon D)) (params.vars fields.length)) .star →
      WfSig (.con p K D params fields :: S)
  | fn {S : Sig} {p : Phase} {F : Name} {Δ : Tele} {κ : Tm} :
      S.Fresh .fn F → ¬ p.IsPrf →
      WfSig S → HasType S Δ .all κ .star →
      WfSig (.fn p F Δ κ :: S)
  | fndef {S : Sig} {p : Phase} {F : Name} {Δ : Tele} {κ t : Tm} :
      .fn p F Δ κ ∈ S → (∀ p' Δ' κ' t', .fndef p' F Δ' κ' t' ∉ S) →
      WfSig S → HasType S Δ p t κ →
      WfSig (.fndef p F Δ κ t :: S)
  | ax {S : Sig} {C : Name} {φ : Tm} :
      WfSig S → S.Fresh .ax C → IsProp φ → HasType S .nil .all φ .star →
      WfSig (.ax C φ :: S)

/-- `Γ ⊢ ctx`: `Γ` is a valid context (figure "Validity of signatures and contexts"). -/
inductive WfCtx : Sig → Tele → Prop where
  | empty {S : Sig} : WfSig S → WfCtx S .nil
  | ty {S : Sig} {Γ : Tele} {p : Phase} {κ : Tm} :
      HasType S Γ .all κ .star → ¬ p.IsPrf →
      WfCtx S (.snoc Γ p κ)
  | prf {S : Sig} {Γ : Tele} {φ : Tm} :
      HasType S Γ .all φ .star → IsProp φ →
      WfCtx S (.snoc Γ .prf φ)
  | irr {S : Sig} {Γ : Tele} {φ : Tm} :
      HasType S Γ .all φ .star → IsProp φ →
      WfCtx S (.snoc Γ .irr φ)

/-- `Γ ⊢ ρ :^ψ κ`: `ρ` has type `κ` at phase `ψ` (figures "Typing rules" and "Well-typed coercions"). -/
inductive HasType : Sig → Tele → Phase → Tm → Tm → Prop where
  -- Expressions
  | var {S : Sig} {Γ : Tele} {i : Nat} {p q : Phase} {κ : Tm} :
      WfCtx S Γ → Lookup Γ i p κ → PhaseIn p q →
      HasType S Γ q (.var i) κ
  | tycon {S : Sig} {Γ : Tele} {D : Name} {params : Tele} {Ks : List Name} :
      WfCtx S Γ → .tycon D params Ks ∈ S →
      HasType S Γ .all (.rigid (.tycon D)) (tyconKind params)
  | con {S : Sig} {Γ : Tele} {p q : Phase} {K D : Name} {params fields : Tele} :
      WfCtx S Γ → .con p K D params fields ∈ S → PhaseIn p q →
      HasType S Γ q (.rigid (.con K)) (conType D params fields)
  | fn {S : Sig} {Γ : Tele} {p q : Phase} {F : Name} {Δ : Tele} {κ : Tm} {δ : Vec} :
      .fn p F Δ κ ∈ S → VecTy S Γ δ (Δ.rel q) → PhaseIn p q →
      HasType S Γ q (.fn F δ) (κ.subst δ.toSubst)
  | app {S : Sig} {Γ : Tele} {p q : Phase} {f s κ₁ κ₂ : Tm} :
      HasType S Γ q f (.quant p κ₁ κ₂) → HasType S Γ (p.rel q) s κ₁ →
      HasType S Γ q (.app f p s) (κ₂.subst1 s)
  | quant {S : Sig} {Γ : Tele} {p : Phase} {κ τ : Tm} :
      HasType S Γ .all κ .star → HasType S (.snoc Γ p κ) .all τ .star →
      HasType S Γ .all (.quant p κ τ) .star
  | cast {S : Sig} {Γ : Tele} {q : Phase} {t γ κ κ' : Tm} :
      HasType S Γ q t κ → HasType S Γ q.coe γ (Tm.eqTy .star .star κ κ') → ¬ q.IsPrf →
      HasType S Γ q (.cast t γ) κ'
  | star {S : Sig} {Γ : Tele} :
      WfCtx S Γ → HasType S Γ .all .star .star
  | eq {S : Sig} {Γ : Tele} :
      WfCtx S Γ → HasType S Γ .all (.rigid .eq) Tm.eqKind
  | lam {S : Sig} {Γ : Tele} {p q : Phase} {κ t τ : Tm} :
      q.IsNonTy → HasType S (.snoc Γ p κ) q t τ →
      HasType S Γ q (.lam p κ t) (.quant p κ τ)
  | case {S : Sig} {Γ : Tele} {q : Phase} {t τ : Tm} {as : Alts} {D : Name} {υs : List Tm}
      {params : Tele} {Ks : List Name} :
      HasType S Γ q t (dtApp D υs) → ¬ q.IsPrf → as ≠ .nil →
      .tycon D params Ks ∈ S → (∀ K ∈ Ks, ∃ Δ b, as.find? K = some (Δ, b)) →
      (∀ a ∈ as.toList, AltTy S Γ q a (dtApp D υs) τ) →
      HasType S Γ q (.case .case t as) τ
  | dcase {S : Sig} {Γ : Tele} {q : Phase} {s τ : Tm} {as : Alts} {D : Name} {υs : List Tm}
      {params : Tele} {Ks : List Name} :
      HasType S Γ (Phase.pi.rel q) s (dtApp D υs) → ¬ q.IsPrf → as ≠ .nil →
      .tycon D params Ks ∈ S → (∀ K ∈ Ks, ∃ Δ b, as.find? K = some (Δ, b)) →
      (∀ a ∈ as.toList, DAltTy S Γ q a s (dtApp D υs) τ) →
      HasType S Γ q (.case .dcase s as) τ
  -- Coercions, at phase `prf` or `irr`.  Premises that are relevant to the
  -- consistency of the conclusion are at the same phase; the others are at `irr`.
  | resp {S : Sig} {Γ Δ : Tele} {q : Phase} {ω : Telco} {τ κ : Tm} :
      q.IsPrf → TelcoTy S Γ q ω Δ → HasType S (Γ.append Δ) .all τ κ →
      HasType S Γ q (.resp ω Δ τ)
        (Tm.eqTy (κ.subst ω.lefts.toSubst) (κ.subst ω.rights.toSubst)
          (τ.subst ω.lefts.toSubst) (τ.subst ω.rights.toSubst))
  | left {S : Sig} {Γ : Tele} {q p p' : Phase} {γ k₁ k₂ τ τ' υ υ' κ κ' : Tm} :
      q.IsPrf →
      HasType S Γ q γ (Tm.eqTy k₁ k₂ (.app τ p τ') (.app υ p' υ')) →
      HasType S Γ .all τ κ → HasType S Γ .all υ κ' → RigidSpine τ → RigidSpine υ →
      HasType S Γ q (.left γ) (Tm.eqTy κ κ' τ υ)
  | right {S : Sig} {Γ : Tele} {q p p' : Phase} {γ k₁ k₂ τ τ' υ υ' κ κ' : Tm} :
      q.IsPrf →
      HasType S Γ q γ (Tm.eqTy k₁ k₂ (.app τ p τ') (.app υ p' υ')) →
      HasType S Γ .all τ' κ → HasType S Γ .all υ' κ' → RigidSpine τ → RigidSpine υ →
      HasType S Γ q (.right γ) (Tm.eqTy κ κ' τ' υ')
  | dom {S : Sig} {Γ : Tele} {q p : Phase} {γ k₁ k₂ κ₁ κ₂ τ₁ τ₂ : Tm} :
      q.IsPrf →
      HasType S Γ q γ (Tm.eqTy k₁ k₂ (.quant p κ₁ τ₁) (.quant p κ₂ τ₂)) →
      HasType S Γ q (.left γ) (Tm.eqTy .star .star κ₁ κ₂)
  | cod {S : Sig} {Γ : Tele} {q : Phase} {γ k₁ k₂ κ₁ κ₂ τ₁ τ₂ : Tm} :
      q.IsPrf →
      HasType S Γ q γ (Tm.eqTy k₁ k₂ (Tm.arr κ₁ τ₁) (Tm.arr κ₂ τ₂)) →
      HasType S Γ q (.right γ) (Tm.eqTy .star .star τ₁ τ₂)
  | ax {S : Sig} {Γ : Tele} {q : Phase} {C : Name} {φ : Tm} :
      q.IsPrf → WfCtx S Γ → .ax C φ ∈ S →
      HasType S Γ q (.ax C) φ
  | app_ty {S : Sig} {Γ : Tele} {q p : Phase} {γ η τ₁ τ₂ υ₁ υ₂ κ₁ κ₂ κ₁' κ₂' : Tm} :
      q.IsPrf → p.IsTy →
      HasType S Γ q γ (Tm.eqTy (.quant p κ₁ κ₁') (.quant p κ₂ κ₂') τ₁ τ₂) →
      HasType S Γ q η (Tm.eqTy κ₁ κ₂ υ₁ υ₂) →
      HasType S Γ q (.congApp p γ η)
        (Tm.eqTy (κ₁'.subst1 υ₁) (κ₂'.subst1 υ₂) (.app τ₁ p υ₁) (.app τ₂ p υ₂))
  | app_prf {S : Sig} {Γ : Tele} {q : Phase} {γ η₁ η₂ τ₁ τ₂ φ₁ φ₂ κ₁ κ₂ : Tm} :
      q.IsPrf →
      HasType S Γ q γ (Tm.eqTy (.quant .prf φ₁ κ₁) (.quant .prf φ₂ κ₂) τ₁ τ₂) →
      HasType S Γ .irr η₁ φ₁ → HasType S Γ .irr η₂ φ₂ →
      HasType S Γ q (.congAppPrf γ η₁ η₂)
        (Tm.eqTy (κ₁.subst1 η₁) (κ₂.subst1 η₂) (.app τ₁ .prf η₁) (.app τ₂ .prf η₂))
  | quant_ty {S : Sig} {Γ : Tele} {q p : Phase} {η γ κ₁ κ₂ τ₁ τ₂ : Tm} :
      q.IsPrf → p.IsTy →
      HasType S (.snoc Γ p κ₁) .all τ₁ .star → HasType S (.snoc Γ p κ₂) .all τ₂ .star →
      HasType S Γ q η (Tm.eqTy .star .star κ₁ κ₂) →
      HasType S Γ q γ ((congQuantTele p κ₁ κ₂).discharge
        (Tm.eqTy .star .star
          (τ₁.ren quantRen₁) (τ₂.ren quantRen₂))) →
      HasType S Γ q (.congQuant p η γ)
        (Tm.eqTy .star .star (.quant p κ₁ τ₁) (.quant p κ₂ τ₂))
  | quant_prf {S : Sig} {Γ : Tele} {q : Phase} {η γ φ₁ φ₂ τ₁ τ₂ : Tm} :
      q.IsPrf →
      HasType S (.snoc Γ .prf φ₁) .all τ₁ .star → HasType S (.snoc Γ .prf φ₂) .all τ₂ .star →
      HasType S Γ q η (Tm.eqTy .star .star φ₁ φ₂) →
      HasType S Γ q γ ((Tele.snoc (.snoc .nil .irr φ₁) .irr (φ₂.shift 1)).discharge
        (Tm.eqTy .star .star
          (τ₁.ren quantPrfRen₁) (τ₂.ren quantPrfRen₂))) →
      HasType S Γ q (.congQuant .prf η γ)
        (Tm.eqTy .star .star (.quant .prf φ₁ τ₁) (.quant .prf φ₂ τ₂))
  | dcase_cong {S : Sig} {Γ : Tele} {q : Phase} {d : CaseKind} {γ k₁ k₂ s s' κ κ' : Tm}
      {ηs : Vec} {as as' : Alts} :
      q.IsPrf →
      HasType S Γ q γ (Tm.eqTy k₁ k₂ s s') →
      CongAlts S Γ q ηs.toList as.toList as'.toList →
      HasType S Γ .all (.case d s as) κ → HasType S Γ .all (.case d s' as') κ' →
      HasType S Γ q (.congCase d γ as as' ηs) (Tm.eqTy κ κ' (.case d s as) (.case d s' as'))
  | cast_prf {S : Sig} {Γ : Tele} {q : Phase} {γ η φ φ' : Tm} :
      q.IsPrf →
      HasType S Γ q γ φ → HasType S Γ q η (Tm.eqTy .star .star φ φ') → IsProp φ' →
      HasType S Γ q (.cast γ η) φ'
  | inst_ty {S : Sig} {Γ : Tele} {q p : Phase} {γ η k₁ k₂ κ₁ κ₂ τ₁ τ₂ υ₁ υ₂ : Tm} :
      q.IsPrf → p.IsTy →
      HasType S Γ q γ (Tm.eqTy k₁ k₂ (.quant p κ₁ τ₁) (.quant p κ₂ τ₂)) →
      HasType S Γ q η (Tm.eqTy κ₁ κ₂ υ₁ υ₂) →
      HasType S Γ q (.inst γ η) (Tm.eqTy .star .star (τ₁.subst1 υ₁) (τ₂.subst1 υ₂))
  | inst_prf {S : Sig} {Γ : Tele} {q p : Phase} {γ η₁ η₂ k₁ k₂ φ₁ φ₂ τ₁ τ₂ : Tm} :
      q.IsPrf → p.IsPrf →
      HasType S Γ q γ (Tm.eqTy k₁ k₂ (.quant p φ₁ τ₁) (.quant p φ₂ τ₂)) →
      HasType S Γ .irr η₁ φ₁ → HasType S Γ .irr η₂ φ₂ →
      HasType S Γ q (.instPrf γ η₁ η₂) (Tm.eqTy .star .star (τ₁.subst1 η₁) (τ₂.subst1 η₂))
  | coh {S : Sig} {Γ : Tele} {q : Phase} {γ η κ₁ κ₂ τ₁ τ₂ υ : Tm} :
      q.IsPrf →
      HasType S Γ q γ (Tm.eqTy κ₁ κ₂ τ₁ τ₂) →
      HasType S Γ q η (Tm.eqTy .star .star κ₁ υ) →
      HasType S Γ q (.coh γ η) (Tm.eqTy υ κ₂ (.cast τ₁ η) τ₂)
  | step {S : Sig} {Γ : Tele} {q : Phase} {τ τ' κ φ : Tm} :
      q.IsPrf →
      HasType S Γ .all τ κ → HasType S Γ .all τ' κ → KStep S Γ τ τ' →
      (∀ t γ, τ = .cast t γ → HasType S Γ q γ φ) →
      HasType S Γ q (.step τ) (Tm.eqTy κ κ τ τ')
  | kind {S : Sig} {Γ : Tele} {q : Phase} {γ κ₁ κ₂ τ₁ τ₂ : Tm} :
      q.IsPrf →
      HasType S Γ q γ (Tm.eqTy κ₁ κ₂ τ₁ τ₂) →
      HasType S Γ q (.kind γ) (Tm.eqTy .star .star κ₁ κ₂)

/-- `Γ ⊢ alt :^ψ D ῡ ⇒ τ`: a well-typed (non-dependent) case branch. -/
inductive AltTy : Sig → Tele → Phase → Alt → Tm → Tm → Prop where
  | alt {S : Sig} {Γ : Tele} {p q : Phase} {K D : Name} {params fields : Tele}
      {υs : Vec} {t τ : Tm} :
      .con p K D params fields ∈ S → υs.length = params.length →
      HasType S (Γ.append (fields.subst υs.toSubst)) q t (τ.shift fields.length) →
      HasType S Γ .all τ .star → PhaseIn p q →
      AltTy S Γ q (.mk K (fields.subst υs.toSubst) t) (dtApp D υs.toList) τ

/-- `Γ ⊢ alt :^ψ (ε : D ῡ) ⇒ τ`: a well-typed dependent case branch. -/
inductive DAltTy : Sig → Tele → Phase → Alt → Tm → Tm → Tm → Prop where
  | dalt {S : Sig} {Γ : Tele} {p q : Phase} {K D : Name} {params fields : Tele}
      {υs : Vec} {s t τ : Tm} :
      .con p K D params fields ∈ S → υs.length = params.length →
      HasType S (Γ.append (daltTele K D fields υs s)) q t (τ.shift (fields.length + 1)) →
      HasType S Γ .all τ .star → PhaseIn p (Phase.pi.rel q) →
      DAltTy S Γ q (.mk K (daltTele K D fields υs s) t) s (dtApp D υs.toList) τ

/-- `Γ ⊢ δ : Δ`: `δ` is a vector in the telescope `Δ` (figure "Vectors and telescoped coercions"). -/
inductive VecTy : Sig → Tele → Vec → Tele → Prop where
  | nil {S : Sig} {Γ : Tele} : WfCtx S Γ → VecTy S Γ .nil .nil
  | snoc {S : Sig} {Γ Δ : Tele} {δ : Vec} {p : Phase} {t κ : Tm} :
      VecTy S Γ δ Δ → HasType S Γ p t (κ.subst δ.toSubst) →
      VecTy S Γ (.snoc δ t) (.snoc Δ p κ)

/-- `Γ ⊢tc ω : Δ`: `ω` is a telescoped coercion in `Δ`, whose coercions are at
phase `q` (figure "Vectors and telescoped coercions"). -/
inductive TelcoTy : Sig → Tele → Phase → Telco → Tele → Prop where
  | nil {S : Sig} {Γ : Tele} {q : Phase} : WfCtx S Γ → TelcoTy S Γ q .nil .nil
  | ty {S : Sig} {Γ Δ : Tele} {q : Phase} {ω : Telco} {p : Phase} {τ υ γ κ : Tm} :
      TelcoTy S Γ q ω Δ → p.IsTy →
      HasType S Γ q γ
        (Tm.eqTy (κ.subst ω.lefts.toSubst) (κ.subst ω.rights.toSubst) τ υ) →
      HasType S Γ .all τ (κ.subst ω.lefts.toSubst) →
      HasType S Γ .all υ (κ.subst ω.rights.toSubst) →
      TelcoTy S Γ q (.snocTy ω τ υ γ) (.snoc Δ p κ)
  | prf {S : Sig} {Γ Δ : Tele} {q : Phase} {ω : Telco} {p : Phase} {η η' φ : Tm} :
      TelcoTy S Γ q ω Δ → p.IsPrf →
      HasType S Γ .irr η (φ.subst ω.lefts.toSubst) →
      HasType S Γ .irr η' (φ.subst ω.rights.toSubst) →
      TelcoTy S Γ q (.snocNon ω η η') (.snoc Δ p φ)
  | dyn {S : Sig} {Γ Δ : Tele} {q : Phase} {ω : Telco} {τ : Tm} :
      TelcoTy S Γ q ω Δ →
      TelcoTy S Γ q (.snocDyn ω) (.snoc Δ .dyn τ)

/-- The premises `Γ ⊢ ηᵢ :^prf altᵢ ≈ alt'ᵢ` of the case congruence rule, where
`(K Δ → τ) ≈ (K Δ' → τ') = (Δ ⋈ Δ') ⊳ (τ ~ τ')`.  The merged telescope binds the
proof fields of the two branches at phase `irr`. -/
inductive CongAlts : Sig → Tele → Phase → List Tm → List Alt → List Alt → Prop where
  | nil {S : Sig} {Γ : Tele} {q : Phase} : CongAlts S Γ q [] [] []
  | cons {S : Sig} {Γ : Tele} {q : Phase} {K : Name} {Δ Δ' M : Tele} {ρ ρ' : Nat → Nat}
      {η b b' κ κ' : Tm} {ηs : List Tm} {as as' : List Alt} :
      Δ.merge .irr Δ' = some (M, ρ, ρ') →
      HasType S (Γ.append M) .all (b.ren ρ) κ →
      HasType S (Γ.append M) .all (b'.ren ρ') κ' →
      HasType S Γ q η (M.discharge (Tm.eqTy κ κ' (b.ren ρ) (b'.ren ρ'))) →
      CongAlts S Γ q ηs as as' →
      CongAlts S Γ q (η :: ηs) (.mk K Δ b :: as) (.mk K Δ' b' :: as')

/-- `ρ ⟶ ρ'`: small-step operational semantics (figure "Operational semantics for shared terms"). -/
inductive Step : Sig → Tele → Tm → Tm → Prop where
  | cx_cast {S : Sig} {Γ : Tele} {t t' η : Tm} :
      Step S Γ t t' → Step S Γ (.cast t η) (.cast t' η)
  | cx_app {S : Sig} {Γ : Tele} {t t' s : Tm} {p : Phase} :
      Step S Γ t t' → Step S Γ (.app t p s) (.app t' p s)
  | cx_case {S : Sig} {Γ : Tele} {t t' : Tm} {as : Alts} :
      KStep S Γ t t' → Step S Γ (.case .case t as) (.case .case t' as)
  | cx_dcase {S : Sig} {Γ : Tele} {s s' : Tm} {as as' : Alts} :
      KStep S Γ s s' → DCastAlts (.step s) s' as as' →
      Step S Γ (.case .dcase s as) (.case .dcase s' as')
  | case {S : Sig} {Γ : Tele} {K : Name} {Δ : Tele} {b : Tm} {as : Alts}
      {tys args : List (Phase × Tm)} :
      as.find? K = some (Δ, b) → args.length = Δ.length →
      Step S Γ (.case .case (Tm.apps (.rigid (.con K)) (tys ++ args)) as)
        (b.subst (Vec.ofList (args.map Prod.snd)).toSubst)
  | dcase {S : Sig} {Γ : Tele} {K : Name} {Δ : Tele} {b : Tm} {as : Alts}
      {tys args : List (Phase × Tm)} :
      as.find? K = some (Δ, b) → args.length + 1 = Δ.length →
      Step S Γ (.case .dcase (Tm.apps (.rigid (.con K)) (tys ++ args)) as)
        (b.subst (Vec.snoc (Vec.ofList (args.map Prod.snd))
          (Tm.refl (Tm.apps (.rigid (.con K)) (tys ++ args)))).toSubst)
  | defn {S : Sig} {Γ : Tele} {p : Phase} {F : Name} {Δ : Tele} {κ t : Tm} {δ : Vec} :
      .fndef p F Δ κ t ∈ S → δ.length = Δ.length →
      Step S Γ (.fn F δ) (t.subst δ.toSubst)
  | beta {S : Sig} {Γ : Tele} {p : Phase} {κ e s : Tm} :
      Step S Γ (.app (.lam p κ e) p s) (e.subst1 s)
  | tpush {S : Sig} {Γ : Tele} {p : Phase} {v γ τ k₁ k₂ κ₁ κ₂ τ₁ τ₂ : Tm} :
      p.IsTy → IsVal v →
      HasType S Γ .irr γ (Tm.eqTy k₁ k₂ (.quant p κ₁ τ₁) (.quant p κ₂ τ₂)) →
      Step S Γ (.app (.cast v γ) p τ)
        (.cast (.app v p (.cast τ (Tm.sym .star .star κ₁ κ₂ (.left γ))))
          (.inst γ (.coh (Tm.refl τ) (Tm.sym .star .star κ₁ κ₂ (.left γ)))))
  | cpush {S : Sig} {Γ : Tele} {p : Phase} {v γ η k₁ k₂ φ₁ φ₂ τ₁ τ₂ : Tm} :
      p.IsPrf → IsVal v →
      HasType S Γ .irr γ (Tm.eqTy k₁ k₂ (.quant p φ₁ τ₁) (.quant p φ₂ τ₂)) →
      Step S Γ (.app (.cast v γ) p η)
        (.cast (.app v p (.cast η (Tm.sym .star .star φ₁ φ₂ (.left γ))))
          (.instPrf γ (.cast η (Tm.sym .star .star φ₁ φ₂ (.left γ))) η))
  | push {S : Sig} {Γ : Tele} {v γ t k₁ k₂ κ₁ κ₂ τ₁ τ₂ : Tm} :
      IsVal v →
      HasType S Γ .irr γ (Tm.eqTy k₁ k₂ (.quant .dyn κ₁ τ₁) (.quant .dyn κ₂ τ₂)) →
      Step S Γ (.app (.cast v γ) .dyn t)
        (.cast (.app v .dyn (.cast t (Tm.sym .star .star κ₁ κ₂ (.left γ)))) (.right γ))
  | coe {S : Sig} {Γ : Tele} {v γ γ' κ₁ κ₂ κ₃ τ₁ τ₂ τ₃ : Tm} :
      IsVal v →
      HasType S Γ .irr γ (Tm.eqTy κ₁ κ₂ τ₁ τ₂) →
      HasType S Γ .irr γ' (Tm.eqTy κ₂ κ₃ τ₂ τ₃) →
      Step S Γ (.cast (.cast v γ) γ') (.cast v (Tm.trans κ₁ τ₁ κ₂ τ₂ κ₃ τ₃ γ γ'))

/-- `ρ ⟶ᵏᵖᵘˢʰ ρ'`: reduction of the scrutinee of a case expression, which may
additionally push a coercion into the arguments of a data constructor. -/
inductive KStep : Sig → Tele → Tm → Tm → Prop where
  | kpush {S : Sig} {Γ : Tele} {p : Phase} {K D : Name} {params fields : Tele}
      {γ : Tm} {τs υs : List Tm} {args : List (Phase × Tm)} :
      HasType S Γ .irr γ (Tm.eqTy .star .star (dtApp D τs) (dtApp D υs)) →
      .con p K D params fields ∈ S →
      τs.length = params.length → υs.length = params.length →
      args.length = fields.length →
      KStep S Γ (.cast (Tm.apps (.rigid (.con K)) (τs.map (.all, ·) ++ args)) γ)
        (kpushResult K params fields γ τs υs args)
  | on {S : Sig} {Γ : Tele} {t t' : Tm} : Step S Γ t t' → KStep S Γ t t'

end

/-- Reflexive-transitive closure `ρ ⟶* ρ'`. -/
inductive Steps (S : Sig) (Γ : Tele) : Tm → Tm → Prop where
  | refl (t : Tm) : Steps S Γ t t
  | trans {t t' t'' : Tm} : Step S Γ t t' → Steps S Γ t' t'' → Steps S Γ t t''

end DependentCore.Evidence
