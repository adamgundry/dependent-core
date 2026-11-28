import DependentCore.Evidence.Typing

/-!
# The evidence language: the rules exactly as in the thesis

A faithful transcription of the typing rules and operational semantics of
Chapter 6 (`thesis/evidence.lhs`, `thesis/inch.ott`), kept for reference.
Subject reduction does not hold for these rules (see
`DependentCore.Evidence.Counterexample`), nor does consistency (see
`DependentCore.Evidence.Inconsistency`).  The repaired system, for which subject
reduction and consistency are proved, is in `DependentCore.Evidence.Typing`; it
differs from this one as described there.

Differences from the thesis that are already present here (see the
conventions in `Typing.lean`): kinds of unkinded equations are made explicit,
the access policy omits `prf ↪ ∀`, metavariables are omitted, the derivable
coercions are definitions, `coe` has typing premises, case expressions have at
least one branch, the reduction rules check vector lengths, and the case
congruence coercion records its branches.  (Type constructor declarations
also list their constructors, which these rules ignore.)  The phase `irr` of
the repaired rules does not occur in the thesis: these rules do not allow
binding variables at `irr`, and relativisation (`prel`) is the thesis's table.
-/

namespace DependentCore.Evidence.Thesis

/-- Relativisation `φ ⊘ ψ` as in the thesis (the repaired rules use
`Phase.rel`, which makes proof arguments irrelevant).  The phase `irr` does not
occur in the thesis (these rules do not allow binding variables at `irr`). -/
def prel : Phase → Phase → Phase
  | .prf, _   => .prf
  | .irr, _   => .irr
  | .all, _   => .all
  | .pi,  .pi  => .pi
  | .pi,  .dyn => .pi
  | .pi,  _    => .all
  | .dyn, .pi  => .pi
  | .dyn, .dyn => .dyn
  | .dyn, _    => .all

/-- Relativisation of a telescope with `prel`. -/
def Tele.prel : Tele → Phase → Tele
  | .nil, _ => .nil
  | .snoc Δ p κ, q => .snoc (Tele.prel Δ q) (Thesis.prel p q) κ

/-! ## Telescoped coercion extension (as in the thesis)

`ω : Γ ≪ δ : Δ` (Subsection "The push rule for scrutinees").  If `ω` is a
telescoped coercion in `Γ` and `δ` is a vector in `[lefts ω/Γ] Δ`, then the
result `ω'` is such that `ω, ω'` is a telescoped coercion in `Γ, Δ` with
`lefts ω' = δ`.  Here `Γ` and `Δ` are telescopes relative to the ambient
context, while `ω` and `δ` live in the ambient context. -/
def tcext (ω : Telco) (Γ : Tele) : Vec → Tele → Telco
  | .snoc δ τ, .snoc Δ p κ =>
    let ω' := tcext ω Γ δ Δ
    let γ := Tm.resp (ω.append ω') (Γ.append Δ) κ
    match p with
    | .all | .pi =>
      -- `(τ, τ ▷ γ, sym (coh ⟨τ⟩ γ))`, where `coh ⟨τ⟩ γ : (τ ▷ γ) ~ τ`
      let κl := κ.subst (ω.append ω').lefts.toSubst
      let κr := κ.subst (ω.append ω').rights.toSubst
      .snocTy ω' τ (.cast τ γ) (Tm.sym κr κl (.cast τ γ) τ (.coh (Tm.refl τ) γ))
    | .prf | .dyn | .irr => .snocNon ω' τ (.cast τ γ)
  | _, _ => .nil

/-- The result `K ῡ (rights ω)` of rule `kpush`, where
`ω = (τᵢ, υᵢ, nthⁱ γ)ᵢ : (∀ aᵢ : κᵢ)ᵢ ≪ δ : Δ`.  The phase annotations of the
field arguments are preserved. -/
def kpushResult (K : Name) (params fields : Tele) (γ : Tm) (τs υs : List Tm)
    (args : List (Phase × Tm)) : Tm :=
  let ω := tcext (kpushTelco γ τs υs) params (Vec.ofList (args.map Prod.snd)) fields
  Tm.apps (.rigid (.con K))
    (υs.map (.all, ·) ++ (args.map Prod.fst).zip ω.rights.toList)

/-! ## The judgments (as in the thesis) -/

mutual

/-- `Σ ⊢ sig`: `Σ` is a valid signature (figure "Validity of signatures and contexts"). -/
inductive WfSig : Sig → Prop where
  | empty : WfSig []
  | tycon {S : Sig} {D : Name} {params : Tele} {Ks : List Name} :
      WfSig S → S.Fresh .tycon D →
      params.AllAt .all → WfCtx S params →
      WfSig (.tycon D params Ks :: S)
  | con {S : Sig} {p : Phase} {K D : Name} {params fields : Tele} :
      WfSig S → S.Fresh .con K → p ≠ .prf →
      params.AllAt .all →
      HasType S (params.append fields) .all
        (Tm.apps (.rigid (.tycon D)) (params.vars fields.length)) .star →
      WfSig (.con p K D params fields :: S)
  | fn {S : Sig} {p : Phase} {F : Name} {Δ : Tele} {κ : Tm} :
      S.Fresh .fn F → p ≠ .prf →
      WfSig S → HasType S Δ .all κ .star →
      WfSig (.fn p F Δ κ :: S)
  | fndef {S : Sig} {p : Phase} {F : Name} {Δ : Tele} {κ t : Tm} :
      .fn p F Δ κ ∈ S →
      WfSig S → HasType S Δ p t κ →
      WfSig (.fndef p F Δ κ t :: S)
  | ax {S : Sig} {C : Name} {φ : Tm} :
      WfSig S → S.Fresh .ax C → IsProp φ → HasType S .nil .all φ .star →
      WfSig (.ax C φ :: S)

/-- `Γ ⊢ ctx`: `Γ` is a valid context (figure "Validity of signatures and contexts"). -/
inductive WfCtx : Sig → Tele → Prop where
  | empty {S : Sig} : WfSig S → WfCtx S .nil
  | ty {S : Sig} {Γ : Tele} {p : Phase} {κ : Tm} :
      HasType S Γ .all κ .star → p ≠ .prf → p ≠ .irr →
      WfCtx S (.snoc Γ p κ)
  | prf {S : Sig} {Γ : Tele} {φ : Tm} :
      HasType S Γ .all φ .star → IsProp φ →
      WfCtx S (.snoc Γ .prf φ)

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
      .fn p F Δ κ ∈ S → VecTy S Γ δ (Tele.prel Δ q) → PhaseIn p q →
      HasType S Γ q (.fn F δ) (κ.subst δ.toSubst)
  | app {S : Sig} {Γ : Tele} {p q : Phase} {f s κ₁ κ₂ : Tm} :
      HasType S Γ q f (.quant p κ₁ κ₂) → HasType S Γ (prel p q) s κ₁ →
      HasType S Γ q (.app f p s) (κ₂.subst1 s)
  | quant {S : Sig} {Γ : Tele} {p : Phase} {κ τ : Tm} :
      HasType S Γ .all κ .star → HasType S (.snoc Γ p κ) .all τ .star →
      HasType S Γ .all (.quant p κ τ) .star
  | cast {S : Sig} {Γ : Tele} {q : Phase} {t γ κ κ' : Tm} :
      HasType S Γ q t κ → HasType S Γ .prf γ (Tm.eqTy .star .star κ κ') → q ≠ .prf →
      HasType S Γ q (.cast t γ) κ'
  | star {S : Sig} {Γ : Tele} :
      WfCtx S Γ → HasType S Γ .all .star .star
  | eq {S : Sig} {Γ : Tele} :
      WfCtx S Γ → HasType S Γ .all (.rigid .eq) Tm.eqKind
  | lam {S : Sig} {Γ : Tele} {p q : Phase} {κ t τ : Tm} :
      q.IsNonTy → HasType S (.snoc Γ p κ) q t τ →
      HasType S Γ q (.lam p κ t) (.quant p κ τ)
  | case {S : Sig} {Γ : Tele} {q : Phase} {t υ τ : Tm} {as : Alts} :
      HasType S Γ q t υ → q ≠ .prf → as ≠ .nil →
      (∀ a ∈ as.toList, AltTy S Γ q a υ τ) →
      HasType S Γ q (.case .case t as) τ
  | dcase {S : Sig} {Γ : Tele} {q : Phase} {s υ τ : Tm} {as : Alts} :
      HasType S Γ (prel .pi q) s υ → q ≠ .prf → as ≠ .nil →
      (∀ a ∈ as.toList, DAltTy S Γ q a s υ τ) →
      HasType S Γ q (.case .dcase s as) τ
  -- Coercions
  | resp {S : Sig} {Γ Δ : Tele} {ω : Telco} {τ κ : Tm} :
      TelcoTy S Γ ω Δ → HasType S (Γ.append Δ) .all τ κ →
      HasType S Γ .prf (.resp ω Δ τ)
        (Tm.eqTy (κ.subst ω.lefts.toSubst) (κ.subst ω.rights.toSubst)
          (τ.subst ω.lefts.toSubst) (τ.subst ω.rights.toSubst))
  | left {S : Sig} {Γ : Tele} {p p' : Phase} {γ k₁ k₂ τ τ' υ υ' κ κ' : Tm} :
      HasType S Γ .prf γ (Tm.eqTy k₁ k₂ (.app τ p τ') (.app υ p' υ')) →
      HasType S Γ .all τ κ → HasType S Γ .all υ κ' →
      HasType S Γ .prf (.left γ) (Tm.eqTy κ κ' τ υ)
  | right {S : Sig} {Γ : Tele} {p p' : Phase} {γ k₁ k₂ τ τ' υ υ' κ κ' : Tm} :
      HasType S Γ .prf γ (Tm.eqTy k₁ k₂ (.app τ p τ') (.app υ p' υ')) →
      HasType S Γ .all τ' κ → HasType S Γ .all υ' κ' →
      HasType S Γ .prf (.right γ) (Tm.eqTy κ κ' τ' υ')
  | dom {S : Sig} {Γ : Tele} {p : Phase} {γ k₁ k₂ κ₁ κ₂ τ₁ τ₂ : Tm} :
      HasType S Γ .prf γ (Tm.eqTy k₁ k₂ (.quant p κ₁ τ₁) (.quant p κ₂ τ₂)) →
      HasType S Γ .prf (.left γ) (Tm.eqTy .star .star κ₁ κ₂)
  | cod {S : Sig} {Γ : Tele} {γ k₁ k₂ κ₁ κ₂ τ₁ τ₂ : Tm} :
      HasType S Γ .prf γ (Tm.eqTy k₁ k₂ (Tm.arr κ₁ τ₁) (Tm.arr κ₂ τ₂)) →
      HasType S Γ .prf (.right γ) (Tm.eqTy .star .star τ₁ τ₂)
  | ax {S : Sig} {Γ : Tele} {C : Name} {φ : Tm} :
      WfCtx S Γ → .ax C φ ∈ S →
      HasType S Γ .prf (.ax C) φ
  | app_ty {S : Sig} {Γ : Tele} {p : Phase} {γ η τ₁ τ₂ υ₁ υ₂ κ₁ κ₂ κ₁' κ₂' : Tm} :
      p.IsTy →
      HasType S Γ .prf γ (Tm.eqTy (.quant p κ₁ κ₁') (.quant p κ₂ κ₂') τ₁ τ₂) →
      HasType S Γ .prf η (Tm.eqTy κ₁ κ₂ υ₁ υ₂) →
      HasType S Γ .prf (.congApp p γ η)
        (Tm.eqTy (κ₁'.subst1 υ₁) (κ₂'.subst1 υ₂) (.app τ₁ p υ₁) (.app τ₂ p υ₂))
  | app_prf {S : Sig} {Γ : Tele} {γ η₁ η₂ τ₁ τ₂ φ₁ φ₂ κ₁ κ₂ : Tm} :
      HasType S Γ .prf γ (Tm.eqTy (.quant .prf φ₁ κ₁) (.quant .prf φ₂ κ₂) τ₁ τ₂) →
      HasType S Γ .prf η₁ φ₁ → HasType S Γ .prf η₂ φ₂ →
      HasType S Γ .prf (.congAppPrf γ η₁ η₂)
        (Tm.eqTy (κ₁.subst1 η₁) (κ₂.subst1 η₂) (.app τ₁ .prf η₁) (.app τ₂ .prf η₂))
  | quant_ty {S : Sig} {Γ : Tele} {p : Phase} {η γ κ₁ κ₂ τ₁ τ₂ : Tm} :
      p.IsTy →
      HasType S (.snoc Γ p κ₁) .all τ₁ .star → HasType S (.snoc Γ p κ₂) .all τ₂ .star →
      HasType S Γ .prf η (Tm.eqTy .star .star κ₁ κ₂) →
      HasType S Γ .prf γ ((congQuantTele p κ₁ κ₂).discharge
        (Tm.eqTy .star .star
          (τ₁.ren fun | 0 => 2 | i + 1 => i + 3)
          (τ₂.ren fun | 0 => 1 | i + 1 => i + 3))) →
      HasType S Γ .prf (.congQuant p η γ)
        (Tm.eqTy .star .star (.quant p κ₁ τ₁) (.quant p κ₂ τ₂))
  | quant_prf {S : Sig} {Γ : Tele} {η γ φ₁ φ₂ τ₁ τ₂ : Tm} :
      HasType S (.snoc Γ .prf φ₁) .all τ₁ .star → HasType S (.snoc Γ .prf φ₂) .all τ₂ .star →
      HasType S Γ .prf η (Tm.eqTy .star .star φ₁ φ₂) →
      HasType S Γ .prf γ ((Tele.snoc (.snoc .nil .prf φ₁) .prf (φ₂.shift 1)).discharge
        (Tm.eqTy .star .star
          (τ₁.ren fun | 0 => 1 | i + 1 => i + 2)
          (τ₂.ren fun | 0 => 0 | i + 1 => i + 2))) →
      HasType S Γ .prf (.congQuant .prf η γ)
        (Tm.eqTy .star .star (.quant .prf φ₁ τ₁) (.quant .prf φ₂ τ₂))
  | dcase_cong {S : Sig} {Γ : Tele} {d : CaseKind} {γ k₁ k₂ s s' κ κ' : Tm} {ηs : Vec}
      {as as' : Alts} :
      HasType S Γ .prf γ (Tm.eqTy k₁ k₂ s s') →
      CongAlts S Γ ηs.toList as.toList as'.toList →
      HasType S Γ .all (.case d s as) κ → HasType S Γ .all (.case d s' as') κ' →
      HasType S Γ .prf (.congCase d γ as as' ηs) (Tm.eqTy κ κ' (.case d s as) (.case d s' as'))
  | cast_prf {S : Sig} {Γ : Tele} {γ η φ φ' : Tm} :
      HasType S Γ .prf γ φ → HasType S Γ .prf η (Tm.eqTy .star .star φ φ') → IsProp φ' →
      HasType S Γ .prf (.cast γ η) φ'
  | inst_ty {S : Sig} {Γ : Tele} {p : Phase} {γ η k₁ k₂ κ₁ κ₂ τ₁ τ₂ υ₁ υ₂ : Tm} :
      p.IsTy →
      HasType S Γ .prf γ (Tm.eqTy k₁ k₂ (.quant p κ₁ τ₁) (.quant p κ₂ τ₂)) →
      HasType S Γ .prf η (Tm.eqTy κ₁ κ₂ υ₁ υ₂) →
      HasType S Γ .prf (.inst γ η) (Tm.eqTy .star .star (τ₁.subst1 υ₁) (τ₂.subst1 υ₂))
  | inst_prf {S : Sig} {Γ : Tele} {γ η₁ η₂ k₁ k₂ φ₁ φ₂ τ₁ τ₂ : Tm} :
      HasType S Γ .prf γ (Tm.eqTy k₁ k₂ (.quant .prf φ₁ τ₁) (.quant .prf φ₂ τ₂)) →
      HasType S Γ .prf η₁ φ₁ → HasType S Γ .prf η₂ φ₂ →
      HasType S Γ .prf (.instPrf γ η₁ η₂) (Tm.eqTy .star .star (τ₁.subst1 η₁) (τ₂.subst1 η₂))
  | coh {S : Sig} {Γ : Tele} {γ η κ₁ κ₂ τ₁ τ₂ υ : Tm} :
      HasType S Γ .prf γ (Tm.eqTy κ₁ κ₂ τ₁ τ₂) →
      HasType S Γ .prf η (Tm.eqTy .star .star κ₁ υ) →
      HasType S Γ .prf (.coh γ η) (Tm.eqTy υ κ₂ (.cast τ₁ η) τ₂)
  | step {S : Sig} {Γ : Tele} {τ τ' κ : Tm} :
      HasType S Γ .all τ κ → HasType S Γ .all τ' κ → KStep S τ τ' →
      HasType S Γ .prf (.step τ) (Tm.eqTy κ κ τ τ')
  | kind {S : Sig} {Γ : Tele} {γ κ₁ κ₂ τ₁ τ₂ : Tm} :
      HasType S Γ .prf γ (Tm.eqTy κ₁ κ₂ τ₁ τ₂) →
      HasType S Γ .prf (.kind γ) (Tm.eqTy .star .star κ₁ κ₂)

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
      HasType S Γ .all τ .star → PhaseIn p (prel .pi q) →
      DAltTy S Γ q (.mk K (daltTele K D fields υs s) t) s (dtApp D υs.toList) τ

/-- `Γ ⊢ δ : Δ`: `δ` is a vector in the telescope `Δ` (figure "Vectors and telescoped coercions"). -/
inductive VecTy : Sig → Tele → Vec → Tele → Prop where
  | nil {S : Sig} {Γ : Tele} : WfCtx S Γ → VecTy S Γ .nil .nil
  | snoc {S : Sig} {Γ Δ : Tele} {δ : Vec} {p : Phase} {t κ : Tm} :
      VecTy S Γ δ Δ → HasType S Γ p t (κ.subst δ.toSubst) →
      VecTy S Γ (.snoc δ t) (.snoc Δ p κ)

/-- `Γ ⊢tc ω : Δ`: `ω` is a telescoped coercion in `Δ` (figure "Vectors and telescoped coercions"). -/
inductive TelcoTy : Sig → Tele → Telco → Tele → Prop where
  | nil {S : Sig} {Γ : Tele} : WfCtx S Γ → TelcoTy S Γ .nil .nil
  | ty {S : Sig} {Γ Δ : Tele} {ω : Telco} {p : Phase} {τ υ γ κ : Tm} :
      TelcoTy S Γ ω Δ → p.IsTy →
      HasType S Γ .prf γ
        (Tm.eqTy (κ.subst ω.lefts.toSubst) (κ.subst ω.rights.toSubst) τ υ) →
      HasType S Γ p τ (κ.subst ω.lefts.toSubst) →
      HasType S Γ p υ (κ.subst ω.rights.toSubst) →
      TelcoTy S Γ (.snocTy ω τ υ γ) (.snoc Δ p κ)
  | prf {S : Sig} {Γ Δ : Tele} {ω : Telco} {η η' φ : Tm} :
      TelcoTy S Γ ω Δ →
      HasType S Γ .prf η (φ.subst ω.lefts.toSubst) →
      HasType S Γ .prf η' (φ.subst ω.rights.toSubst) →
      TelcoTy S Γ (.snocNon ω η η') (.snoc Δ .prf φ)
  | dyn {S : Sig} {Γ Δ : Tele} {ω : Telco} {e e' τ : Tm} :
      TelcoTy S Γ ω Δ →
      HasType S Γ .dyn e (τ.subst ω.lefts.toSubst) →
      HasType S Γ .dyn e' (τ.subst ω.rights.toSubst) →
      TelcoTy S Γ (.snocNon ω e e') (.snoc Δ .dyn τ)

/-- The premises `Γ ⊢ ηᵢ :^prf altᵢ ≈ alt'ᵢ` of the case congruence rule, where
`(K Δ → τ) ≈ (K Δ' → τ') = (Δ ⋈ Δ') ⊳ (τ ~ τ')`. -/
inductive CongAlts : Sig → Tele → List Tm → List Alt → List Alt → Prop where
  | nil {S : Sig} {Γ : Tele} : CongAlts S Γ [] [] []
  | cons {S : Sig} {Γ : Tele} {K : Name} {Δ Δ' M : Tele} {ρ ρ' : Nat → Nat}
      {η b b' κ κ' : Tm} {ηs : List Tm} {as as' : List Alt} :
      Δ.merge .prf Δ' = some (M, ρ, ρ') →
      HasType S (Γ.append M) .all (b.ren ρ) κ →
      HasType S (Γ.append M) .all (b'.ren ρ') κ' →
      HasType S Γ .prf η (M.discharge (Tm.eqTy κ κ' (b.ren ρ) (b'.ren ρ'))) →
      CongAlts S Γ ηs as as' →
      CongAlts S Γ (η :: ηs) (.mk K Δ b :: as) (.mk K Δ' b' :: as')

/-- `ρ ⟶ ρ'`: small-step operational semantics (figure "Operational semantics for shared terms"). -/
inductive Step : Sig → Tm → Tm → Prop where
  | cx_cast {S : Sig} {t t' η : Tm} :
      Step S t t' → Step S (.cast t η) (.cast t' η)
  | cx_app {S : Sig} {t t' s : Tm} {p : Phase} :
      Step S t t' → Step S (.app t p s) (.app t' p s)
  | cx_case {S : Sig} {t t' : Tm} {as : Alts} :
      KStep S t t' → Step S (.case .case t as) (.case .case t' as)
  | cx_dcase {S : Sig} {s s' : Tm} {as : Alts} :
      KStep S s s' →
      Step S (.case .dcase s as) (.case .dcase s' (as.map (Alt.dcast (.step s) s')))
  | case {S : Sig} {K : Name} {Δ : Tele} {b : Tm} {as : Alts}
      {tys args : List (Phase × Tm)} :
      .mk K Δ b ∈ as.toList → args.length = Δ.length →
      Step S (.case .case (Tm.apps (.rigid (.con K)) (tys ++ args)) as)
        (b.subst (Vec.ofList (args.map Prod.snd)).toSubst)
  | dcase {S : Sig} {K : Name} {Δ : Tele} {b : Tm} {as : Alts}
      {tys args : List (Phase × Tm)} :
      .mk K Δ b ∈ as.toList → args.length + 1 = Δ.length →
      Step S (.case .dcase (Tm.apps (.rigid (.con K)) (tys ++ args)) as)
        (b.subst (Vec.snoc (Vec.ofList (args.map Prod.snd))
          (Tm.refl (Tm.apps (.rigid (.con K)) (tys ++ args)))).toSubst)
  | defn {S : Sig} {p : Phase} {F : Name} {Δ : Tele} {κ t : Tm} {δ : Vec} :
      .fndef p F Δ κ t ∈ S → δ.length = Δ.length →
      Step S (.fn F δ) (t.subst δ.toSubst)
  | beta {S : Sig} {p : Phase} {κ e s : Tm} :
      Step S (.app (.lam p κ e) p s) (e.subst1 s)
  | tpush {S : Sig} {Γ : Tele} {p : Phase} {v γ τ k₁ k₂ κ₁ κ₂ τ₁ τ₂ : Tm} :
      p.IsTy → IsVal v →
      HasType S Γ .prf γ (Tm.eqTy k₁ k₂ (.quant p κ₁ τ₁) (.quant p κ₂ τ₂)) →
      Step S (.app (.cast v γ) p τ)
        (.cast (.app v p (.cast τ (Tm.sym .star .star κ₁ κ₂ (.left γ))))
          (.inst γ (.coh (Tm.refl τ) (Tm.sym .star .star κ₁ κ₂ (.left γ)))))
  | cpush {S : Sig} {Γ : Tele} {v γ η k₁ k₂ φ₁ φ₂ τ₁ τ₂ : Tm} :
      IsVal v →
      HasType S Γ .prf γ (Tm.eqTy k₁ k₂ (.quant .prf φ₁ τ₁) (.quant .prf φ₂ τ₂)) →
      Step S (.app (.cast v γ) .prf η)
        (.cast (.app v .prf (.cast η (Tm.sym .star .star φ₁ φ₂ (.left γ))))
          (.instPrf γ (.cast η (Tm.sym .star .star φ₁ φ₂ (.left γ))) η))
  | push {S : Sig} {Γ : Tele} {v γ t k₁ k₂ κ₁ κ₂ τ₁ τ₂ : Tm} :
      IsVal v →
      HasType S Γ .prf γ (Tm.eqTy k₁ k₂ (.quant .dyn κ₁ τ₁) (.quant .dyn κ₂ τ₂)) →
      Step S (.app (.cast v γ) .dyn t)
        (.cast (.app v .dyn (.cast t (Tm.sym .star .star κ₁ κ₂ (.left γ)))) (.right γ))
  | coe {S : Sig} {Γ : Tele} {v γ γ' κ₁ κ₂ κ₃ τ₁ τ₂ τ₃ : Tm} :
      IsVal v →
      HasType S Γ .prf γ (Tm.eqTy κ₁ κ₂ τ₁ τ₂) →
      HasType S Γ .prf γ' (Tm.eqTy κ₂ κ₃ τ₂ τ₃) →
      Step S (.cast (.cast v γ) γ') (.cast v (Tm.trans κ₁ τ₁ κ₂ τ₂ κ₃ τ₃ γ γ'))

/-- `ρ ⟶ᵏᵖᵘˢʰ ρ'`: reduction of the scrutinee of a case expression, which may
additionally push a coercion into the arguments of a data constructor. -/
inductive KStep : Sig → Tm → Tm → Prop where
  | kpush {S : Sig} {Γ : Tele} {p : Phase} {K D : Name} {params fields : Tele}
      {γ : Tm} {τs υs : List Tm} {args : List (Phase × Tm)} :
      HasType S Γ .prf γ (Tm.eqTy .star .star (dtApp D τs) (dtApp D υs)) →
      .con p K D params fields ∈ S →
      τs.length = params.length → υs.length = params.length →
      args.length = fields.length →
      KStep S (.cast (Tm.apps (.rigid (.con K)) (τs.map (.all, ·) ++ args)) γ)
        (kpushResult K params fields γ τs υs args)
  | on {S : Sig} {t t' : Tm} : Step S t t' → KStep S t t'

end

end DependentCore.Evidence.Thesis
