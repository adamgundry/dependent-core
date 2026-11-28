import DependentCore.Evidence.Meta.Simulation

/-!
# The model of propositions

Erased propositions are interpreted as statements about joinability:
`Val S φ θ` says that `φ` holds when its free variables are interpreted by the
erased expressions `θ`.  An equation `(τ : κ) ~ (υ : κ')` holds if `τ` and `υ`
are joinable, and so are `κ` and `κ'`; a relevant proof quantifier is an
implication; an irrelevant proof quantifier ignores its hypothesis; and a type
quantifier ranges over all erased expressions.  Quantifiers are interpreted in
all extensions of the scope (along arbitrary renamings `ρ`), so validity is
stable under renaming.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.Evidence

/-- `θ` followed by the renaming `ρ`. -/
def renSubst (ρ : Nat → Nat) (θ : Nat → Tm) : Nat → Tm := fun i => (θ i).ren ρ

/-- Extend a substitution with an image for the variable `0`. -/
def scons (x : Tm) (θ : Nat → Tm) : Nat → Tm
  | 0 => x
  | i + 1 => θ i

/-- Validity of an erased proposition under a substitution of erased expressions. -/
def Val (S : Sig) : Tm → (Nat → Tm) → Prop
  | .quant p κ ψ, θ =>
    match p with
    | .prf => ∀ ρ : Nat → Nat, Val S κ (renSubst ρ θ) → Val S ψ (scons .hole (renSubst ρ θ))
    | .irr => ∀ ρ : Nat → Nat, Val S ψ (scons .hole (renSubst ρ θ))
    | _ => ∀ (ρ : Nat → Nat) (x : Tm), Erased x → Val S ψ (scons x (renSubst ρ θ))
  | t, θ =>
    match t.asEq? with
    | some (k₁, k₂, t₁, t₂) => Join S (k₁.subst θ) (k₂.subst θ) ∧ Join S (t₁.subst θ) (t₂.subst θ)
    | none => False

/-- Erased propositions: quantified equations, where the hypotheses of relevant
proof quantifiers are themselves propositions. -/
inductive EProp : Tm → Prop
  | eq (κ₁ κ₂ τ₁ τ₂ : Tm) : EProp (Tm.eqTy κ₁ κ₂ τ₁ τ₂)
  | quant (p : Phase) (κ φ : Tm) : EProp φ → (p = .prf → EProp κ) → EProp (.quant p κ φ)

theorem Val.eqTy (S : Sig) (κ₁ κ₂ τ₁ τ₂ : Tm) (θ : Nat → Tm) :
    Val S (Tm.eqTy κ₁ κ₂ τ₁ τ₂) θ ↔
      Join S (κ₁.subst θ) (κ₂.subst θ) ∧ Join S (τ₁.subst θ) (τ₂.subst θ) := by
  simp [Val, Tm.eqTy, Tm.asEq?]

/-! ## Substitutions -/

theorem renSubst_comp (ρ ρ' : Nat → Nat) (θ : Nat → Tm) :
    renSubst ρ' (renSubst ρ θ) = renSubst (ρ' ∘ ρ) θ := by
  funext i; simp [renSubst, Tm.ren_ren]

theorem renSubst_erased {θ : Nat → Tm} (h : ∀ i, Erased (θ i)) (ρ : Nat → Nat) :
    ∀ i, Erased (renSubst ρ θ i) := fun i => (h i).ren ρ

theorem scons_erased {x : Tm} {θ : Nat → Tm} (hx : Erased x) (h : ∀ i, Erased (θ i)) :
    ∀ i, Erased (scons x θ i)
  | 0 => hx
  | i + 1 => h i

/-- Substitute then interpret. -/
def compSubst (σ θ : Nat → Tm) : Nat → Tm := fun i => (σ i).subst θ

theorem Tm.subst_ren_comm (t : Tm) (θ : Nat → Tm) (ρ : Nat → Nat) :
    (t.subst θ).ren ρ = t.subst (renSubst ρ θ) := by
  rw [Tm.ren_subst]; rfl

theorem upSub_compSubst (σ : Nat → Tm) (x : Tm) (θ : Nat → Tm) (ρ : Nat → Nat) :
    compSubst (upSub σ) (scons x (renSubst ρ θ)) = scons x (renSubst ρ (compSubst σ θ)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [compSubst, upSub, scons, renSubst, Tm.shift, Tm.subst_ren]
    rw [Tm.subst_ren_comm]; rfl

theorem compSubst_renSubst (σ θ : Nat → Tm) (ρ : Nat → Nat) :
    compSubst σ (renSubst ρ θ) = renSubst ρ (compSubst σ θ) := by
  funext i; simp only [compSubst, renSubst, Tm.subst_ren_comm]

theorem Val.ren {S : Sig} : ∀ {φ : Tm} {θ : Nat → Tm}, EProp φ → Val S φ θ →
    ∀ ρ : Nat → Nat, Val S φ (renSubst ρ θ)
  | _, θ, .eq κ₁ κ₂ τ₁ τ₂, h, ρ => by
    rw [Val.eqTy] at h ⊢
    rw [← Tm.subst_ren_comm, ← Tm.subst_ren_comm, ← Tm.subst_ren_comm, ← Tm.subst_ren_comm]
    exact ⟨h.1.ren ρ, h.2.ren ρ⟩
  | _, θ, .quant p κ φ _ _, h, ρ => by
    cases p <;> simp only [Val] at h ⊢ <;> intro ρ' <;> rw [renSubst_comp] <;> exact h _

/-- Interpreting a substituted proposition. -/
theorem Val.subst {S : Sig} : ∀ {φ : Tm}, EProp φ → ∀ (σ θ : Nat → Tm),
    Val S (φ.subst σ) θ ↔ Val S φ (compSubst σ θ)
  | _, .eq κ₁ κ₂ τ₁ τ₂, σ, θ => by
    simp only [Tm.eqTy_subst, Val.eqTy, Tm.subst_subst]; rfl
  | _, .quant p κ φ hφ hκ, σ, θ => by
    cases p with
    | prf =>
      simp only [Tm.subst, Val]
      refine forall_congr' fun ρ => ?_
      rw [Val.subst (hκ rfl), Val.subst hφ, upSub_compSubst, compSubst_renSubst]
    | irr =>
      simp only [Tm.subst, Val]
      refine forall_congr' fun ρ => ?_
      rw [Val.subst hφ, upSub_compSubst]
    | all | pi | dyn =>
      all_goals
        simp only [Tm.subst, Val]
        refine forall_congr' fun ρ => forall_congr' fun x => forall_congr' fun _ => ?_
        rw [Val.subst hφ, upSub_compSubst]

/-! ## Free variables -/

theorem EProp.subst : ∀ {φ : Tm}, EProp φ → ∀ σ : Nat → Tm, EProp (φ.subst σ)
  | _, .eq _ _ _ _, σ => by rw [Tm.eqTy_subst]; exact .eq _ _ _ _
  | _, .quant p κ φ hφ hκ, σ => .quant p _ _ (hφ.subst _) fun e => (hκ e).subst σ

theorem EProp.erased_parts : ∀ {φ : Tm}, EProp φ → Erased φ → True
  | _, _, _ => trivial

theorem Tm.occ_eqTy {κ₁ κ₂ τ₁ τ₂ : Tm} {i : Nat} :
    (Tm.eqTy κ₁ κ₂ τ₁ τ₂).Occ i ↔ κ₁.Occ i ∨ κ₂.Occ i ∨ τ₁.Occ i ∨ τ₂.Occ i := by
  simp [Tm.eqTy, Tm.Occ, or_assoc]

theorem Val.congr {S : Sig} : ∀ {φ : Tm}, EProp φ → ∀ {θ θ' : Nat → Tm},
    (∀ i, φ.Occ i → θ i = θ' i) → (Val S φ θ ↔ Val S φ θ')
  | _, .eq κ₁ κ₂ τ₁ τ₂, θ, θ', h => by
    rw [Val.eqTy, Val.eqTy]
    rw [Tm.subst_congr κ₁ θ θ' fun i hi => h i (Tm.occ_eqTy.2 (.inl hi)),
      Tm.subst_congr κ₂ θ θ' fun i hi => h i (Tm.occ_eqTy.2 (.inr (.inl hi))),
      Tm.subst_congr τ₁ θ θ' fun i hi => h i (Tm.occ_eqTy.2 (.inr (.inr (.inl hi)))),
      Tm.subst_congr τ₂ θ θ' fun i hi => h i (Tm.occ_eqTy.2 (.inr (.inr (.inr hi))))]
  | _, .quant p κ φ hφ hκ, θ, θ', h => by
    have hψ : ∀ (x : Tm) (ρ : Nat → Nat), (Val S φ (scons x (renSubst ρ θ)) ↔
        Val S φ (scons x (renSubst ρ θ'))) := fun x ρ =>
      Val.congr hφ fun i hi => by
        cases i with
        | zero => rfl
        | succ i => simp only [scons, renSubst, h i (.inr hi)]
    cases p with
    | prf =>
      simp only [Val]
      refine forall_congr' fun ρ => ?_
      rw [Val.congr (hκ rfl) (θ := renSubst ρ θ) (θ' := renSubst ρ θ')
        (fun i hi => by simp only [renSubst, h i (.inl hi)]), hψ]
    | irr => simp only [Val]; exact forall_congr' fun ρ => hψ _ ρ
    | all | pi | dyn =>
      all_goals
        simp only [Val]
        exact forall_congr' fun ρ => forall_congr' fun x => forall_congr' fun _ => hψ x ρ

/-! ## Joinable propositions -/

theorem Tm.subst_upSub_ren (t : Tm) (θ : Nat → Tm) (ρ : Nat → Nat) :
    (t.subst (upSub θ)).ren (upRen ρ) = t.subst (upSub (renSubst ρ θ)) := by
  rw [Tm.ren_subst]; congr 1; funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Function.comp, upSub, renSubst, Tm.shift, Tm.ren_ren]
    congr 1

theorem Tm.subst_upSub_scons (t : Tm) (θ : Nat → Tm) (x : Tm) :
    (t.subst (upSub θ)).subst (scons x Tm.var) = t.subst (scons x θ) := by
  rw [Tm.subst_subst]; congr 1; funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Function.comp, upSub, scons, Tm.shift, Tm.subst_ren]
    exact Tm.subst_var _

theorem Join.subst1 {S : Sig} {a b : Tm} (h : Join S a b) (ea : Erased a) (eb : Erased b)
    {σ : Nat → Tm} (hσ : ∀ i, Erased (σ i)) : Join S (a.subst σ) (b.subst σ) := by
  obtain ⟨u, h₁, h₂⟩ := h
  exact ⟨u.subst σ, h₁.subst ea hσ, h₂.subst eb hσ⟩

theorem Erased.var_subst : ∀ i, Erased (Tm.var i) := fun i => .var i

/-- Instantiating joinable bodies. -/
theorem Join.body {S : Sig} {ψ ψ' : Tm} {θ θ' : Nat → Tm}
    (h : Join S (ψ.subst (upSub θ)) (ψ'.subst (upSub θ'))) (eψ : Erased ψ) (eψ' : Erased ψ')
    (eθ : ∀ i, Erased (θ i)) (eθ' : ∀ i, Erased (θ' i)) (ρ : Nat → Nat) {x : Tm} (ex : Erased x) :
    Join S (ψ.subst (scons x (renSubst ρ θ))) (ψ'.subst (scons x (renSubst ρ θ'))) := by
  have h₁ := (h.ren (upRen ρ))
  rw [Tm.subst_upSub_ren, Tm.subst_upSub_ren] at h₁
  have h₂ := h₁.subst1 (eψ.subst (Erased.up (renSubst_erased eθ ρ)))
    (eψ'.subst (Erased.up (renSubst_erased eθ' ρ))) (scons_erased ex Erased.var_subst)
  rwa [Tm.subst_upSub_scons, Tm.subst_upSub_scons] at h₂

theorem Tm.headArgs_eqTy (κ₁ κ₂ τ₁ τ₂ : Tm) :
    (Tm.eqTy κ₁ κ₂ τ₁ τ₂).headArgs = (.rigid .eq, [(.all, κ₁), (.all, κ₂), (.dyn, τ₁), (.dyn, τ₂)]) :=
  rfl

theorem Erased.eqTy_inv {κ₁ κ₂ τ₁ τ₂ : Tm} (h : Erased (Tm.eqTy κ₁ κ₂ τ₁ τ₂)) :
    Erased κ₁ ∧ Erased κ₂ ∧ Erased τ₁ ∧ Erased τ₂ := by
  cases h with | app _ h₁ h₂ => cases h₁ with | app _ h₃ h₄ => cases h₃ with
  | app _ h₅ h₆ => cases h₅ with | app _ _ h₈ => exact ⟨h₈, h₆, h₄, h₂⟩

theorem Val.join {S : Sig} : ∀ {φ φ' : Tm}, EProp φ → EProp φ' → Erased φ → Erased φ' →
    ∀ {θ θ' : Nat → Tm}, (∀ i, Erased (θ i)) → (∀ i, Erased (θ' i)) →
    Join S (φ.subst θ) (φ'.subst θ') → (Val S φ θ ↔ Val S φ' θ')
  | _, _, .eq κ₁ κ₂ τ₁ τ₂, .eq κ₁' κ₂' τ₁' τ₂', e, e', θ, θ', eθ, eθ', hj => by
    rw [Tm.eqTy_subst, Tm.eqTy_subst] at hj
    obtain ⟨-, ha⟩ := hj.spine_inv (Tm.headArgs_eqTy _ _ _ _) (Tm.headArgs_eqTy _ _ _ _)
    cases ha with | cons h₁ ha => cases ha with | cons h₂ ha => cases ha with
    | cons h₃ ha => cases ha with | cons h₄ _ =>
    obtain ⟨a₁, a₂, a₃, a₄⟩ := e.eqTy_inv
    obtain ⟨b₁, b₂, b₃, b₄⟩ := e'.eqTy_inv
    rw [Val.eqTy, Val.eqTy]
    have E₁ := a₁.subst eθ; have E₂ := a₂.subst eθ; have E₃ := a₃.subst eθ; have E₄ := a₄.subst eθ
    have F₁ := b₁.subst eθ'; have F₂ := b₂.subst eθ'; have F₃ := b₃.subst eθ'
    have F₄ := b₄.subst eθ'
    constructor
    · rintro ⟨k, t⟩
      exact ⟨(h₁.symm.trans k E₁).trans h₂ E₂, (h₃.symm.trans t E₃).trans h₄ E₄⟩
    · rintro ⟨k, t⟩
      exact ⟨(h₁.trans k F₁).trans h₂.symm F₂, (h₃.trans t F₃).trans h₄.symm F₄⟩
  | _, _, .eq .., .quant .., _, _, _, _, _, _, hj => by
    rw [Tm.eqTy_subst] at hj
    exact (Join.spine_quant (Tm.headArgs_eqTy _ _ _ _) hj).elim
  | _, _, .quant .., .eq .., _, _, _, _, _, _, hj => by
    rw [Tm.eqTy_subst] at hj
    exact (Join.spine_quant (Tm.headArgs_eqTy _ _ _ _) hj.symm).elim
  | _, _, .quant p κ ψ hψ hκ, .quant p' κ' ψ' hψ' hκ', e, e', θ, θ', eθ, eθ', hj => by
    obtain ⟨rfl, hjκ, hjψ⟩ := Join.quant_inv hj
    cases e with | quant _ eκ eψ =>
    cases e' with | quant _ eκ' eψ' =>
    have hb : ∀ (ρ : Nat → Nat) (x : Tm), Erased x →
        (Val S ψ (scons x (renSubst ρ θ)) ↔ Val S ψ' (scons x (renSubst ρ θ'))) :=
      fun ρ x ex => Val.join hψ hψ' eψ eψ' (scons_erased ex (renSubst_erased eθ ρ))
        (scons_erased ex (renSubst_erased eθ' ρ)) (Join.body hjψ eψ eψ' eθ eθ' ρ ex)
    cases p with
    | prf =>
      simp only [Val]
      refine forall_congr' fun ρ => ?_
      have hk := Val.join (hκ rfl) (hκ' rfl) eκ eκ' (renSubst_erased eθ ρ) (renSubst_erased eθ' ρ)
        (by rw [← Tm.subst_ren_comm, ← Tm.subst_ren_comm]; exact hjκ.ren ρ)
      rw [hk, hb ρ _ (.rigid _)]
    | irr => simp only [Val]; exact forall_congr' fun ρ => hb ρ _ (.rigid _)
    | all | pi | dyn =>
      all_goals
        simp only [Val]
        exact forall_congr' fun ρ => forall_congr' fun x => forall_congr' fun ex => hb ρ x ex

/-! ## Facts about typing -/

theorem WfCtx.lookup_prop {S : Sig} : ∀ {Γ : Tele} {i : Nat} {p : Phase} {κ : Tm},
    WfCtx S Γ → Lookup Γ i p κ → p.IsPrf → IsProp κ
  | .snoc Γ p' κ', _, _, _, hΓ, .here, hp => by
    rw [Tm.shift_eq_subst]; exact ((WfCtx.snoc_inv hΓ).2 hp).subst _
  | .snoc Γ p' κ', _, _, _, hΓ, .there hl, hp => by
    rw [Tm.shift_eq_subst]; exact (WfCtx.lookup_prop (WfCtx.snoc_inv hΓ).1.wfCtx hl hp).subst _

/-- The types of proofs are propositions. -/
theorem HasType.isProp {S : Sig} {Γ : Tele} {q : Phase} {γ φ : Tm} :
    HasType S Γ q γ φ → q.IsPrf → IsProp φ
  | .var hΓ hl hp, hq => hΓ.lookup_prop hl (hq.of_phaseIn' hp)
  | .tycon .., hq => absurd hq (by decide)
  | .con hΓ hm hp, hq => absurd (hq.of_phaseIn' hp) (hΓ.wfSig.entry hm).1
  | .fn hm hv hp, hq => absurd (hq.of_phaseIn' hp) (hv.wfCtx.wfSig.entry hm).1
  | .app h₁ _, hq => (h₁.isProp hq).quant_inv.subst _
  | .quant .., hq => absurd hq (by decide)
  | .cast _ _ hq', hq => absurd hq hq'
  | .star _, hq => absurd hq (by decide)
  | .eq _, hq => absurd hq (by decide)
  | .lam _ h, hq => .quant _ _ _ (h.isProp hq)
  | .case _ hq' .., hq => absurd hq hq'
  | .dcase _ hq' .., hq => absurd hq hq'
  | .resp .., _ => .eq _ _ _ _
  | .left .., _ => .eq _ _ _ _
  | .right .., _ => .eq _ _ _ _
  | .dom .., _ => .eq _ _ _ _
  | .cod .., _ => .eq _ _ _ _
  | .ax _ hΓ hm, _ => (hΓ.wfSig.entry hm).1
  | .app_ty .., _ => .eq _ _ _ _
  | .app_prf .., _ => .eq _ _ _ _
  | .quant_ty .., _ => .eq _ _ _ _
  | .quant_prf .., _ => .eq _ _ _ _
  | .dcase_cong .., _ => .eq _ _ _ _
  | .cast_prf _ _ _ hφ, _ => hφ
  | .inst_ty .., _ => .eq _ _ _ _
  | .inst_prf .., _ => .eq _ _ _ _
  | .coh .., _ => .eq _ _ _ _
  | .step .., _ => .eq _ _ _ _
  | .kind .., _ => .eq _ _ _ _

theorem Tm.erase_eqTy (S : Sig) (κ₁ κ₂ τ₁ τ₂ : Tm) :
    (Tm.eqTy κ₁ κ₂ τ₁ τ₂).erase S = Tm.eqTy (κ₁.erase S) (κ₂.erase S) (τ₁.erase S) (τ₂.erase S) := by
  simp [Tm.eqTy, Tm.erase, Phase.IsPrf]

/-- Well-formed propositions erase to propositions. -/
theorem HasType.eprop {S : Sig} : ∀ (φ : Tm) {Γ : Tele} {κ : Tm}, HasType S Γ .all φ κ →
    IsProp φ → EProp (φ.erase S)
  | .quant p κ ψ, Γ, _, h, hp => by
    obtain ⟨-, -, hκ, hψ⟩ := h.quant_inv
    simp only [Tm.erase]
    refine .quant p _ _ (HasType.eprop ψ hψ hp.quant_inv) fun e => ?_
    subst e
    exact HasType.eprop κ hκ ((WfCtx.snoc_inv hψ.wfCtx).2 trivial)
  | .var _, _, _, _, hp => nomatch hp
  | .app .., _, _, _, hp => by
    cases hp with
    | eq κ₁ κ₂ τ₁ _ =>
      show EProp ((Tm.eqTy _ _ _ _).erase S)
      rw [Tm.erase_eqTy]; exact .eq _ _ _ _
  | .rigid _, _, _, _, hp => nomatch hp
  | .fn .., _, _, _, hp => nomatch hp
  | .cast .., _, _, _, hp => nomatch hp
  | .lam .., _, _, _, hp => nomatch hp
  | .case .., _, _, _, hp => nomatch hp
  | .ax _, _, _, _, hp => nomatch hp
  | .resp .., _, _, _, hp => nomatch hp
  | .left _, _, _, _, hp => nomatch hp
  | .right _, _, _, _, hp => nomatch hp
  | .congApp .., _, _, _, hp => nomatch hp
  | .congAppPrf .., _, _, _, hp => nomatch hp
  | .congQuant .., _, _, _, hp => nomatch hp
  | .congCase .., _, _, _, hp => nomatch hp
  | .inst .., _, _, _, hp => nomatch hp
  | .instPrf .., _, _, _, hp => nomatch hp
  | .coh .., _, _, _, hp => nomatch hp
  | .kind _, _, _, _, hp => nomatch hp
  | .step _, _, _, _, hp => nomatch hp

/-- Nothing is both a type and a proof. -/
theorem HasType.not_all_prf {S : Sig} {Γ : Tele} {t κ : Tm} :
    HasType S Γ .all t κ → ∀ {q : Phase} {κ' : Tm}, HasType S Γ q t κ' → q.IsPrf → False
  | .var _ hl hp, _, _, h', hq => by
    cases h' with
    | var _ hl' hp' =>
      obtain ⟨rfl, -⟩ := Lookup.unique hl hl'
      have := hq.of_phaseIn' hp'
      cases hp <;> simp [Phase.IsPrf] at this
  | .tycon _ _, _, _, h', hq => by cases h' <;> simp_all [Phase.IsPrf]
  | .con hΓ _ _, _, _, h', hq => by
    cases h' with
    | con _ hm' hp' => exact (hΓ.wfSig.entry hm').1 (hq.of_phaseIn' hp')
  | .fn _ hv _, _, _, h', hq => by
    cases h' with
    | fn hm' _ hp' => exact (hv.wfCtx.wfSig.entry hm').1 (hq.of_phaseIn' hp')
  | .app h₁ _, _, _, h', hq => by
    cases h' with
    | app h₁' _ => exact h₁.not_all_prf h₁' hq
  | .quant _ _, _, _, h', hq => by cases h' <;> simp_all [Phase.IsPrf]
  | .cast h₁ _ _, _, _, h', hq => by
    cases h' with
    | cast _ _ hq' => exact hq' hq
    | cast_prf _ h₁' _ _ => exact h₁.not_all_prf h₁' hq
  | .star _, _, _, h', hq => by cases h' <;> simp_all [Phase.IsPrf]
  | .eq _, _, _, h', hq => by cases h' <;> simp_all [Phase.IsPrf]
  | .lam hq' _, _, _, _, _ => absurd hq' (by decide)
  | .case _ hq' .., _, _, h', hq => by cases h' with | case _ hq'' => exact hq'' hq
  | .dcase _ hq' .., _, _, h', hq => by cases h' with | dcase _ hq'' => exact hq'' hq
  | .resp hq' .., _, _, _, _ => absurd hq' (by decide)
  | .left hq' .., _, _, _, _ => absurd hq' (by decide)
  | .right hq' .., _, _, _, _ => absurd hq' (by decide)
  | .dom hq' _, _, _, _, _ => absurd hq' (by decide)
  | .cod hq' _, _, _, _, _ => absurd hq' (by decide)
  | .ax hq' .., _, _, _, _ => absurd hq' (by decide)
  | .app_ty hq' .., _, _, _, _ => absurd hq' (by decide)
  | .app_prf hq' .., _, _, _, _ => absurd hq' (by decide)
  | .quant_ty hq' .., _, _, _, _ => absurd hq' (by decide)
  | .quant_prf hq' .., _, _, _, _ => absurd hq' (by decide)
  | .dcase_cong hq' .., _, _, _, _ => absurd hq' (by decide)
  | .cast_prf hq' .., _, _, _, _ => absurd hq' (by decide)
  | .inst_ty hq' .., _, _, _, _ => absurd hq' (by decide)
  | .inst_prf hq' .., _, _, _, _ => absurd hq' (by decide)
  | .coh hq' .., _, _, _, _ => absurd hq' (by decide)
  | .step hq' .., _, _, _, _ => absurd hq' (by decide)
  | .kind hq' _, _, _, _, _ => absurd hq' (by decide)

/-! ## Environments -/

/-- A valid interpretation of the context `Γ`: erased expressions for its
variables, validating its relevant proof assumptions. -/
structure EnvOK (S : Sig) (Γ : Tele) (θ : Nat → Tm) : Prop where
  erased : ∀ i, Erased (θ i)
  valid : ∀ i φ, Lookup Γ i .prf φ → Val S (φ.erase S) θ

theorem WfCtx.lookup_eprop {S : Sig} {Γ : Tele} (hΓ : WfCtx S Γ) {i : Nat} {φ : Tm}
    (hl : Lookup Γ i .prf φ) : EProp (φ.erase S) :=
  HasType.eprop φ (hΓ.lookup_kind hl) (hΓ.lookup_prop hl trivial)

theorem EnvOK.ren {S : Sig} {Γ : Tele} {θ : Nat → Tm} (hΓ : WfCtx S Γ) (h : EnvOK S Γ θ)
    (ρ : Nat → Nat) : EnvOK S Γ (renSubst ρ θ) :=
  ⟨renSubst_erased h.erased ρ, fun i φ hl => (h.valid i φ hl).ren (hΓ.lookup_eprop hl) ρ⟩

theorem compSubst_succ (x : Tm) (θ : Nat → Tm) :
    compSubst (fun i => .var (i + 1)) (scons x θ) = θ := rfl

theorem Val.shift1 {S : Sig} {φ : Tm} (hφ : EProp φ) (x : Tm) (θ : Nat → Tm) :
    Val S (φ.shift 1) (scons x θ) ↔ Val S φ θ := by
  rw [Tm.shift_eq_subst, Val.subst hφ, compSubst_succ]

theorem EnvOK.cons {S : Sig} {Γ : Tele} {p : Phase} {κ x : Tm} {θ : Nat → Tm}
    (hΓ : WfCtx S (.snoc Γ p κ)) (h : EnvOK S Γ θ) (hx : Erased x)
    (hκ : p = .prf → Val S (κ.erase S) θ) : EnvOK S (.snoc Γ p κ) (scons x θ) := by
  refine ⟨scons_erased hx h.erased, fun i φ hl => ?_⟩
  have hΓ₀ := (WfCtx.snoc_inv hΓ).1.wfCtx
  cases hl with
  | here =>
    rw [Tm.erase_shift]
    exact (Val.shift1 (HasType.eprop κ (WfCtx.snoc_inv hΓ).1 ((WfCtx.snoc_inv hΓ).2 trivial)) _ _).2
      (hκ rfl)
  | there hl' =>
    rw [Tm.erase_shift]
    exact (Val.shift1 (hΓ₀.lookup_eprop hl') _ _).2 (h.valid _ _ hl')

theorem renSubst_id (θ : Nat → Tm) : renSubst id θ = θ := by
  funext i; simp [renSubst, Tm.ren_id]

/-! ## Kinds of rigid spines -/

theorem RigidSpine.erase (S : Sig) {t : Tm} (h : RigidSpine t) : RigidSpine (t.erase S) := by
  induction h with
  | rigid h => exact .rigid h
  | app p s _ ih => exact .app p _ ih

theorem RigidSpine.headArgs {t : Tm} (h : RigidSpine t) :
    ∃ hd l, t.headArgs = (.rigid hd, l) := by
  induction h with
  | rigid h => exact ⟨h, [], rfl⟩
  | app p s _ ih =>
    obtain ⟨hd, l, e⟩ := ih
    exact ⟨hd, l ++ [(p, s)], by simp [Tm.headArgs, e]⟩

theorem ArgsJoin.append_inv {S : Sig} : ∀ {l l' : List (Phase × Tm)} {x y : Phase × Tm},
    ArgsJoin S (l ++ [x]) (l' ++ [y]) → ArgsJoin S l l' ∧ x.1 = y.1 ∧ Join S x.2 y.2
  | [], [], _, _, h => by
    simp only [List.nil_append] at h
    cases h with | cons h₁ _ => exact ⟨.nil, rfl, h₁⟩
  | [], _ :: _, _, _, h => by
    have := h.length; simp only [List.length_append, List.length_cons, List.length_nil] at this
    exact absurd this (by omega)
  | _ :: _, [], _, _, h => by
    have := h.length; simp only [List.length_append, List.length_cons, List.length_nil] at this
    exact absurd this (by omega)
  | (p, a) :: l, (p', b) :: l', x, y, h => by
    simp only [List.cons_append] at h
    cases h with
    | cons h hs =>
      obtain ⟨h₁, h₂, h₃⟩ := ArgsJoin.append_inv hs
      exact ⟨.cons h h₁, h₂, h₃⟩

theorem Join.apps {S : Sig} : ∀ {l l' : List (Phase × Tm)}, ArgsJoin S l l' →
    (∀ a ∈ l, Erased a.2) → (∀ a ∈ l', Erased a.2) →
    ∀ {f f' : Tm}, Join S f f' → Erased f → Erased f' → Join S (Tm.apps f l) (Tm.apps f' l')
  | _, _, .nil, _, _, _, _, h, _, _ => h
  | _, _, .cons (p := p) h₁ h₂, e, e', _, _, h, ef, ef' => by
    simp only [Tm.apps, List.foldl]
    have ea := e _ List.mem_cons_self
    have ea' := e' _ List.mem_cons_self
    exact Join.apps h₂ (fun a ha => e a (List.mem_cons_of_mem _ ha))
      (fun a ha => e' a (List.mem_cons_of_mem _ ha))
      (Join.app p h h₁ ef ef' ea ea') (.app p ef ea) (.app p ef' ea')

theorem Tm.erase_subst1 (S : Sig) (B a : Tm) :
    (B.subst1 a).erase S = (B.erase S).subst (scons (a.erase S) Tm.var) := by
  rw [Tm.subst1, Tm.erase_subst]; congr 1; funext i
  cases i <;> rfl

theorem subst_scons_subst (t x : Tm) (θ : Nat → Tm) :
    (t.subst (scons x Tm.var)).subst θ = t.subst (scons (x.subst θ) θ) := by
  rw [Tm.subst_subst]; congr 1; funext i
  cases i <;> rfl

theorem Tm.headArgs_app_of {f : Tm} {h : Tm} {l : List (Phase × Tm)} (e : f.headArgs = (h, l))
    (p : Phase) (x : Tm) : (Tm.app f p x).headArgs = (h, l ++ [(p, x)]) := by
  simp [Tm.headArgs, e]

theorem Tm.erase_app (S : Sig) (f : Tm) (p : Phase) (a : Tm) :
    (Tm.app f p a).erase S = .app (f.erase S) p (if p.IsPrf then .hole else a.erase S) := rfl

theorem spine_kind_join {S : Sig} (hS : WfSig S) {Γ : Tele} {θ : Nat → Tm}
    (eθ : ∀ i, Erased (θ i)) : ∀ {τ υ κ κ' : Tm}, RigidSpine τ → RigidSpine υ →
    HasType S Γ .all τ κ → HasType S Γ .all υ κ' →
    Join S ((τ.erase S).subst θ) ((υ.erase S).subst θ) →
    Join S ((κ.erase S).subst θ) ((κ'.erase S).subst θ)
  | _, _, _, _, .rigid h, .rigid h', hτ, hυ, hj => by
    simp only [Tm.erase, Tm.subst] at hj
    obtain ⟨rfl, -⟩ := hj.spine_inv (h := h) (h' := h') (l := []) (l' := []) rfl rfl
    rw [HasType.unique hS hτ hυ]; exact Join.refl _
  | _, _, _, _, .rigid h, .app p' b hg, _, _, hj => by
    obtain ⟨hd, l, e⟩ := (((hg.erase S).subst θ).app p' ((if p'.IsPrf then .hole else b.erase S).subst θ)).headArgs
    simp only [Tm.erase, Tm.subst] at hj
    obtain ⟨-, ha⟩ := hj.spine_inv (h := h) (l := []) rfl e
    have := ha.length
    simp only [Tm.headArgs, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    exact absurd this (by omega)
  | _, _, _, _, .app p a hf, .rigid h', _, _, hj => by
    obtain ⟨hd, l, e⟩ := (((hf.erase S).subst θ).app p ((if p.IsPrf then .hole else a.erase S).subst θ)).headArgs
    simp only [Tm.erase, Tm.subst] at hj
    obtain ⟨-, ha⟩ := hj.spine_inv (h' := h') (l' := []) e rfl
    have := ha.length
    simp only [Tm.headArgs, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    exact absurd this (by omega)
  | _, _, _, _, .app (f := f) p a hf, .app (f := g) p' b hg, hτ, hυ, hj => by
    obtain ⟨A, B, hf', ha', rfl⟩ := hτ.app_inv
    obtain ⟨A', B', hg', hb', rfl⟩ := hυ.app_inv
    have ef := (Tm.erased_erase S f).subst eθ
    have eg := (Tm.erased_erase S g).subst eθ
    obtain ⟨hdf, lf, ehf⟩ := (hf.erase S |>.subst θ).headArgs
    obtain ⟨hdg, lg, ehg⟩ := (hg.erase S |>.subst θ).headArgs
    rw [Tm.erase_app, Tm.erase_app] at hj
    simp only [Tm.subst] at hj
    obtain ⟨rfl, hl₀⟩ := Join.spine_inv hj (Tm.headArgs_app_of ehf _ _) (Tm.headArgs_app_of ehg _ _)
    obtain ⟨hl, hpp, hab⟩ := ArgsJoin.append_inv hl₀
    simp only at hpp hab; subst hpp
    -- the function parts are joinable
    have hjf : Join S ((f.erase S).subst θ) ((g.erase S).subst θ) := by
      rw [Tm.headArgs_rigid ehf, Tm.headArgs_rigid ehg]
      exact Join.apps hl (ef.spine ehf) (eg.spine ehg) (Join.refl _) (.rigid _) (.rigid _)
    have ih := spine_kind_join hS eθ hf hg hf' hg' hjf
    simp only [Tm.erase, Tm.subst] at ih
    obtain ⟨-, -, hB⟩ := Join.quant_inv ih
    have eB := Tm.erased_erase S B
    have eB' := Tm.erased_erase S B'
    rw [Tm.erase_subst1, Tm.erase_subst1, subst_scons_subst, subst_scons_subst]
    have hbody := fun (x : Tm) (ex : Erased x) => by
      have := Join.body hB eB eB' eθ eθ id ex
      rwa [renSubst_id] at this
    by_cases hp : p.IsPrf
    · -- proof arguments do not occur
      obtain ⟨-, -, -, hBk⟩ := hf'.sanity.quant_inv
      obtain ⟨-, -, -, hBk'⟩ := hg'.sanity.quant_inv
      have n₀ := (hBk.erase_scope (by decide)).not_prf (.here) hp
      have n₀' := (hBk'.erase_scope (by decide)).not_prf (.here) hp
      have e₁ : (B.erase S).subst (scons ((a.erase S).subst θ) θ) = (B.erase S).subst (scons .hole θ) :=
        Tm.subst_congr _ _ _ fun i hi => by cases i with | zero => exact absurd hi n₀ | succ => rfl
      have e₂ : (B'.erase S).subst (scons ((b.erase S).subst θ) θ) =
          (B'.erase S).subst (scons .hole θ) :=
        Tm.subst_congr _ _ _ fun i hi => by cases i with | zero => exact absurd hi n₀' | succ => rfl
      rw [e₁, e₂]
      exact hbody _ (.rigid _)
    · simp only [hp, if_false] at hab
      have ea := (Tm.erased_erase S a).subst eθ
      have eb := (Tm.erased_erase S b).subst eθ
      have h₁ : Join S ((B.erase S).subst (scons ((a.erase S).subst θ) θ))
          ((B.erase S).subst (scons ((b.erase S).subst θ) θ)) :=
        Join.subst eB (fun i => by cases i with | zero => exact hab | succ i => exact Join.refl _)
          (scons_erased ea eθ) (scons_erased eb eθ)
      exact h₁.trans (hbody _ eb) (eB.subst (scons_erased eb eθ))

/-! ## Telescoped coercions -/

/-- `lefts ω`, with the proof entries replaced by `□`. -/
def Telco.leftsE : Telco → Vec
  | .nil => .nil
  | .snocTy ω τ _ _ => .snoc ω.leftsE τ
  | .snocNon ω _ _ => .snoc ω.leftsE .hole
  | .snocDyn ω => .snoc ω.leftsE (.rigid .star)

/-- `rights ω`, with the proof entries replaced by `□`. -/
def Telco.rightsE : Telco → Vec
  | .nil => .nil
  | .snocTy ω _ υ _ => .snoc ω.rightsE υ
  | .snocNon ω _ _ => .snoc ω.rightsE .hole
  | .snocDyn ω => .snoc ω.rightsE (.rigid .star)

theorem Telco.leftsE_length : ∀ ω : Telco, ω.leftsE.length = ω.length
  | .nil => rfl
  | .snocTy ω .. => by simp [Telco.leftsE, Vec.length, Telco.length, Telco.leftsE_length ω]
  | .snocNon ω .. => by simp [Telco.leftsE, Vec.length, Telco.length, Telco.leftsE_length ω]
  | .snocDyn ω => by simp [Telco.leftsE, Vec.length, Telco.length, Telco.leftsE_length ω]

theorem Telco.rightsE_length : ∀ ω : Telco, ω.rightsE.length = ω.length
  | .nil => rfl
  | .snocTy ω .. => by simp [Telco.rightsE, Vec.length, Telco.length, Telco.rightsE_length ω]
  | .snocNon ω .. => by simp [Telco.rightsE, Vec.length, Telco.length, Telco.rightsE_length ω]
  | .snocDyn ω => by simp [Telco.rightsE, Vec.length, Telco.length, Telco.rightsE_length ω]

/-- On the non-proof variables of the telescope, the sides of a telescoped
coercion agree with their versions with the proofs replaced by `□`. -/
theorem TelcoTy.sides_eq {S : Sig} {Γ : Tele} {q : Phase} : ∀ {ω : Telco} {Δ : Tele},
    TelcoTy S Γ q ω Δ → ∀ {i : Nat} {p : Phase} {κ : Tm}, Lookup (Γ.append Δ) i p κ → ¬ p.IsPrf →
    ω.lefts.toSubst i = ω.leftsE.toSubst i ∧ ω.rights.toSubst i = ω.rightsE.toSubst i
  | _, _, .nil _, i, _, _, _, _ => ⟨rfl, rfl⟩
  | _, _, .ty hω _ _ _ _, 0, _, _, _, _ => ⟨rfl, rfl⟩
  | _, _, .ty hω _ _ _ _, i + 1, _, _, hl, hp => by
    simp only [Tele.append_snoc] at hl
    cases hl with | there hl' => exact hω.sides_eq hl' hp
  | _, _, .prf hω hp₀ _ _, 0, _, _, hl, hp => by
    simp only [Tele.append_snoc] at hl
    cases hl with | here => exact absurd hp₀ hp
  | _, _, .prf hω _ _ _, i + 1, _, _, hl, hp => by
    simp only [Tele.append_snoc] at hl
    cases hl with | there hl' => exact hω.sides_eq hl' hp
  | _, _, .dyn hω, 0, _, _, _, _ => ⟨rfl, rfl⟩
  | _, _, .dyn hω, i + 1, _, _, hl, hp => by
    simp only [Tele.append_snoc] at hl
    cases hl with | there hl' => exact hω.sides_eq hl' hp

theorem Telco.erased_leftsE {S : Sig} {Γ : Tele} {q : Phase} {θ : Nat → Tm}
    (eθ : ∀ i, Erased (θ i)) : ∀ {ω : Telco} {Δ : Tele}, TelcoTy S Γ q ω Δ →
    ∀ i, Erased (((ω.leftsE.toSubst i).erase S).subst θ) ∧
      Erased (((ω.rightsE.toSubst i).erase S).subst θ)
  | _, _, .nil _, _ => ⟨(Tm.erased_erase S _).subst eθ, (Tm.erased_erase S _).subst eθ⟩
  | _, _, .ty _ _ _ _ _, 0 => ⟨(Tm.erased_erase S _).subst eθ, (Tm.erased_erase S _).subst eθ⟩
  | _, _, .ty hω _ _ _ _, i + 1 => Telco.erased_leftsE eθ hω i
  | _, _, .prf _ _ _ _, 0 => ⟨.rigid _, .rigid _⟩
  | _, _, .prf hω _ _ _, i + 1 => Telco.erased_leftsE eθ hω i
  | _, _, .dyn _, 0 => ⟨.rigid _, .rigid _⟩
  | _, _, .dyn hω, i + 1 => Telco.erased_leftsE eθ hω i

/-- Interpreting a substitution by a telescoped coercion. -/
theorem resp_join {S : Sig} {Γ Δ : Tele} {q : Phase} {ω : Telco} {t T : Tm} {θ : Nat → Tm}
    (eθ : ∀ i, Erased (θ i)) (hω : TelcoTy S Γ q ω Δ) (ht : HasType S (Γ.append Δ) .all t T)
    (hj : ∀ i, Join S (((ω.leftsE.toSubst i).erase S).subst θ)
      (((ω.rightsE.toSubst i).erase S).subst θ)) :
    Join S (((t.subst ω.lefts.toSubst).erase S).subst θ) (((t.subst ω.rights.toSubst).erase S).subst θ) := by
  have hsc := ht.erase_scope (by decide)
  have eL : ((t.subst ω.lefts.toSubst).erase S).subst θ =
      (t.erase S).subst (compSubst (Tm.eraseSubst S ω.leftsE.toSubst) θ) := by
    rw [Tm.erase_subst, Tm.subst_subst]
    apply Tm.subst_congr
    intro i hi
    obtain ⟨p, κ, hl, hp⟩ := hsc i hi
    simp only [Function.comp, compSubst, Tm.eraseSubst, (hω.sides_eq hl hp).1]
  have eR : ((t.subst ω.rights.toSubst).erase S).subst θ =
      (t.erase S).subst (compSubst (Tm.eraseSubst S ω.rightsE.toSubst) θ) := by
    rw [Tm.erase_subst, Tm.subst_subst]
    apply Tm.subst_congr
    intro i hi
    obtain ⟨p, κ, hl, hp⟩ := hsc i hi
    simp only [Function.comp, compSubst, Tm.eraseSubst, (hω.sides_eq hl hp).2]
  rw [eL, eR]
  exact Join.subst (Tm.erased_erase S t) hj (fun i => (Telco.erased_leftsE eθ hω i).1)
    (fun i => (Telco.erased_leftsE eθ hω i).2)

/-! ## Helpers for the soundness proof -/

theorem upSub_eq_scons (θ : Nat → Tm) : upSub θ = scons (.var 0) (renSubst Nat.succ θ) := by
  funext i; cases i with
  | zero => rfl
  | succ i => simp [upSub, scons, renSubst, Tm.shift]

theorem compSubst_scons_var (x : Tm) (θ : Nat → Tm) :
    compSubst (scons x Tm.var) θ = scons (x.subst θ) θ := by
  funext i; cases i <;> rfl

theorem Join.inst {S : Sig} {a b x y : Tm} {θ : Nat → Tm}
    (h : Join S (a.subst (upSub θ)) (b.subst (upSub θ))) (hxy : Join S x y)
    (ea : Erased a) (eb : Erased b) (eθ : ∀ i, Erased (θ i)) (ex : Erased x) (ey : Erased y) :
    Join S (a.subst (scons x θ)) (b.subst (scons y θ)) := by
  have h₁ := Join.body h ea eb eθ eθ id ex
  rw [renSubst_id] at h₁
  have h₂ : Join S (b.subst (scons x θ)) (b.subst (scons y θ)) :=
    Join.subst eb (fun i => by cases i with | zero => exact hxy | succ i => exact Join.refl _)
      (scons_erased ex eθ) (scons_erased ey eθ)
  exact h₁.trans h₂ (eb.subst (scons_erased ex eθ))

theorem Join.inst_irrel {S : Sig} {a b x y : Tm} {θ : Nat → Tm}
    (h : Join S (a.subst (upSub θ)) (b.subst (upSub θ))) (ha : ¬ a.Occ 0) (hb : ¬ b.Occ 0)
    (ea : Erased a) (eb : Erased b) (eθ : ∀ i, Erased (θ i)) :
    Join S (a.subst (scons x θ)) (b.subst (scons y θ)) := by
  have e₁ : a.subst (scons x θ) = a.subst (scons .hole θ) :=
    Tm.subst_congr _ _ _ fun i hi => by cases i with | zero => exact absurd hi ha | succ => rfl
  have e₂ : b.subst (scons y θ) = b.subst (scons .hole θ) :=
    Tm.subst_congr _ _ _ fun i hi => by cases i with | zero => exact absurd hi hb | succ => rfl
  rw [e₁, e₂]
  have := Join.body h ea eb eθ eθ id (.rigid .star)
  rwa [renSubst_id] at this

theorem Join.spine_fun {S : Sig} {τ υ ea eb : Tm} {p p' : Phase} {θ : Nat → Tm}
    (rτ : RigidSpine τ) (rυ : RigidSpine υ) (eτ : Erased τ) (eυ : Erased υ)
    (hj : Join S ((Tm.app τ p ea).subst θ) ((Tm.app υ p' eb).subst θ)) (eθ : ∀ i, Erased (θ i)) :
    Join S (τ.subst θ) (υ.subst θ) ∧ p = p' ∧ Join S (ea.subst θ) (eb.subst θ) := by
  obtain ⟨hdf, lf, ehf⟩ := (rτ.subst θ).headArgs
  obtain ⟨hdg, lg, ehg⟩ := (rυ.subst θ).headArgs
  simp only [Tm.subst] at hj
  obtain ⟨rfl, hl₀⟩ := Join.spine_inv hj (Tm.headArgs_app_of ehf _ _) (Tm.headArgs_app_of ehg _ _)
  obtain ⟨hl, hpp, hab⟩ := ArgsJoin.append_inv hl₀
  refine ⟨?_, hpp, hab⟩
  rw [Tm.headArgs_rigid ehf, Tm.headArgs_rigid ehg]
  exact Join.apps hl ((eτ.subst eθ).spine ehf) ((eυ.subst eθ).spine ehg) (Join.refl _) (.rigid _)
    (.rigid _)

theorem subst_quantRen₁ (t x₁ x₂ : Tm) (θ : Nat → Tm) :
    (t.ren quantRen₁).subst (scons .hole (scons x₂ (scons x₁ θ))) = t.subst (scons x₁ θ) := by
  rw [Tm.subst_ren]; congr 1; funext i; cases i <;> rfl

theorem subst_quantRen₂ (t x₁ x₂ : Tm) (θ : Nat → Tm) :
    (t.ren quantRen₂).subst (scons .hole (scons x₂ (scons x₁ θ))) = t.subst (scons x₂ θ) := by
  rw [Tm.subst_ren]; congr 1; funext i; cases i <;> rfl

theorem subst_quantPrfRen₁ (t x₁ x₂ : Tm) (θ : Nat → Tm) :
    (t.ren quantPrfRen₁).subst (scons x₂ (scons x₁ θ)) = t.subst (scons x₁ θ) := by
  rw [Tm.subst_ren]; congr 1; funext i; cases i <;> rfl

theorem subst_quantPrfRen₂ (t x₁ x₂ : Tm) (θ : Nat → Tm) :
    (t.ren quantPrfRen₂).subst (scons x₂ (scons x₁ θ)) = t.subst (scons x₂ θ) := by
  rw [Tm.subst_ren]; congr 1; funext i; cases i <;> rfl

theorem shift2_scons (t x₁ x₂ : Tm) (θ : Nat → Tm) :
    (t.shift 2).subst (scons x₂ (scons x₁ θ)) = t.subst θ := by
  rw [Tm.shift_subst]; rfl

theorem shift1_scons (t x : Tm) (θ : Nat → Tm) : (t.shift 1).subst (scons x θ) = t.subst θ := by
  rw [Tm.shift_subst]; rfl

/-- The scope of a body under a proof binder. -/
theorem not_occ_prf0 {S : Sig} {Γ : Tele} {p : Phase} {A B T : Tm} (hp : p.IsPrf)
    (h : HasType S (.snoc Γ p A) .all B T) : ¬ (B.erase S).Occ 0 :=
  (h.erase_scope (by decide)).not_prf .here hp

/-- Axioms are valid in the model. -/
def AxOK (S : Sig) : Prop :=
  ∀ C φ, .ax C φ ∈ S → ∀ θ : Nat → Tm, (∀ i, Erased (θ i)) → Val S (φ.erase S) θ

theorem ArgsJoin.refl {S : Sig} : ∀ l : List (Phase × Tm), ArgsJoin S l l
  | [] => .nil
  | _ :: l => .cons (Join.refl _) (ArgsJoin.refl l)

theorem ArgsJoin.append {S : Sig} : ∀ {l₁ l₁' l₂ l₂' : List (Phase × Tm)}, ArgsJoin S l₁ l₁' →
    ArgsJoin S l₂ l₂' → ArgsJoin S (l₁ ++ l₂) (l₁' ++ l₂')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h₁ h₂, h => .cons h₁ (h₂.append h)

theorem erased_eraseArgs (S : Sig) {θ : Nat → Tm} (eθ : ∀ i, Erased (θ i))
    (l : List (Phase × Tm)) :
    ∀ a ∈ (l.map (Tm.eraseArg S)).map (fun a => (a.1, a.2.subst θ)), Erased a.2 := by
  intro a ha
  simp only [List.map_map, List.mem_map, Function.comp, Tm.eraseArg] at ha
  obtain ⟨b, -, rfl⟩ := ha
  simp only
  split
  · exact .rigid _
  · exact (Tm.erased_erase S _).subst eθ

/-! ## Merged telescopes -/

/-- The interpretation of the variables of a merged telescope `Δ ⋈ Δ'` that
identifies corresponding variables (with the proof variables interpreted by
`□`), under the interpretation `θ` of the ambient context. -/
def mergeInst (θ : Nat → Tm) : Tele → Nat → Tm
  | .nil => θ
  | .snoc Δ p _ =>
    match p with
    | .all | .pi => scons .hole (scons (.var 0) (scons (.var 0) (renSubst Nat.succ (mergeInst θ Δ))))
    | .prf | .irr => scons .hole (scons .hole (renSubst Nat.succ (mergeInst θ Δ)))
    | .dyn => scons (.var 0) (scons (.var 0) (renSubst Nat.succ (mergeInst θ Δ)))

theorem upSubN_succ_apply (n i : Nat) (θ : Nat → Tm) :
    upSubN (n + 1) θ (i + 1) = (upSubN n θ i).ren Nat.succ := rfl

theorem mergeInst_erased {θ : Nat → Tm} (eθ : ∀ i, Erased (θ i)) :
    ∀ Δ : Tele, ∀ i, Erased (mergeInst θ Δ i)
  | .nil, i => eθ i
  | .snoc Δ p _, i => by
    have h := renSubst_erased (mergeInst_erased eθ Δ) Nat.succ
    cases p <;> simp only [mergeInst] <;>
      first
      | exact scons_erased (.rigid _) (scons_erased (.var 0) (scons_erased (.var 0) h)) i
      | exact scons_erased (.rigid _) (scons_erased (.rigid _) h) i
      | exact scons_erased (.var 0) (scons_erased (.var 0) h) i

/-- On the non-proof variables, the interpretation of a merged telescope agrees,
along either renaming, with the identity on the telescope. -/
theorem mergeInst_agree {θ : Nat → Tm} {Γ : Tele} : ∀ {Δ Δ' M : Tele} {ρ ρ' : Nat → Nat},
    Δ.merge .irr Δ' = some (M, ρ, ρ') →
    (∀ {i p κ}, Lookup (Γ.append Δ) i p κ → ¬ p.IsPrf → mergeInst θ Δ (ρ i) = upSubN Δ.length θ i) ∧
    (∀ {i p κ}, Lookup (Γ.append Δ') i p κ → ¬ p.IsPrf → mergeInst θ Δ (ρ' i) = upSubN Δ.length θ i)
  | .nil, .nil, M, ρ, ρ', h => by
    simp only [Tele.merge, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | .nil, .snoc _ _ _, _, _, _, h => by simp [Tele.merge] at h
  | .snoc _ _ _, .nil, _, _, _, h => by simp [Tele.merge] at h
  | .snoc Δ p κ, .snoc Δ' p' κ', M, ρ, ρ', h => by
    simp only [Tele.merge] at h
    split at h
    · rename_i hp
      subst hp
      cases hm : Δ.merge .irr Δ' with
      | none => simp [hm] at h
      | some r =>
        obtain ⟨M₀, ρ₀, ρ₀'⟩ := r
        obtain ⟨ih₁, ih₂⟩ := mergeInst_agree (θ := θ) (Γ := Γ) hm
        simp only [hm, Option.map_some, Option.some.injEq] at h
        cases p with
        | all | pi =>
          all_goals
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨fun {i p₁ κ₁} hl hp => ?_, fun {i p₁ κ₁} hl hp => ?_⟩
            all_goals
              simp only [Tele.append_snoc] at hl
              cases hl with
              | here => rfl
              | there hl' =>
                rename_i j _
                simp only [mergeInst, scons, renSubst, Tele.length]
                first | rw [ih₁ hl' hp] | rw [ih₂ hl' hp]
                rfl
        | prf | irr =>
          all_goals
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨fun {i p₁ κ₁} hl hp => ?_, fun {i p₁ κ₁} hl hp => ?_⟩
            all_goals
              simp only [Tele.append_snoc] at hl
              cases hl with
              | here => exact absurd trivial hp
              | there hl' =>
                rename_i j _
                simp only [mergeInst, scons, renSubst, Tele.length]
                first | rw [ih₁ hl' hp] | rw [ih₂ hl' hp]
                rfl
        | dyn =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨fun {i p₁ κ₁} hl hp => ?_, fun {i p₁ κ₁} hl hp => ?_⟩
          all_goals
            simp only [Tele.append_snoc] at hl
            cases hl with
            | here => rfl
            | there hl' =>
              rename_i j _
              simp only [mergeInst, scons, renSubst, Tele.length]
              first | rw [ih₁ hl' hp] | rw [ih₂ hl' hp]
              rfl
    · simp at h

/-- The kinds of corresponding non-proof bindings of two telescopes are joinable. -/
def KindsJoin (S : Sig) (θ : Nat → Tm) : Tele → Tele → Prop
  | .nil, .nil => True
  | .snoc Δ p κ, .snoc Δ' _ κ' => KindsJoin S θ Δ Δ' ∧
      (¬ p.IsPrf → Join S ((κ.erase S).subst (upSubN Δ.length θ))
        ((κ'.erase S).subst (upSubN Δ'.length θ)))
  | _, _ => False

theorem scope_subst_eq {S : Sig} {Γ : Tele} {t T : Tm} {σ σ' : Nat → Tm}
    (h : HasType S Γ .all t T)
    (he : ∀ {i p κ}, Lookup Γ i p κ → ¬ p.IsPrf → σ i = σ' i) :
    (t.erase S).subst σ = (t.erase S).subst σ' :=
  Tm.subst_congr _ _ _ fun i hi => by
    obtain ⟨p, κ, hl, hp⟩ := h.erase_scope (by decide) i hi
    exact he hl hp

/-- Instantiating the variables of a proposition discharged over a merged
telescope. -/
theorem merge_val {S : Sig} {Γ : Tele} {θ : Nat → Tm} :
    ∀ {Δ Δ' M : Tele} {ρ ρ' : Nat → Nat}, Δ.merge .irr Δ' = some (M, ρ, ρ') →
    WfCtx S (Γ.append Δ) → WfCtx S (Γ.append Δ') → KindsJoin S θ Δ Δ' →
    ∀ φ, Val S ((M.discharge φ).erase S) θ → Val S (φ.erase S) (mergeInst θ Δ)
  | .nil, .nil, M, ρ, ρ', h, _, _, _, φ, hv => by
    simp only [Tele.merge, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hv
  | .nil, .snoc _ _ _, _, _, _, h, _, _, _, _, _ => by simp [Tele.merge] at h
  | .snoc _ _ _, .nil, _, _, _, h, _, _, _, _, _ => by simp [Tele.merge] at h
  | .snoc Δ p κ, .snoc Δ' p' κ', M, ρ, ρ', h, hw, hw', hk, φ, hv => by
    simp only [Tele.merge] at h
    split at h
    · rename_i hpp
      subst hpp
      cases hm : Δ.merge .irr Δ' with
      | none => simp [hm] at h
      | some r =>
        obtain ⟨M₀, ρ₀, ρ₀'⟩ := r
        obtain ⟨hl, -, -, -⟩ := Tele.merge_spec .irr Δ Δ' hm
        simp only [Tele.append_snoc] at hw hw'
        have hw₀ := (WfCtx.snoc_inv hw).1.wfCtx
        have hw₀' := (WfCtx.snoc_inv hw').1.wfCtx
        obtain ⟨hk₀, hkκ⟩ := hk
        simp only [hm, Option.map_some, Option.some.injEq] at h
        cases p with
        | all | pi =>
          all_goals
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have ih := merge_val hm hw₀ hw₀' hk₀ _ hv
            simp only [Tm.erase, Val, Tm.erase_eqTy, Tm.erase_shift, Tm.erase_ren] at ih
            have h₁ := ih Nat.succ (.var 0) (.var 0) id (.var 0) (.var 0) id
            rw [renSubst_id, renSubst_id] at h₁
            simp only [mergeInst]
            refine h₁ ((Val.eqTy S _ _ _ _ _).2 ⟨?_, Join.refl _⟩)
            rw [shift2_scons, shift2_scons, Tm.subst_ren, Tm.subst_ren]
            have e₁ : (κ.erase S).subst (renSubst Nat.succ (mergeInst θ Δ) ∘ ρ₀) =
                ((κ.erase S).subst (upSubN Δ.length θ)).ren Nat.succ := by
              rw [Tm.subst_ren_comm]
              exact scope_subst_eq (WfCtx.snoc_inv hw).1 fun hl' hp => by
                simp only [Function.comp, renSubst, (mergeInst_agree hm).1 hl' hp]
            have e₂ : (κ'.erase S).subst (renSubst Nat.succ (mergeInst θ Δ) ∘ ρ₀') =
                ((κ'.erase S).subst (upSubN Δ'.length θ)).ren Nat.succ := by
              rw [Tm.subst_ren_comm, ← hl]
              exact scope_subst_eq (WfCtx.snoc_inv hw').1 fun hl' hp => by
                simp only [Function.comp, renSubst, (mergeInst_agree hm).2 hl' hp]
            rw [e₁, e₂]
            exact (hkκ (by decide)).ren _
        | prf | irr =>
          all_goals
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have ih := merge_val hm hw₀ hw₀' hk₀ _ hv
            simp only [Tm.erase, Val] at ih
            have h₁ := ih Nat.succ id
            rw [renSubst_id] at h₁
            simp only [mergeInst]
            exact h₁
        | dyn =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have ih := merge_val hm hw₀ hw₀' hk₀ _ hv
          simp only [Tm.erase, Val] at ih
          have h₁ := ih Nat.succ (.var 0) (.var 0) id (.var 0) (.var 0)
          rw [renSubst_id] at h₁
          simp only [mergeInst]
          exact h₁
    · simp at h

/-! ### Typing under a merged telescope -/

theorem Lookup.there3 {Γ : Tele} {i : Nat} {p p₁ p₂ p₃ : Phase} {κ A B C : Tm}
    (h : Lookup Γ i p κ) :
    Lookup (.snoc (.snoc (.snoc Γ p₁ A) p₂ B) p₃ C) (i + 3) p (κ.shift 3) := by
  have := Lookup.there (p' := p₃) (κ' := C) (Lookup.there (p' := p₂) (κ' := B)
    (Lookup.there (p' := p₁) (κ' := A) h))
  simpa [Tm.shift_shift] using this

theorem Lookup.there2 {Γ : Tele} {i : Nat} {p p₁ p₂ : Phase} {κ A B : Tm} (h : Lookup Γ i p κ) :
    Lookup (.snoc (.snoc Γ p₁ A) p₂ B) (i + 2) p (κ.shift 2) := by
  have := Lookup.there (p' := p₂) (κ' := B) (Lookup.there (p' := p₁) (κ' := A) h)
  simpa [Tm.shift_shift] using this

theorem Lookup.merge3₁ {X : Tele} {p : Phase} {A B C : Tm} :
    Lookup (.snoc (.snoc (.snoc X p A) p B) .prf C) 2 p (A.shift 3) := by
  have := Lookup.there (p' := .prf) (κ' := C)
    (Lookup.there (p' := p) (κ' := B) (Lookup.here (Γ := X) (p := p) (κ := A)))
  simpa [Tm.shift_shift] using this

theorem Lookup.merge3₂ {X : Tele} {p : Phase} {A B C : Tm} :
    Lookup (.snoc (.snoc (.snoc X p A) p B) .prf C) 1 p (B.shift 2) := by
  have := Lookup.there (p' := .prf) (κ' := C) (Lookup.here (Γ := .snoc X p A) (p := p) (κ := B))
  simpa [Tm.shift_shift] using this

theorem Lookup.merge2₁ {X : Tele} {p : Phase} {A B : Tm} :
    Lookup (.snoc (.snoc X p A) p B) 1 p (A.shift 2) := by
  have := Lookup.there (p' := p) (κ' := B) (Lookup.here (Γ := X) (p := p) (κ := A))
  simpa [Tm.shift_shift] using this

theorem Lookup.merge2₂ {X : Tele} {p : Phase} {A B : Tm} :
    Lookup (.snoc (.snoc X p A) p B) 0 p (B.shift 1) := Lookup.here

theorem Tm.shift_ren_comp (κ : Tm) (ρ ρ₀ : Nat → Nat) (k : Nat) (h : ∀ i, ρ (i + 1) = ρ₀ i + k) :
    (κ.shift 1).ren ρ = (κ.ren ρ₀).shift k := by
  simp only [Tm.shift, Tm.ren_ren]; congr 1; funext i; simp [Function.comp, h]

/-- Variables of the two sides of a merge, in the merged telescope. -/
theorem Tele.merge_lookup {Γ : Tele} : ∀ {Δ Δ' M : Tele} {ρ ρ' : Nat → Nat},
    Δ.merge .irr Δ' = some (M, ρ, ρ') →
    (∀ {i p κ}, Lookup (Γ.append Δ) i p κ →
      ∃ p', Lookup (Γ.append M) (ρ i) p' (κ.ren ρ) ∧ (p' = p ∨ (p.IsPrf ∧ p' = .irr))) ∧
    (∀ {i p κ}, Lookup (Γ.append Δ') i p κ →
      ∃ p', Lookup (Γ.append M) (ρ' i) p' (κ.ren ρ') ∧ (p' = p ∨ (p.IsPrf ∧ p' = .irr)))
  | .nil, .nil, M, ρ, ρ', h => by
    simp only [Tele.merge, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun hl => ⟨_, by simpa [Tm.ren_id] using hl, .inl rfl⟩,
      fun hl => ⟨_, by simpa [Tm.ren_id] using hl, .inl rfl⟩⟩
  | .nil, .snoc _ _ _, _, _, _, h => by simp [Tele.merge] at h
  | .snoc _ _ _, .nil, _, _, _, h => by simp [Tele.merge] at h
  | .snoc Δ p κ, .snoc Δ' p' κ', M, ρ, ρ', h => by
    simp only [Tele.merge] at h
    split at h
    · rename_i hpp
      subst hpp
      cases hm : Δ.merge .irr Δ' with
      | none => simp [hm] at h
      | some r =>
        obtain ⟨M₀, ρ₀, ρ₀'⟩ := r
        obtain ⟨ih₁, ih₂⟩ := Tele.merge_lookup (Γ := Γ) hm
        simp only [hm, Option.map_some, Option.some.injEq] at h
        cases p with
        | all | pi =>
          all_goals
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨fun {i p₁ κ₁} hl => ?_, fun {i p₁ κ₁} hl => ?_⟩
            · simp only [Tele.append_snoc] at hl ⊢
              cases hl with
              | here =>
                rw [Tm.shift_ren_comp _ _ ρ₀ 3 fun _ => rfl]
                exact ⟨_, Lookup.merge3₁, .inl rfl⟩
              | there hl' =>
                obtain ⟨p₂, hl₂, hp₂⟩ := ih₁ hl'
                rw [Tm.shift_ren_comp _ _ ρ₀ 3 fun _ => rfl]
                exact ⟨p₂, hl₂.there3, hp₂⟩
            · simp only [Tele.append_snoc] at hl ⊢
              cases hl with
              | here =>
                rw [Tm.shift_ren_comp _ _ ρ₀' 3 fun _ => rfl]
                have e : (κ'.ren ρ₀').shift 3 = ((κ'.ren ρ₀').shift 1).shift 2 := by
                  rw [Tm.shift_shift]
                rw [e]
                exact ⟨_, Lookup.merge3₂, .inl rfl⟩
              | there hl' =>
                obtain ⟨p₂, hl₂, hp₂⟩ := ih₂ hl'
                rw [Tm.shift_ren_comp _ _ ρ₀' 3 fun _ => rfl]
                exact ⟨p₂, hl₂.there3, hp₂⟩
        | prf | irr | dyn =>
          all_goals
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨fun {i p₁ κ₁} hl => ?_, fun {i p₁ κ₁} hl => ?_⟩
            · simp only [Tele.append_snoc] at hl ⊢
              cases hl with
              | here =>
                rw [Tm.shift_ren_comp _ _ ρ₀ 2 fun _ => rfl]
                first
                | exact ⟨_, Lookup.merge2₁, .inr ⟨trivial, rfl⟩⟩
                | exact ⟨_, Lookup.merge2₁, .inl rfl⟩
              | there hl' =>
                obtain ⟨p₂, hl₂, hp₂⟩ := ih₁ hl'
                rw [Tm.shift_ren_comp _ _ ρ₀ 2 fun _ => rfl]
                exact ⟨p₂, hl₂.there2, hp₂⟩
            · simp only [Tele.append_snoc] at hl ⊢
              cases hl with
              | here =>
                rw [Tm.shift_ren_comp _ _ ρ₀' 2 fun _ => rfl]
                have e : (κ'.ren ρ₀').shift 2 = ((κ'.ren ρ₀').shift 1).shift 1 := by
                  rw [Tm.shift_shift]
                rw [e]
                first
                | exact ⟨_, Lookup.merge2₂, .inr ⟨trivial, rfl⟩⟩
                | exact ⟨_, Lookup.merge2₂, .inl rfl⟩
              | there hl' =>
                obtain ⟨p₂, hl₂, hp₂⟩ := ih₂ hl'
                rw [Tm.shift_ren_comp _ _ ρ₀' 2 fun _ => rfl]
                exact ⟨p₂, hl₂.there2, hp₂⟩
    · simp at h

theorem Phase.irr_of_reach_all : ∀ p q : Phase, PhaseIn p q → Phase.Reach .all q → p.IsPrf →
    PhaseIn .irr q := by decide

/-- Typing a branch body in the merged telescope. -/
theorem HasType.ren_merge {S : Sig} {Γ Δ Δ' M : Tele} {ρ ρ' : Nat → Nat}
    (hm : Δ.merge .irr Δ' = some (M, ρ, ρ')) (hM : WfCtx S (Γ.append M)) {b T : Tm}
    (hb : HasType S (Γ.append Δ) .all b T) : HasType S (Γ.append M) .all (b.ren ρ) (T.ren ρ) := by
  have hσ : SubstOK S .all (Γ.append M) (Tm.var ∘ ρ) (Γ.append Δ) := by
    intro i p κ hl Θ hw q hr hp
    obtain ⟨p', hl', hp'⟩ := (Tele.merge_lookup hm).1 hl
    have hl'' := hl'.weaken Θ
    have e : ((Tm.var ∘ ρ) i).shift Θ.length = .var (ρ i + Θ.length) := rfl
    rw [e, ← Tm.ren_eq_subst]
    refine .var hw hl'' ?_
    rcases hp' with rfl | ⟨hpp, rfl⟩
    · exact hp
    · exact Phase.irr_of_reach_all p q hp hr hpp
  have := HasType.substGen hσ hM hb .nil rfl (Phase.Reach.refl _)
  simpa [Tele.subst, upSubN, ← Tm.ren_eq_subst] using this

/-- Typing the other branch body in the merged telescope. -/
theorem HasType.ren_merge' {S : Sig} {Γ Δ Δ' M : Tele} {ρ ρ' : Nat → Nat}
    (hm : Δ.merge .irr Δ' = some (M, ρ, ρ')) (hM : WfCtx S (Γ.append M)) {b T : Tm}
    (hb : HasType S (Γ.append Δ') .all b T) : HasType S (Γ.append M) .all (b.ren ρ') (T.ren ρ') := by
  have hσ : SubstOK S .all (Γ.append M) (Tm.var ∘ ρ') (Γ.append Δ') := by
    intro i p κ hl Θ hw q hr hp
    obtain ⟨p', hl', hp'⟩ := (Tele.merge_lookup hm).2 hl
    have hl'' := hl'.weaken Θ
    have e : ((Tm.var ∘ ρ') i).shift Θ.length = .var (ρ' i + Θ.length) := rfl
    rw [e, ← Tm.ren_eq_subst]
    refine .var hw hl'' ?_
    rcases hp' with rfl | ⟨hpp, rfl⟩
    · exact hp
    · exact Phase.irr_of_reach_all p q hp hr hpp
  have := HasType.substGen hσ hM hb .nil rfl (Phase.Reach.refl _)
  simpa [Tele.subst, upSubN, ← Tm.ren_eq_subst] using this

theorem Tm.shift_ren_renOK {n m : Nat} {ρ : Nat → Nat} (h : RenOK n m ρ) (t : Tm) :
    (t.shift n).ren ρ = t.shift m := by
  simp only [Tm.shift, Tm.ren_ren]; congr 1; funext i; simp [Function.comp, h.1 i]

/-! ### Kinds of branch telescopes -/

theorem KindsJoin.subst {S : Sig} {θ : Nat → Tm} (eθ : ∀ i, Erased (θ i)) {v v' : Vec}
    (ev : ErasedVec (Vec.erase S [] v)) (hj : ∀ j, Join S (((v.toSubst j).erase S).subst θ)
      (((v'.toSubst j).erase S).subst θ))
    (hev : ∀ j, Erased (((v.toSubst j).erase S).subst θ))
    (hev' : ∀ j, Erased (((v'.toSubst j).erase S).subst θ)) :
    ∀ F : Tele, KindsJoin S θ (F.subst v.toSubst) (F.subst v'.toSubst)
  | .nil => trivial
  | .snoc F p κ => by
    refine ⟨KindsJoin.subst eθ ev hj hev hev' F, fun _ => ?_⟩
    simp only [Tele.length_subst]
    rw [Tm.erase_subst, Tm.erase_subst, Tm.subst_subst, Tm.subst_subst]
    refine Join.subst (Tm.erased_erase S κ) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    all_goals
      simp only [Function.comp]
      by_cases hi : i < F.length
      · simp only [Tm.eraseSubst, upSubN_lt _ hi, Tm.erase, Tm.subst]
        first | exact Join.refl _ | exact .var _
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + F.length := ⟨i - F.length, by omega⟩
        simp only [Tm.eraseSubst, upSubN_add, Tm.erase_shift, Tm.shift_subst_upSubN]
        first
        | exact (hj j).ren _
        | exact (hev j).ren _
        | exact (hev' j).ren _

theorem KindsJoin.rel_pi {S : Sig} {θ : Nat → Tm} : ∀ {Δ Δ' : Tele}, KindsJoin S θ Δ Δ' →
    KindsJoin S θ (Δ.rel .pi) (Δ'.rel .pi)
  | .nil, .nil, _ => trivial
  | .snoc Δ p κ, .snoc Δ' _ κ', ⟨h₁, h₂⟩ => by
    refine ⟨KindsJoin.rel_pi h₁, fun hp => ?_⟩
    simp only [Tele.length_rel]
    exact h₂ (fun h => hp (by cases p <;> simp_all [Phase.IsPrf, Phase.rel]))
  | .nil, .snoc _ _ _, h => h.elim
  | .snoc _ _ _, .nil, h => h.elim

/-! ### Branches -/

/-- Corresponding branches, with joinable bodies. -/
inductive AltsJ (S : Sig) (θ : Nat → Tm) : Alts → Alts → Prop
  | nil : AltsJ S θ .nil .nil
  | cons {K : Name} {Δ Δ' : Tele} {b b' : Tm} {as as' : Alts} :
      Δ.shape = Δ'.shape →
      Join S ((b.erase S).subst (upSubN Δ.length θ)) ((b'.erase S).subst (upSubN Δ.length θ)) →
      AltsJ S θ as as' → AltsJ S θ (.cons (.mk K Δ b) as) (.cons (.mk K Δ' b') as')

theorem AltsJ.prs {S : Sig} {θ : Nat → Tm} (eθ : ∀ i, Erased (θ i)) : ∀ {as as' : Alts},
    AltsJ S θ as as' →
    ∃ w, PRsA S ((Alts.erase S as).subst θ) w ∧ PRsA S ((Alts.erase S as').subst θ) w
  | _, _, .nil => ⟨.nil, .refl _, .refl _⟩
  | _, _, .cons (K := K) (Δ := Δ) (Δ' := Δ') (b := b) (b' := b') hsh hb h => by
    obtain ⟨w, h₁, h₂⟩ := AltsJ.prs eθ h
    obtain ⟨u, h₃, h₄⟩ := hb
    have hl : Δ'.length = Δ.length := by rw [← Tele.length_shape Δ', ← hsh, Tele.length_shape]
    simp only [Alts.erase, Alts.subst, Alt.subst, Tele.shape_subst', Tele.length_shape]
    rw [hsh, hl]
    exact ⟨.cons (.mk K Δ'.shape u) w,
      PRsA.cons h₃ h₁ ((Tm.erased_erase S b).subst (Erased.upN eθ _))
        ((Alts.erased_erase S _).subst eθ),
      PRsA.cons h₄ h₂ ((Tm.erased_erase S b').subst (Erased.upN eθ _))
        ((Alts.erased_erase S _).subst eθ)⟩

/-- Equations between corresponding branches, interpreted. -/
inductive CongAltsOK (S : Sig) (Γ : Tele) (θ : Nat → Tm) : List Tm → List Alt → List Alt → Prop
  | nil : CongAltsOK S Γ θ [] [] []
  | cons {K : Name} {Δ Δ' M : Tele} {ρ ρ' : Nat → Nat} {η b b' κ κ' : Tm} {ηs : List Tm}
      {as as' : List Alt} :
      Δ.merge .irr Δ' = some (M, ρ, ρ') →
      HasType S (Γ.append M) .all (b.ren ρ) κ → HasType S (Γ.append M) .all (b'.ren ρ') κ' →
      Val S ((M.discharge (Tm.eqTy κ κ' (b.ren ρ) (b'.ren ρ'))).erase S) θ →
      CongAltsOK S Γ θ ηs as as' →
      CongAltsOK S Γ θ (η :: ηs) (.mk K Δ b :: as) (.mk K Δ' b' :: as')

theorem Tele.merge_shape (pp : Phase) : ∀ {Δ Δ' : Tele} {M : Tele} {ρ ρ' : Nat → Nat},
    Δ.merge pp Δ' = some (M, ρ, ρ') → Δ.shape = Δ'.shape
  | .nil, .nil, _, _, _, _ => rfl
  | .nil, .snoc _ _ _, _, _, _, h => by simp [Tele.merge] at h
  | .snoc _ _ _, .nil, _, _, _, h => by simp [Tele.merge] at h
  | .snoc Δ p κ, .snoc Δ' p' κ', _, _, _, h => by
    simp only [Tele.merge] at h
    split at h
    · rename_i hpp; subst hpp
      cases hm : Δ.merge pp Δ' with
      | none => simp [hm] at h
      | some r => simp [Tele.shape, Tele.merge_shape pp hm]
    · simp at h

/-- A single pair of corresponding branches. -/
theorem alt_cong_join {S : Sig} (hS : WfSig S) {Γ : Tele} {θ : Nat → Tm} (eθ : ∀ i, Erased (θ i))
    {Δ Δ' M : Tele} {ρ ρ' : Nat → Nat} {b b' κb κb' τc τc' : Tm}
    (hm : Δ.merge .irr Δ' = some (M, ρ, ρ'))
    (hb : HasType S (Γ.append M) .all (b.ren ρ) κb) (hb' : HasType S (Γ.append M) .all (b'.ren ρ') κb')
    (hv : Val S ((M.discharge (Tm.eqTy κb κb' (b.ren ρ) (b'.ren ρ'))).erase S) θ)
    (hbt : HasType S (Γ.append Δ) .all b (τc.shift Δ.length))
    (hbt' : HasType S (Γ.append Δ') .all b' (τc'.shift Δ'.length))
    (hτc : HasType S Γ .all τc .star) (hτc' : HasType S Γ .all τc' .star)
    (hk : KindsJoin S θ Δ Δ') :
    Join S ((b.erase S).subst (upSubN Δ.length θ)) ((b'.erase S).subst (upSubN Δ.length θ)) ∧
    Join S ((τc.erase S).subst θ) ((τc'.erase S).subst θ) := by
  obtain ⟨hl, hρ, hρ', -⟩ := Tele.merge_spec .irr Δ Δ' hm
  have hv' := merge_val hm hbt.wfCtx hbt'.wfCtx hk _ hv
  rw [Tm.erase_eqTy, Val.eqTy] at hv'
  obtain ⟨hK, hB⟩ := hv'
  have eB : ((b.ren ρ).erase S).subst (mergeInst θ Δ) = (b.erase S).subst (upSubN Δ.length θ) := by
    rw [Tm.erase_ren, Tm.subst_ren]
    exact scope_subst_eq hbt fun hl' hp => (mergeInst_agree (θ := θ) hm).1 hl' hp
  have eB' : ((b'.ren ρ').erase S).subst (mergeInst θ Δ) = (b'.erase S).subst (upSubN Δ.length θ) := by
    rw [Tm.erase_ren, Tm.subst_ren]
    exact scope_subst_eq hbt' fun hl' hp => (mergeInst_agree (θ := θ) hm).2 hl' hp
  rw [eB, eB'] at hB
  refine ⟨hB, ?_⟩
  -- the kinds of the bodies are the shifted types of the branches
  have hM := hb.wfCtx
  have k₁ := HasType.unique hS hb (HasType.ren_merge hm hM hbt)
  have k₂ := HasType.unique hS hb' (HasType.ren_merge' hm hM hbt')
  rw [Tm.shift_ren_renOK hρ] at k₁
  rw [Tm.shift_ren_renOK hρ'] at k₂
  subst k₁ k₂
  have e₁ : ((τc.shift M.length).erase S).subst (mergeInst θ Δ) = ((τc.erase S).subst θ).shift Δ.length := by
    rw [Tm.erase_shift, Tm.shift_subst, Tm.shift, Tm.ren_subst]
    exact scope_subst_eq hτc fun {j p κ} hl' hp => by
      have := (mergeInst_agree (θ := θ) hm).1 (hl'.weaken Δ) hp
      rw [hρ.1 j, upSubN_add] at this
      exact this
  have e₂ : ((τc'.shift M.length).erase S).subst (mergeInst θ Δ) =
      ((τc'.erase S).subst θ).shift Δ.length := by
    rw [Tm.erase_shift, Tm.shift_subst, Tm.shift, Tm.ren_subst]
    exact scope_subst_eq hτc' fun {j p κ} hl' hp => by
      have := (mergeInst_agree (θ := θ) hm).2 (hl'.weaken Δ') hp
      rw [hρ'.1 j, ← hl, upSubN_add] at this
      exact this
  rw [e₁, e₂] at hK
  have ev : ErasedVec (Vec.ofList (List.replicate Δ.length Tm.hole)) :=
    ErasedVec.ofList fun t ht => by rw [(List.mem_replicate.1 ht).2]; exact .rigid _
  have hj := hK.subst1 (((Tm.erased_erase S _).subst eθ).ren _) (((Tm.erased_erase S _).subst eθ).ren _)
    ev.toSubst
  have hlen : (Vec.ofList (List.replicate Δ.length Tm.hole)).length = Δ.length := by simp
  have e₃ := Tm.shift_subst_toSubst ((τc.erase S).subst θ) (Vec.ofList (List.replicate Δ.length Tm.hole))
  have e₄ := Tm.shift_subst_toSubst ((τc'.erase S).subst θ) (Vec.ofList (List.replicate Δ.length Tm.hole))
  rw [hlen] at e₃ e₄
  rw [e₃, e₄] at hj
  exact hj

/-- Pointwise joinability of type arguments, as substitutions. -/
theorem vec_join {S : Sig} {θ : Nat → Tm} : ∀ (l l' : List Tm),
    ArgsJoin S (l.map fun u => (Phase.all, (u.erase S).subst θ))
      (l'.map fun u => (Phase.all, (u.erase S).subst θ)) →
    ∀ j, Join S ((((Vec.ofList l).toSubst j).erase S).subst θ)
      ((((Vec.ofList l').toSubst j).erase S).subst θ)
  | l, l', h, j => by
    rcases List.eq_nil_or_concat l with rfl | ⟨l₀, x, rfl⟩
    · have := h.length
      simp only [List.map_nil, List.length_nil, List.length_map] at this
      have : l' = [] := List.eq_nil_of_length_eq_zero this
      subst this
      exact Join.refl _
    · rcases List.eq_nil_or_concat l' with rfl | ⟨l₀', x', rfl⟩
      · have := h.length
        simp only [List.concat_eq_append, List.length_map, List.length_append, List.length_cons,
          List.length_nil] at this
        exact absurd this (by omega)
      · simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil] at h
        obtain ⟨h₀, -, hx⟩ := ArgsJoin.append_inv h
        simp only [List.concat_eq_append, Vec.ofList_concat]
        cases j with
        | zero => exact hx
        | succ j => exact vec_join l₀ l₀' h₀ j
termination_by l => l.length

theorem dtApp_join_inv {S : Sig} {θ : Nat → Tm} {D D' : Name} {υs υs' : List Tm}
    (h : Join S (((dtApp D υs).erase S).subst θ) (((dtApp D' υs').erase S).subst θ)) :
    D = D' ∧ ∀ j, Join S ((((Vec.ofList υs).toSubst j).erase S).subst θ)
      ((((Vec.ofList υs').toSubst j).erase S).subst θ) := by
  simp only [dtApp, Tm.erase_apps, Tm.apps_subst, Tm.erase, Tm.subst, List.map_map] at h
  obtain ⟨e, hl⟩ := h.spine_inv (Tm.headArgs_apps_rigid _ _) (Tm.headArgs_apps_rigid _ _)
  simp only [Head.tycon.injEq] at e
  refine ⟨e, vec_join υs υs' ?_⟩
  have h₁ : ∀ l : List Tm, l.map ((fun a : Phase × Tm => (a.1, a.2.subst θ)) ∘ Tm.eraseArg S ∘
      fun x => (Phase.all, x)) = l.map fun u => (Phase.all, (u.erase S).subst θ) := by
    intro l; apply List.map_congr_left; intro u _
    simp [Function.comp, Tm.eraseArg, Phase.IsPrf]
  rw [h₁, h₁] at hl
  exact hl

theorem ErasedVec.toSubst_erase {S : Sig} {θ : Nat → Tm} (eθ : ∀ i, Erased (θ i)) (v : Vec) :
    ∀ j, Erased (((v.toSubst j).erase S).subst θ) :=
  fun _ => (Tm.erased_erase S _).subst eθ

/-- Corresponding branches of two case expressions related by case congruence. -/
theorem congAltsOK_altsJ {S : Sig} (hS : WfSig S) {Γ : Tele} {θ : Nat → Tm}
    (eθ : ∀ i, Erased (θ i)) {τc τc' : Tm} (hτc : HasType S Γ .all τc .star)
    (hτc' : HasType S Γ .all τc' .star) : ∀ {ηs : List Tm} {l l' : List Alt},
    CongAltsOK S Γ θ ηs l l' →
    (∀ K Δ b Δ' b', Alt.mk K Δ b ∈ l → Alt.mk K Δ' b' ∈ l' → KindsJoin S θ Δ Δ' ∧
      HasType S (Γ.append Δ) .all b (τc.shift Δ.length) ∧
      HasType S (Γ.append Δ') .all b' (τc'.shift Δ'.length)) →
    (∀ as as' : Alts, as.toList = l → as'.toList = l' → AltsJ S θ as as') ∧
    (l ≠ [] → Join S ((τc.erase S).subst θ) ((τc'.erase S).subst θ))
  | _, _, _, .nil, _ => by
    refine ⟨fun as as' e e' => ?_, fun h => absurd rfl h⟩
    cases as <;> cases as' <;> simp [Alts.toList] at e e'
    exact .nil
  | _, _, _, .cons (K := K) (Δ := Δ) (Δ' := Δ') (b := b) (b' := b') hm hb hb' hv hok, hpair => by
    obtain ⟨hk, hbt, hbt'⟩ := hpair K Δ b Δ' b' List.mem_cons_self List.mem_cons_self
    obtain ⟨hB, hT⟩ := alt_cong_join hS eθ hm hb hb' hv hbt hbt' hτc hτc' hk
    obtain ⟨ih, -⟩ := congAltsOK_altsJ hS eθ hτc hτc' hok fun K Δ b Δ' b' h₁ h₂ =>
      hpair K Δ b Δ' b' (List.mem_cons_of_mem _ h₁) (List.mem_cons_of_mem _ h₂)
    refine ⟨fun as as' e e' => ?_, fun _ => hT⟩
    cases as with
    | nil => simp [Alts.toList] at e
    | cons a as =>
      cases as' with
      | nil => simp [Alts.toList] at e'
      | cons a' as' =>
        simp only [Alts.toList, List.cons.injEq] at e e'
        obtain ⟨rfl, e⟩ := e
        obtain ⟨rfl, e'⟩ := e'
        exact .cons (Tele.merge_shape .irr hm) hB (ih as as' e e')

end DependentCore.Evidence
