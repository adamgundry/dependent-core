import DependentCore.Evidence.Meta.Weakening

/-!
# Uniqueness of types and determinism of reduction

In a valid signature, the type of an expression in a given context is unique
(independently of the phase at which it is checked), and reduction is
deterministic.  These are proved together, since the type of `step τ` mentions
the reduct of `τ`, and the push rules consult the types of coercions.
-/

namespace DependentCore.Evidence

/-! ## Syntactic injectivity -/

theorem Tm.shift_inj {t t' : Tm} {n : Nat} (h : t.shift n = t'.shift n) : t = t' := by
  have e := Tm.shift_subst_toSubst t (Vec.ofList (List.replicate n .star))
  have e' := Tm.shift_subst_toSubst t' (Vec.ofList (List.replicate n .star))
  simp only [Vec.length_ofList, List.length_replicate] at e e'
  rw [← e, ← e', h]

theorem Tm.ren_inj_of_inv {ρ : Nat → Nat} (σ : Nat → Tm) (hσ : ∀ i, σ (ρ i) = .var i)
    {t t' : Tm} (h : t.ren ρ = t'.ren ρ) : t = t' := by
  have e : ∀ u : Tm, (u.ren ρ).subst σ = u := fun u => by
    rw [Tm.subst_ren]; rw [show σ ∘ ρ = Tm.var from funext hσ]; exact Tm.subst_var u
  rw [← e t, ← e t', h]

theorem Tele.discharge_inj : ∀ (Δ : Tele) {τ τ' : Tm}, Δ.discharge τ = Δ.discharge τ' → τ = τ'
  | .nil, _, _, h => h
  | .snoc Δ _ _, _, _, h => by
    have := Tele.discharge_inj Δ h
    simp only [Tm.quant.injEq] at this; exact this.2.2

theorem Tm.eqTy_inj {a b c d a' b' c' d' : Tm} (h : Tm.eqTy a b c d = Tm.eqTy a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  simp only [Tm.eqTy, Tm.app.injEq] at h; exact ⟨h.1.1.1.2.2, h.1.1.2.2, h.1.2.2, h.2.2⟩

/-- The head and arguments of an application spine. -/
def Tm.headArgs : Tm → Tm × List (Phase × Tm)
  | .app f p s => ((f.headArgs).1, (f.headArgs).2 ++ [(p, s)])
  | t => (t, [])

theorem Tm.headArgs_apps (f : Tm) (l : List (Phase × Tm)) :
    (Tm.apps f l).headArgs = (f.headArgs.1, f.headArgs.2 ++ l) := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    simp only [Tm.apps, List.foldl] at ih ⊢
    rw [ih]; simp [Tm.headArgs]

theorem Tm.apps_rigid_inj {h h' : Head} {l l' : List (Phase × Tm)}
    (e : Tm.apps (.rigid h) l = Tm.apps (.rigid h') l') : h = h' ∧ l = l' := by
  have := congrArg Tm.headArgs e
  simp only [Tm.headArgs_apps, Tm.headArgs, List.nil_append, Prod.mk.injEq, Tm.rigid.injEq] at this
  exact this

theorem dtApp_inj {D D' : Name} {τs υs : List Tm} (e : dtApp D τs = dtApp D' υs) :
    D = D' ∧ τs = υs := by
  obtain ⟨h₁, h₂⟩ := Tm.apps_rigid_inj e
  simp only [Head.tycon.injEq] at h₁
  refine ⟨h₁, ?_⟩
  have := congrArg (List.map Prod.snd) h₂
  simpa [List.map_map, Function.comp_def] using this

theorem map_all_inj {τs υs : List Tm} (h : τs.map (Phase.all, ·) = υs.map (Phase.all, ·)) :
    τs = υs := by
  have := congrArg (List.map Prod.snd) h
  simpa [List.map_map, Function.comp_def] using this

theorem Tm.apps_rigid_head (h : Head) (l : List (Phase × Tm)) :
    (Tm.apps (.rigid h) l).headArgs.1 = .rigid h := by
  simp [Tm.headArgs_apps, Tm.headArgs]

theorem Phase.not_isTy_of_isPrf {p : Phase} (h : p.IsPrf) : ¬ p.IsTy := by
  cases p <;> simp_all [Phase.IsTy, Phase.IsPrf]

/-! ## Values do not reduce -/

theorem Step.head_rigid {S : Sig} {Γ : Tele} {h : Head} :
    ∀ {t t' : Tm}, t.headArgs.1 = .rigid h → ¬ Step S Γ t t'
  | .app f _ _, _, e, st => by
    simp only [Tm.headArgs] at e
    cases st with
    | cx_app st => exact Step.head_rigid e st
    | beta => simp [Tm.headArgs] at e
    | tpush => simp [Tm.headArgs] at e
    | cpush => simp [Tm.headArgs] at e
    | push => simp [Tm.headArgs] at e
  | .rigid _, _, _, st => nomatch st
  | .var _, _, e, _ => by simp [Tm.headArgs] at e
  | .quant .., _, e, _ => by simp [Tm.headArgs] at e
  | .fn .., _, e, _ => by simp [Tm.headArgs] at e
  | .cast .., _, e, _ => by simp [Tm.headArgs] at e
  | .lam .., _, e, _ => by simp [Tm.headArgs] at e
  | .case .., _, e, _ => by simp [Tm.headArgs] at e
  | .ax _, _, e, _ => by simp [Tm.headArgs] at e
  | .resp .., _, e, _ => by simp [Tm.headArgs] at e
  | .left _, _, e, _ => by simp [Tm.headArgs] at e
  | .right _, _, e, _ => by simp [Tm.headArgs] at e
  | .congApp .., _, e, _ => by simp [Tm.headArgs] at e
  | .congAppPrf .., _, e, _ => by simp [Tm.headArgs] at e
  | .congQuant .., _, e, _ => by simp [Tm.headArgs] at e
  | .congCase .., _, e, _ => by simp [Tm.headArgs] at e
  | .inst .., _, e, _ => by simp [Tm.headArgs] at e
  | .instPrf .., _, e, _ => by simp [Tm.headArgs] at e
  | .coh .., _, e, _ => by simp [Tm.headArgs] at e
  | .kind _, _, e, _ => by simp [Tm.headArgs] at e
  | .step _, _, e, _ => by simp [Tm.headArgs] at e

theorem IsVal.not_step {S : Sig} {Γ : Tele} {v t : Tm} (hv : IsVal v) : ¬ Step S Γ v t := by
  cases hv with
  | con h args => exact Step.head_rigid (Tm.apps_rigid_head h args)
  | quant => intro st; nomatch st
  | lam => intro st; nomatch st

theorem IsVal.ne_cast {v a b : Tm} (hv : IsVal v) : v ≠ .cast a b := by
  cases hv with
  | con h args =>
    intro e
    have := congrArg (fun t => t.headArgs.1) e
    simp [Tm.headArgs_apps, Tm.headArgs] at this
  | quant => simp
  | lam => simp

theorem IsVal.not_step_cast {S : Sig} {Γ : Tele} {v γ t : Tm} (hv : IsVal v) :
    ¬ Step S Γ (.cast v γ) t := by
  intro st
  cases st with
  | cx_cast st => exact hv.not_step st
  | coe hv' _ _ => exact hv.ne_cast rfl

theorem IsVal.not_kstep {S : Sig} {Γ : Tele} {v t : Tm} (hv : IsVal v) : ¬ KStep S Γ v t := by
  intro st
  cases st with
  | kpush => exact hv.ne_cast rfl
  | on st => exact hv.not_step st

/-! ## Branch coercion is functional -/

theorem DCastAlt.det {γ s' : Tm} {a a₁ a₂ : Alt} (h₁ : DCastAlt γ s' a a₁) (h₂ : DCastAlt γ s' a a₂) :
    a₁ = a₂ := by
  cases h₁ with
  | mk =>
    generalize e : Alt.mk _ _ _ = a at h₂
    cases h₂
    simp only [Alt.mk.injEq, Tele.snoc.injEq] at e
    obtain ⟨rfl, ⟨rfl, -, he⟩, rfl⟩ := e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Tm.eqTy_inj he
    rfl

theorem DCastAlts.det {γ s' : Tm} : ∀ {as as₁ as₂ : Alts},
    DCastAlts γ s' as as₁ → DCastAlts γ s' as as₂ → as₁ = as₂
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => by rw [h₁.det h₂, DCastAlts.det t₁ t₂]

theorem Alts.exists_mem {as : Alts} (h : as ≠ .nil) : ∃ a, a ∈ as.toList := by
  cases as with
  | nil => exact absurd rfl h
  | cons a _ => exact ⟨a, List.mem_cons_self⟩

/-! ## Inversion of reduction -/

theorem Step.inv_app {S : Sig} {Γ : Tele} {f s t₂ : Tm} {p : Phase} (h : Step S Γ (.app f p s) t₂) :
    (∃ f', Step S Γ f f' ∧ t₂ = .app f' p s) ∨
    (∃ κ e, f = .lam p κ e ∧ t₂ = e.subst1 s) ∨
    (∃ v γ, f = .cast v γ ∧ IsVal v) := by
  cases h with
  | cx_app h => exact .inl ⟨_, h, rfl⟩
  | beta => exact .inr (.inl ⟨_, _, rfl, rfl⟩)
  | tpush _ hv _ => exact .inr (.inr ⟨_, _, rfl, hv⟩)
  | cpush _ hv _ => exact .inr (.inr ⟨_, _, rfl, hv⟩)
  | push hv _ => exact .inr (.inr ⟨_, _, rfl, hv⟩)

/-! ## The main result -/

mutual

theorem HasType.unique {S : Sig} (hS : WfSig S) {Γ : Tele} {q : Phase} {t κ : Tm} :
    HasType S Γ q t κ → ∀ {q' : Phase} {κ' : Tm}, HasType S Γ q' t κ' → κ = κ'
  | .var _ hl _, _, _, h' => by
    cases h' with
    | var _ hl' _ => exact (Lookup.unique hl hl').2
  | .tycon _ hm, _, _, h' => by
    cases h' with
    | tycon _ hm' => rw [(hS.tycon_unique hm hm').1]
  | .con _ hm _, _, _, h' => by
    cases h' with
    | con _ hm' _ => obtain ⟨-, rfl, rfl, rfl⟩ := hS.con_unique hm hm'; rfl
  | .fn hm _ _, _, _, h' => by
    cases h' with
    | fn hm' _ _ => obtain ⟨-, rfl, rfl⟩ := hS.fn_unique hm hm'; rfl
  | .app h₁ _, _, _, h' => by
    cases h' with
    | app h₁' _ =>
      have := HasType.unique hS h₁ h₁'
      simp only [Tm.quant.injEq] at this
      rw [this.2.2]
  | .quant _ _, _, _, h' => by cases h'; rfl
  | .cast _ h₂ _, _, _, h' => by
    cases h' with
    | cast _ h₂' _ => exact (Tm.eqTy_inj (HasType.unique hS h₂ h₂')).2.2.2
    | cast_prf _ _ h₂' _ => exact (Tm.eqTy_inj (HasType.unique hS h₂ h₂')).2.2.2
  | .star _, _, _, h' => by cases h'; rfl
  | .eq _, _, _, h' => by cases h'; rfl
  | .lam _ h, _, _, h' => by
    cases h' with
    | lam _ h'' => rw [HasType.unique hS h h'']
  | .case (as := as) _ _ hne _ _ hs, _, _, h' => by
    cases h' with
    | case _ _ _ _ _ hs' =>
      obtain ⟨a, ha⟩ := Alts.exists_mem hne
      exact AltTy.unique hS (hs a ha) (hs' a ha)
  | .dcase (as := as) _ _ hne _ _ hs, _, _, h' => by
    cases h' with
    | dcase _ _ _ _ _ hs' =>
      obtain ⟨a, ha⟩ := Alts.exists_mem hne
      exact DAltTy.unique hS (hs a ha) (hs' a ha)
  | .resp _ _ hτ, _, _, h' => by
    cases h' with
    | resp _ _ hτ' => rw [HasType.unique hS hτ hτ']
  | .left _ h hτ hυ _ _, _, _, h' => by
    cases h' with
    | left _ h'' hτ' hυ' _ _ =>
      have i₀ := HasType.unique hS h h''
      have i₁ := @HasType.unique _ hS _ _ _ _ hτ
      have i₂ := @HasType.unique _ hS _ _ _ _ hυ
      obtain ⟨-, -, e₁, e₂⟩ := Tm.eqTy_inj i₀
      simp only [Tm.app.injEq] at e₁ e₂
      obtain ⟨rfl, -, -⟩ := e₁; obtain ⟨rfl, -, -⟩ := e₂
      rw [i₁ hτ', i₂ hυ']
    | dom _ h'' =>
      obtain ⟨-, -, e₁, -⟩ := Tm.eqTy_inj (HasType.unique hS h h'')
      simp at e₁
  | .right _ h hτ hυ _ _, _, _, h' => by
    cases h' with
    | right _ h'' hτ' hυ' _ _ =>
      have i₀ := HasType.unique hS h h''
      have i₁ := @HasType.unique _ hS _ _ _ _ hτ
      have i₂ := @HasType.unique _ hS _ _ _ _ hυ
      obtain ⟨-, -, e₁, e₂⟩ := Tm.eqTy_inj i₀
      simp only [Tm.app.injEq] at e₁ e₂
      obtain ⟨-, -, rfl⟩ := e₁; obtain ⟨-, -, rfl⟩ := e₂
      rw [i₁ hτ', i₂ hυ']
    | cod _ h'' =>
      obtain ⟨-, -, e₁, -⟩ := Tm.eqTy_inj (HasType.unique hS h h'')
      simp [Tm.arr] at e₁
  | .dom _ h, _, _, h' => by
    cases h' with
    | left _ h'' _ _ _ _ =>
      obtain ⟨-, -, e₁, -⟩ := Tm.eqTy_inj (HasType.unique hS h h'')
      simp at e₁
    | dom _ h'' =>
      obtain ⟨-, -, e₁, e₂⟩ := Tm.eqTy_inj (HasType.unique hS h h'')
      simp only [Tm.quant.injEq] at e₁ e₂
      rw [e₁.2.1, e₂.2.1]
  | .cod _ h, _, _, h' => by
    cases h' with
    | right _ h'' _ _ _ _ =>
      obtain ⟨-, -, e₁, -⟩ := Tm.eqTy_inj (HasType.unique hS h h'')
      simp [Tm.arr] at e₁
    | cod _ h'' =>
      obtain ⟨-, -, e₁, e₂⟩ := Tm.eqTy_inj (HasType.unique hS h h'')
      simp only [Tm.arr, Tm.quant.injEq] at e₁ e₂
      rw [Tm.shift_inj e₁.2.2, Tm.shift_inj e₂.2.2]
  | .ax _ _ hm, _, _, h' => by
    cases h' with
    | ax _ _ hm' => exact hS.ax_unique hm hm'
  | .app_ty _ _ h₁ h₂, _, _, h' => by
    cases h' with
    | app_ty _ _ h₁' h₂' =>
      have i₁ := HasType.unique hS h₁ h₁'
      have i₂ := HasType.unique hS h₂ h₂'
      obtain ⟨e₁, e₂, rfl, rfl⟩ := Tm.eqTy_inj i₁
      obtain ⟨-, -, rfl, rfl⟩ := Tm.eqTy_inj i₂
      simp only [Tm.quant.injEq] at e₁ e₂
      rw [e₁.2.2, e₂.2.2]
  | .app_prf _ h₁ _ _, _, _, h' => by
    cases h' with
    | app_prf _ h₁' _ _ =>
      obtain ⟨e₁, e₂, rfl, rfl⟩ := Tm.eqTy_inj (HasType.unique hS h₁ h₁')
      simp only [Tm.quant.injEq] at e₁ e₂
      rw [e₁.2.2, e₂.2.2]
  | .quant_ty _ hp _ _ hη hγ, _, _, h' => by
    cases h' with
    | quant_ty _ _ _ _ hη' hγ' =>
      have i₁ := HasType.unique hS hη hη'
      have i₂ := HasType.unique hS hγ hγ'
      obtain ⟨-, -, rfl, rfl⟩ := Tm.eqTy_inj i₁
      have e := Tele.discharge_inj _ i₂
      obtain ⟨-, -, e₁, e₂⟩ := Tm.eqTy_inj e
      rw [Tm.ren_inj_of_inv (fun | 2 => .var 0 | i + 3 => .var (i + 1) | _ => .star)
          (fun i => by cases i <;> rfl) e₁,
        Tm.ren_inj_of_inv (fun | 1 => .var 0 | i + 3 => .var (i + 1) | _ => .star)
          (fun i => by cases i <;> rfl) e₂]
    | quant_prf => exact absurd hp (by simp [Phase.IsTy])
  | .quant_prf _ _ _ hη hγ, _, _, h' => by
    cases h' with
    | quant_ty _ hp _ _ _ _ => exact absurd hp (by simp [Phase.IsTy])
    | quant_prf _ _ _ hη' hγ' =>
      have i₁ := HasType.unique hS hη hη'
      have i₂ := HasType.unique hS hγ hγ'
      obtain ⟨-, -, rfl, rfl⟩ := Tm.eqTy_inj i₁
      have e := Tele.discharge_inj _ i₂
      obtain ⟨-, -, e₁, e₂⟩ := Tm.eqTy_inj e
      rw [Tm.ren_inj_of_inv (fun | 1 => .var 0 | i + 2 => .var (i + 1) | _ => .star)
          (fun i => by cases i <;> rfl) e₁,
        Tm.ren_inj_of_inv (fun | 0 => .var 0 | i + 2 => .var (i + 1) | _ => .star)
          (fun i => by cases i <;> rfl) e₂]
  | .dcase_cong _ hγ _ h₁ h₂, _, _, h' => by
    cases h' with
    | dcase_cong _ hγ' _ h₁' h₂' =>
      have i₀ := HasType.unique hS hγ hγ'
      have i₁ := @HasType.unique _ hS _ _ _ _ h₁
      have i₂ := @HasType.unique _ hS _ _ _ _ h₂
      obtain ⟨-, -, rfl, rfl⟩ := Tm.eqTy_inj i₀
      rw [i₁ h₁', i₂ h₂']
  | .cast_prf _ _ h₂ _, _, _, h' => by
    cases h' with
    | cast _ h₂' _ => exact (Tm.eqTy_inj (HasType.unique hS h₂ h₂')).2.2.2
    | cast_prf _ _ h₂' _ => exact (Tm.eqTy_inj (HasType.unique hS h₂ h₂')).2.2.2
  | .inst_ty _ _ h₁ h₂, _, _, h' => by
    cases h' with
    | inst_ty _ _ h₁' h₂' =>
      have i₁ := HasType.unique hS h₁ h₁'
      have i₂ := HasType.unique hS h₂ h₂'
      obtain ⟨-, -, e₁, e₂⟩ := Tm.eqTy_inj i₁
      obtain ⟨-, -, rfl, rfl⟩ := Tm.eqTy_inj i₂
      simp only [Tm.quant.injEq] at e₁ e₂
      rw [e₁.2.2, e₂.2.2]
  | .inst_prf _ _ h₁ _ _, _, _, h' => by
    cases h' with
    | inst_prf _ _ h₁' _ _ =>
      obtain ⟨-, -, e₁, e₂⟩ := Tm.eqTy_inj (HasType.unique hS h₁ h₁')
      simp only [Tm.quant.injEq] at e₁ e₂
      rw [e₁.2.2, e₂.2.2]
  | .coh _ h₁ h₂, _, _, h' => by
    cases h' with
    | coh _ h₁' h₂' =>
      have i₁ := HasType.unique hS h₁ h₁'
      have i₂ := HasType.unique hS h₂ h₂'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Tm.eqTy_inj i₁
      obtain ⟨-, -, -, rfl⟩ := Tm.eqTy_inj i₂
      rfl
  | .step _ h₁ _ hk _, _, _, h' => by
    cases h' with
    | step _ h₁' _ hk' _ =>
      have i₁ := HasType.unique hS h₁ h₁'
      have i₂ := KStep.det hS hk hk'
      rw [i₁, i₂]
  | .kind _ h, _, _, h' => by
    cases h' with
    | kind _ h'' =>
      obtain ⟨rfl, rfl, -, -⟩ := Tm.eqTy_inj (HasType.unique hS h h'')
      rfl
termination_by structural h => h

theorem AltTy.unique {S : Sig} (hS : WfSig S) {Γ : Tele} {q : Phase} {a : Alt} {υ τ : Tm} :
    AltTy S Γ q a υ τ → ∀ {q' : Phase} {υ' τ' : Tm}, AltTy S Γ q' a υ' τ' → τ = τ'
  | .alt (fields := fields) (υs := υs) _ _ hb _ _, _, _, _, h' => by
    generalize e : Alt.mk _ (fields.subst υs.toSubst) _ = a at h'
    cases h' with
    | @alt _ _ _ _ _ _ _ fields' υs' _ _ _ _ hb' _ _ =>
      simp only [Alt.mk.injEq] at e
      obtain ⟨-, he, rfl⟩ := e
      have hl : fields.length = fields'.length := by
        rw [← Tele.length_subst υs.toSubst, he, Tele.length_subst]
      rw [← he, ← hl] at hb'
      exact Tm.shift_inj (HasType.unique hS hb hb')
termination_by structural h => h

theorem DAltTy.unique {S : Sig} (hS : WfSig S) {Γ : Tele} {q : Phase} {a : Alt} {s υ τ : Tm} :
    DAltTy S Γ q a s υ τ → ∀ {q' : Phase} {s' υ' τ' : Tm}, DAltTy S Γ q' a s' υ' τ' → τ = τ'
  | .dalt (K := K) (D := D) (fields := fields) (υs := υs) (s := s) _ _ hb _ _, _, _, _, _, h' => by
    generalize e : Alt.mk _ (daltTele K D fields υs s) _ = a at h'
    cases h' with
    | @dalt _ _ _ _ _ _ _ fields' _ _ _ _ _ _ hb' _ _ =>
      simp only [Alt.mk.injEq] at e
      obtain ⟨-, he, rfl⟩ := e
      have hl : fields.length = fields'.length := by
        have := congrArg Tele.length he
        simp only [daltTele_length] at this; omega
      rw [← he, ← hl] at hb'
      exact Tm.shift_inj (HasType.unique hS hb hb')
termination_by structural h => h

theorem Step.det {S : Sig} (hS : WfSig S) {Γ : Tele} {t t₁ : Tm} : Step S Γ t t₁ → ∀ {t₂ : Tm}, Step S Γ t t₂ → t₁ = t₂
  | .cx_cast h, _, h' => by
    cases h' with
    | cx_cast h'' => rw [Step.det hS h h'']
    | coe hv _ _ => exact absurd h (hv.not_step_cast)
  | .cx_app h, _, h' => by
    rcases Step.inv_app h' with ⟨f', h'', rfl⟩ | ⟨κ, e, rfl, -⟩ | ⟨v, γ, rfl, hv⟩
    · rw [Step.det hS h h'']
    · nomatch h
    · exact absurd h hv.not_step_cast
  | .cx_case h, _, h' => by
    cases h' with
    | cx_case h'' => rw [KStep.det hS h h'']
    | case => exact absurd h (IsVal.not_kstep (.con _ _))
  | .cx_dcase h hd, _, h' => by
    cases h' with
    | cx_dcase h'' hd' =>
      have := KStep.det hS h h''
      subst this
      rw [hd.det hd']
    | dcase => exact absurd h (IsVal.not_kstep (.con _ _))
  | .case (K := K) (Δ := Δ) (as := as) (tys := tys) (args := args) hf hl, _, h' => by
    generalize e : Tm.case .case (Tm.apps (.rigid (.con K)) (tys ++ args)) as = x at h'
    cases h' with
    | cx_case h'' =>
      simp only [Tm.case.injEq] at e; obtain ⟨-, rfl, rfl⟩ := e
      exact absurd h'' (IsVal.not_kstep (.con _ _))
    | case hf' hl' =>
      simp only [Tm.case.injEq, true_and] at e
      obtain ⟨e₁, rfl⟩ := e
      obtain ⟨h₁, h₂⟩ := Tm.apps_rigid_inj e₁
      simp only [Head.con.injEq] at h₁; subst h₁
      rw [hf] at hf'; simp only [Option.some.injEq, Prod.mk.injEq] at hf'
      obtain ⟨rfl, rfl⟩ := hf'
      obtain ⟨-, rfl⟩ := List.append_inj' h₂.symm (by omega)
      rfl
    | _ => simp at e
  | .dcase (K := K) (Δ := Δ) (as := as) (tys := tys) (args := args) hf hl, _, h' => by
    generalize e : Tm.case .dcase (Tm.apps (.rigid (.con K)) (tys ++ args)) as = x at h'
    cases h' with
    | cx_dcase h'' _ =>
      simp only [Tm.case.injEq] at e; obtain ⟨-, rfl, rfl⟩ := e
      exact absurd h'' (IsVal.not_kstep (.con _ _))
    | dcase hf' hl' =>
      simp only [Tm.case.injEq, true_and] at e
      obtain ⟨e₁, rfl⟩ := e
      have e₂ := e₁
      obtain ⟨h₁, h₂⟩ := Tm.apps_rigid_inj e₁
      simp only [Head.con.injEq] at h₁; subst h₁
      rw [hf] at hf'; simp only [Option.some.injEq, Prod.mk.injEq] at hf'
      obtain ⟨rfl, rfl⟩ := hf'
      obtain ⟨rfl, rfl⟩ := List.append_inj' h₂.symm (by omega)
      rfl
    | _ => simp at e
  | .defn hm hl, _, h' => by
    cases h' with
    | defn hm' _ => obtain ⟨-, -, -, rfl⟩ := hS.fndef_unique hm hm'; rfl
  | .beta, _, h' => by
    rcases Step.inv_app h' with ⟨f', h'', -⟩ | ⟨κ, e, he, rfl⟩ | ⟨v, γ, he, -⟩
    · nomatch h''
    · simp only [Tm.lam.injEq] at he; obtain ⟨-, -, rfl⟩ := he; rfl
    · simp at he
  | .tpush hp hv hγ, _, h' => by
    cases h' with
    | cx_app h'' => exact absurd h'' hv.not_step_cast
    | tpush _ _ hγ' =>
      obtain ⟨-, -, e₁, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ hγ')
      simp only [Tm.quant.injEq] at e₁ e₂
      rw [e₁.2.1, e₂.2.1]
    | cpush hp' => exact absurd hp (Phase.not_isTy_of_isPrf hp')
    | push => exact absurd hp (by simp [Phase.IsTy])
  | .cpush hp hv hγ, _, h' => by
    cases h' with
    | cx_app h'' => exact absurd h'' hv.not_step_cast
    | tpush hp' => exact absurd hp' (Phase.not_isTy_of_isPrf hp)
    | push => exact absurd hp (by simp [Phase.IsPrf])
    | cpush _ _ hγ' =>
      obtain ⟨-, -, e₁, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ hγ')
      simp only [Tm.quant.injEq] at e₁ e₂
      rw [e₁.2.1, e₂.2.1]
  | .push hv hγ, _, h' => by
    cases h' with
    | cx_app h'' => exact absurd h'' hv.not_step_cast
    | tpush hp => exact absurd hp (by simp [Phase.IsTy])
    | cpush hp => exact absurd hp (by simp [Phase.IsPrf])
    | push _ hγ' =>
      obtain ⟨-, -, e₁, e₂⟩ := Tm.eqTy_inj (HasType.unique hS hγ hγ')
      simp only [Tm.quant.injEq] at e₁ e₂
      rw [e₁.2.1, e₂.2.1]
  | .coe hv h₁ h₂, _, h' => by
    cases h' with
    | cx_cast h'' => exact absurd h'' hv.not_step_cast
    | coe _ h₁' h₂' =>
      have i₁ := HasType.unique hS h₁ h₁'
      have i₂ := HasType.unique hS h₂ h₂'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Tm.eqTy_inj i₁
      obtain ⟨-, rfl, -, rfl⟩ := Tm.eqTy_inj i₂
      rfl
termination_by structural h => h

theorem KStep.det {S : Sig} (hS : WfSig S) {Γ : Tele} {t t₁ : Tm} : KStep S Γ t t₁ → ∀ {t₂ : Tm}, KStep S Γ t t₂ → t₁ = t₂
  | .kpush (K := K) (γ := γ) (τs := τs) (args := args) hγ hm hτ hυ ha, _, h' => by
    generalize e : Tm.cast (Tm.apps (.rigid (.con K)) (τs.map (.all, ·) ++ args)) γ = x at h'
    cases h' with
    | kpush hγ' hm' hτ' hυ' ha' =>
      have i₀ := @HasType.unique _ hS _ _ _ _ hγ
      simp only [Tm.cast.injEq] at e
      obtain ⟨e₁, rfl⟩ := e
      obtain ⟨h₁, h₂⟩ := Tm.apps_rigid_inj e₁
      simp only [Head.con.injEq] at h₁; subst h₁
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hS.con_unique hm hm'
      obtain ⟨h₃, rfl⟩ := List.append_inj' h₂.symm (by omega)
      obtain rfl := map_all_inj h₃
      obtain ⟨-, -, -, e₂⟩ := Tm.eqTy_inj (i₀ hγ')
      obtain ⟨-, rfl⟩ := dtApp_inj e₂
      rfl
    | on h'' =>
      subst e
      exact absurd h'' (IsVal.not_step_cast (.con _ _))
  | .on h, _, h' => by
    cases h' with
    | kpush => exact absurd h (IsVal.not_step_cast (.con _ _))
    | on h'' => exact Step.det hS h h''
termination_by structural h => h

end

end DependentCore.Evidence
