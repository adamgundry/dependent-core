import DependentCore.Evidence.Meta.EraseScope

/-!
# Reduction of types is simulated by parallel reduction

If a type `τ` reduces to `τ'` then the erasures of `τ` and `τ'` are joinable.
The push rules and `coe` only move casts and proofs, so they are invisible
after erasure; the other rules are simulated by parallel reduction.  When the
scrutinee of a case expression pushes a coercion into a data constructor, the
type arguments of the constructor change, but the case expressions before and
after both reduce to the same branch.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.Evidence

/-! ## Erasure of application spines and branches -/

/-- Erasure of an argument of an application spine. -/
def Tm.eraseArg (S : Sig) (a : Phase × Tm) : Phase × Tm :=
  (a.1, if a.1.IsPrf then .hole else a.2.erase S)

theorem Tm.erase_apps (S : Sig) : ∀ (f : Tm) (l : List (Phase × Tm)),
    (Tm.apps f l).erase S = Tm.apps (f.erase S) (l.map (Tm.eraseArg S))
  | _, [] => rfl
  | f, (p, a) :: l => by
    have ih := Tm.erase_apps S (.app f p a) l
    simp only [Tm.apps, List.foldl, List.map] at ih ⊢
    rw [ih]
    rfl

theorem Alts.find?_erase (S : Sig) {K : Name} : ∀ {as : Alts} {Δ : Tele} {b : Tm},
    as.find? K = some (Δ, b) → (Alts.erase S as).find? K = some (Δ.shape, b.erase S)
  | .nil, _, _, h => nomatch h
  | .cons (.mk K' Δ' b') as, Δ, b, h => by
    simp only [Alts.find?] at h
    simp only [Alts.erase, Alts.find?]
    split at h
    · cases h; rename_i hK; simp [hK]
    · rename_i hK; simp only [hK, if_false]; exact Alts.find?_erase S h

theorem Vec.ofList_concat' (l : List Tm) (t : Tm) :
    Vec.ofList (l ++ [t]) = Vec.snoc (Vec.ofList l) t := Vec.ofList_concat l t

theorem List.eq_concat_of_map_fst {l : List (Phase × Tm)} {ps : List Phase} {p : Phase}
    (h : l.map Prod.fst = ps ++ [p]) : ∃ l₀ a, l = l₀ ++ [(p, a)] ∧ l₀.map Prod.fst = ps := by
  have hl : l ≠ [] := by intro e; subst e; simp at h
  obtain ⟨l₀, x, rfl⟩ := List.eq_nil_or_concat l |>.resolve_left hl
  rw [List.concat_eq_append, List.map_append] at h
  rw [List.concat_eq_append]
  obtain ⟨h₁, h₂⟩ := List.append_inj' h (by simp)
  obtain ⟨p', a⟩ := x
  simp at h₂; subst h₂
  exact ⟨l₀, a, rfl, h₁⟩

/-- Instantiating an erased branch body with erased arguments, where the
arguments at proof phases are replaced by `□`.  The phases of the telescope are
those of the arguments, transformed by `f`, which preserves proof phases. -/
theorem toSubst_eraseArgs (S : Sig) {Γ : Tele} (f : Phase → Phase)
    (hf : ∀ x, ¬ (f x).IsPrf → ¬ x.IsPrf) : ∀ (Θ : Tele) (l : List (Phase × Tm)),
    (l.map Prod.fst).map f = Θ.phases → ∀ {i : Nat} {p : Phase} {κ : Tm},
    Lookup (Γ.append Θ) i p κ → ¬ p.IsPrf →
    (Vec.ofList ((l.map (Tm.eraseArg S)).map Prod.snd)).toSubst i =
      ((Vec.ofList (l.map Prod.snd)).toSubst i).erase S
  | .nil, l, h, i, _, _, _, _ => by
    have : l = [] := by simpa [Tele.phases] using h
    subst this; rfl
  | .snoc Θ p₀ κ₀, l, h, i, p, κ, hl, hp => by
    simp only [Tele.phases] at h
    have hl₀ : l ≠ [] := by intro e; subst e; simp at h
    obtain ⟨l₀, x, rfl⟩ := List.eq_nil_or_concat l |>.resolve_left hl₀
    rw [List.concat_eq_append] at h ⊢
    simp only [List.map_append, List.map_cons, List.map_nil] at h
    obtain ⟨h₀, h₁⟩ := List.append_inj' h (by simp)
    simp only [List.cons.injEq, and_true] at h₁
    simp only [List.map_append, List.map_cons, List.map_nil, Vec.ofList_concat']
    simp only [Tele.append_snoc] at hl
    cases hl with
    | here =>
      have : ¬ x.1.IsPrf := hf _ (h₁ ▸ hp)
      simp [Vec.toSubst, Tm.eraseArg, this]
    | there hl' =>
      rename_i j _
      exact toSubst_eraseArgs S f hf Θ l₀ h₀ hl' hp

theorem erase_inst_args (S : Sig) {Γ Θ : Tele} {b : Tm} (f : Phase → Phase)
    (hf : ∀ x, ¬ (f x).IsPrf → ¬ x.IsPrf)
    (h : EVarsOK (Γ.append Θ) (fun i => (b.erase S).Occ i)) (l : List (Phase × Tm))
    (hph : (l.map Prod.fst).map f = Θ.phases) :
    (b.erase S).subst (Vec.ofList ((l.map (Tm.eraseArg S)).map Prod.snd)).toSubst =
      (b.subst (Vec.ofList (l.map Prod.snd)).toSubst).erase S := by
  rw [Tm.erase_subst]
  apply Tm.subst_congr
  intro i hi
  obtain ⟨p, κ, hl, hp⟩ := h i hi
  exact toSubst_eraseArgs S f hf Θ l hph hl hp

/-- Instantiating an erased function body. -/
theorem toSubstC_erase (S : Sig) : ∀ (Δ : Tele) (δ : Vec), δ.length = Δ.length →
    ∀ {i : Nat} {p : Phase} {κ : Tm}, Lookup Δ i p κ → ¬ p.IsPrf →
    (Vec.erase S Δ.revPhases δ).toSubstC i = (δ.toSubst i).erase S
  | .nil, _, _, _, _, _, hl, _ => nomatch hl
  | .snoc Δ p₀ κ₀, .snoc δ t, hlen, i, p, κ, hl, hp => by
    simp only [Tele.revPhases, Vec.erase, List.tail_cons]
    cases hl with
    | here => simp only [Vec.toSubstC, Vec.toSubst, hp, if_false]
    | there hl' =>
      exact toSubstC_erase S Δ δ (by simp only [Vec.length, Tele.length] at hlen; omega) hl' hp
  | .snoc _ _ _, .nil, hlen, _, _, _, _, _ => by
    simp only [Vec.length, Tele.length] at hlen; exact absurd hlen (by omega)

theorem erase_inst_fn (S : Sig) {Δ : Tele} {t : Tm}
    (h : EVarsOK Δ (fun i => (t.erase S).Occ i)) (δ : Vec) (hl : δ.length = Δ.length) :
    (t.erase S).subst (Vec.erase S Δ.revPhases δ).toSubstC = (t.subst δ.toSubst).erase S := by
  rw [Tm.erase_subst]
  apply Tm.subst_congr
  intro i hi
  obtain ⟨p, κ, hl', hp⟩ := h i hi
  exact toSubstC_erase S Δ δ hl hl' hp

/-! ## Function definitions -/

theorem Sig.fndef?_some_of_mem : ∀ {S : Sig} {p : Phase} {F : Name} {Δ : Tele} {κ t : Tm},
    .fndef p F Δ κ t ∈ S →
    ∃ Δ' t', S.fndef? F = some (Δ', t') ∧ ∃ p' κ', .fndef p' F Δ' κ' t' ∈ S
  | [], _, _, _, _, _, h => nomatch h
  | e :: S, p, F, Δ, κ, t, h => by
    cases e with
    | fndef p' F' Δ' κ' t' =>
      by_cases hF : F' = F
      · subst hF; exact ⟨Δ', t', by simp [Sig.fndef?], p', κ', List.mem_cons_self⟩
      · rcases List.mem_cons.1 h with e | h
        · cases e; exact absurd rfl hF
        · obtain ⟨Δ'', t'', he, p'', κ'', hm⟩ := Sig.fndef?_some_of_mem h
          exact ⟨Δ'', t'', by simp [Sig.fndef?, hF, he], p'', κ'', List.mem_cons_of_mem _ hm⟩
    | tycon | con | fn | ax =>
      all_goals
        rcases List.mem_cons.1 h with e | h
        · cases e
        · obtain ⟨Δ'', t'', he, p'', κ'', hm⟩ := Sig.fndef?_some_of_mem h
          exact ⟨Δ'', t'', by simpa [Sig.fndef?] using he, p'', κ'', List.mem_cons_of_mem _ hm⟩

theorem WfSig.fndef? {S : Sig} (hS : WfSig S) {p : Phase} {F : Name} {Δ : Tele} {κ t : Tm}
    (h : .fndef p F Δ κ t ∈ S) : S.fndef? F = some (Δ, t) := by
  obtain ⟨Δ', t', he, p', κ', hm⟩ := Sig.fndef?_some_of_mem h
  obtain ⟨-, rfl, -, rfl⟩ := hS.fndef_unique h hm
  exact he

/-! ## The push rule for scrutinees -/

theorem tcext_erase (S : Sig) (ω : Telco) (Θ₀ : Tele) : ∀ (δ : Vec) (Θ : Tele),
    δ.length = Θ.length → (tcext ω Θ₀ δ Θ).2.map (Tm.erase S) = δ.toList.map (Tm.erase S)
  | .nil, .nil, _ => rfl
  | .nil, .snoc _ _ _, h => (Nat.succ_ne_zero _ h.symm).elim
  | .snoc _ _, .nil, h => (Nat.succ_ne_zero _ h).elim
  | .snoc δ τ, .snoc Θ p κ, h => by
    have ih := tcext_erase S ω Θ₀ δ Θ (Nat.succ.inj h)
    simp only [tcext]
    cases p <;> simp [Vec.toList, ih, Tm.erase]

theorem zip_eraseArg (S : Sig) : ∀ (ps : List Phase) (xs ys : List Tm),
    xs.map (Tm.erase S) = ys.map (Tm.erase S) →
    (ps.zip xs).map (Tm.eraseArg S) = (ps.zip ys).map (Tm.eraseArg S)
  | [], _, _, _ => rfl
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | p :: ps, x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.map_cons, Tm.eraseArg, h.1, zip_eraseArg S ps xs ys h.2]

theorem kpushResult_erase (S : Sig) {K : Name} {params fields : Tele} {γ : Tm} {τs υs : List Tm}
    {args : List (Phase × Tm)} (ha : args.length = fields.length) :
    (kpushResult K params fields γ τs υs args).erase S =
      Tm.apps (.rigid (.con K)) ((υs.map (.all, ·)).map (Tm.eraseArg S) ++ args.map (Tm.eraseArg S)) := by
  simp only [kpushResult, Tm.erase_apps, List.map_append]
  congr 2
  have := tcext_erase S (kpushTelco γ τs υs) params (Vec.ofList (args.map Prod.snd)) fields
    (by simp [ha])
  rw [Vec.toList_ofList] at this
  rw [zip_eraseArg S _ _ _ this, zip_map_fst_snd]

theorem drop_args {α : Type} (l₁ l₂ : List α) {n : Nat} (h : n = l₂.length) :
    (l₁ ++ l₂).drop ((l₁ ++ l₂).length - n) = l₂ := by
  subst h; simp

theorem drop_args' {α : Type} (l₁ l₂ : List α) {n : Nat} (h : n = l₂.length + 1) :
    (l₁ ++ l₂).drop ((l₁ ++ l₂).length + 1 - n) = l₂ := by
  subst h; simp

theorem ErasedVec.eraseArgs (S : Sig) (l : List (Phase × Tm)) :
    ErasedVec (Vec.ofList ((l.map (Tm.eraseArg S)).map Prod.snd)) :=
  ErasedVec.ofList fun x hx => by
    simp only [List.map_map, List.mem_map, Function.comp, Tm.eraseArg] at hx
    obtain ⟨a, -, rfl⟩ := hx
    split
    · exact .rigid _
    · exact Tm.erased_erase S _

/-- The datatype and branches of a type-level case expression whose scrutinee is
a coerced data constructor, as in the push rule. -/
theorem kpush_case_inv {S : Sig} (hS : WfSig S) {Γ : Tele} {d : CaseKind} {p : Phase}
    {K D : Name} {params fields : Tele} {γ : Tm} {τs υs : List Tm} {args : List (Phase × Tm)}
    {as : Alts} {τ : Tm}
    (ht : HasType S Γ .all
      (.case d (.cast (Tm.apps (.rigid (.con K)) (τs.map (Phase.all, ·) ++ args)) γ) as) τ)
    (hγ : HasType S Γ .irr γ (Tm.eqTy .star .star (dtApp D τs) (dtApp D υs)))
    (hm : .con p K D params fields ∈ S) :
    ∃ Δ b, as.find? K = some (Δ, b) ∧
      Δ.length = fields.length + (match d with | .case => 0 | .dcase => 1) := by
  obtain ⟨-, -, ⟨Ks₀, hD₀, hK⟩, -⟩ := hS.entry hm
  cases d with
  | case =>
    cases ht with
    | case h₀ _ _ hD hex hs =>
      cases h₀ with
      | cast _ hγ' _ =>
        obtain ⟨-, -, -, e⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
        obtain ⟨rfl, -⟩ := dtApp_inj e
        obtain ⟨-, rfl⟩ := hS.tycon_unique hD hD₀
        obtain ⟨Δ, b, hf⟩ := hex K hK
        obtain ⟨p', D', params'', fields', υsv, hm', -, rfl, -, -, -, -⟩ :=
          (hs _ (Alts.find?_mem K as hf)).inv
        obtain ⟨-, -, -, rfl⟩ := hS.con_unique hm hm'
        exact ⟨_, _, hf, by simp⟩
      | cast_prf hq => exact absurd hq (by decide)
  | dcase =>
    cases ht with
    | dcase h₀ _ _ hD hex hs =>
      have h₀' : HasType S Γ .all _ _ := h₀
      cases h₀' with
      | cast _ hγ' _ =>
        obtain ⟨-, -, -, e⟩ := Tm.eqTy_inj (HasType.unique hS hγ' hγ)
        obtain ⟨rfl, -⟩ := dtApp_inj e
        obtain ⟨-, rfl⟩ := hS.tycon_unique hD hD₀
        obtain ⟨Δ, b, hf⟩ := hex K hK
        obtain ⟨p', D', params'', fields', υsv, hm', -, rfl, -, -, -, -⟩ :=
          (hs _ (Alts.find?_mem K as hf)).inv
        obtain ⟨-, -, -, rfl⟩ := hS.con_unique hm hm'
        exact ⟨_, _, hf, by simp [daltTele_length]⟩
      | cast_prf hq => exact absurd hq (by decide)

/-- A case expression on an applied data constructor, after erasure, reduces to
the instantiated branch, whatever the type arguments of the constructor. -/
theorem case_spine_PR {S : Sig} {d : CaseKind} {K : Name} {pre args : List (Phase × Tm)}
    {as : Alts} {Δ : Tele} {b : Tm} (hf : as.find? K = some (Δ, b))
    (hl : Δ.length = args.length + (match d with | .case => 0 | .dcase => 1)) :
    PR S (.case d (Tm.apps (.rigid (.con K)) (pre ++ args.map (Tm.eraseArg S))) (Alts.erase S as))
      ((b.erase S).subst (match d with
        | .case => Vec.ofList ((args.map (Tm.eraseArg S)).map Prod.snd)
        | .dcase => Vec.snoc (Vec.ofList ((args.map (Tm.eraseArg S)).map Prod.snd)) .hole).toSubst) := by
  have hfE := Alts.find?_erase S hf
  have hv := PRVec.refl (S := S) (ErasedVec.eraseArgs S args)
  cases d with
  | case =>
    simp only [Nat.add_zero] at hl
    refine .caseR (Tm.headArgs_apps_rigid _ _) hfE (by simp; omega) (PR.refl (Tm.erased_erase S b)) ?_
    rw [drop_args _ _ (by simp [hl])]; exact hv
  | dcase =>
    simp only at hl
    refine .dcaseR (Tm.headArgs_apps_rigid _ _) hfE (by simp; omega) (by simp; omega)
      (PR.refl (Tm.erased_erase S b)) ?_
    rw [drop_args' _ _ (by simp [hl])]; exact hv

/-- Pushing a coercion into the scrutinee of a type-level case expression does
not change the erasure of its reduct. -/
theorem kpush_case_join {S : Sig} (hS : WfSig S) {Γ : Tele} {d : CaseKind} {p : Phase}
    {K D : Name} {params fields : Tele} {γ : Tm} {τs υs : List Tm} {args : List (Phase × Tm)}
    {as : Alts} {τ : Tm}
    (ht : HasType S Γ .all
      (.case d (.cast (Tm.apps (.rigid (.con K)) (τs.map (Phase.all, ·) ++ args)) γ) as) τ)
    (hγ : HasType S Γ .irr γ (Tm.eqTy .star .star (dtApp D τs) (dtApp D υs)))
    (hm : .con p K D params fields ∈ S) (ha : args.length = fields.length) :
    Join S ((Tm.case d (.cast (Tm.apps (.rigid (.con K)) (τs.map (Phase.all, ·) ++ args)) γ) as).erase S)
      ((Tm.case d (kpushResult K params fields γ τs υs args) as).erase S) := by
  obtain ⟨Δ, b, hf, hl⟩ := kpush_case_inv hS ht hγ hm
  rw [← ha] at hl
  have eL : (Tm.case d (.cast (Tm.apps (.rigid (.con K)) (τs.map (Phase.all, ·) ++ args)) γ) as).erase S
      = .case d (Tm.apps (.rigid (.con K))
          ((τs.map (Phase.all, ·)).map (Tm.eraseArg S) ++ args.map (Tm.eraseArg S)))
          (Alts.erase S as) := by
    simp only [Tm.erase, Tm.erase_apps, List.map_append]
  have eR : (Tm.case d (kpushResult K params fields γ τs υs args) as).erase S
      = .case d (Tm.apps (.rigid (.con K))
          ((υs.map (Phase.all, ·)).map (Tm.eraseArg S) ++ args.map (Tm.eraseArg S)))
          (Alts.erase S as) := by
    simp only [Tm.erase]; rw [kpushResult_erase S ha]
  rw [eL, eR]
  exact ⟨_, .single (case_spine_PR hf hl), .single (case_spine_PR hf hl)⟩

/-! ## Coercion of dependent branches -/

theorem DCastAlt.erase_eq {S : Sig} {Γ : Tele} {s υ τ γ s' : Tm} {a a' : Alt}
    (hd : DCastAlt γ s' a a') (h : DAltTy S Γ .all a s υ τ) :
    Alts.erase S (.cons a' .nil) = Alts.erase S (.cons a .nil) := by
  cases hd with
  | @mk K Δ κ₁ κ₂ s₀ r b =>
    obtain ⟨p₀, D₀, params₀, fields₀, υs₀, -, -, -, -, hb, -, -⟩ := h.inv
    have hsc := HasType.erase_scope hb (by decide)
    have e : (b.subst (dcastSubst Δ.length κ₁ κ₂ s₀ s' r γ)).erase S = b.erase S := by
      rw [Tm.erase_subst]
      conv => rhs; rw [← Tm.subst_var (b.erase S)]
      apply Tm.subst_congr
      intro i hi
      cases i with
      | zero =>
        exact absurd hi (hsc.not_prf (by rw [Tele.append_snoc]; exact .here) Phase.isPrf_prf)
      | succ i => rfl
    simp only [Alts.erase, Tele.shape, e]

theorem DCastAlts.erase_eq {S : Sig} {Γ : Tele} {s υ τ γ s' : Tm} : ∀ {as as' : Alts},
    DCastAlts γ s' as as' → (∀ a ∈ as.toList, DAltTy S Γ .all a s υ τ) →
    Alts.erase S as' = Alts.erase S as
  | _, _, .nil, _ => rfl
  | .cons a as, .cons a' as', .cons ha hs, h => by
    have ih := DCastAlts.erase_eq hs fun a ha => h a (by simp [Alts.toList, ha])
    have e := ha.erase_eq (h a (by simp [Alts.toList]))
    obtain ⟨K, Δ, b⟩ := a
    obtain ⟨K', Δ', b'⟩ := a'
    simp only [Alts.erase, Alts.cons.injEq] at e ⊢
    exact ⟨e.1, ih⟩

/-! ## The simulation -/

theorem HasType.case_scrut {S : Sig} {Γ : Tele} {d : CaseKind} {s τ : Tm} {as : Alts}
    (h : HasType S Γ .all (.case d s as) τ) : ∃ κ, HasType S Γ .all s κ := by
  cases d with
  | case => cases h with | case h₀ => exact ⟨_, h₀⟩
  | dcase => cases h with | dcase h₀ => exact ⟨_, h₀⟩

theorem Join.case_scrut {S : Sig} {d : CaseKind} {s s' : Tm} {as : Alts} (h : Join S s s')
    (es : Erased s) (es' : Erased s') (eas : ErasedAlts as) :
    Join S (.case d s as) (.case d s' as) := by
  obtain ⟨u, h₁, h₂⟩ := h
  exact ⟨.case d u as, PRs.case d h₁ (.refl _) es eas, PRs.case d h₂ (.refl _) es' eas⟩

mutual

/-- Reduction of a type is simulated by joinability of erasures. -/
theorem Step.join_erase {S : Sig} (hS : WfSig S) {Γ : Tele} {t t' : Tm} :
    Step S Γ t t' → ∀ {κ : Tm}, HasType S Γ .all t κ → Join S (t.erase S) (t'.erase S)
  | .cx_cast h, _, ht => by
    cases ht with
    | cast h₁ _ _ => have := Step.join_erase hS h h₁; exact this
    | cast_prf hq => exact absurd hq (by decide)
  | .cx_app (p := p) h, _, ht => by
    obtain ⟨A, B, h₁, -, rfl⟩ := ht.app_inv
    simp only [Tm.erase]
    exact Join.app p (Step.join_erase hS h h₁) (Join.refl _) (Tm.erased_erase _ _)
      (Tm.erased_erase _ _) (by split <;> first | exact .rigid _ | exact Tm.erased_erase _ _)
      (by split <;> first | exact .rigid _ | exact Tm.erased_erase _ _)
  | .cx_case h, _, ht => KStep.join_erase_case hS h ht
  | .cx_dcase (s' := s') (as := as) (as' := as') h hd, _, ht => by
    have := KStep.join_erase_case hS h ht
    cases ht with
    | dcase _ _ _ _ _ hs =>
      have e : (Tm.case .dcase s' as').erase S = (Tm.case .dcase s' as).erase S := by
        simp only [Tm.erase]; rw [hd.erase_eq hs]
      rw [e]; exact this
  | .case (K := K) (Δ := Δ) (b := b) (tys := tys) (args := args) hf hl, _, ht => by
    cases ht with
    | case h₀ _ _ _ _ hs =>
      obtain ⟨p, D, params, fields, υs, hm, -, rfl, hυ, hb, -, -⟩ :=
        (hs _ (Alts.find?_mem K _ hf)).inv
      obtain ⟨-, hph, -, -⟩ := con_spine_split h₀ hm hυ (by simpa using hl)
      have hb' := hb.erase_scope (by decide)
      have e := erase_inst_args S id (fun _ h => h) hb' args (by simp [hph, Tele.phases_subst])
      simp only [Tm.erase, Tm.erase_apps, List.map_append]
      rw [← e]
      exact .of_PRs (.single (case_spine_PR (d := .case) hf (by simp at hl ⊢; omega)))
  | .dcase (K := K) (Δ := Δ) (b := b) (tys := tys) (args := args) hf hl, _, ht => by
    cases ht with
    | dcase h₀ _ _ _ _ hs =>
      obtain ⟨p, D, params, fields, υs, hm, -, rfl, hυ, hb, -, -⟩ :=
        (hs _ (Alts.find?_mem K _ hf)).inv
      rw [daltTele_length] at hl
      obtain ⟨-, hph, -, -⟩ := con_spine_split h₀ hm hυ (by omega)
      have hb' := hb.erase_scope (by decide)
      simp only [Tm.erase, Tm.erase_apps, List.map_append]
      have e : (b.erase S).subst (Vec.snoc (Vec.ofList ((args.map (Tm.eraseArg S)).map Prod.snd))
          .hole).toSubst = (b.subst (Vec.snoc (Vec.ofList (args.map Prod.snd))
            (Tm.refl (Tm.apps (.rigid (.con K)) (tys ++ args)))).toSubst).erase S := by
        rw [Tm.erase_subst]
        apply Tm.subst_congr
        intro i hi
        obtain ⟨p', κ', hl', hp'⟩ := hb' i hi
        rw [daltTele, Tele.append_snoc] at hl'
        cases hl' with
        | here => rfl
        | there hl'' =>
          exact toSubst_eraseArgs S (·.rel .pi) (fun x hx => by
            cases x <;> simp_all [Phase.rel, Phase.IsPrf]) _ args
            (by simp [hph, Tele.phases_rel, Tele.phases_subst]) hl'' hp'
      rw [← e]
      exact .of_PRs (.single (case_spine_PR (S := S) (d := .dcase) (pre := tys.map (Tm.eraseArg S))
        hf (by simp [daltTele_length]; omega)))
  | .defn hm hl, _, ht => by
    cases ht with
    | fn hfn hv _ =>
      obtain ⟨hfn', hbody⟩ := hS.entry hm
      obtain ⟨rfl, rfl, rfl⟩ := hS.fn_unique hfn' hfn
      have hnp : ¬ _ := (hS.entry hfn).1
      have e := erase_inst_fn S (hbody.erase_scope hnp) _ hl
      simp only [Tm.erase]
      rw [hS.fnPhases hfn, ← e]
      exact .of_PRs (.single (.defn (hS.fndef? hm) (by simp [hl])
        (PRVec.refl (Vec.erased_erase S _ _))))
  | .beta, _, ht => by
    obtain ⟨A, B, h₁, -, -⟩ := ht.app_inv
    obtain ⟨τ, hq, -, -⟩ := h₁.lam_inv
    exact absurd hq (by decide)
  | .tpush .., _, _ => .refl _
  | .cpush .., _, _ => .refl _
  | .push .., _, _ => .refl _
  | .coe .., _, _ => .refl _

/-- Reduction of the scrutinee of a type-level case expression. -/
theorem KStep.join_erase_case {S : Sig} (hS : WfSig S) {Γ : Tele} {s s' : Tm} :
    KStep S Γ s s' → ∀ {d : CaseKind} {as : Alts} {τ : Tm}, HasType S Γ .all (.case d s as) τ →
    Join S ((Tm.case d s as).erase S) ((Tm.case d s' as).erase S)
  | .kpush hγ hm _ _ ha, _, _, _, ht => kpush_case_join hS ht hγ hm ha
  | .on h, _, _, _, ht => by
    obtain ⟨κ, hs⟩ := ht.case_scrut
    simp only [Tm.erase]
    exact Join.case_scrut (Step.join_erase hS h hs) (Tm.erased_erase _ _) (Tm.erased_erase _ _)
      (Alts.erased_erase _ _)

end

end DependentCore.Evidence
