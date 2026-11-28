import DependentCore.Evidence.Meta.ParRed

/-!
# Proof variables do not survive erasure

If `t` is well-typed at a non-proof phase, then the proof variables of the
context (those bound at `prf` or `irr`) do not occur in the erasure of `t`:
they can only occur inside proofs, which erasure removes.  So the erasure of
`t` does not depend on what is substituted for them.
-/

namespace DependentCore.Evidence

/-- Every variable satisfying `P` is bound in `Γ` at a non-proof phase. -/
def EVarsOK (Γ : Tele) (P : Nat → Prop) : Prop :=
  ∀ i, P i → ∃ p κ, Lookup Γ i p κ ∧ ¬ p.IsPrf

namespace EVarsOK

theorem or {Γ : Tele} {P Q : Nat → Prop} (h₁ : EVarsOK Γ P) (h₂ : EVarsOK Γ Q) :
    EVarsOK Γ (fun i => P i ∨ Q i) :=
  fun i hi => hi.elim (h₁ i) (h₂ i)

theorem false {Γ : Tele} : EVarsOK Γ (fun _ => False) := fun _ h => h.elim

theorem under {Γ Δ : Tele} {P : Nat → Prop} (h : EVarsOK (Γ.append Δ) P) :
    EVarsOK Γ (fun i => P (i + Δ.length)) := fun i hi => by
  obtain ⟨p, κ, hl, hp⟩ := h _ hi
  obtain ⟨κ₀, hl₀, -⟩ := Lookup.append_inv Δ hl (by omega)
  exact ⟨p, κ₀, by simpa using hl₀, hp⟩

theorem under1 {Γ : Tele} {p : Phase} {κ : Tm} {P : Nat → Prop}
    (h : EVarsOK (.snoc Γ p κ) P) : EVarsOK Γ (fun i => P (i + 1)) :=
  under (Δ := .snoc .nil p κ) h

theorem mono {Γ : Tele} {P Q : Nat → Prop} (h : EVarsOK Γ P) (hQ : ∀ i, Q i → P i) :
    EVarsOK Γ Q := fun i hi => h i (hQ i hi)

/-- A proof variable is not among the variables. -/
theorem not_prf {Γ : Tele} {P : Nat → Prop} (h : EVarsOK Γ P) {i : Nat} {p : Phase} {κ : Tm}
    (hl : Lookup Γ i p κ) (hp : p.IsPrf) : ¬ P i := fun hi => by
  obtain ⟨p', κ', hl', hp'⟩ := h i hi
  obtain ⟨rfl, -⟩ := Lookup.unique hl hl'
  exact hp' hp

end EVarsOK

theorem Tele.shape_not_occ : ∀ (Δ : Tele) (i : Nat), ¬ Δ.shape.Occ i
  | .nil, _ => fun h => h
  | .snoc Δ _ _, i => fun h => by
    simp only [Tele.shape, Tele.Occ] at h
    rcases h with h | h
    · exact Tele.shape_not_occ Δ i h
    · exact h

/-! ## The phases of the arguments of a function -/

theorem Sig.fnPhases_mem : ∀ {S : Sig} {p : Phase} {F : Name} {Δ : Tele} {κ : Tm},
    .fn p F Δ κ ∈ S → ∃ p' Δ' κ', .fn p' F Δ' κ' ∈ S ∧ S.fnPhases F = Δ'.revPhases
  | [], _, _, _, _, h => nomatch h
  | e :: S, p, F, Δ, κ, h => by
    cases e with
    | fn p' F' Δ' κ' =>
      by_cases hF : F' = F
      · subst hF; exact ⟨p', Δ', κ', List.mem_cons_self, by simp [Sig.fnPhases]⟩
      · rcases List.mem_cons.1 h with e | h
        · cases e; exact absurd rfl hF
        · obtain ⟨p'', Δ'', κ'', hm, he⟩ := Sig.fnPhases_mem h
          exact ⟨p'', Δ'', κ'', List.mem_cons_of_mem _ hm, by simp [Sig.fnPhases, hF, he]⟩
    | tycon | con | fndef | ax =>
      all_goals
        rcases List.mem_cons.1 h with e | h
        · cases e
        · obtain ⟨p'', Δ'', κ'', hm, he⟩ := Sig.fnPhases_mem h
          exact ⟨p'', Δ'', κ'', List.mem_cons_of_mem _ hm, by simpa [Sig.fnPhases] using he⟩

theorem WfSig.fnPhases {S : Sig} (hS : WfSig S) {p : Phase} {F : Name} {Δ : Tele} {κ : Tm}
    (h : .fn p F Δ κ ∈ S) : S.fnPhases F = Δ.revPhases := by
  obtain ⟨p', Δ', κ', hm, he⟩ := Sig.fnPhases_mem h
  obtain ⟨-, rfl, -⟩ := hS.fn_unique h hm
  exact he

/-- The phases of the arguments, as checked, are not proof phases where the
declared phases are not. -/
def Tele.ErOK : List Phase → Tele → Prop
  | _, .nil => True
  | ps, .snoc Θ p' _ => Tele.ErOK ps.tail Θ ∧
      (match ps with
       | p :: _ => ¬ p.IsPrf → ¬ p'.IsPrf
       | [] => ¬ p'.IsPrf)

theorem Tele.erOK_rel {q : Phase} (hq : ¬ q.IsPrf) : ∀ Δ : Tele, Tele.ErOK Δ.revPhases (Δ.rel q)
  | .nil => trivial
  | .snoc Δ p _ => ⟨Tele.erOK_rel hq Δ, fun hp => Phase.rel_not_isPrf p q hp⟩

theorem AltsScope {S : Sig} {Γ : Tele} : ∀ {as : Alts},
    (∀ a ∈ as.toList, EVarsOK Γ (fun i => (Alts.erase S (.cons a .nil)).Occ i)) →
    EVarsOK Γ (fun i => (Alts.erase S as).Occ i)
  | .nil, _ => EVarsOK.false
  | .cons (.mk K Δ b) as, h => by
    have h₁ := h (.mk K Δ b) (by simp [Alts.toList])
    have h₂ := AltsScope (as := as) fun a ha => h a (by simp [Alts.toList, ha])
    simp only [Alts.erase, Alts.Occ] at h₁ ⊢
    exact EVarsOK.or (h₁.mono fun i hi => .inl hi) h₂

/-! ## The main lemma -/

mutual

theorem HasType.erase_scope {S : Sig} {Γ : Tele} {q : Phase} {t κ : Tm} :
    HasType S Γ q t κ → ¬ q.IsPrf → EVarsOK Γ (fun i => (t.erase S).Occ i)
  | .var _ hl hp, hq => fun i hi => by
    simp only [Tm.erase, Tm.Occ] at hi; subst hi
    exact ⟨_, _, hl, fun h => hq (h.of_phaseIn hp)⟩
  | .tycon _ _, _ => EVarsOK.false
  | .con _ _ _, _ => EVarsOK.false
  | .fn hm hv _, hq => by
    have hS := hv.wfCtx.wfSig
    simp only [Tm.erase, Tm.Occ]
    rw [hS.fnPhases hm]
    exact VecTy.erase_scope hv (Tele.erOK_rel hq _)
  | .app (p := p) h₁ h₂, hq => by
    simp only [Tm.erase, Tm.Occ]
    refine EVarsOK.or (h₁.erase_scope hq) ?_
    split
    · exact EVarsOK.false
    · rename_i hp; exact h₂.erase_scope (Phase.rel_not_isPrf _ _ hp)
  | .quant h₁ h₂, _ => by
    simp only [Tm.erase, Tm.Occ]
    exact EVarsOK.or (h₁.erase_scope (by decide)) (h₂.erase_scope (by decide)).under1
  | .cast h₁ _ _, hq => by
    simp only [Tm.erase]; exact h₁.erase_scope hq
  | .star _, _ => EVarsOK.false
  | .eq _, _ => EVarsOK.false
  | .lam _ h, hq => by
    simp only [Tm.erase, Tm.Occ]
    exact EVarsOK.or EVarsOK.false (h.erase_scope hq).under1
  | .case h hq' _ _ _ hs, hq => by
    simp only [Tm.erase, Tm.Occ]
    exact EVarsOK.or (h.erase_scope hq) (AltsScope (fun a ha => (hs a ha).erase_scope hq))
  | .dcase h hq' _ _ _ hs, hq => by
    simp only [Tm.erase, Tm.Occ]
    exact EVarsOK.or (h.erase_scope (Phase.rel_not_isPrf _ _ (by decide)))
      (AltsScope (fun a ha => (hs a ha).erase_scope hq))
  | .resp hq' _ _, hq => absurd hq' hq
  | .left hq' .., hq => absurd hq' hq
  | .right hq' .., hq => absurd hq' hq
  | .dom hq' _, hq => absurd hq' hq
  | .cod hq' _, hq => absurd hq' hq
  | .ax hq' _ _, hq => absurd hq' hq
  | .app_ty hq' .., hq => absurd hq' hq
  | .app_prf hq' .., hq => absurd hq' hq
  | .quant_ty hq' .., hq => absurd hq' hq
  | .quant_prf hq' .., hq => absurd hq' hq
  | .dcase_cong hq' .., hq => absurd hq' hq
  | .cast_prf hq' .., hq => absurd hq' hq
  | .inst_ty hq' .., hq => absurd hq' hq
  | .inst_prf hq' .., hq => absurd hq' hq
  | .coh hq' .., hq => absurd hq' hq
  | .step hq' .., hq => absurd hq' hq
  | .kind hq' _, hq => absurd hq' hq

theorem AltTy.erase_scope {S : Sig} {Γ : Tele} {q : Phase} {a : Alt} {υ τ : Tm} :
    AltTy S Γ q a υ τ → ¬ q.IsPrf → EVarsOK Γ (fun i => (Alts.erase S (.cons a .nil)).Occ i)
  | .alt _ _ hb _ _, hq => by
    simp only [Alts.erase, Alts.Occ, Alt.Occ, Tele.length_shape]
    refine EVarsOK.or (EVarsOK.or (fun i h => (Tele.shape_not_occ _ i h).elim) ?_) EVarsOK.false
    have := (hb.erase_scope hq).under
    simpa [Tele.length_subst] using this

theorem DAltTy.erase_scope {S : Sig} {Γ : Tele} {q : Phase} {a : Alt} {s υ τ : Tm} :
    DAltTy S Γ q a s υ τ → ¬ q.IsPrf → EVarsOK Γ (fun i => (Alts.erase S (.cons a .nil)).Occ i)
  | .dalt _ _ hb _ _, hq => by
    simp only [Alts.erase, Alts.Occ, Alt.Occ, Tele.length_shape]
    refine EVarsOK.or (EVarsOK.or (fun i h => (Tele.shape_not_occ _ i h).elim) ?_) EVarsOK.false
    exact (hb.erase_scope hq).under

theorem VecTy.erase_scope {S : Sig} {Γ : Tele} {δ : Vec} {Θ : Tele} {ps : List Phase} :
    VecTy S Γ δ Θ → Tele.ErOK ps Θ → EVarsOK Γ (fun i => (Vec.erase S ps δ).Occ i)
  | .nil _, _ => EVarsOK.false
  | .snoc hv ht, ⟨h₁, h₂⟩ => by
    simp only [Vec.erase, Vec.Occ]
    refine EVarsOK.or (hv.erase_scope h₁) ?_
    rcases ps with _ | ⟨p, ps⟩
    · exact ht.erase_scope h₂
    · simp only
      split
      · exact EVarsOK.false
      · rename_i hp; exact ht.erase_scope (h₂ hp)

end

end DependentCore.Evidence
