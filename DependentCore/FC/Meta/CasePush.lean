import DependentCore.FC.Meta.Lift

/-!
# GHC Core: typing of the reduct of `S_CasePush`

Pushing a coercion `γ : T τ̄ ~R T τ̄'` into the arguments of a data constructor
gives a well-typed application of the constructor at `T τ̄'`.
-/

set_option linter.unusedSimpArgs false

namespace DependentCore.FC

variable {S : Sig}

/-! ## Telescopes of type variables -/

theorem Tm.shift_subst_take (t : Tm) {vs : List Tm} {i j : Nat} (h : j + i + 1 = vs.length) :
    (t.shift (i + 1)).subst (substOfList vs) = t.subst (substOfList (vs.take j)) := by
  have := substOfList_shift_take h
  simp only [Tm.shift, Tm.subst_ren, Function.comp_def, this]

theorem AppK.kinds_unique {ts : Tms} {κs κs' : List Tm} {K κ κ' : Tm} :
    AppK ts κs K κ → AppK ts κs' K κ' → κs = κs'
  | .nil, h => by cases h; rfl
  | .arrow h₁, h => by cases h with | arrow h₂ => rw [h₁.kinds_unique h₂]
  | .forAll h₁, h => by cases h with | forAll h₂ => rw [h₁.kinds_unique h₂]

theorem TysK.get {Γ : Ctx} : ∀ {ts : Tms} {κs : List Tm}, TysK S Γ ts κs →
    ∀ {i : Nat} {t κ : Tm}, ts.get? i = some t → κs[i]? = some κ → TyK S Γ t κ
  | _, _, .nil, _, _, _, h, _ => nomatch h
  | _, _, .cons h _, 0, _, _, ht, hκ => by
    simp only [Tms.get?, Option.some.injEq, List.getElem?_cons_zero] at ht hκ
    subst ht hκ; exact h
  | _, _, .cons _ hs, i + 1, _, _, ht, hκ => hs.get ht (by simpa using hκ)

theorem TysK.length {Γ : Ctx} : ∀ {ts : Tms} {κs : List Tm}, TysK S Γ ts κs → κs.length = ts.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [Tms.length, hs.length]

theorem Tms.get?_ofList : ∀ (ts : List Tm) (i : Nat), (Tms.ofList ts).get? i = ts[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ts, i + 1 => Tms.get?_ofList ts i

theorem SubstOkTy.prefix {Γ Δ Γ' : Ctx} {σ : Nat → Tm} (h : SubstOkTy S Γ σ (Δ ++ Γ')) :
    SubstOkTy S Γ σ Δ := by
  intro i e he Θ
  have hi : i < Δ.length := (Ctx.varEntry_isSome_iff Δ i).1 (by simp [he])
  exact h i e (by rw [Ctx.varEntry_append_lt _ _ hi, he]) Θ

/-- A telescope of type variables, instantiated by types of the instantiated
kinds. -/
theorem SubstOkTy.ofKinds (hS : WfSig S) {Γ : Ctx} (Δ vs : List Tm) (hlen : vs.length = Δ.length)
    (h : ∀ (j : Nat) (κ v : Tm), Δ[j]? = some κ → vs[j]? = some v →
      TyK S Γ v (κ.subst (substOfList (vs.take j)))) :
    SubstOkTy S Γ (substOfList vs) (Δ.map Entry.ty).reverse := by
  have := SubstOk.telescope (S := S) (Γ := Γ) (Δ.map Entry.ty) vs (by simpa using hlen)
    (fun j e v he hv Θ => by
      simp only [List.getElem?_map, Option.map_eq_some_iff] at he
      obtain ⟨κ, hκ, rfl⟩ := he
      have hk := (h j κ v hκ hv).weaken hS Θ
      exact hk)
  exact this.toTy.prefix

theorem Ctx.varEntry_reverse_map (L : List Tm) {k : Nat} (hk : k < L.length) :
    Ctx.varEntry (L.map Entry.ty).reverse (L.length - 1 - k) =
      some (.ty ((L[k]).shift (L.length - k))) := by
  rw [Ctx.varEntry_lt _ _ (by simp; omega)]
  have e : L.length - 1 - (L.length - 1 - k) = k := by omega
  simp only [List.getElem_reverse, List.getElem_map, List.length_map, e, Entry.shift_def]
  congr 3; omega

theorem TyK.inv_var {Γ : Ctx} {i : Nat} {κ : Tm} (h : TyK S Γ (.var i) κ) :
    Γ.varEntry i = some (.ty κ) := by
  cases h with
  | var h => exact h

theorem Tm.boundVars_getElem (n k a : Nat) (h : a < n) :
    (Tm.boundVars n k)[a]'(by simp [Tm.boundVars]; omega) = .var (n - 1 - a + k) := by
  simp [Tm.boundVars, List.getElem_reverse]

/-- The universal type arguments of a data constructor have the instantiated
kinds of its universals. -/
theorem univ_kinds (hS : WfSig S) {Γ : Ctx} {d : DataConInfo} {ts' : List Tm} {κ : Tm}
    (hok : d.Ok S) (h : TyK S Γ (.tyConApp (.alg d.tycon) (Tms.ofList ts')) κ)
    (hlen : ts'.length = d.univs.length) :
    ∀ (a : Nat) (x κa : Tm), ts'[a]? = some x → d.univs[a]? = some κa →
      TyK S Γ x (κa.subst (substOfList (ts'.take a))) := by
  intro a x κa hx hκa
  have ha : a < d.univs.length := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨κs_b, hT, -, hbs, hkb⟩ := hok.result.inv_tyConApp
  obtain ⟨κs', -, -, hts', hk'⟩ := h.inv_tyConApp
  have hkb' := hkb.subst (substOfList ts')
  rw [(hS.tyConKind_closed hT).subst_closed, ← Tms.ofList_map_subst] at hkb'
  have hbv : (Tm.boundVars d.univs.length 0).map (·.subst (substOfList ts')) = ts' := by
    have := Tm.boundVars_subst (ts := ts') (ss := [])
    simpa [hlen] using this
  rw [hbv] at hkb'
  have he := hk'.kinds_unique hkb'
  have hlb := hbs.length
  rw [Tms.length_ofList] at hlb
  simp only [Tm.boundVars, List.length_map, List.length_reverse, List.length_range] at hlb
  have hka : κs_b[a]? = some (κs_b[a]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hx' := hts'.get (i := a) (by rw [Tms.get?_ofList]; exact hx)
    (κ := (κs_b[a]'(by omega)).subst (substOfList ts')) (by rw [he]; simp [hka])
  have hbva := hbs.get (i := a) (t := .var (d.univs.length - 1 - a))
    (by rw [Tms.get?_ofList, List.getElem?_eq_getElem (by simp [Tm.boundVars]; omega),
      Tm.boundVars_getElem _ _ _ ha]; rfl) hka
  have hv := hbva.inv_var
  have hL := Ctx.varEntry_reverse_map d.univs ha
  simp only [DataConInfo.exCtx, List.take_zero, List.append_nil] at hv
  rw [hL] at hv
  simp only [Option.some.injEq, Entry.ty.injEq] at hv
  rw [← hv] at hx'
  rw [show d.univs.length - a = d.univs.length - 1 - a + 1 by omega,
    Tm.shift_subst_take _ (j := a) (by omega)] at hx'
  have hκ' : d.univs[a] = κa := by
    rw [List.getElem?_eq_getElem ha] at hκa; exact Option.some.inj hκa
  rwa [hκ'] at hx'

/-! ## The lifting context of `S_CasePush` -/

theorem univRoles_getElem (S : Sig) (d : DataConInfo) {a : Nat} (ha : a < d.univs.length) :
    (univRoles S d)[d.univs.length - 1 - a]? = some (S.roleAt .rep (.alg d.tycon) a) := by
  rw [univRoles, List.getElem?_eq_getElem (by simp; omega)]
  simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range, Option.some.injEq]
  congr 1; omega

theorem univCos_getElem (S : Sig) (d : DataConInfo) (γ : Tm) {a : Nat} (ha : a < d.univs.length) :
    (univCos S d γ)[d.univs.length - 1 - a]? =
      some (.nth (S.roleAt .rep (.alg d.tycon) a) a γ) := by
  rw [univCos, List.getElem?_eq_getElem (by simp; omega)]
  simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range, Option.some.injEq]
  have e : d.univs.length - 1 - (d.univs.length - 1 - a) = a := by omega
  simp only [e]

@[simp] theorem univRoles_length (S : Sig) (d : DataConInfo) :
    (univRoles S d).length = d.univs.length := by simp [univRoles]

@[simp] theorem univCos_length (S : Sig) (d : DataConInfo) (γ : Tm) :
    (univCos S d γ).length = d.univs.length := by simp [univCos]

/-- The coercions between the universal type arguments. -/
theorem univ_hψ {Γ : Ctx} {d : DataConInfo} {γ κ₀ κ : Tm} {ts ts' : List Tm}
    (hts : ts.length = d.univs.length) (hts' : ts'.length = d.univs.length)
    (hγ : CoTy S Γ .rel γ (.tyConApp (.alg d.tycon) (Tms.ofList ts)) κ₀ .rep κ
      (.tyConApp (.alg d.tycon) (Tms.ofList ts')))
    (hk : ∀ (a : Nat) (x κa : Tm), ts[a]? = some x → d.univs[a]? = some κa →
      TyK S Γ x (κa.subst (substOfList (ts.take a))))
    (hk' : ∀ (a : Nat) (x κa : Tm), ts'[a]? = some x → d.univs[a]? = some κa →
      TyK S Γ x (κa.subst (substOfList (ts'.take a)))) :
    ∀ i K R₀, (d.exCtx 0).varEntry i = some (.ty K) → (d.roles S 0)[i]? = some R₀ → R₀ ≠ .ph →
      ∃ γ', (univCos S d γ)[i]? = some γ' ∧
        CoTy S Γ .rel γ' (substOfList ts i) (K.subst (substOfList ts)) R₀
          (K.subst (substOfList ts')) (substOfList ts' i) := by
  intro i K R₀ hK hR hph
  have hi : i < d.univs.length := by
    have := (Ctx.varEntry_isSome_iff (d.exCtx 0) i).1 (by rw [hK]; rfl)
    simpa [DataConInfo.exCtx] using this
  obtain ⟨a, ha, rfl⟩ : ∃ a, a < d.univs.length ∧ i = d.univs.length - 1 - a :=
    ⟨d.univs.length - 1 - i, by omega, by omega⟩
  have hL := Ctx.varEntry_reverse_map d.univs ha
  simp only [DataConInfo.exCtx, List.take_zero, List.append_nil] at hK
  rw [hL] at hK
  simp only [Option.some.injEq, Entry.ty.injEq] at hK
  subst hK
  simp only [DataConInfo.roles, List.replicate_zero, List.nil_append] at hR
  rw [univRoles_getElem S d ha, Option.some.injEq] at hR
  subst hR
  refine ⟨_, univCos_getElem S d γ ha, ?_⟩
  have hx : ts[a]? = some (ts[a]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hx' : ts'[a]? = some (ts'[a]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hκ : d.univs[a]? = some (d.univs[a]) := List.getElem?_eq_getElem ha
  have e₁ : substOfList ts (d.univs.length - 1 - a) = ts[a]'(by omega) := by
    rw [substOfList_lt (by omega)]; congr 1; omega
  have e₂ : substOfList ts' (d.univs.length - 1 - a) = ts'[a]'(by omega) := by
    rw [substOfList_lt (by omega)]; congr 1; omega
  rw [e₁, e₂, show d.univs.length - a = d.univs.length - 1 - a + 1 by omega,
    Tm.shift_subst_take _ (j := a) (by omega), Tm.shift_subst_take _ (j := a) (by omega)]
  exact .nthTyCon hγ (by decide) (by simp [Tms.length_ofList, hts, hts'])
    (by rw [Tms.get?_ofList]; exact hx) (by rw [Tms.get?_ofList]; exact hx')
    (hk a _ _ hx hκ) (hk' a _ _ hx' hκ) rfl

/-! ## The existential type arguments -/

theorem substOfList_snoc_zero (L : List Tm) (x : Tm) : substOfList (L ++ [x]) 0 = x := by
  simp [substOfList]

theorem substOfList_snoc_succ (L : List Tm) (x : Tm) (i : Nat) :
    substOfList (L ++ [x]) (i + 1) = substOfList L i := by
  simp only [substOfList, List.length_append, List.length_singleton]
  by_cases h : i < L.length
  · rw [dif_pos (by omega), dif_pos h, List.getElem_append_left (by omega)]; congr 1; omega
  · rw [dif_neg (by omega), dif_neg h]; congr 1; omega

theorem DataConInfo.exCtx_succ (d : DataConInfo) {j : Nat} (hj : j < d.exs.length) :
    d.exCtx (j + 1) = .ty d.exs[j] :: d.exCtx j := by
  simp only [DataConInfo.exCtx]
  rw [List.take_succ_eq_append_getElem hj, ← List.append_assoc, List.map_append,
    List.reverse_append]
  rfl

theorem DataConInfo.roles_succ (S : Sig) (d : DataConInfo) (j : Nat) :
    d.roles S (j + 1) = .nom :: d.roles S j := by
  simp [DataConInfo.roles, List.replicate_succ]

/-- The invariant of the existential type arguments after `j` steps of
`pushExs`. -/
structure ExInv (S : Sig) (Γ : Ctx) (d : DataConInfo) (γ : Tm) (ts ts' ss : List Tm) (j : Nat) :
    Prop where
  len₁ : (pushExs S d γ ts ts' ss j).1.length = j
  len₂ : (pushExs S d γ ts ts' ss j).2.length = j
  kinds : ∀ (j' : Nat) (x κ : Tm), (pushExs S d γ ts ts' ss j).2[j']? = some x →
    d.exs[j']? = some κ →
    TyK S Γ x (κ.subst (substOfList (ts' ++ (pushExs S d γ ts ts' ss j).2.take j')))
  hψ : ∀ i K R₀, (d.exCtx j).varEntry i = some (.ty K) → (d.roles S j)[i]? = some R₀ →
    R₀ ≠ .ph → ∃ γ', ((pushExs S d γ ts ts' ss j).1 ++ univCos S d γ)[i]? = some γ' ∧
      CoTy S Γ .rel γ' (substOfList (ts ++ ss.take j) i) (K.subst (substOfList (ts ++ ss.take j)))
        R₀ (K.subst (substOfList (ts' ++ (pushExs S d γ ts ts' ss j).2)))
        (substOfList (ts' ++ (pushExs S d γ ts ts' ss j).2) i)

/-- Instantiating the universals and the first `j` existentials. -/
theorem SubstOkTy.exCtx (hS : WfSig S) {Γ : Ctx} {d : DataConInfo} {ts xs : List Tm} {j : Nat}
    (hj : j ≤ d.exs.length) (hts : ts.length = d.univs.length) (hxs : xs.length = j)
    (hk : ∀ (a : Nat) (x κa : Tm), ts[a]? = some x → d.univs[a]? = some κa →
      TyK S Γ x (κa.subst (substOfList (ts.take a))))
    (hex : ∀ (j' : Nat) (x κ : Tm), xs[j']? = some x → d.exs[j']? = some κ →
      TyK S Γ x (κ.subst (substOfList (ts ++ xs.take j')))) :
    SubstOkTy S Γ (substOfList (ts ++ xs)) (d.exCtx j) := by
  apply SubstOkTy.ofKinds hS (d.univs ++ d.exs.take j) (ts ++ xs) (by simp; omega)
  intro k κ v hκ hv
  rcases Nat.lt_or_ge k d.univs.length with hk' | hk'
  · rw [List.getElem?_append_left hk'] at hκ
    rw [List.getElem?_append_left (by omega)] at hv
    rw [List.take_append_of_le_length (by omega)]
    exact hk k v κ hv hκ
  · obtain ⟨j', rfl⟩ : ∃ j', k = d.univs.length + j' := ⟨k - d.univs.length, by omega⟩
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hκ
    rw [List.getElem?_append_right (by omega), hts, Nat.add_sub_cancel_left] at hv
    have hj' : j' < j := by
      have := (List.getElem?_eq_some_iff.1 hv).1; omega
    rw [List.getElem?_take, if_pos hj'] at hκ
    rw [← hts, List.take_append]
    simp only [List.take_of_length_le (show ts.length ≤ ts.length + j' by omega), Nat.add_sub_cancel_left]
    exact hex j' v κ hv hκ

theorem exInv (hS : WfSig S) {Γ : Ctx} {d : DataConInfo} {γ κ₀ κ : Tm} {ts ts' ss : List Tm}
    (hok : d.Ok S) (hts : ts.length = d.univs.length) (hts' : ts'.length = d.univs.length)
    (hss : ss.length = d.exs.length)
    (hγ : CoTy S Γ .rel γ (.tyConApp (.alg d.tycon) (Tms.ofList ts)) κ₀ .rep κ
      (.tyConApp (.alg d.tycon) (Tms.ofList ts')))
    (hk : ∀ (a : Nat) (x κa : Tm), ts[a]? = some x → d.univs[a]? = some κa →
      TyK S Γ x (κa.subst (substOfList (ts.take a))))
    (hk' : ∀ (a : Nat) (x κa : Tm), ts'[a]? = some x → d.univs[a]? = some κa →
      TyK S Γ x (κa.subst (substOfList (ts'.take a))))
    (hex : ∀ (j : Nat) (x κ : Tm), ss[j]? = some x → d.exs[j]? = some κ →
      TyK S Γ x (κ.subst (substOfList (ts ++ ss.take j)))) :
    ∀ j, j ≤ d.exs.length → ExInv S Γ d γ ts ts' ss j
  | 0, _ => by
    refine ⟨rfl, rfl, fun _ _ _ h => by simp [pushExs] at h, ?_⟩
    have := univ_hψ hts hts' hγ hk hk'
    simpa [pushExs] using this
  | j + 1, hj => by
    have ih := exInv hS hok hts hts' hss hγ hk hk' hex j (by omega)
    have hjm : j < d.exs.length := by omega
    have hssj : j < ss.length := by omega
    have hσ₁ : SubstOkTy S Γ (substOfList (ts ++ ss.take j)) (d.exCtx j) :=
      SubstOkTy.exCtx hS (by omega) hts (by simp; omega) hk (fun j' x κ hx hκ => by
        rw [List.getElem?_take] at hx
        split at hx
        · rw [List.take_take, Nat.min_eq_left (by omega)]; exact hex j' x κ hx hκ
        · simp at hx)
    have hσ₂ := SubstOkTy.exCtx hS (by omega) hts' ih.len₂ hk' ih.kinds
    have hκj : d.exs[j]? = some d.exs[j] := List.getElem?_eq_getElem hjm
    have hη := lift_typing hS hσ₁ hσ₂ ih.hψ (hok.exs j _ hκj) (hok.exs_lift j _ hκj) (by decide)
    simp only [Tm.star_subst] at hη
    have hsj : ss[j]? = some ss[j] := List.getElem?_eq_getElem hssj
    have hsk := hex j _ _ hsj hκj
    have unfold : pushExs S d γ ts ts' ss (j + 1) =
        (.greflCo .nom ss[j] (lift S (d.roles S j) ((pushExs S d γ ts ts' ss j).1 ++ univCos S d γ)
          (substOfList (ts ++ ss.take j)) (substOfList (ts' ++ (pushExs S d γ ts ts' ss j).2))
          .nom d.exs[j]) :: (pushExs S d γ ts ts' ss j).1,
         (pushExs S d γ ts ts' ss j).2 ++ [.castTy ss[j] (lift S (d.roles S j)
          ((pushExs S d γ ts ts' ss j).1 ++ univCos S d γ) (substOfList (ts ++ ss.take j))
          (substOfList (ts' ++ (pushExs S d γ ts ts' ss j).2)) .nom d.exs[j])]) := by
      simp only [pushExs, DataConInfo.roles, List.getD_eq_getElem?_getD, hκj, hsj, Option.getD_some]
    generalize hηdef : lift S (d.roles S j) ((pushExs S d γ ts ts' ss j).1 ++ univCos S d γ)
      (substOfList (ts ++ ss.take j)) (substOfList (ts' ++ (pushExs S d γ ts ts' ss j).2))
      .nom d.exs[j] = η at hη unfold
    have htake : ss.take (j + 1) = ss.take j ++ [ss[j]] := List.take_succ_eq_append_getElem hssj
    refine ⟨by rw [unfold]; simp [ih.len₁], by rw [unfold]; simp [ih.len₂], ?_, ?_⟩
    · intro j' x κ hx hκ
      rw [unfold] at hx ⊢
      simp only at hx ⊢
      rcases Nat.lt_or_ge j' j with hlt | hge
      · rw [List.getElem?_append_left (by rw [ih.len₂]; exact hlt)] at hx
        rw [List.take_append_of_le_length (by rw [ih.len₂]; omega)]
        exact ih.kinds j' x κ hx hκ
      · have hlt' : j' < j + 1 := by
          have := (List.getElem?_eq_some_iff.1 hx).1
          simpa [ih.len₂] using this
        obtain rfl : j' = j := by omega
        rw [List.getElem?_append_right (by rw [ih.len₂]; omega), ih.len₂, Nat.sub_self] at hx
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        rw [hκj, Option.some.injEq] at hκ
        subst hκ
        rw [List.take_append_of_le_length (by rw [ih.len₂]; omega),
          List.take_of_length_le (by rw [ih.len₂]; omega)]
        exact .castTy hsk hη.toIrr
    · intro i K R₀ hK hR hph
      rw [unfold]
      simp only
      rw [DataConInfo.exCtx_succ d hjm] at hK
      rw [DataConInfo.roles_succ] at hR
      rw [htake, ← List.append_assoc, ← List.append_assoc]
      cases i with
      | zero =>
        simp only [Ctx.varEntry_cons_zero, Option.some.injEq, Entry.shift_def, Entry.ty.injEq] at hK
        subst hK
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hR
        subst hR
        refine ⟨_, rfl, ?_⟩
        rw [substOfList_snoc_zero, substOfList_snoc_zero]
        have e₁ := Tm.shift_subst_append d.exs[j] (ts ++ ss.take j) [ss[j]]
        have e₂ := Tm.shift_subst_append d.exs[j] (ts' ++ (pushExs S d γ ts ts' ss j).2)
          [.castTy ss[j] η]
        simp only [List.length_singleton] at e₁ e₂
        rw [e₁, e₂]
        exact .greflCo hsk hη
      | succ i =>
        rw [Ctx.varEntry_cons_succ] at hK
        obtain ⟨e₀, he₀, h₀⟩ := Option.map_eq_some_iff.1 hK
        cases e₀ <;> simp [Entry.shift_def] at h₀
        rename_i K'
        subst h₀
        simp only [List.getElem?_cons_succ] at hR
        obtain ⟨γ', hγ', hco⟩ := ih.hψ i K' R₀ he₀ hR hph
        refine ⟨γ', by simpa using hγ', ?_⟩
        rw [substOfList_snoc_succ, substOfList_snoc_succ]
        have e₁ := Tm.shift_subst_append K' (ts ++ ss.take j) [ss[j]]
        have e₂ := Tm.shift_subst_append K' (ts' ++ (pushExs S d γ ts ts' ss j).2)
          [.castTy ss[j] η]
        simp only [List.length_singleton] at e₁ e₂
        rw [e₁, e₂]
        exact hco

/-! ## The fields -/

theorem pushFields_ok (hS : WfSig S) {Γ : Ctx} {d : DataConInfo} {O : List Role} {ψ : List Tm}
    {σ₁ σ₂ : Nat → Tm} (hσ₁ : SubstOkTy S (Ctx.reset Γ) σ₁ (d.exCtx d.exs.length))
    (hσ₂ : SubstOkTy S (Ctx.reset Γ) σ₂ (d.exCtx d.exs.length))
    (hO : O = DataConInfo.roles S d d.exs.length)
    (hψ : ∀ i K R₀, (d.exCtx d.exs.length).varEntry i = some (.ty K) → O[i]? = some R₀ →
      R₀ ≠ .ph → ∃ γ, ψ[i]? = some γ ∧
        CoTy S (Ctx.reset Γ) .rel γ (σ₁ i) (K.subst σ₁) R₀ (K.subst σ₂) (σ₂ i)) :
    ∀ {fs : List Field} {es : List Tm}, FieldsOk S (Ctx.reset Γ) σ₁ fs es →
      (∀ f ∈ fs, FieldWf S d f) →
      FieldsOk S (Ctx.reset Γ) σ₂ fs ((fs.zip es).map fun p => pushField S O ψ σ₁ σ₂ p.1 p.2)
  | _, _, .nil, _ => .nil
  | _, _, .tm (l := l) (t := t) he hs, hf => by
    obtain ⟨ht, hl⟩ : FieldWf S d (.tm l t) := hf _ (by simp)
    subst hO
    have hlift := lift_typing hS hσ₁ hσ₂ hψ ht hl (by decide)
    simp only [Tm.typeOf_subst] at hlift
    refine .tm ?_ (pushFields_ok hS hσ₁ hσ₂ rfl hψ hs fun f hf' => hf f (by simp [hf']))
    simp only [pushField]
    rw [Ctx.reset_reset]
    exact .cast he hlift
  | _, _, .co (φ := φ) (g := g) hφ hg hs, hf => by
    obtain ⟨κa, κb, a, b, rfl, hφk, ha, hb⟩ : FieldWf S d (.co φ) := hf _ (by simp)
    subst hO
    obtain ⟨-, hκa, hκb, hta, htb⟩ := hφk.inv_eqTy
    have la := lift_typing hS hσ₁ hσ₂ hψ hta ha (by decide)
    have lb := lift_typing hS hσ₁ hσ₂ hψ htb hb (by decide)
    simp only [Tm.eqTy_subst, Tm.eqTy, Tm.coParts?, Option.some.injEq, Prod.mk.injEq] at hφ
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hφ
    refine .co (φ := Tm.eqTy κa κb a b) rfl ?_
      (pushFields_ok hS hσ₁ hσ₂ rfl hψ hs fun f hf' => hf f (by simp [hf']))
    exact .trans (.trans (.sym la) hg) lb

/-! ## `S_CasePush` -/

theorem Tms.toList_append : ∀ (ts ts' : Tms), (ts.append ts').toList = ts.toList ++ ts'.toList
  | .nil, _ => rfl
  | .cons _ ts, ts' => by simp [Tms.append, Tms.toList, Tms.toList_append ts ts']

theorem Tms.ofList_append : ∀ (l₁ l₂ : List Tm), Tms.ofList (l₁ ++ l₂) = (Tms.ofList l₁).append (Tms.ofList l₂)
  | [], _ => rfl
  | _ :: l₁, l₂ => by simp [Tms.ofList, Tms.append, Tms.ofList_append l₁ l₂]

theorem conArgList_toList (ts ss es : List Tm) :
    (conArgList ts ss es).toList = ts.map .type ++ ss.map .type ++ es := by
  simp [conArgList, Tms.toList_append, Tms.toList_ofList]

theorem casePushArgs_eq (S : Sig) (d : DataConInfo) (γ : Tm) {ts ss es ts' : List Tm}
    (hts : ts.length = d.univs.length) (hss : ss.length = d.exs.length) :
    casePushArgs S d (conArgList ts ss es).toList γ ts' =
      ts'.map .type ++ (pushExs S d γ ts ts' ss d.exs.length).2.map .type ++
        (d.fields.zip es).map fun p =>
          pushField S (DataConInfo.roles S d d.exs.length)
            ((pushExs S d γ ts ts' ss d.exs.length).1 ++ univCos S d γ)
            (substOfList (ts ++ ss)) (substOfList (ts' ++ (pushExs S d γ ts ts' ss d.exs.length).2))
            p.1 p.2 := by
  have h₁ : ((ts.map Tm.type ++ ss.map Tm.type ++ es).take d.univs.length).map Tm.argOf = ts := by
    rw [List.append_assoc, List.take_append_of_le_length (by simp [hts]),
      List.take_of_length_le (by simp [hts])]
    simp [Function.comp_def, Tm.argOf]
  have h₂ : (((ts.map Tm.type ++ ss.map Tm.type ++ es).drop d.univs.length).take
      d.exs.length).map Tm.argOf = ss := by
    rw [List.append_assoc, List.drop_append_of_le_length (by simp [hts]),
      List.drop_of_length_le (by simp [hts]), List.nil_append,
      List.take_append_of_le_length (by simp [hss]), List.take_of_length_le (by simp [hss])]
    simp [Function.comp_def, Tm.argOf]
  have h₃ : (ts.map Tm.type ++ ss.map Tm.type ++ es).drop (d.univs.length + d.exs.length) = es := by
    rw [List.drop_append]
    simp [hts, hss]
  simp only [casePushArgs, conArgList_toList, h₁, h₂, h₃, DataConInfo.roles]

/-- The reduct of `S_CasePush` is well-typed. -/
theorem case_push (hS : WfSig S) {Γ : Ctx} {K : Name} {d : DataConInfo} {args : Tms} {γ s : Tm}
    {ts' : List Tm} (hΓ : WfCtx S (Ctx.reset Γ)) (hd : S.datacon K = some d)
    (hlen : args.length = d.univs.length + d.arity)
    (hs : s = .tyConApp (.alg d.tycon) (Tms.ofList ts')) (hts' : ts'.length = d.univs.length)
    (h : HasType S (Ctx.reset Γ) (.cast (Tms.apps (.con K) args) γ) s) :
    HasType S (Ctx.reset Γ) (Tms.apps (.con K) (Tms.ofList (casePushArgs S d args.toList γ ts'))) s := by
  cases h with
  | cast hv hγ =>
  rw [Ctx.reset_reset] at hv
  obtain ⟨ts, ss, es, rfl, hca, rfl⟩ := hv.inv_conApp hS hd hlen
  have hok := hS.datacon_ok _ _ hd
  obtain ⟨-, hsk, -, -⟩ := hγ.regular hS hΓ
  subst hs
  have hk' := univ_kinds hS hok hsk hts'
  have hinv := exInv hS hok hca.univs_length hts' hca.exs_length hγ hca.univs hk' hca.exs
    d.exs.length (Nat.le_refl _)
  rw [casePushArgs_eq S d γ hca.univs_length hca.exs_length, List.append_assoc,
    Tms.ofList_append, Tms.ofList_append]
  have hσ₁ := SubstOkTy.exCtx (j := d.exs.length) hS (Nat.le_refl _) hca.univs_length hca.exs_length
    hca.univs (fun j' x κ hx hκ => by
      have := hca.exs j' x κ hx hκ; exact this)
  have hσ₂ := SubstOkTy.exCtx (j := d.exs.length) hS (Nat.le_refl _) hts' hinv.len₂ hk' hinv.kinds
  have hψ := hinv.hψ
  rw [List.take_of_length_le (by rw [hca.exs_length]; exact Nat.le_refl _)] at hψ
  have hf := pushFields_ok hS hσ₁ hσ₂ rfl hψ hca.fields hok.fields
  exact HasType.conApp hS hd ⟨hts', hinv.len₂, hk', hinv.kinds, hf⟩

end DependentCore.FC
