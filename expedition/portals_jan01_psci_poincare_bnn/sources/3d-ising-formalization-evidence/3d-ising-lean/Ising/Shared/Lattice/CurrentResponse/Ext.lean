import Ising.Shared.Lattice.CurrentResponse.Pivot

/-!
# Random-current responses: sub-graphs and one-bond insertion (stage U5, infrastructure)

* Extension by zero of a current on `E₁ ⊆ E` (`bubbleRestrict E₁ E`): it keeps the weight, the
  sources and the traced graph (`curResp_currentWeight_ext`, `curResp_currentSources_ext`,
  `curResp_currentGraph_ext`).
* `curResp_dcw_restrict`, `curResp_dcw_erase`: the double-current weight of an event on which
  the bonds of `E \ E₁` are closed is the double-current weight on `E₁`. In particular
  `W_E^{A,B}[e closed ∧ P] = W_{E \ e}^{A,B}[P]`.
* `curResp_sum_spin_exp_eq`: the random-current expansion `Σ_σ σ_A e^{Σ J σ} = 2^{|V|} Z_A` for
  couplings of any sign (absolute convergence).
* `curResp_currentSum_insert`: one-bond insertion `Z_A(E) = cosh J_e Z_A(E \ e) +
  sinh J_e Z_{A Δ e}(E \ e)`, for a coupling `J_e` of any sign.
-/

open Filter Topology Finset

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-! ### Extension by zero -/

/-- Restricting the extension by zero gives back the current. -/
theorem curResp_restrict_ext (E₁ E : Finset (Sym2 V)) (h : E₁ ⊆ E) (r : E₁ → ℕ) :
    bubbleRestrict E E₁ (bubbleRestrict E₁ E r) = r := by
  funext e
  simp only [bubbleRestrict, bubbleVal_of_mem E _ (h e.2), bubbleVal_coe]

/-- The extension by zero vanishes on the complementary bonds. -/
theorem curResp_restrict_ext_sdiff (E₁ E : Finset (Sym2 V)) (r : E₁ → ℕ) :
    bubbleRestrict E (E \ E₁) (bubbleRestrict E₁ E r) = 0 := by
  funext e
  have he := Finset.mem_sdiff.1 e.2
  simp only [bubbleRestrict, bubbleVal_of_mem E _ he.1, Pi.zero_apply]
  exact bubbleVal_of_notMem E₁ r he.2

/-- The extension by zero has the same weight. -/
theorem curResp_currentWeight_ext (E₁ E : Finset (Sym2 V)) (h : E₁ ⊆ E) (J : Sym2 V → ℝ)
    (r : E₁ → ℕ) : currentWeight E J (bubbleRestrict E₁ E r) = currentWeight E₁ J r := by
  rw [bubble_currentWeight_restrict E E₁ h, curResp_restrict_ext E₁ E h,
    curResp_restrict_ext_sdiff]
  simp [currentWeight]

/-- The extension by zero has the same sources. -/
theorem curResp_currentSources_ext (E₁ E : Finset (Sym2 V)) (h : E₁ ⊆ E) (r : E₁ → ℕ) :
    currentSources E (bubbleRestrict E₁ E r) = currentSources E₁ r := by
  rw [bubble_currentSources_restrict E E₁ h, curResp_restrict_ext E₁ E h,
    curResp_restrict_ext_sdiff, currentSources_zero, ← Set.bot_eq_empty, symmDiff_bot]

/-- The extension by zero traces the same graph. -/
theorem curResp_currentGraph_ext (E₁ E : Finset (Sym2 V)) (h : E₁ ⊆ E) (r : E₁ → ℕ) :
    currentGraph E (bubbleRestrict E₁ E r) = currentGraph E₁ r := by
  unfold currentGraph
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨he, hpos⟩
    have hpos' : 0 < bubbleVal E₁ r e := hpos
    have he₁ := mem_of_bubbleVal_pos E₁ r hpos'
    rw [bubbleVal_of_mem E₁ r he₁] at hpos'
    exact ⟨he₁, hpos'⟩
  · rintro ⟨he₁, hpos⟩
    refine ⟨h he₁, ?_⟩
    change 0 < bubbleVal E₁ r e
    rw [bubbleVal_of_mem E₁ r he₁]
    exact hpos

/-- The extension by zero is additive. -/
theorem curResp_ext_add (E₁ E : Finset (Sym2 V)) (r₁ r₂ : E₁ → ℕ) :
    bubbleRestrict E₁ E (r₁ + r₂) = bubbleRestrict E₁ E r₁ + bubbleRestrict E₁ E r₂ := by
  funext e
  simp only [bubbleRestrict, bubbleVal, Pi.add_apply]
  split_ifs <;> simp

/-- A current vanishing outside `E₁` is the extension by zero of its restriction. -/
theorem curResp_ext_restrict (E₁ E : Finset (Sym2 V)) (n : E → ℕ)
    (hn : ∀ e : E, (e : Sym2 V) ∉ E₁ → n e = 0) :
    bubbleRestrict E₁ E (bubbleRestrict E E₁ n) = n := by
  funext e
  by_cases he : (e : Sym2 V) ∈ E₁
  · simp only [bubbleRestrict, bubbleVal_of_mem E₁ _ he, bubbleVal_coe]
  · simp only [bubbleRestrict, bubbleVal_of_notMem E₁ _ he]
    exact (hn e he).symm

/-- The extension by zero is injective. -/
theorem curResp_ext_injective (E₁ E : Finset (Sym2 V)) (h : E₁ ⊆ E) :
    Function.Injective (bubbleRestrict E₁ E) := fun r r' hr ↦ by
  rw [← curResp_restrict_ext E₁ E h r, ← curResp_restrict_ext E₁ E h r', hr]

omit [DecidableEq V] in
/-- The bonds of a traced graph belong to the bond set. -/
theorem curResp_mem_of_mem_edgeSet (E : Finset (Sym2 V)) (n : E → ℕ) {e : Sym2 V}
    (he : e ∈ (currentGraph E n).edgeSet) : e ∈ E := by
  rw [currentGraph, SimpleGraph.edgeSet_fromEdgeSet] at he
  exact he.1.1

omit [DecidableEq V] in
/-- A non-diagonal bond with a positive current is a bond of the traced graph. -/
theorem curResp_mem_edgeSet_of_pos (E : Finset (Sym2 V)) (n : E → ℕ) (e : E)
    (hd : ¬ (e : Sym2 V).IsDiag) (hpos : 0 < n e) : (e : Sym2 V) ∈ (currentGraph E n).edgeSet := by
  rw [currentGraph, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨⟨e.2, hpos⟩, hd⟩

/-- **Restriction to a sub-graph.** If `E₁ ⊆ E`, the double-current weight on `E` of an event on
which the bonds of `E \ E₁` are closed equals the double-current weight on `E₁`. -/
theorem curResp_dcw_restrict (E₁ E : Finset (Sym2 V)) (h : E₁ ⊆ E)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (J : Sym2 V → ℝ) (A B : Set V) (P : SimpleGraph V → Prop) :
    doubleCurrentWeight E J A B
        (fun G ↦ (∀ e ∈ E, e ∉ E₁ → e ∉ G.edgeSet) ∧ P G) =
      doubleCurrentWeight E₁ J A B P := by
  classical
  set g : (E₁ → ℕ) × (E₁ → ℕ) → (E → ℕ) × (E → ℕ) :=
    fun r ↦ (bubbleRestrict E₁ E r.1, bubbleRestrict E₁ E r.2) with hg_def
  have hg : Function.Injective g := by
    intro r r' hr
    simp only [hg_def, Prod.mk.injEq] at hr
    exact Prod.ext (curResp_ext_injective E₁ E h hr.1) (curResp_ext_injective E₁ E h hr.2)
  unfold doubleCurrentWeight
  rw [← hg.tsum_eq]
  · refine tsum_congr fun r ↦ ?_
    simp only [hg_def, Set.indicator_apply, Set.mem_ofPred_eq, curResp_currentWeight_ext E₁ E h,
      curResp_currentSources_ext E₁ E h, ← curResp_ext_add, curResp_currentGraph_ext E₁ E h]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2, -, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun e _ he₁ hmem ↦ he₁ (curResp_mem_of_mem_edgeSet E₁ _ hmem), h3⟩
  · intro n hn
    have hmem : n ∈ {p : (E → ℕ) × (E → ℕ) | currentSources E p.1 = A ∧
        currentSources E p.2 = B ∧ (fun G ↦ (∀ e ∈ E, e ∉ E₁ → e ∉ G.edgeSet) ∧ P G)
          (currentGraph E (p.1 + p.2))} := by
      by_contra hc
      exact hn (Set.indicator_of_notMem hc _)
    have hzero : ∀ e : E, (e : Sym2 V) ∉ E₁ → n.1 e = 0 ∧ n.2 e = 0 := by
      intro e he
      by_contra hc
      have hpos : 0 < (n.1 + n.2) e := by
        simp only [Pi.add_apply]
        omega
      exact hmem.2.2.1 e e.2 he (curResp_mem_edgeSet_of_pos E _ e (hE e e.2) hpos)
    refine ⟨(bubbleRestrict E E₁ n.1, bubbleRestrict E E₁ n.2), ?_⟩
    simp only [hg_def]
    rw [curResp_ext_restrict E₁ E n.1 fun e he ↦ (hzero e he).1,
      curResp_ext_restrict E₁ E n.2 fun e he ↦ (hzero e he).2]

/-- **Deleting one closed bond.** For `f ∈ E`, `W_E^{A,B}[f closed ∧ P] = W_{E \ f}^{A,B}[P]`. -/
theorem curResp_dcw_erase (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (J : Sym2 V → ℝ)
    (A B : Set V) {f : Sym2 V} (hf : f ∈ E) (P : SimpleGraph V → Prop) :
    doubleCurrentWeight E J A B (fun G ↦ f ∉ G.edgeSet ∧ P G) =
      doubleCurrentWeight (E.erase f) J A B P := by
  rw [← curResp_dcw_restrict (E.erase f) E (Finset.erase_subset f E) hE]
  congr 1
  funext G
  congr 1
  apply propext
  constructor
  · intro h e he he'
    have : e = f := by
      by_contra hne
      exact he' (Finset.mem_erase.2 ⟨hne, he⟩)
    rw [this]
    exact h
  · intro h
    exact h f hf (Finset.notMem_erase f E)

omit [DecidableEq V] in
/-- The double-current weight of the impossible event vanishes. -/
theorem curResp_dcw_false (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A B : Set V) :
    doubleCurrentWeight E J A B (fun _ ↦ False) = 0 := by
  simp [doubleCurrentWeight]

/-! ### The random-current expansion for couplings of any sign -/

/-- The current weights are absolutely summable for couplings of any sign. -/
theorem curResp_summable_abs_currentWeight (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) :
    Summable fun n : E → ℕ ↦ |currentWeight E J n| :=
  (summable_currentWeight E (fun e ↦ |J e|) fun _ _ ↦ abs_nonneg _).congr fun n ↦ by
    simp only [currentWeight, Finset.abs_prod, abs_div, abs_pow, Nat.abs_cast]

/-- **Random-current expansion, any sign.** `Σ_σ σ_A exp(Σ_e J_e σ_e) = 2^{|V|} Z_A`. -/
theorem curResp_sum_spin_exp_eq (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (A : Finset V) (hA : A ⊆ Vs) :
    ∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) * Real.exp (∑ e ∈ E, J e * pairSpin S e) =
      2 ^ Vs.card * currentSum E J (A : Set V) := by
  have hS : ∀ S ∈ Vs.powerset, HasSum
      (fun n : E → ℕ ↦ (∏ x ∈ A, spin S x) *
        (currentWeight E J n * ∏ e : E, pairSpin S e ^ n e))
      ((∏ x ∈ A, spin S x) * Real.exp (∑ e ∈ E, J e * pairSpin S e)) := by
    intro S _
    refine HasSum.mul_left _ ?_
    have h := hasSum_pi_prod
      (fun (e : E) (k : ℕ) ↦ (J e * pairSpin S e) ^ k / (k.factorial : ℝ))
      (fun e : E ↦ Real.exp (J e * pairSpin S e)) ?_ ?_
    · rw [← Finset.sum_coe_sort E, Real.exp_sum]
      convert h using 1
      funext n
      simp only [currentWeight, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [mul_pow]
      ring
    · refine (curResp_summable_abs_currentWeight E J).congr fun n ↦ ?_
      simp only [currentWeight, Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      simp [abs_div, abs_pow, abs_mul, abs_pairSpin]
    · intro e
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
  have key : ∀ n : E → ℕ, ∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) *
      (currentWeight E J n * ∏ e : E, pairSpin S e ^ n e) =
      2 ^ Vs.card * Set.indicator {n : E → ℕ | currentSources E n = A} (currentWeight E J) n := by
    intro n
    have hterm : ∀ S : Finset V, (∏ x ∈ A, spin S x) *
        (currentWeight E J n * ∏ e : E, pairSpin S e ^ n e) =
        currentWeight E J n * ∏ v ∈ Vs, spin S v ^
          ((∑ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} n e) +
            if v ∈ A then 1 else 0) := by
      intro S
      have hA' : ∏ x ∈ A, spin S x = ∏ v ∈ Vs, spin S v ^ (if v ∈ A then 1 else 0) := by
        simp only [pow_ite, pow_one, pow_zero]
        rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hA]
      rw [prod_pairSpin_pow Vs E hE S n, hA']
      simp_rw [pow_add, Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl fun S _ ↦ hterm S, ← Finset.mul_sum, sum_powerset_prod_spin_pow_aux,
      Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, ← currentSources_eq_iff Vs E (fun e he ↦ (hE e he).2) A hA n]
    split_ifs <;> ring
  rw [← (hasSum_sum hS).tsum_eq, currentSum, ← tsum_mul_left]
  exact tsum_congr key

omit [DecidableEq V] in
/-- The current sums only depend on the couplings of the bonds of `E`. -/
theorem curResp_currentSum_congr (E : Finset (Sym2 V)) {J J' : Sym2 V → ℝ}
    (h : ∀ e ∈ E, J e = J' e) (A : Set V) : currentSum E J A = currentSum E J' A := by
  have hw : currentWeight E J = currentWeight E J' := by
    funext n
    unfold currentWeight
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [h e e.2]
  rw [currentSum, currentSum, hw]

/-- The spin sum of `σ_A` with the bond `e = s(a, b)` split off:
`Σ_σ σ_A e^{Σ_E J σ} = cosh J_e Σ_σ σ_A e^{Σ_{E \ e} J σ} +
sinh J_e Σ_σ σ_{A Δ e} e^{Σ_{E \ e} J σ}`. -/
theorem curResp_spin_insert (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) {a b : V}
    (hab : a ≠ b) (he : s(a, b) ∈ E) (A : Finset V) :
    ∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) * Real.exp (∑ e ∈ E, J e * pairSpin S e) =
      Real.cosh (J s(a, b)) * ∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) *
          Real.exp (∑ e ∈ E.erase s(a, b), J e * pairSpin S e) +
        Real.sinh (J s(a, b)) * ∑ S ∈ Vs.powerset, (∏ x ∈ symmDiff A {a, b}, spin S x) *
          Real.exp (∑ e ∈ E.erase s(a, b), J e * pairSpin S e) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.add_sum_erase E _ he, Real.exp_add,
    exp_mul_sign_eq_cosh_add (J s(a, b)) (pairSpin S s(a, b))
      (spin_mul_spin_eq_one_or_neg_one S a b),
    ← curResp_prod_mul_pairSpin S A hab]
  ring

/-- **One-bond insertion.** For `e = s(a, b) ∈ E` (coupling of any sign) and `A ⊆ Vs`:
`Z_A(E) = cosh J_e Z_A(E \ e) + sinh J_e Z_{A Δ ab}(E \ e)`. -/
theorem curResp_currentSum_insert (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) {a b : V} (he : s(a, b) ∈ E)
    (A : Finset V) (hA : A ⊆ Vs) :
    currentSum E J ↑A = Real.cosh (J s(a, b)) * currentSum (E.erase s(a, b)) J ↑A +
      Real.sinh (J s(a, b)) * currentSum (E.erase s(a, b)) J ↑(symmDiff A {a, b}) := by
  obtain ⟨hab, ha, hb⟩ := curResp_ends Vs E hE he
  have hH : ∀ e ∈ E.erase s(a, b), ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs :=
    fun e h' ↦ hE e (Finset.mem_of_mem_erase h')
  have h := curResp_spin_insert Vs E J hab he A
  rw [curResp_sum_spin_exp_eq Vs E J hE A hA, curResp_sum_spin_exp_eq Vs _ J hH A hA,
    curResp_sum_spin_exp_eq Vs _ J hH _ (curResp_symmDiff_subset hA
      (curResp_pair_subset ha hb))] at h
  have h2 : (2 : ℝ) ^ Vs.card ≠ 0 := pow_ne_zero _ two_ne_zero
  apply mul_left_cancel₀ h2
  linear_combination h

/-- `Z_∅ > 0` for couplings of any sign. -/
theorem curResp_currentSum_empty_pos (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) : 0 < currentSum E J ∅ := by
  have h := curResp_sum_spin_exp_eq Vs E J hE ∅ (Finset.empty_subset _)
  simp only [Finset.prod_empty, one_mul, Finset.coe_empty] at h
  have hpos := curResp_Zspin_pos Vs E J
  unfold curResp_Zspin at hpos
  rw [h] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

/-- `⟨σ_A⟩ = Z_A / Z_∅` for couplings of any sign. -/
theorem curResp_corr_eq_aux (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (A : Finset V) (hA : A ⊆ Vs) :
    curResp_corr Vs E J A = currentSum E J (A : Set V) / currentSum E J ∅ := by
  have h1 := curResp_sum_spin_exp_eq Vs E J hE A hA
  have h0 := curResp_sum_spin_exp_eq Vs E J hE ∅ (Finset.empty_subset _)
  simp only [Finset.prod_empty, one_mul, Finset.coe_empty] at h0
  rw [curResp_corr, graphGibbs, h1, h0, mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]

end

end Ising3D
