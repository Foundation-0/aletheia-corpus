/- Reading edition
Shows that a ratio algebra has the required fraction field and transfers chart conditions
to the pair 1 and 1 − t by doubling monomial exponents.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds
import P.GeometricBounds.V.ValuationInputsForSolutionCounting

noncomputable section

open Filter Set

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticModel

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma is_fraction_ring_of_clear_denominators {R : Subalgebra k K}
    (h : ∀ x : K, ∃ a ∈ R, ∃ s ∈ R, s ≠ 0 ∧ x * s = a) : IsFractionRing R K := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨fun t => ?_, fun x => ?_, fun {u v} huv => ⟨1, ?_⟩⟩
  · refine isUnit_iff_ne_zero.2 fun h0 => nonZeroDivisors.coe_ne_zero t ?_
    exact Subtype.ext h0
  · obtain ⟨a, ha, s, hs, hs0, e⟩ := h x
    refine ⟨(⟨a, ha⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h0 => hs0 (congrArg Subtype.val h0)⟩), e⟩
  · rw [Subtype.ext huv]

open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma exists_fraction_over_ratio_algebra {M : ℕ} (w : Fin M → K) (t : K) (i₀ : Fin M) (h1 : w i₀ = 1) (ht : t ≠ 0)
    (top : IntermediateField.adjoin k (range w) = ⊤) (x : K) :
    ∃ a ∈ ratioAlgebra2 k w t, ∃ s ∈ ratioAlgebra2 k w t, s ≠ 0 ∧ x * s = a := by
  set S : Set K := range fun i => w i / t
  have hS : IntermediateField.adjoin k S = ⊤ := by
    rw [eq_top_iff, ← top, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have e : w i = (w i / t) / (w i₀ / t) := by rw [h1]; field_simp
    rw [SetLike.mem_coe, e]
    exact div_mem (IntermediateField.subset_adjoin k S ⟨i, rfl⟩) (IntermediateField.subset_adjoin k S ⟨i₀, rfl⟩)
  have hx : x ∈ IntermediateField.adjoin k S := by rw [hS]; trivial
  obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (Algebra.adjoin k S))
    (⟨x, hx⟩ : IntermediateField.adjoin k S)
  refine ⟨a, a.2, s.1, s.1.2, fun h0 => nonZeroDivisors.coe_ne_zero s (Subtype.ext h0), congrArg Subtype.val e⟩

private lemma pair_product_eq_neg_sub_sq (u v : K) : pairwiseDiffProduct ![u, v] = -(u - v) ^ 2 := by
  have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp [pairwiseDiffProduct, Fin.prod_univ_two, e0, e1]
  ring

private lemma grid_node_double_exponents {n : ℕ} (a : Fin n → ℕ) (z : Fin n → K) : supportProduct (fun i => 2 * a i) z = supportProduct a z := by
  unfold supportProduct
  congr 1
  ext i
  simp

private lemma injective_one_one_sub {t : K} (ht : t ≠ 0) : Function.Injective (![1, 1 - t] : Fin 2 → K) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
  exact ht (by linear_combination h)

private lemma chart_condition_one_one_sub {d n : ℕ} {y : Fin d → K} {S : Subalgebra k K} {z : Fin n → K} {a₀ : Fin n → ℕ}
    (hc : IsMonomialChart k y S z a₀) (t : K) {a : Fin n → ℕ} (h1 : t / ∏ i, z i ^ a i ∈ S)
    (h2 : (∏ i, z i ^ a i) / t ∈ S) : IsMonomialChart k ![1, 1 - t] S z (fun i => 2 * a i) := by
  have hM : (∏ i, z i ^ a i) ∈ S := prod_mem fun i _ => pow_mem (hc.mem i).1 _
  have hProdNe12 : (∏ i, z i ^ a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hc.mem i).2
  have ht : t ∈ S := by
    rw [← div_mul_cancel₀ t hProdNe12]
    exact mul_mem h1 hM
  have hy : (fun j => (![1, 1 - t] : Fin 2 → K) j / ![1, 1 - t] 0) = ![1, 1 - t] := by
    ext j
    simp
  have hProdSq : (∏ i, z i ^ (2 * a i)) = (∏ i, z i ^ a i) ^ 2 := by
    rw [← Finset.prod_pow]
    simp only [pow_mul']
  refine ⟨hc.mem, hc.span, hc.coprime, 0, by simp, fun j => ?_, ?_, ?_⟩
  · fin_cases j
    · simp
    · simpa using sub_mem (one_mem S) ht
  · rw [hy, pair_product_eq_neg_sub_sq, hProdSq, sub_sub_cancel, neg_div, ← div_pow]
    exact neg_mem (pow_mem h1 _)
  · rw [hy, pair_product_eq_neg_sub_sq, hProdSq, sub_sub_cancel, div_neg, ← div_pow]
    exact neg_mem (pow_mem h2 _)

theorem two_point_charts_of_jacobian_facts : TransitionsFromJacobianHypotheses := by
  intro h k K _ _ _ _ n P A a l hl
  have hσ : ∀ b, A.σ b ≠ 0 := A.ne
  have hq : ∀ b b', A.σ b / A.σ b' ∈ A.ring b' := fun b b' => Algebra.subset_adjoin ⟨A.s b, rfl⟩
  have hSigmaDivNeZero : ∀ b b', A.σ b / A.σ b' ≠ 0 := fun b b' => div_ne_zero (hσ b) (hσ b')
  have hle' : ∀ b b', A.ring b' ≤ adjoinInv (A.ring b') (A.σ b / A.σ b') := fun b b' x hx =>
    Algebra.subset_adjoin (mem_insert_of_mem _ hx)
  have hle : ∀ b b', A.ring b ≤ adjoinInv (A.ring b') (A.σ b / A.σ b') := by
    intro b b'
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    have e : A.w i / A.σ b = A.w i / A.σ b' * (A.σ b / A.σ b')⁻¹ := by
      have := hσ b; have := hσ b'; field_simp
    rw [SetLike.mem_coe]
    simp only
    rw [e]
    exact mul_mem (hle' b b' (Algebra.subset_adjoin ⟨i, rfl⟩)) (Algebra.subset_adjoin (mem_insert _ _))
  have hsub : ∀ b b', adjoinInv (A.ring b) (A.σ b' / A.σ b) ≤ adjoinInv (A.ring b') (A.σ b / A.σ b') := by
    intro b b'
    refine Algebra.adjoin_le (insert_subset_iff.2 ⟨?_, hle b b'⟩)
    rw [inv_div]
    exact hle' b b' (hq b b')
  have hRingDivSymm : ∀ b b', adjoinInv (A.ring b) (A.σ b' / A.σ b) = adjoinInv (A.ring b') (A.σ b / A.σ b') := fun b b' =>
    le_antisymm (hsub b b') (hsub b' b)
  have ev : ∀ b b' x, x ∈ adjoinInv (A.ring b') (A.σ b / A.σ b') →
      ∀ᶠ c in atTop, (A.σ b / A.σ b') ^ c * x ∈ A.ring b' := by
    intro b b' x hx
    obtain ⟨e, he⟩ := ((h.away k K (A.ring b') _ (hq b b') (hSigmaDivNeZero b b')).1 x).1 hx
    filter_upwards [eventually_ge_atTop e] with c hc
    rw [← Nat.add_sub_cancel' hc, pow_add, mul_comm ((A.σ b / A.σ b') ^ e), mul_assoc]
    exact mul_mem (pow_mem (hq b b') _) he
  have mono : ∀ c c', c ≤ c' → A.IsAdmissibleAtlas c → A.IsAdmissibleAtlas c' := by
    rintro c c' hcc ⟨h1, h2⟩
    refine ⟨h1, fun b => ?_⟩
    obtain ⟨x1, hx1Prop, hx1Spec, hForallB⟩ := h2 b
    refine ⟨x1, hx1Prop, hx1Spec, fun b' => ?_⟩
    have up : ∀ x, (A.σ b / A.σ b') ^ c * x ∈ A.ring b' → (A.σ b / A.σ b') ^ c' * x ∈ A.ring b' := by
      intro x hx
      rw [← Nat.sub_add_cancel hcc, pow_add, mul_assoc]
      exact mul_mem (pow_mem (hq b b') _) hx
    obtain ⟨yFamily, y2, zElem⟩ := hForallB b'
    exact ⟨fun i => up _ (yFamily i), up _ y2, up _ zElem⟩
  have hInjective15 : Function.Injective (![0, 1] : Fin (0 + 2) → K) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by simp)
  obtain ⟨c₀, hc₀⟩ := h.glue k K n _ _ A hInjective15
  have hw : ∀ b i, P.w i (l b i) ≠ 0 := fun b i => ((hl b).1 i).1
  have hr : ∀ b i j, P.w i j / P.w i (l b i) ∈ A.ring b := fun b i j => ((hl b).1 i).2 j
  have hu0 : ∀ b, P.w 3 (l b 3) / P.w 2 (l b 2) ≠ 0 := fun b => div_ne_zero (hw b 3) (hw b 2)
  have key : ∀ b b', ∀ᶠ c in atTop, (A.σ b / A.σ b') ^ c * (monomialVolumeRatio A a b / monomialVolumeRatio A a b') ∈ A.ring b' ∧
      (A.σ b / A.σ b') ^ c * (P.w 0 (l b 0) / P.w 1 (l b 1) / (P.w 0 (l b' 0) / P.w 1 (l b' 1))) ∈
        A.ring b' := by
    intro b b'
    set R := adjoinInv (A.ring b') (A.σ b / A.σ b')
    set u : K := P.w 3 (l b 3) / P.w 2 (l b 2) with hu
    set u' : K := P.w 3 (l b' 3) / P.w 2 (l b' 2) with hu'
    have hR : IsFractionRing R K := is_fraction_ring_of_clear_denominators fun x => by
      obtain ⟨a, ha, s, hs, hs0, e⟩ :=
        exists_fraction_over_ratio_algebra (k := k) A.w (A.σ b') (A.o 0) A.one (hσ b') A.top x
      exact ⟨a, hle' b b' ha, s, hle' b b' hs, hs0, e⟩
    have huDivMemR : u / u' ∈ R := by
      have e : u / u' = P.w 3 (l b 3) / P.w 3 (l b' 3) * (P.w 2 (l b' 2) / P.w 2 (l b 2)) := by
        have := hw b 2; have := hw b 3; have := hw b' 2; have := hw b' 3
        rw [hu, hu']
        field_simp
      rw [e]
      exact mul_mem (hle' b b' (hr b' 3 _)) (hle b b' (hr b 2 _))
    have huu' : u' / u ∈ R := by
      have e : u' / u = P.w 3 (l b' 3) / P.w 3 (l b 3) * (P.w 2 (l b 2) / P.w 2 (l b' 2)) := by
        have := hw b 2; have := hw b 3; have := hw b' 2; have := hw b' 3
        rw [hu, hu']
        field_simp
      rw [e]
      exact mul_mem (hle b b' (hr b 3 _)) (hle' b b' (hr b' 2 _))
    have hcb : IsMonomialChart k ![1, 1 - u] R (A.z b) (fun i => 2 * a b i) := by
      have := (h.away k K (A.ring b) _ (hq b' b) (hSigmaDivNeZero b' b)).2.2 n _ _ (A.z b) (A.a b) (A.chart2 b).2
      rw [hRingDivSymm b b'] at this
      exact chart_condition_one_one_sub this u (hle b b' (hl b).2.2.1) (hle b b' (hl b).2.2.2)
    have hScaledRel : IsMonomialChart k ![1, 1 - u] R (A.z b') (fun i => 2 * a b' i) := by
      have := (h.away k K (A.ring b') _ (hq b b') (hSigmaDivNeZero b b')).2.2 n _ _ (A.z b') (A.a b') (A.chart2 b').2
      have hProdNe12 : (∏ i, A.z b' i ^ a b' i) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((A.chart2 b').2.mem i).2
      refine chart_condition_one_one_sub this u ?_ ?_
      · have e : u / ∏ i, A.z b' i ^ a b' i = u / u' * (u' / ∏ i, A.z b' i ^ a b' i) := by
          have : u ≠ 0 := hu0 b
          have : u' ≠ 0 := hu0 b'
          field_simp
        rw [e]
        exact mul_mem huDivMemR (hle' b b' (hl b').2.2.1)
      · have e : (∏ i, A.z b' i ^ a b' i) / u = (∏ i, A.z b' i ^ a b' i) / u' * (u' / u) := by
          have : u ≠ 0 := hu0 b
          have : u' ≠ 0 := hu0 b'
          field_simp
        rw [e]
        exact mul_mem (hle' b b' (hl b').2.2.2) huu'
    have h2 := h.two k K n 2 _ R A.D (A.z b') (A.z b) _ _ (injective_one_one_sub (hu0 b)) hScaledRel hcb
    have hRatioDivMemR : monomialVolumeRatio A a b / monomialVolumeRatio A a b' ∈ R := by
      simpa only [monomialVolumeRatio, MonomialChartModel.volume3, grid_node_double_exponents] using h2.2.2
    have hom : P.w 0 (l b 0) / P.w 1 (l b 1) / (P.w 0 (l b' 0) / P.w 1 (l b' 1)) ∈ R := by
      have e : P.w 0 (l b 0) / P.w 1 (l b 1) / (P.w 0 (l b' 0) / P.w 1 (l b' 1)) =
          P.w 0 (l b 0) / P.w 0 (l b' 0) * (P.w 1 (l b' 1) / P.w 1 (l b 1)) := by
        have := hw b 0; have := hw b 1; have := hw b' 0; have := hw b' 1
        field_simp
      rw [e]
      exact mul_mem (hle' b b' (hr b' 0 _)) (hle b b' (hr b 1 _))
    exact (ev b b' _ hRatioDivMemR).and (ev b b' _ hom)
  obtain ⟨c, hc⟩ := ((eventually_ge_atTop c₀).and (eventually_all.2 fun b => eventually_all.2 (key b))).exists
  refine ⟨c, mono c₀ c hc.1 hc₀, fun b => ⟨?_, fun b' => (hc.2 b b').1⟩,
    fun b => ⟨div_ne_zero (hw b 0) (hw b 1), fun b' => (hc.2 b b').2⟩⟩
  exact div_ne_zero (hc₀.2 b).1 (Finset.prod_ne_zero_iff.2 fun i _ => ((A.chart2 b).2.mem i).2)

end ArithmeticCore.MilnorWood2.Cone
