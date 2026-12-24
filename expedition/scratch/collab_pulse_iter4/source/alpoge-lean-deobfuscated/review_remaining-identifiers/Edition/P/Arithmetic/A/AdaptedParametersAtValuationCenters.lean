/- Reading edition
Shows that vanishing divisor equations select an adapted parameter of valuation below one
and that dual derivations preserving the valuation ring make it a uniformizer.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

section Filtration8

open scoped ENNReal

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem valuation_lt_one_of_mem_span2 {R : Set K} (O : ValuationSubring K)
    (hR : R ⊆ (O : Set K)) {ι : Type} [Fintype ι] {z : ι → K} (hz : ∀ l, O.valuation (z l) < 1)
    {w : K} (hw : w ∈ spanOver R z) : O.valuation w < 1 := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine Valuation.map_sum_lt _ one_ne_zero fun l _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hR (hc l)))).trans_lt (hz l)

theorem exists_adapted_parameter_lt_one {X : ImportedModel L K} (Δ : WeightedEquationSystem X) {n : ℕ}
    {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.chart2 b)} {z : Fin n → K}
    {ι : Fin Δ.count → Option (Fin n)} (hA : IsNormalCrossingsChart Δ b q z ι) (O : ValuationSubring K)
    (hO : X.localRing2 b q ⊆ (O : Set K)) (j : Fin Δ.count)
    (hj : ∃ b', (∀ i, X.x i / X.x b' ∈ O) ∧ ∀ l, O.valuation (chartEquation2 Δ b' j l) < 1) :
    ∃ i, ι j = some i ∧ O.valuation (z i) < 1 := by
  obtain ⟨b', -, hb'⟩ := hj
  have heq : ∀ l, O.valuation (chartEquation2 Δ b j l) < 1 := by
    intro l
    have hr : X.x b' / X.x b ∈ O := hO (mem_local_ring_of_mem_chart q (coord_ratio_mem_chart X b b'))
    have h : chartEquation2 Δ b j l = chartEquation2 Δ b' j l * (X.x b' / X.x b) ^ Δ.deg j := by
      have hXNeB := X.x_ne b
      have hXNeBPrime := X.x_ne b'
      unfold chartEquation2
      rw [div_pow, div_mul_div_comm, mul_comm (X.x b' ^ _) (X.x b ^ _),
        mul_div_mul_right _ _ (pow_ne_zero _ hXNeBPrime)]
    rw [h, map_mul]
    refine (mul_le_of_le_one_right' ?_).trans_lt (hb' l)
    rw [map_pow]
    exact pow_le_one' ((O.valuation_le_one_iff _).2 hr) _
  have key : ∀ w, w ∈ spanOver (X.localRing2 b q) ![(ι j).elim 1 z] → O.valuation w < 1 :=
    fun w hw => valuation_lt_one_of_mem_span2 O hO heq (by rw [hA.ideal j]; exact hw)
  cases hi : ι j with
  | none =>
    have h1 := key 1 (by rw [hi]; simpa using generator_mem_local_span q ![(1 : K)] 0)
    simp at h1
  | some i =>
    exact ⟨i, rfl, key (z i) (by rw [hi]; simpa using generator_mem_local_span q ![z i] 0)⟩

theorem is_uniformizer_of_dual_parameter {n : ℕ} {z : Fin n → K}
    {D : Fin n → Derivation L K K} (hd : IsDualDifferentialBasis D z) (O : ValuationSubring K)
    (hDerivMem22 : ∀ a, ∀ w ∈ O, D a w ∈ O) {π : K} (hπ : IsUniformizer3 O π) (i : Fin n)
    (hz : O.valuation (z i) < 1) : IsUniformizer3 O (z i) := by
  have hD1 : D i (z i) = 1 := by rw [hd.1]; simp
  have hZiNeZero : z i ≠ 0 := by
    rintro h
    rw [h, map_zero] at hD1
    exact zero_ne_one hD1
  have hle : O.valuation (z i) ≤ O.valuation π := (hπ.2 _).1 hz
  have heq : O.valuation (z i) = O.valuation π := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have hPiVal := hπ.1
    obtain ⟨h, hZiEq⟩ : ∃ h, z i = π * h := ⟨z i / π, by field_simp⟩
    have hh : O.valuation h < 1 := by
      refine lt_of_not_ge fun hc => ?_
      have : O.valuation π ≤ O.valuation (z i) := by
        rw [hZiEq, map_mul]
        exact le_mul_of_one_le_right' hc
      exact absurd hlt (not_lt.2 this)
    have hPiSpec := hπ.valuation_lt_one
    have hmem : ∀ w, O.valuation w < 1 → w ∈ O := fun w hw => (O.valuation_le_one_iff _).1 hw.le
    have hsum : O.valuation (π • D i h + h • D i π) < 1 := by
      refine O.valuation.map_add_lt ?_ ?_
      · rw [smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_right'
          ((O.valuation_le_one_iff _).2 (hDerivMem22 i h (hmem h hh)))).trans_lt hPiSpec
      · rw [smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_right'
          ((O.valuation_le_one_iff _).2 (hDerivMem22 i π (hmem π hPiSpec)))).trans_lt hh
    rw [← Derivation.leibniz, ← hZiEq, hD1, map_one] at hsum
    exact lt_irrefl _ hsum
  exact ⟨hZiNeZero, fun a => by rw [heq]; exact hπ.2 a⟩

theorem exists_eq_iSup_of_one_lt {ι : Type} [Finite ι] (C : ι → Prop) (f : ι → ℝ≥0∞)
    (h : 1 < ⨆ (j) (_ : C j), f j) : ∃ j, C j ∧ f j = ⨆ (j) (_ : C j), f j := by
  obtain ⟨witnessIdx, -⟩ := lt_iSup_iff.1 h
  have : Nonempty ι := ⟨witnessIdx⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ⨆ (_ : C j), f j)
  by_cases hc : C j
  · exact ⟨j, hc, by rw [← hj, iSup_pos hc]⟩
  · rw [← hj, iSup_neg hc] at h
    exact absurd h not_lt_bot

end Filtration8

theorem local_parameter_result_of_discreteness : WeightDichotomyStep := by
  intro hD L K _ _ _ _ X Δ n b q z ι D O hA hd hO hsub hDerivMem22
  obtain ⟨-, π, hπ, -⟩ := hD L K X O hO
  unfold ArithmeticCore.PluriformRegularity.orbifoldWeight
  by_cases h1 : (⨆ (j) (_ : ∃ b, (∀ i, X.x i / X.x b ∈ O) ∧
      ∀ l, O.valuation (chartEquation2 Δ b j l) < 1), (Δ.level : ENNReal) / Δ.weight j) ≤ 1
  · exact Or.inl (sup_eq_left.2 h1)
  obtain ⟨j, hC, hjSpec⟩ := exists_eq_iSup_of_one_lt _ _ (not_le.1 h1)
  obtain ⟨i, hi, hzi⟩ := exists_adapted_parameter_lt_one Δ hA O hsub j hC
  exact Or.inr ⟨j, i, hi, is_uniformizer_of_dual_parameter hd O hDerivMem22 hπ i hzi,
    by rw [sup_eq_right.2 (not_le.1 h1).le, hjSpec]⟩

end ArithmeticCore.PluriformRegularity
