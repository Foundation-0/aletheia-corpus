/- Reading edition
Uses unit valuations of normalized differences and monomial factors to construct
coordinates whose volume has the prescribed logarithmic Jacobian valuation.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

variable {K : Type} [Field K]

private theorem valuation_unit_adjustment (O : ValuationSubring K) {x : K} (hx : x ∈ O) :
    O.valuation (if O.valuation x = 1 then x else x + 1) = 1 := by
  split_ifs with h
  · exact h
  · have hlt : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 hx) h
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]

private theorem valuation_normalized_diff_prod_eq_one {d : ℕ} (O : ValuationSubring K) (y : Fin (d + 2) → K)
    (hy0 : y 0 = 0) (hy : ∀ i j, i ≠ j → O.valuation (y i - y j) = 1) {l : Fin (d + 2)} (hl : y l ≠ 0) :
    O.valuation (pairwiseDiffProduct fun j => y j / y l) = 1 := by
  have hZeroNeL : (0 : Fin (d + 2)) ≠ l := fun h => hl (h ▸ hy0)
  have hValOne : O.valuation (y l) = 1 := by
    have := hy 0 l hZeroNeL
    rwa [hy0, zero_sub, Valuation.map_neg] at this
  unfold pairwiseDiffProduct
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_eq_one fun j hj => ?_
  rw [← sub_div, map_div₀, hy i j (Finset.ne_of_mem_erase hj).symm, hValOne, div_one]

private theorem valuation_eq_one_of_prod_pow {n : ℕ} (O : ValuationSubring K) (z : Fin n → K) (a : Fin n → ℕ)
    (hz : ∀ i, z i ∈ O) (hP : 1 ≤ O.valuation (∏ i, z i ^ a i)) {i : Fin n} (hi : 0 < a i) :
    O.valuation (z i) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 (hz i)) (hP.trans ?_)
  have hR : z i ^ (a i - 1) * ∏ j ∈ Finset.univ.erase i, z j ^ a j ∈ O :=
    mul_mem (pow_mem (hz i) _) (prod_mem fun j _ => pow_mem (hz j) _)
  have hsplit : ∏ j, z j ^ a j = z i * (z i ^ (a i - 1) * ∏ j ∈ Finset.univ.erase i, z j ^ a j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hi]
  rw [hsplit, map_mul]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hR)

theorem exists_coords_with_log_volume_value : MonomialJacobianValuation := by
  intro k K _ _ _ n d y S z a D O hy0 hy2 hS
  classical
  have hz : ∀ i, z i ∈ O := fun i => hS _ (hy2.mem i).1
  let u : Fin n → K := fun i => if 0 < a i then z i else if O.valuation (z i) = 1 then z i else z i + 1
  have hDuz : ∀ b i, D b (u i) = D b (z i) := by
    intro b i
    simp only [u]
    split_ifs <;> simp
  have hvu : ∀ i, ¬ 0 < a i → O.valuation (u i) = 1 := by
    intro i hi
    simp only [u, hi, ↓reduceIte]
    exact valuation_unit_adjustment O (hz i)
  refine ⟨u, fun hy i => ?_, ?_⟩
  · by_cases hi : 0 < a i
    · obtain ⟨l, hl, -, hMonomial, -⟩ := hy2.monomial
      have hg := valuation_normalized_diff_prod_eq_one O y hy0 hy hl
      have hP0 : (∏ i, z i ^ a i) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hy2.mem j).2
      have hle := (O.valuation_le_one_iff _).2 (hS _ hMonomial)
      rw [map_div₀, hg, one_div, inv_le_one₀ ((Valuation.pos_iff _).2 hP0)] at hle
      simp only [u, hi, ↓reduceIte]
      exact valuation_eq_one_of_prod_pow O z a hz hle hi
    · exact hvu i hi
  · have hDProd : placeVolumeSum D u = (∏ i, (u i)⁻¹) * base_scale_input D z := by
      unfold placeVolumeSum base_scale_input
      rw [← Matrix.det_transpose (Matrix.of fun i j => D j (z i)), ← Matrix.det_mul_row]
      congr 1
      ext b i
      simp [hDuz, div_eq_inv_mul]
    have hProdSplit : ∏ i, u i = supportProduct a z * ∏ i ∈ Finset.univ.filter (fun i => ¬ 0 < a i), u i := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => 0 < a i)]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by simp only [u, (Finset.mem_filter.1 hi).2, ↓reduceIte]
    have hValProdOne : O.valuation (∏ i ∈ Finset.univ.filter (fun i => ¬ 0 < a i), u i) = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun i hi => hvu i (Finset.mem_filter.1 hi).2
    rw [hDProd, Finset.prod_inv_distrib, map_mul, map_inv₀, hProdSplit, map_mul, hValProdOne, mul_one, map_div₀,
      div_eq_inv_mul]

end ArithmeticCore.MilnorWood2.ArithmeticModel
