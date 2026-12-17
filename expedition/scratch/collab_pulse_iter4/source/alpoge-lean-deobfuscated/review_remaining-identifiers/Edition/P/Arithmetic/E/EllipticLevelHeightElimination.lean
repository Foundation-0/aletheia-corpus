/- Reading edition
For a non-CM elliptic curve, bounds the order of a stable cyclic subgroup in terms
of the height of j. A uniform height estimate then removes the dependence on j.
-/

import P.Arithmetic.L.LatticeMultiplierAndLevelBound
import P.AdditionalResults.B.BoundedDegreeExplicitIsogenyOrder
import P.AdditionalResults.P.PeriodIndexBoundsFromVanishing

namespace ArithmeticCore.Numerics.LevelEstimates

open ArithmeticResults CyclicIsogenyBounds CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.F Module

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ}

theorem level_le_parameter_bound_pow (hW : NoComplexMultiplication W) (hst : HasStableCyclicSubgroup W N) {l : AlgebraicClosure K} (hLegendre : HasLegendreParameter W l) :
    N ≤ isogenyHeightScale (finrank ℚ K) (affineHeight2 l) N ^ 90 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨ι, Λ, hLevelEq, K1, _, _, liftHom, l1, r, hLiftImageEq, hg, hDegreeBound⟩ := bounded_degree_period_data K W N l hLegendre hst hN
  have hInvariantEq : affineHeight2 l1 = affineHeight2 l := by rw [← affine_height_embedding_invariant K1 ℂ liftHom l1, hLiftImageEq, affine_height_embedding_invariant _ ℂ ι l]
  have hnn : 0 ≤ affineHeight2 l := IsogenyHeightAssembly.affine_height_nonneg2 l
  have hdR : (1 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.one_le_cast.2 finrank_pos
  have hFinrankBound : (finrank ℚ K1 : ℝ) ≤ 36 * (finrank ℚ K : ℝ) := by exact_mod_cast hDegreeBound
  have hLogNNonneg : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hLogSixMulN : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have hOneLtLogSix := IsogenyHeightAssembly.one_lt_log_six
  have hH : 26 ≤ 3 * affineHeight2 l + 26 * Real.log (6 * (N : ℝ)) := by linarith
  have hceil : 36000 * (finrank ℚ K : ℝ) * (3 * affineHeight2 l + 26 * Real.log (6 * (N : ℝ))) ≤
      (isogenyHeightScale (finrank ℚ K) (affineHeight2 l) N : ℝ) := Nat.le_ceil _
  have hHeightEq : projective_height_properties l1 Λ.N = 3 * affineHeight2 l + 26 * Real.log (6 * (N : ℝ)) := by rw [projective_height_properties, hInvariantEq, hLevelEq]
  have hBoundLower : (46000 : ℝ) ≤ (isogenyHeightScale (finrank ℚ K) (affineHeight2 l) N : ℝ) := by nlinarith
  have hAuxBounds := legendre_root_tuple_height_bound (ι l) Λ K1 liftHom l1 r hLiftImageEq hg
  obtain ⟨_, hLegendreRel⟩ := hLegendre
  refine hLevelEq.ge.trans (period_index_bounds (ι l) Λ _ K1 liftHom l1 r hLiftImageEq hg ?_ ?_ (by exact_mod_cast hBoundLower)
    (lattice_multiplier_is_integer hW hLegendreRel ι Λ.L1 Λ.eval_L1)).2
  · rw [hLevelEq, hInvariantEq] at hAuxBounds
    linarith
  · rw [hHeightEq]
    nlinarith

theorem level_le_j_height_bound (hW : NoComplexMultiplication W) (hst : HasStableCyclicSubgroup W N) :
    (N : ℝ) ≤ 10 ^ 1800 * ((finrank ℚ K : ℝ) * (1 + affineHeight2 W.j)) ^ (180 : ℝ) := by
  obtain ⟨l, hHeightRed⟩ := HeightReduction.exists_legendre_parameter W
  exact HeightReduction.add_le_mul_of_le _ _ _ _ finrank_pos (IsogenyHeightAssembly.affine_height_nonneg2 _) (legendre_affine_height_le_j_add_ten K W l hHeightRed)
    (level_le_parameter_bound_pow hW hst hHeightRed)

theorem eliminate_logarithmic_height {n c κ k X d h : ℝ} (hn : 1 ≤ n) (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hk : 2 ≤ k)
    (hX : 1 ≤ X) (hdNonneg : 0 ≤ d) (hd : d ≤ k) (hh : 0 ≤ h) (hAlternative : n ≤ X ∨ h ≤ X * Real.log (6 * n))
    (hE : n ≤ c * (d * (1 + h)) ^ κ) : n ≤ 6 * c ^ 2 * (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
  rcases hAlternative with h1 | h2
  · have hXLe : X ≤ 2 * κ * (X * k ^ 2) :=
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    have hZ2 := Real.self_le_rpow_of_one_le (hX.trans hXLe) (by linarith : (1 : ℝ) ≤ 2 * κ)
    exact ((h1.trans hXLe).trans hZ2).trans (le_mul_of_one_le_left (by linarith) (by nlinarith))
  · exact HeightElimination2.order_bound_of_log_height_bound n c κ k X d h hn hc hκ hk hX hdNonneg hd hh h2 hE

theorem level_bound_of_height_estimate {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : BoundedDegreeHeightInequality (6 * finrank ℚ K) A B)
    (hW : NoComplexMultiplication W) (hst : HasStableCyclicSubgroup W N) :
    (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 * (2 * 180 * (isogenyBoundFactor A B (finrank ℚ K) : ℝ) ^ (k1_2 + 2)) ^ (2 * 180 : ℝ) := by
  have hk : (1024 : ℝ) ≤ (isogenyBoundFactor A B (finrank ℚ K) : ℝ) := by exact_mod_cast auxiliary_bound_ge_1024 hA B finrank_pos
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) _)
  rw [pow_add]
  exact eliminate_logarithmic_height (Nat.one_le_cast.2 hN) (one_le_pow₀ (by norm_num)) (by norm_num) (by linarith)
    (one_le_pow₀ (by linarith)) (Nat.cast_nonneg _) (HeightElimination2.degree_le_auxiliary_bound hA B _) (IsogenyHeightAssembly.affine_height_nonneg2 _)
    ((IsShiftInvariant.bounded_degree_order_or_j_height A B hA K hU W N hst).imp_left fun h => (Nat.cast_le.2 h).trans_eq (Nat.cast_pow _ _))
    (level_le_j_height_bound hW hst)

end ArithmeticCore.Numerics.LevelEstimates
