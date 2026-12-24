/- Reading edition
Bounds the average degree of generic fibers at shifted discriminant points by node
degrees, a balance term, logarithmic norm terms, minus torsion, and explicit
polynomial-logarithmic error terms.
-/

module

public import P.Zeta.C.CyclicLowerTermSummation
public import P.Zeta.W.WeightedDimensionSumBound
public import P.Zeta.B.BinomialRowFiltrationBounds
public import P.Zeta.G.GenericFiberNormRhoIdentity
public import P.Zeta.B.BalanceTermShiftedFormula
public import P.Zeta.L.LogarithmicParameterBound

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone ZetaTheory.Probabilistic.LogBound

namespace UniformNodeData

set_option maxHeartbeats 800000 in
theorem fiber_degree_average_bound : ∃ C : ℝ, ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (F : UniformNodeData A k) (a H : ℕ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) →
      (1 / k : ℝ) * ∑ w, d.D (F.E.eval2 (intPairToRat (F.point2 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.gramDefect + 1 / 2 * ∑ v, F.localNodeWeight v * norm2 (F.nodeFiltrationAtRadius v) ^ 2 -
          A.tau2 F.nodeInterpolationMatrix F.S + C * k * (2 * F.radius8 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.radius8 : ℕ) * Real.log (2 * a * H * k * (2 * F.radius8 : ℕ)) := by
  obtain ⟨growthConstant, hG⟩ := degree_torsion_sum_bound
  refine ⟨max growthConstant 0 + 5, fun A d k F a H ha hH hParam hu => ?_⟩
  have hTwoLeK : 2 ≤ k := F.two_le
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hOneLeKCast : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hLogANonneg : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have hOneLeR : 1 ≤ F.radius8 := F.one_le_radius
  obtain ⟨baseIndex⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hp0 := isAdapted_scaled_node F ha hu baseIndex
  have hDiscriminantNeZero : intPairToRat (F.point2 a baseIndex) ≠ 0 := hp0.1
  have hEvalEq := F.E.toData2.supportFiltration_eval_of_adapted hp0
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (k * (2 * F.radius8 : ℕ) ^ 2 * Real.log 4 +
      growthConstant * (k * (2 * F.radius8) : ℕ) * Real.log (2 * (k * (2 * F.radius8) : ℕ))) + ∑ v, d.D (F.E.z v) -
      A.tau2 F.nodeInterpolationMatrix F.S + Real.log a * (∑ v, ∑ j : Fin (2 * F.radius8),
        ((2 * F.radius8 - j : ℕ) : ℝ) * FiniteRankModel.size2 ((F.E.z v).step ((F.radius8 : ℝ) - j))) := ⟨_, rfl⟩
  have hper : ∀ c : Fin k, ∑ n : Fin (k * (2 * F.radius8)),
      -d.deg ((F.E.eval2 (intPairToRat (F.point2 a (F.cyclicNodeIndex c n)))).step ((F.E.degree2 : ℝ) - (((k * (2 * F.radius8)) - n - 1 : ℕ) : ℝ))) ≤
      K0 - ∑ n : Fin (k * (2 * F.radius8)), cyclicLowerTerm F a n (F.cyclicNodeIndex c n) := by
    intro c
    have hg := hG A d k F a ha hu c
    have hSumDegreeEq : ∑ n : Fin (k * (2 * F.radius8)), d.deg ((F.restrictedKernel a c n).map (F.binomialSingleRow a c n) : A.M.Sub Unit) =
        ∑ n : Fin (k * (2 * F.radius8)), d.deg ((F.E.eval2 (intPairToRat (F.point2 a (F.cyclicNodeIndex c n)))).step
          ((F.E.degree2 : ℝ) - (((k * (2 * F.radius8)) - n - 1 : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun n _ => by rw [(F.row_image_eq_step_and_dim ha hu c n).1]
    rw [hSumDegreeEq, F.torsion_row_sum_eq d ha hu c, deg_S_eq_neg_sum_D F d] at hg
    have hT : ∑ n : Fin (k * (2 * F.radius8)), cyclicLowerTerm F a n (F.cyclicNodeIndex c n) ≤ ∑ n : Fin (k * (2 * F.radius8)),
        (F.E.rho2 ((k * (2 * F.radius8)) - n) * Real.log (F.pivotScale a c n) +
          A.tau2 (evalRow (F.point2 a (F.cyclicNodeIndex c n)) ((k * (2 * F.radius8)) - n)) (F.E.sectionSubmodule ((k * (2 * F.radius8)) - n))) :=
      Finset.sum_le_sum fun n _ => cyclicLowerTerm_le F d ha hu c n
    rw [Finset.sum_neg_distrib, hK0]
    linarith
  have hsum : ∑ w, d.D (F.E.eval2 (intPairToRat (F.point2 a w))) ≤
      k * K0 - ∑ w, ∑ n : Fin (k * (2 * F.radius8)), cyclicLowerTerm F a n w := by
    have h := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hper c
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_cyclicShift_reindex F (k * (2 * F.radius8)) (fun n w => cyclicLowerTerm F a n w)] at h
    have hW : ∑ c : Fin k, ∑ n : Fin (k * (2 * F.radius8)), -d.deg ((F.E.eval2 (intPairToRat (F.point2 a (F.cyclicNodeIndex c n)))).step
        ((F.E.degree2 : ℝ) - (((k * (2 * F.radius8)) - n - 1 : ℕ) : ℝ))) = ∑ w, d.D (F.E.eval2 (intPairToRat (F.point2 a w))) :=
      (sum_cyclicShift_reindex F (k * (2 * F.radius8)) (fun n w => -d.deg ((F.E.eval2 (intPairToRat (F.point2 a w))).step
        ((F.E.degree2 : ℝ) - (((k * (2 * F.radius8)) - n - 1 : ℕ) : ℝ))))).trans
        (Finset.sum_congr rfl fun w _ => (D_genericFiber_eq_sum_deg F d ha hu w).symm)
    linarith
  rw [sum_cyclicLowerTerm_eq F a] at hsum
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = norm2 ((F.E.eval2 (intPairToRat (F.point2 a baseIndex))).translate2 F.E.degree2) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact dist_nonneg
  have hPointEstimate := F.norm_sq_eq_rho_weighted_sum hp0
  have hM1 := F.floor_weighted_rho_le_norm_sq hp0
  have hM2 := F.norm_sq_sub_le_weighted_rho hp0
  rw [← hy] at hPointEstimate hM1 hM2
  have hRewrittenEstimate := F.balance_term_eq_shifted hDiscriminantNeZero
  rw [hEvalEq, ← hy] at hRewrittenEstimate
  have hip : ∀ v, pairing2 (F.nodeFiltrationAtRadius v) ((F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)).translate2 F.E.degree2) ≤ norm2 (F.nodeFiltrationAtRadius v) * y ∧
      pairing2 (F.nodeFiltrationAtRadius v) ((F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)).translate2 F.E.degree2) ≤
        (2 * F.radius8 : ℕ) * ((k * (2 * F.radius8)) : ℕ) := fun v => by
    have h := F.translated_node_gram_bounds v hDiscriminantNeZero
    rw [hEvalEq, ← hy] at h
    exact h
  have hLogExpMulKEq : Real.log (Real.exp 1 * k) = 1 + Real.log k := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hKPos.ne', Real.log_exp]
  have hOneLeLogExpMulK : 1 ≤ Real.log (Real.exp 1 * k) := by rw [hLogExpMulKEq]; linarith [Real.log_nonneg hOneLeKCast]
  have hSumNonneg : ∀ v, 0 ≤ ∑ n : Fin (k * (2 * F.radius8)), F.nodeContribution v n := fun v =>
    Finset.sum_nonneg fun n _ => F.node_contribution_nonneg v n
  have hKM : ∀ v, ∑ n : Fin (k * (2 * F.radius8)), F.nodeContribution v n -
      ∑ n : Fin (k * (2 * F.radius8)), (((n : ℕ) : ℝ) / k - 1) * F.E.rho2 (k * (2 * F.radius8) - n) ≤
      (k : ℝ) / 2 * norm2 (F.nodeFiltrationAtRadius v) ^ 2 + 2 * k * (2 * F.radius8 : ℕ) := fun v => by
    have h1 := F.sum_node_contribution_le_gram v
    have h2 := (hip v).1
    have q : norm2 (F.nodeFiltrationAtRadius v) * y - y ^ 2 / (2 * k) ≤ (k : ℝ) / 2 * norm2 (F.nodeFiltrationAtRadius v) ^ 2 := by
      have h0 : 0 ≤ ((k : ℝ) * norm2 (F.nodeFiltrationAtRadius v) - y) ^ 2 / (2 * k) := by positivity
      have e : (k : ℝ) / 2 * norm2 (F.nodeFiltrationAtRadius v) ^ 2 - (norm2 (F.nodeFiltrationAtRadius v) * y - y ^ 2 / (2 * k)) =
          ((k : ℝ) * norm2 (F.nodeFiltrationAtRadius v) - y) ^ 2 / (2 * k) := by
        field_simp
        ring
      linarith
    linarith [hM2]
  have hNodeLogSum : ∀ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)|)) = ((k : ℝ) - 1) * Real.log a + F.localNodeWeight v +
      ∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)| := fun v => by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, logBalancedWordCount_eq_sum]
    have e1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have e2 : ∑ w ∈ Finset.univ.erase v, Real.log |((F.node w - F.node v : ℤ) : ℝ)| =
        ∑ w ∈ Finset.univ.erase v, Real.log |((F.node v - F.node w : ℤ) : ℝ)| :=
      Finset.sum_congr rfl fun w _ => by
        rw [show ((F.node w - F.node v : ℤ) : ℝ) = -((F.node v - F.node w : ℤ) : ℝ) by push_cast; ring, abs_neg]
    rw [e1, e2]
  have hNodeLogSum2 : ∀ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.radius8)), F.nodeContribution v n -
      F.localNodeWeight v * ∑ n : Fin (k * (2 * F.radius8)), (((n : ℕ) : ℝ) / k - 1) * F.E.rho2 (k * (2 * F.radius8) - n) ≤
      ((k : ℝ) - 1) * Real.log a * pairing2 (F.nodeFiltrationAtRadius v) ((F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)).translate2 F.E.degree2) +
        F.localNodeWeight v * ((k : ℝ) / 2 * norm2 (F.nodeFiltrationAtRadius v) ^ 2 + 2 * k * (2 * F.radius8 : ℕ)) +
        2 * Real.log (Real.exp 1 * k) * ((2 * F.radius8 : ℕ) * ((k * (2 * F.radius8)) : ℕ)) := fun v => by
    rw [hNodeLogSum v]
    have a1 : ((k : ℝ) - 1) * Real.log a * ∑ n : Fin (k * (2 * F.radius8)), F.nodeContribution v n ≤
        ((k : ℝ) - 1) * Real.log a * pairing2 (F.nodeFiltrationAtRadius v) ((F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)).translate2 F.E.degree2) :=
      mul_le_mul_of_nonneg_left (F.sum_node_contribution_le_gram v) (mul_nonneg (by linarith) hLogANonneg)
    have a2 : (∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
        ∑ n : Fin (k * (2 * F.radius8)), F.nodeContribution v n ≤
        2 * Real.log (Real.exp 1 * k) * ((2 * F.radius8 : ℕ) * ((k * (2 * F.radius8)) : ℕ)) :=
      mul_le_mul (F.sum_inv_node_gap_le_log v) ((F.sum_node_contribution_le_gram v).trans (hip v).2) (hSumNonneg v) (by linarith)
    have a3 := mul_le_mul_of_nonneg_left (hKM v) (lam_nonneg F v)
    linarith
  have hVs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hNodeLogSum2 v
  have s1 : ∑ v, ((∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.radius8)), F.nodeContribution v n -
      F.localNodeWeight v * ∑ n : Fin (k * (2 * F.radius8)), (((n : ℕ) : ℝ) / k - 1) * F.E.rho2 (k * (2 * F.radius8) - n)) =
      ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.radius8)), F.nodeContribution v n -
      (∑ v, F.localNodeWeight v) * ∑ n : Fin (k * (2 * F.radius8)), (((n : ℕ) : ℝ) / k - 1) * F.E.rho2 (k * (2 * F.radius8) - n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  have t1 : ∑ v, ((k : ℝ) - 1) * Real.log a * pairing2 (F.nodeFiltrationAtRadius v) ((F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)).translate2 F.E.degree2) =
      ((k : ℝ) - 1) * Real.log a * ∑ v, pairing2 (F.nodeFiltrationAtRadius v) ((F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)).translate2 F.E.degree2) :=
    (Finset.mul_sum _ _ _).symm
  have t2 : ∑ v, F.localNodeWeight v * ((k : ℝ) / 2 * norm2 (F.nodeFiltrationAtRadius v) ^ 2 + 2 * k * (2 * F.radius8 : ℕ)) =
      (k : ℝ) / 2 * ∑ v, F.localNodeWeight v * norm2 (F.nodeFiltrationAtRadius v) ^ 2 + 2 * k * (2 * F.radius8 : ℕ) * ∑ v, F.localNodeWeight v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hConstSumEq : ∑ _v : Fin k, 2 * Real.log (Real.exp 1 * k) * ((2 * F.radius8 : ℕ) * ((k * (2 * F.radius8)) : ℕ) : ℝ) =
      k * (2 * Real.log (Real.exp 1 * k) * ((2 * F.radius8 : ℕ) * ((k * (2 * F.radius8)) : ℕ))) := by
    simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, t1, t2, hConstSumEq, s1] at hVs
  have hX : ∑ v, ∑ j : Fin (2 * F.radius8), ((2 * F.radius8 - j : ℕ) : ℝ) * FiniteRankModel.size2 ((F.E.z v).step ((F.radius8 : ℝ) - j)) ≤
      1 / 2 * ∑ v, norm2 (F.nodeFiltrationAtRadius v) ^ 2 + k * F.radius8 := by
    calc _ ≤ ∑ v, (1 / 2 * norm2 (F.nodeFiltrationAtRadius v) ^ 2 + (F.radius8 : ℝ)) :=
          Finset.sum_le_sum fun v _ => weighted_dim_sum_le_norm_sq (F.radius_eq v ▸ F.E.int v) (F.E.fin v)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have hScaledXBound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hLogANonneg) hKPos.le
  have hSE : ∑ n : Fin (k * (2 * F.radius8)), ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n) =
      ∑ n : Fin (k * (2 * F.radius8)), (2 * ((n : ℕ) : ℝ) + 1) * F.E.rho2 (k * (2 * F.radius8) - n) -
      ∑ n : Fin (k * (2 * F.radius8)), (((n : ℕ) / k : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.cast_sub ((Nat.div_le_self _ _).trans (by omega))]
    push_cast
    ring
  have hLogWeightedSumLe : Real.log a * (k * y ^ 2 - y ^ 2 / 2) ≤ k * (Real.log a * ∑ n : Fin (k * (2 * F.radius8)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n)) := by
    have h : y ^ 2 - y ^ 2 / (2 * k) ≤ ∑ n : Fin (k * (2 * F.radius8)),
        ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n) := by
      rw [hSE]; linarith
    have e : (k : ℝ) * (y ^ 2 - y ^ 2 / (2 * k)) = k * y ^ 2 - y ^ 2 / 2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left h hKPos.le
    rw [e] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hLogANonneg
    linarith
  have hLogWeightedIdentity : (k : ℝ) * (Real.log a * F.gramDefect) = Real.log a * (((k : ℝ) - 1) *
      ∑ v, pairing2 (F.nodeFiltrationAtRadius v) ((F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)).translate2 F.E.degree2)) -
      Real.log a * (k * y ^ 2 - y ^ 2 / 2) + Real.log a * ((k : ℝ) / 2 * ∑ v, norm2 (F.nodeFiltrationAtRadius v) ^ 2) := by
    rw [hRewrittenEstimate]
    field_simp
  have hSumLeKLogBound : ∑ v, F.localNodeWeight v ≤ k * (k * Real.log (2 * H)) := by
    calc ∑ v, F.localNodeWeight v ≤ ∑ _v : Fin k, (k : ℝ) * Real.log (2 * H) :=
          Finset.sum_le_sum fun v _ => log_abs_node_poly_except_eval_le F hH hParam v
      _ = _ := by simp
  have hScaledGrowthBound := mul_le_mul_of_nonneg_left (log_cost_le_quadratic_bound growthConstant (by omega : 1 ≤ k) hOneLeR ha hH hSumLeKLogBound) hKPos.le
  rw [one_div, inv_mul_le_iff₀ hKPos]
  have hSumDLe : ∑ w, d.D (F.E.eval2 (intPairToRat (F.point2 a w))) ≤ k * K0 - k * (Real.log a * ∑ n : Fin (k * (2 * F.radius8)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho2 (k * (2 * F.radius8) - n)) +
      (((k : ℝ) - 1) * Real.log a * ∑ v, pairing2 (F.nodeFiltrationAtRadius v) ((F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)).translate2 F.E.degree2) +
        ((k : ℝ) / 2 * ∑ v, F.localNodeWeight v * norm2 (F.nodeFiltrationAtRadius v) ^ 2 + 2 * k * (2 * F.radius8 : ℕ) * ∑ v, F.localNodeWeight v) +
        k * (2 * Real.log (Real.exp 1 * k) * ((2 * F.radius8 : ℕ) * ((k * (2 * F.radius8)) : ℕ)))) := by
    linarith only [hsum, hVs]
  have hKMulKZeroLe : (k : ℝ) * K0 ≤ k * (k * (2 * F.radius8 : ℕ) ^ 2 * Real.log 4 +
      growthConstant * (k * (2 * F.radius8) : ℕ) * Real.log (2 * (k * (2 * F.radius8) : ℕ))) + k * ∑ v, d.D (F.E.z v) -
      k * A.tau2 F.nodeInterpolationMatrix F.S + k * (Real.log a * (1 / 2 * ∑ v, norm2 (F.nodeFiltrationAtRadius v) ^ 2 + k * F.radius8)) := by
    rw [hK0]; linarith only [hScaledXBound]
  linarith only [hSumDLe, hKMulKZeroLe, hLogWeightedSumLe, hLogWeightedIdentity, hScaledGrowthBound]

end UniformNodeData

end ZetaTheory.Probabilistic
