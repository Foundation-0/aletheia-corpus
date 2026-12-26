/- Reading edition
Under band approximant existence, harmonic balance, and support bounds, proves an
asymptotic upper bound on the squared norm from zero of a generic fiber in terms of
cross-energy and profile-difference functionals.
-/

module
public import P.Zeta.O.OppositeCellEnergyBound
public import P.Zeta.E.EndomorphismOrderSumBounds
public import P.Zeta.T.TruncationAndQuadraticAlgebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.FiberNormUpperBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

set_option maxHeartbeats 800000 in
theorem genericFiber_normFromZero_sq_le (hS : BandApproximantExists) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) → sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : SampleDomain → Box N), Uniform2 Z →
    ∀ D : LocalModels.Data2 w.A.M k, (∀ u, D.g u = shear6 (ν u)) →
      (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      ∀ p : ℚ × ℚ, p ≠ 0 →
        norm2 (D.supportFiltration.eval2 p) ^ 2 ≤ (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * totalSelfEnergy sc.n st - 2 * k * σ' * levelMassDrop e sc.n st +
          Θ ^ c * Fintype.card σ * (hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
            k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨cU, hU⟩ := oppositeCell_dist_sq_le hS 1
  obtain ⟨cL, hL⟩ := ZetaTheory.IsAdmissibleZeta.EnergyBounds.sheared_and_opposite_filtered hS 1
  refine ⟨cU + cL + 20, fun c hc w sc g hR hG Pl Rest σ _ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp
    hHiLe6 hlh Θ hmLeTheta hQ hNLogYLe hOneLeBetaT6 J k ν hν hThreeLeK2 hKBound15 hNuAbsLe2 hVecBound σ' hσ1 hSigmaLeLo hInterp3 hΛ Z hDataZ D hGEq15 hREq3 hDz p hp => ?_⟩
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeSigmaReal : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hCastSigmaPos : (0 : ℝ) < σ' := by linarith
  have hSigmaPos : (0 : ℝ≥0) < σ' := by exact_mod_cast hCastSigmaPos
  have hThreeLeCastK : (3 : ℝ) ≤ k := by exact_mod_cast hThreeLeK2
  have hCastKPos : (0 : ℝ) < k := by linarith
  have hlo : 0 < lo := by linarith
  have hHiNonneg : 0 ≤ hi := by linarith
  obtain ⟨hLowerEstimate, hUpperEstimate⟩ := QuadraticBoundAlgebra.two_le_and_depth_le_theta (c := c) (by omega) hR hOneLeBetaT6 hNLogYLe
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hPl : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (show Fintype.card Pl ≤ Fintype.card σ by omega)
  obtain ⟨-, hSupportEstimate⟩ := sum_crossEnergy_bounds sc.n st hlo hsupp hHiLe6 hC.le_one
  have hLevelEstimate := neg_bound_le_profileMomentDiff e sc.n st hlo hHiNonneg hsupp hC.le_one
  obtain ⟨hR1, hRUpper⟩ := hREq3 ⟨0, by omega⟩
  set R : ℕ := D.R ⟨0, by omega⟩
  have hGFifthLeRDivSigma : sc.G ^ 5 ≤ (R : ℝ) / σ' := by
    rw [le_div_iff₀ hCastSigmaPos]
    linarith [mul_comm (sc.G ^ 5) (σ' : ℝ)]
  set z := fun v : Fin k => gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v) N
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hSigmaMulInvT : (σ' : ℝ) * (sc.T ^ 1)⁻¹ = σ' / sc.T := by rw [pow_one, div_eq_mul_inv]
  have hScaledDistBound : ∀ v, dist (LocalModels.normalizeTrunc R (σ' • (z v).Y Z)) (σ' • (z v).Y Z) ≤ 2 * (σ' / sc.T) + 1 := by
    intro v
    obtain ⟨x, hx, hxd⟩ :=
      (hL c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J (ν v) (hNuAbsLe2 v) _ hGFifthLeRDivSigma).2 Z hDataZ
    have h := QuadraticBoundAlgebra.dist_normalizeTrunc_le_one hSigmaPos hx hxd
    rw [hSigmaMulInvT] at h
    exact h
  have hScaledCoordZero : ∀ v, (σ' • (z v).Y Z).mean2 = 0 := fun v => by
    rw [Filtration2.degree_smul, (z v).mean Z hDataZ, mul_zero]
  set D' : LocalModels.Data2 w.A.M k := TransferCertificate.truncatedChartData hν σ' R z Z with hD'
  have hz' : ∀ v, D'.z v = LocalModels.normalizeTrunc R (σ' • (z v).Y Z) := fun v => rfl
  have hg : D.g = D'.g := by
    funext v
    rw [hGEq15 v]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hD', TransferCertificate.truncatedChartData, gradedDataOfIntegralMatrices, TransferCertificate.chartMatrix, shear6, intMatrixCast]
  set q0 : ℚ × ℚ := (((0 : ℤ) : ℚ), ((1 : ℤ) : ℚ)) with hQZeroDef
  have hQNonzero : q0 ≠ 0 := by simp [hQZeroDef]
  have hDist12 : ∀ v, dist (D.z v) (D'.z v) ≤ 3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T) := by
    intro v
    have h1 : dist (D.z v) (σ' • (z v).Y Z) ≤ 2 + σ' / sc.T ^ 2 := hDz v
    have h2 : dist (σ' • (z v).Y Z) (D'.z v) ≤ 2 * (σ' / sc.T) + 1 := by
      rw [dist_comm, hz' v]
      exact hScaledDistBound v
    linarith [dist_triangle (D.z v) (σ' • (z v).Y Z) (D'.z v)]
  have hdist : dist (D.supportFiltration.eval2 q0) (D'.supportFiltration.eval2 q0) ≤ k * (3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T)) := by
    calc dist (D.supportFiltration.eval2 q0) (D'.supportFiltration.eval2 q0) ≤ ∑ v, dist (D.z v) (D'.z v) := LocalModels.dist_supportFiltration_eval_le D D' hg q0 hQNonzero
      _ ≤ ∑ _v : Fin k, (3 + (σ' : ℝ) / sc.T ^ 2 + 2 * (σ' / sc.T)) :=
          Finset.sum_le_sum fun v _ => hDist12 v
      _ = k * (3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hAbsMoment : |(D'.supportFiltration.eval2 q0).mean2| ≤ k * (2 * (σ' / sc.T) + 1) := by
    rw [D'.supportFiltration_degree_eq_sum hQNonzero]
    calc |∑ v, (D'.z v).mean2| ≤ ∑ v, |(D'.z v).mean2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 * ((σ' : ℝ) / sc.T) + 1) := Finset.sum_le_sum fun v _ => by
          have h := Filtration2.abs_degree_sub_le_dist hm (D'.z v) (σ' • (z v).Y Z)
          rw [hScaledCoordZero v, sub_zero] at h
          have h2 := hScaledDistBound v
          rw [← hz' v] at h2
          linarith
      _ = k * (2 * (σ' / sc.T) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNuZeroOne : TransferCertificate.admissiblePoint ν (0, 1) := ⟨by simp, fun v => by simpa using hVecBound v⟩
  have hUApplied := hU c (by omega) w sc g hR hG e st m l L q₀ N Q H hC lo hi hsupp hHiLe6 hlh J ν hν hThreeLeK2 hKBound15 hNuAbsLe2
    σ' hσ1 hSigmaLeLo hInterp3 hΛ R hR1 hRUpper 0 hNuZeroOne (by norm_num; linarith [hC.one_le_height_of_totalRadius_pos]) Θ hQ Z hDataZ
  set a := norm2 ((TransferCertificate.averagedStructuralData hν (0, 1) σ' R z).Y Z) with hAEq6
  have ha0 : 0 ≤ a := normOf_nonneg _
  have hKCastNeZero : (k : ℝ) ≠ 0 := hCastKPos.ne'
  have hSigmaCastNeZero : (σ' : ℝ) ≠ 0 := hCastSigmaPos.ne'
  have hCenteredNormEq : norm2 (D'.supportFiltration.eval2 q0).center2 = (k : ℝ) * σ' * a := by
    have hY : (TransferCertificate.averagedStructuralData hν (0, 1) σ' R z).Y Z = ((k : ℝ≥0) * σ')⁻¹ • (D'.supportFiltration.eval2 q0).center2 := rfl
    rw [hAEq6, hY, MetricCone.normOf_smul]
    push_cast
    field_simp
  set s := √(σ' : ℝ) with hsEq
  have hss : (σ' : ℝ) = s * s := (Real.mul_self_sqrt hCastSigmaPos.le).symm
  have hs1 : 1 ≤ s := by rw [hsEq]; exact Real.one_le_sqrt.mpr hOneLeSigmaReal
  have hs0 : 0 < s := by linarith
  have hASqLe : a ^ 2 ≤ totalSelfEnergy sc.n st - 2 * levelMassDrop e sc.n st / (k * σ') +
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
      c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / s + (sc.T ^ 1)⁻¹ := hUApplied
  have hScaledSquareBound : ((k : ℝ) * σ' * a) ^ 2 ≤ (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * totalSelfEnergy sc.n st - 2 * k * σ' * levelMassDrop e sc.n st +
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 +
      c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) * ((k : ℝ) ^ 2 * σ' * s) + (k : ℝ) ^ 2 * σ' * (σ' / sc.T) := by
    have h := mul_le_mul_of_nonneg_left hASqLe (sq_nonneg ((k : ℝ) * σ'))
    have hE : ((k : ℝ) * σ') ^ 2 * (totalSelfEnergy sc.n st - 2 * levelMassDrop e sc.n st / (k * σ') +
        2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / s + (sc.T ^ 1)⁻¹) =
        (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * totalSelfEnergy sc.n st - 2 * k * σ' * levelMassDrop e sc.n st +
        2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 +
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) * ((k : ℝ) ^ 2 * σ' * s) + (k : ℝ) ^ 2 * σ' * (σ' / sc.T) := by
      rw [pow_one, hss]
      field_simp
    calc ((k : ℝ) * σ' * a) ^ 2 = ((k : ℝ) * σ') ^ 2 * a ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := hE
  have hFiberNormEq : norm2 (D.supportFiltration.eval2 p) = norm2 (D.supportFiltration.eval2 q0) := by
    rw [D.supportFiltration.norm_genericFiber_eq_sqrt_pairing hp, D.supportFiltration.norm_genericFiber_eq_sqrt_pairing hQNonzero]
  have hA : norm2 (D'.supportFiltration.eval2 q0) ≤ k * σ' * a + k * (2 * (σ' / sc.T) + 1) := by
    have h := Filtration2.normOf_truncation_sq hm (D'.supportFiltration.eval2 q0)
    rw [hCenteredNormEq] at h
    have h1 : (D'.supportFiltration.eval2 q0).mean2 ^ 2 ≤ (k * (2 * (σ' / sc.T) + 1)) ^ 2 :=
      sq_le_sq.mpr (hAbsMoment.trans (le_abs_self _))
    have hx : 0 ≤ (k : ℝ) * σ' * a := by positivity
    have hy : 0 ≤ (k : ℝ) * (2 * (σ' / sc.T) + 1) := by positivity
    apply QuadraticBoundAlgebra.le_of_sq_le_sq_nonneg5 (by positivity)
    linarith [mul_nonneg hx hy]
  have hF : norm2 (D.supportFiltration.eval2 p) ≤ k * σ' * a + k * (4 + 5 * (σ' / sc.T)) := by
    have h := dist_triangle (D.supportFiltration.eval2 q0) (D'.supportFiltration.eval2 q0) 0
    have e1 : norm2 (D.supportFiltration.eval2 q0) = dist (D.supportFiltration.eval2 q0) 0 := rfl
    have e2 : norm2 (D'.supportFiltration.eval2 q0) = dist (D'.supportFiltration.eval2 q0) 0 := rfl
    have hSigmaDivSqLe : (σ' : ℝ) / sc.T ^ 2 ≤ σ' / sc.T :=
      div_le_div_of_nonneg_left hCastSigmaPos.le hTPos (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left hSigmaDivSqLe hCastKPos.le]
  have hLogTwoNonneg : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hSLeSigma : s ≤ (σ' : ℝ) := by rw [hss]; nlinarith
  have hab := QuadraticBoundAlgebra.scaled_norm_le_of_sq_bound hThreeLeCastK hOneLeSigmaReal hs0.le hSLeSigma hOneLeT hM1 hPl (Nat.cast_nonneg _) hUpperEstimate (Nat.cast_nonneg _) hLowerEstimate hc0
    hLogTwoNonneg hLogTwoLeOne hSupportEstimate hLevelEstimate hHiNonneg hInterp3 ha0 hScaledSquareBound
  have hfin := QuadraticBoundAlgebra.perturbed_sq_bound_of_quadratic hCastKPos.le hss hs1 hOneLeT hM1 hPl (Nat.cast_nonneg _) hUpperEstimate (Nat.cast_nonneg _) hLowerEstimate hc0 hLogTwoNonneg hLogTwoLeOne
    rfl (QuadraticBoundAlgebra.linear_mul_theta_le_pow (by omega) hLowerEstimate) (normOf_nonneg _) hF hab hScaledSquareBound
  have hrp : (σ' : ℝ) ^ ((3 : ℝ) / 2) = σ' * s := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hCastSigmaPos, Real.rpow_one, hsEq,
      Real.sqrt_eq_rpow]
  rw [hrp]
  calc norm2 (D.supportFiltration.eval2 p) ^ 2 ≤ _ := hfin
    _ = _ := by ring

end ZetaTheory.IsAdmissibleZeta.FiberNormUpperBound
