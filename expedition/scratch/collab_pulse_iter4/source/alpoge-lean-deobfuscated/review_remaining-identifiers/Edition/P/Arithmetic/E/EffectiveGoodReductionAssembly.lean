/- Reading edition
Establishes norm degree and house estimates, controls common divisor degrees and absolute
irreducibility under reduction, and combines these results to obtain good reduction.
-/

import P.Arithmetic.I.IntegralPointReductionStatements
import P.Arithmetic.E.EffectiveAbsoluteIrreducibilityReduction
import P.Arithmetic.H.HomogeneousResultantNormBounds
import P.Arithmetic.G.GoodReductionPolynomialEstimates
import P.Arithmetic.P.ProductWittRelationEmbeddings
import P.Arithmetic.E.ExplicitResultantCoefficientBound
import P.NumberFields.B.BoundedRankPreservationCertificate

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open NumberField Polynomial AuxiliaryTheory goodReductionFromPolynomialBounds
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open D (sylvesterMatrix sylvesterColumn map_sylvester_matrix resultant_degree_bound natDegree_resultant_le)
open HeightElimination (logHouse)
open NumberFields (exists_rank_preservation_certificate)

theorem norm_degree_and_house_bounds_hold : normDegreeAndHouseBounds := norm_bounds_of_resultant_coeff_bound norm_coeff_bound

theorem common_divisor_gap_reduction_holds : commonDivisorGapReduction := by
  intro n N F _ _ A B L hAPos7 hAn hBn hA hB hR
  classical
  have hz : logHouse (0 : 𝓞 F) = 0 := by simp [logHouse, house]
  have hL : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left _ _)) (hA 0)
  set M := sylvesterMatrix n A.natDegree A B with hM
  have hMb : ∀ i j, logHouse (M i j) ≤ L := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hM, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_left]
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hA _
      · rw [hz]; exact hL
    | right j =>
      simp only [hM, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_right]
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hB _
      · rw [hz]; exact hL
  obtain ⟨E₁, hE1Nonneg, hl₁, hK₁⟩ := exists_rank_preservation_certificate F _ _ M L hL hMb
  set M₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => A.coeff A.natDegree with hM5
  obtain ⟨E₂, hE2Nonneg, hl₂, hK₂⟩ := exists_rank_preservation_certificate F 1 1 M₀ L hL fun _ _ => hA _
  have inj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  refine ⟨E₁ * E₂, mul_ne_zero hE1Nonneg hE2Nonneg, ?_, fun K _ φ hE => ?_⟩
  · have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm : ((n + A.natDegree : ℕ) : ℝ) ≤ 2 * n := by
      have : (A.natDegree : ℝ) ≤ n := by exact_mod_cast hAn
      push_cast; linarith
    have hm0 : (0 : ℝ) ≤ ((n + A.natDegree : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((n + A.natDegree : ℕ) : ℝ) = m at hl₁ hm hm0
    have g₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m + m + 1 by positivity)
    have g₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
    have hnLNonneg : 0 ≤ (n : ℝ) * L := mul_nonneg hnNonneg hL
    have b₁ : L + Real.log (m + m + 1) ≤ 4 * (n + 1) * (1 + L) := by nlinarith
    have b₂ : L + Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ 4 * (n + 1) * (1 + L) := by
      push_cast at g₂ ⊢; nlinarith
    have c₁ : logHouse E₁ ≤ 4 * (n + 1) * (4 * (n + 1) * (1 + L)) :=
      (hl₁.trans (mul_le_mul_of_nonneg_left b₁ (by positivity))).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have c₂ : logHouse E₂ ≤ 4 * (n + 1) * (4 * (n + 1) * (1 + L)) :=
      (hl₂.trans (mul_le_mul_of_nonneg_left b₂ (by positivity))).trans
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))
    have e : (0 : ℝ) ≤ (n + 1) ^ 2 * (1 + L) := by positivity
    calc logHouse (E₁ * E₂) ≤ logHouse E₁ + logHouse E₂ := log_house_mul_le12 _ _
      _ ≤ 32 * ((n + 1) ^ 2 * (1 + L)) := by linarith
      _ ≤ 50 * (n + 1) ^ 2 * (1 + L) := by linarith
  · rw [map_mul] at hE
    have hlc : φ (A.coeff A.natDegree) ≠ 0 := by
      intro h0
      have hr := hK₂ K φ (right_ne_zero_of_mul hE)
      have hMapZero : M₀.map φ = 0 := by
        ext i j
        simp only [hM5, Matrix.map_apply, Matrix.of_apply, h0, Matrix.zero_apply]
      have hunit : IsUnit (M₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ inj).2 (leadingCoeff_ne_zero.2 hAPos7))
      rw [hMapZero, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have hDegMap : (A.map φ).natDegree = A.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hlc
    have hNonzero : A.map φ ≠ 0 := fun h0 => hlc (by rw [← coeff_map, h0, coeff_zero])
    refine ⟨hNonzero, fun h h₁ h₂ => ?_⟩
    have k₁ := resultant_degree_bound (e := n) hDegMap.le hNonzero (natDegree_map_le.trans hBn) h₁ h₂
    have k₂ := natDegree_resultant_le (e := n) (φ := B.map (algebraMap (𝓞 F) F))
      (natDegree_map_eq_of_injective inj A) ((Polynomial.map_ne_zero_iff inj).2 hAPos7) (natDegree_map_le.trans hBn)
    have k₃ := hR _ (gcd_dvd_right _ _) (gcd_dvd_left _ _)
    have k₄ := hK₁ K φ (left_ne_zero_of_mul hE)
    rw [hM, map_sylvester_matrix, map_sylvester_matrix] at k₄
    omega

open EffectiveDiophantineBounds.absoluteIrreducibilityReduction LevelPolynomial in
theorem absolute_irreducibility_reduction : absoluteIrreducibilityReduction := by
  have h0 := D.rigidity_of_absolute_irreducibility
  have hp := D.bounded_witnesses_of_factorization
  intro a N F _ _ ParameterInputIndex Λ ha hN hIntegrable hB hirr
  have hΛ : 0 ≤ Λ := hB.nonneg2
  have hN1 : 1 ≤ N := by omega
  have hC : 1 ≤ D.sexticBound a N := Nat.succ_le_of_lt (by unfold D.sexticBound; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (D.sexticBound a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ D.sexticBound a N); linarith
  have hWeightEq : D.dehomogenizeCoefficients (LevelPolynomial.homogenizedFrame a N ParameterInputIndex) = ParameterInputIndex := dehomogenize_homogenized hIntegrable.deg.le hIntegrable.wt
  obtain ⟨hFirstEntryBound, hSecondEntryBound⟩ := D.matrix_entry_log_house_bounds a N F (LevelPolynomial.homogenizedFrame a N ParameterInputIndex) Λ hΛ (homogenized_is_homogeneous_monic hIntegrable) (hB.of_le_const_level a N)
  rw [hWeightEq] at hFirstEntryBound hSecondEntryBound
  obtain ⟨hUnit, hCNonneg, hFirstRankSize, leftRestriction⟩ := exists_rank_preservation_certificate F _ _ (D.differentialMatrix a N ParameterInputIndex) _ hl hFirstEntryBound
  obtain ⟨hSecondUnit, hSecondWithin, hSecondRankSize, rightRestriction⟩ := exists_rank_preservation_certificate F _ _ (D.syzygyMatrix a N ParameterInputIndex) _ hl hSecondEntryBound
  have hGBound := hIntegrable.map (algebraMap (𝓞 F) F)
  obtain ⟨hDerivRel, hConstMod⟩ := h0 D.constant_mod_of_curve_derivation F N (up ParameterInputIndex) hGBound.monic hGBound.deg hN1 hirr
  obtain ⟨hRank, -, hRankBound, -⟩ := D.polynomial_matrix_rank_criteria a N (𝓞 F) ParameterInputIndex F (algebraMap (𝓞 F) F) hN1 (bidegree_of_rectangle hGBound)
  have hFieldResult := hRank fun u w hu _ hR => hDerivRel u w hu.1 hR
  have hIrredResult := hRankBound fun x y _ hy hxy => hConstMod x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨hUnit * hSecondUnit, mul_ne_zero hCNonneg hSecondWithin, ?_, ?_⟩
  · have hDiffBound := fun m n => D.log_height_arithmetic_bound 1 m n _ Λ hΛ hC
    simp only [Nat.cast_one, one_mul] at hDiffBound
    calc logHouse (hUnit * hSecondUnit) ≤ logHouse hUnit + logHouse hSecondUnit := log_house_mul_le12 _ _
      _ ≤ _ := add_le_add (hFirstRankSize.trans (hDiffBound _ _)) (hSecondRankSize.trans (hDiffBound _ _))
      _ = (D.quarticBound a N 1 : ℝ) * (1 + Λ) := by unfold D.quarticBound; push_cast; ring
      _ ≤ base_proof a N 1 ^ 10 * (1 + Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          unfold base_proof
          exact_mod_cast factor_reduction_const_le_pow_ten (d := 1) ha hN
  · intro p _ φ hMapNe hNe81
    rw [map_mul] at hMapNe
    have rR := leftRestriction (PrimeFieldClosure p) φ (left_ne_zero_of_mul hMapNe)
    have hRightRestr := rightRestriction (PrimeFieldClosure p) φ (right_ne_zero_of_mul hMapNe)
    have hMapDeg := hIntegrable.map φ
    obtain ⟨-, hRankLeft, -, hRankRight⟩ := D.polynomial_matrix_rank_criteria a N (𝓞 F) ParameterInputIndex (PrimeFieldClosure p) φ hN1 (bidegree_of_rectangle hMapDeg)
    by_contra hni
    rw [hMapDeg.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, hf0, hg0⟩ := hni fun h1 => by
      have := hMapDeg.deg; rw [h1, natDegree_one] at this; omega
    obtain ⟨hFactorF, hFactorG⟩ := hp D.homogeneous_factor_bounds (PrimeFieldClosure p) p a N _ f g hfg.symm hf hg (by omega) (by omega)
      hMapDeg.deg hNe81 (wt_of_rectangle hMapDeg)
    rcases hFactorG with ⟨u, w, hu, hw', hR, hNonzero⟩ | ⟨x, y, hx, hy, hxy, hNonzero⟩
    · have := hRankLeft hFactorF u w hu hw' hR hNonzero; omega
    · have := hRankRight x y hx hy hxy hNonzero; omega

theorem good_reduction_holds2 : WittGrowthOutsideExceptionalPrimes := by
  intro a N l F _ _ ParameterInputIndex m0 z Λ L hS hD hirr hB hl hm0 hz0 hz2 hx0 hw0 hCond3 hdisc hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have hLambdaNonneg : 0 ≤ Λ := (Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).trans hl
  have hLNonneg : 0 ≤ L := (HeightElimination.logHouse_nonneg2 _).trans hz0
  obtain ⟨hLogHouseBound, hBD, hDerivHouse⟩ := derivative_log_house_bounds hS hB hl ha hN
  have hNatDegree : (derivative ParameterInputIndex).natDegree ≤ N := (natDegree_derivative_le _).trans (by rw [hS.deg]; omega)
  obtain ⟨hADegree, hCeilBound⟩ := norm_degree_and_house_bounds_hold a N F ParameterInputIndex (derivative ParameterInputIndex) (2 * Λ + base_proof a N 1) ha hN hS hNatDegree
    (nat_degree_coeff_derivative_le4 hS) hDerivHouse hBD
  obtain ⟨hBDegree, hBc⟩ := norm_degree_and_house_bounds_hold a N F ParameterInputIndex (directionalDerivative9 l ParameterInputIndex) (2 * Λ + base_proof a N 1) ha hN hS
    (directional_deriv_nat_degree_le hS l) (directional_deriv_coeff_degree_le hS l) hDerivHouse hLogHouseBound
  obtain ⟨A, hADef⟩ : ∃ A, A = norm2 ParameterInputIndex (derivative ParameterInputIndex) := ⟨_, rfl⟩
  obtain ⟨B, hBDef⟩ : ∃ B, B = norm2 ParameterInputIndex (directionalDerivative9 l ParameterInputIndex) := ⟨_, rfl⟩
  obtain ⟨coverConst, hConstDef5⟩ : ∃ coverConst : ℝ, coverConst = base_proof a N 1 ^ 4 * (1 + (2 * Λ + base_proof a N 1)) := ⟨_, rfl⟩
  rw [← hADef] at hADegree hCeilBound
  rw [← hBDef] at hBDegree hBc
  rw [← hConstDef5] at hCeilBound hBc
  have hHomMap2 : ∀ (K : Type) [Field K] (ψ : 𝓞 F →+* K),
      A.map ψ = norm2 (ParameterInputIndex.map (mapRingHom ψ)) (derivative (ParameterInputIndex.map (mapRingHom ψ))) := by
    intro K _ ψ
    rw [hADef, map_norm_from_zero ψ hS.monic, derivative_map]
  have hHomMap : ∀ (K : Type) [Field K] (ψ : 𝓞 F →+* K),
      B.map ψ = norm2 (ParameterInputIndex.map (mapRingHom ψ))
        ((l : K[X][X]) * derivative (ParameterInputIndex.map (mapRingHom ψ)) - D.coeffwiseDerivative2 (ParameterInputIndex.map (mapRingHom ψ))) := by
    intro K _ ψ
    rw [hBDef, map_norm_from_zero ψ hS.monic, map_directional_derivative2]
    rfl
  have hAPos7 : A ≠ 0 := by
    intro h
    have e := hHomMap2 F (algebraMap (𝓞 F) F)
    rw [h, Polynomial.map_zero] at e
    exact hD.ne e.symm
  obtain ⟨resultant, hResultantNe, hEnvSpec2, hResidueSpec2⟩ := common_divisor_gap_reduction_holds (a * N ^ 2) N F A B coverConst hAPos7 hADegree hBDegree hCeilBound hBc (by
    intro h h1 h2
    have e1 := hHomMap2 F (algebraMap (𝓞 F) F)
    have e2 := hHomMap F (algebraMap (𝓞 F) F)
    rw [e1] at h1
    rw [e2] at h2
    have key : h.natDegree + N < (norm2 (ParameterInputIndex.map (mapRingHom (algebraMap (𝓞 F) F)))
        (derivative (ParameterInputIndex.map (mapRingHom (algebraMap (𝓞 F) F))))).natDegree := hD.R h h1 h2
    rw [← e1, natDegree_map_eq_of_injective (IsFractionRing.injective (𝓞 F) F)] at key
    exact key)
  obtain ⟨E2, hE2Spec2, hE2Bound2, hE2Spec⟩ := absolute_irreducibility_reduction a N F ParameterInputIndex Λ ha hN hS hB hirr
  obtain ⟨denomPoly, hDenomDef⟩ : ∃ denomPoly : 𝓞 F,
      denomPoly = ∑ j ∈ Finset.range (a * N ^ 2 + 1), A.coeff j * z 0 ^ j * z 2 ^ (2 * N * (a * N ^ 2 - j)) := ⟨_, rfl⟩
  have hZ2Ne : algebraMap (𝓞 F) F (z 2) ≠ 0 := fun h =>
    hw0 ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).1 h)
  have hDenomNe : denomPoly ≠ 0 := by
    intro h
    have e := map_homogenized_eval_sum (algebraMap (𝓞 F) F) A hADegree (2 * N) (z 0) (z 2) hZ2Ne
    rw [← hDenomDef, h, map_zero, hHomMap2 F (algebraMap (𝓞 F) F)] at e
    rcases mul_eq_zero.1 e.symm with h1 | h1
    · exact pow_ne_zero _ hZ2Ne h1
    · exact hdisc h1
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb1 : base_proof a N 1 = 30 * ((a : ℝ) * N ^ 2) := by unfold base_proof; push_cast; ring
  have hConstEq4 : coverConst = (30 * ((a : ℝ) * N ^ 2)) ^ 4 * (1 + (2 * Λ + 30 * ((a : ℝ) * N ^ 2))) := by rw [hConstDef5, hb1]
  have hCoverNonneg : 0 ≤ coverConst := by rw [hConstEq4]; exact mul_nonneg (by positivity) (by positivity)
  have hLogHouseZ2 : logHouse (z 2) ≤ L := by nlinarith [HeightElimination.logHouse_nonneg2 (z 2)]
  have hTermBound : ∀ j ∈ Finset.range (a * N ^ 2 + 1),
      logHouse (A.coeff j * z 0 ^ j * z 2 ^ (2 * N * (a * N ^ 2 - j))) ≤ coverConst + ((a : ℝ) * N ^ 2) * L := by
    intro j hj
    have hj' : j ≤ a * N ^ 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 := log_house_mul_le12 (A.coeff j * z 0 ^ j) (z 2 ^ (2 * N * (a * N ^ 2 - j)))
    have h2 := log_house_mul_le12 (A.coeff j) (z 0 ^ j)
    have h3 := log_house_pow_le11 (z 0) j
    have h4 := log_house_pow_le11 (z 2) (2 * N * (a * N ^ 2 - j))
    have h5 := hCeilBound j
    have hcast : ((2 * N * (a * N ^ 2 - j) : ℕ) : ℝ) * logHouse (z 2) =
        ((a * N ^ 2 - j : ℕ) : ℝ) * (2 * N * logHouse (z 2)) := by push_cast; ring
    have hExpBound : ((a * N ^ 2 - j : ℕ) : ℝ) * (2 * N * logHouse (z 2)) ≤ ((a * N ^ 2 - j : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_left hz2 (Nat.cast_nonneg _)
    have h7 : (j : ℝ) * logHouse (z 0) ≤ j * L := mul_le_mul_of_nonneg_left hz0 (Nat.cast_nonneg _)
    have hSumL : ((a * N ^ 2 - j : ℕ) : ℝ) * L + (j : ℝ) * L = ((a : ℝ) * N ^ 2) * L := by
      rw [Nat.cast_sub hj']; push_cast; ring
    linarith
  have hLogHouseBound4 : logHouse denomPoly ≤ coverConst + ((a : ℝ) * N ^ 2) * L + ((a : ℝ) * N ^ 2 + 1) := by
    have hBoundNonneg : 0 ≤ coverConst + ((a : ℝ) * N ^ 2) * L := by positivity
    have := D.log_house_integral_sum_le _ _ hBoundNonneg hTermBound
    rw [Finset.card_range, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at this
    rw [hDenomDef]
    exact this
  have hFourLeDeg : (4 : ℝ) ≤ (a : ℝ) * N ^ 2 := by nlinarith
  have hfin := good_reduction_combined_bound (e := 1) hFourLeDeg le_rfl hLambdaNonneg hLNonneg hConstEq4
  simp only [mul_one, one_mul] at hfin
  push_cast at hEnvSpec2
  refine ⟨resultant * E2 * (z 0 * (z 2 * (m0 * denomPoly))),
    mul_ne_zero (mul_ne_zero hResultantNe hE2Spec2) (mul_ne_zero hx0 (mul_ne_zero hw0 (mul_ne_zero hCond3 hDenomNe))), ?_, ?_⟩
  · rw [hb1] at hE2Bound2 ⊢
    linarith [log_house_mul_le12 (resultant * E2) (z 0 * (z 2 * (m0 * denomPoly))), log_house_mul_le12 resultant E2, log_house_mul_le12 (z 0) (z 2 * (m0 * denomPoly)),
      log_house_mul_le12 (z 2) (m0 * denomPoly), log_house_mul_le12 m0 denomPoly]
  · intro p _ σ hSigmaNe hNe81
    obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝓞 F →+* PrimeFieldClosure p, ψ = (D.wittConstCoeff (p := p) (K := PrimeFieldClosure p)).comp σ := ⟨_, rfl⟩
    have hPsiApply : ∀ u, ψ u = D.wittConstCoeff (σ u) := fun u => by rw [hψ]; rfl
    have hM : ψ (resultant * E2 * (z 0 * (z 2 * (m0 * denomPoly)))) ≠ 0 := by
      rw [hPsiApply]; exact (hSigmaNe.map D.wittConstCoeff).ne_zero
    simp only [map_mul, mul_ne_zero_iff] at hM
    obtain ⟨⟨hMemLeft3, hMemRight3⟩, hPsiEq, hwAux, hSmul, hDPsi⟩ := hM
    obtain ⟨residue, hResidueEq⟩ := hResidueSpec2 (PrimeFieldClosure p) ψ hMemLeft3
    have hMapDeg : (ParameterInputIndex.map (mapRingHom σ)).map (mapRingHom (D.wittConstCoeff (p := p) (K := PrimeFieldClosure p))) = ParameterInputIndex.map (mapRingHom ψ) := by
      rw [hψ]; exact bivariate_map_map σ _ ParameterInputIndex
    refine ⟨rectangle_representation_map σ hS, ?_, ?_, ?_, hPsiApply _ ▸ hPsiEq, hPsiApply _ ▸ hwAux, hPsiApply _ ▸ hSmul, ?_⟩
    · rw [hMapDeg]
      exact ⟨ha, hN, rectangle_representation_map ψ hS, by rw [← hHomMap2 (PrimeFieldClosure p) ψ]; exact residue,
        fun h h1 h2 => by rw [← hHomMap2 (PrimeFieldClosure p) ψ] at h1 ⊢; rw [← hHomMap (PrimeFieldClosure p) ψ] at h2; exact hResidueEq h h1 h2⟩
    · rw [hMapDeg]; exact hE2Spec p ψ hMemRight3 hNe81
    · rw [hMapDeg, ← hHomMap2 (PrimeFieldClosure p) ψ, ← hPsiApply, ← hPsiApply]
      have e := map_homogenized_eval_sum ψ A hADegree (2 * N) (z 0) (z 2) hwAux
      rw [← hDenomDef] at e
      intro h0
      apply hDPsi
      rw [e, h0, mul_zero]
    · intro q
      rw [rho_map_compatibility a N (𝓞 F) (WittVector p (PrimeFieldClosure p)) σ ParameterInputIndex m0 q, show (fun i => σ (z i)) = σ ∘ z from rfl,
        ← map_mv_polynomial_eval, hrel q, map_zero]

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
