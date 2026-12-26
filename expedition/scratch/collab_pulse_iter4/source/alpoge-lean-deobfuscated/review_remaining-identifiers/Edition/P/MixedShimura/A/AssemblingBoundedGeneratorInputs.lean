/- Reading edition
Combines several extension, orbit and splitting hypotheses into bounded number-field
generators and then into the second-step statement of the special framework.
-/

import P.MixedShimura.E.EffectiveReductionStepStatements
import P.MixedShimura.D.DenominatorsAndAlternatingFormIdentities
import P.MixedShimura.L.LocalDataProductSplitting
set_option autoImplicit false
noncomputable section
section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast mem_base_change_iff_forall_linear_map mem_of_cast_mem_span commutator_mem_span lieOfPredicate commutator_mem mem_normalizer_iff3 tailIndicator lowProjection pp IsSymplecticLieWithLowScalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem bounded_generators_of_ext : Ext → SymmetricOrthogonalProjectorBounds → InvariantSubspaceProjectorDescription → ProjectorAdmissibleLieConstruction → ProjectorTransportCongruence → GaloisSplitDataTransport := by
  intro E hO hR hS hK g r R₀ hRAuxiliary hg hr
  obtain ⟨cO, hCOBound, hO⟩ := hO r R₀ hRAuxiliary hr
  obtain ⟨cR, hRBound20, hR⟩ := hR g r R₀ hRAuxiliary hg hr
  obtain ⟨cS, hCSBound, hS⟩ := hS g r R₀ hRAuxiliary hg hr
  have b1 := NatPowerBound.id2.pow cR
  have b2 := ((NatPowerBound.const 2).mul (NatPowerBound.id2.pow cO)).mul (b1.mul b1)
  obtain ⟨c, hCPoly, hc⟩ := (((((NatPowerBound.const 2).mul b2).mul b2).add ((b1.add (NatPowerBound.const 2)).pow cS)).add NatPowerBound.id2).outputMatrix (GrowthBounds.le_E_succ_of_Le (k := 11) hRAuxiliary (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  clear b1 b2
  refine ⟨c, hCPoly, fun σ T T' u Y 𝔨 B L mm t ad => ?_⟩
  replace hc := hc (Y + 2) (by omega)
  beta_reduce at hc
  obtain ⟨m1, -, -, -, hShiftAux, hShiftCompat, hShiftSpec⟩ := E.zero_add_shift_eq_mixed_add_zero
  obtain ⟨D₀, χ, hDZeroSpec, hDZeroBound, hχ, ho⟩ := hO L Y t.1.2.1 t.2.2.2
  obtain ⟨D, P, hDLe22, pj, hB⟩ := hR (tau2 T) mm.src.2 B Y t.2.2.1 fun w h => span_induction_cast (U := 𝔨.toSubmodule)
    (mulRightLinearMap _ ℝ (realMatrix w)) _ (fun a x => by
      have := rat_cast_mem_base_change (K := ℝ) (t.1.2.2.1 a x w h)
      rwa [Special2.G.cast_mul5] at this) _ (((hShiftSpec g r T mm.src).2.1 _ _ _ t.1).1.1 ad).1.2.2
  obtain ⟨P', pj', hP⟩ := hK g r σ _ _ _ D P mm.pure pj
  obtain ⟨γ, level14, B', hTail19, st, s1, s2, hB'⟩ := hS (tau2 T') mm.tgt.2 D P' pj'
  obtain ⟨hProjectionAux, k⟩ := pair_congruence_of_projector_compat E mm t.1 ad pj.2.1 hB hP pj.1
  clear hO hR hS hK hP hB
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pj.1.ne'
  have D2 : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hDZeroSpec.ne'
  have hq : ∀ X : ReducedFourVertexData r ℚ, X.IsSymm → (D₀ : ℚ) • X - (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) ∈ L :=
    fun X x => mem_of_cast_mem_span (K := ℚ) (ho ℚ X x)
  have hMemLOfTraceZero : ∀ X : ReducedFourVertexData r ℚ, X.IsSymm → (∀ i j, ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace = 0) → X ∈ L := fun X x h => by
    have := hq X x
    rwa [show (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = 0 from Matrix.ext h, sub_zero,
      Submodule.smul_mem_iff _ D2] at this
  have hPairSymm : ∀ a b : MixedShimura2.IsPowerProductForm g r ℚ, (alternatingPairing ℚ a b).IsSymm := fun a b => ((m1 g r).1 ℚ 0 0 0 0 0 a b 0 0).2.2.2.1
  have bL : ∀ a b, IsTrivialOn D P' a → IsTrivialOn D P' b → alternatingPairing ℚ a b ∈ L := fun a b x y =>
    hMemLOfTraceZero _ (hPairSymm a b) fun i j => hProjectionAux _ (hχ i j).2.2.2 a b x y
  obtain ⟨pr, r1, r2, hProjectionSpec⟩ : ∃ pr : MixedShimura2.IsPowerProductForm g r ℚ →ₗ[ℚ] MixedShimura2.IsPowerProductForm g r ℚ, (∀ w, IsTrivialOn D P' (pr w)) ∧
      (∀ w, blockMatrixAction (P'.map (Int.castRingHom ℚ)) w = (D : ℚ) • pr w) ∧ ∀ w, Lower2 1 w → Lower2 D (pr w) :=
    ⟨(D : ℚ)⁻¹ • blockMatrixAction (P'.map (Int.castRingHom ℚ)), fun w => by
      rw [LinearMap.smul_apply, ← map_smul]; exact fixed_projectorAction_of_idempotent pj'.2.1 _, fun w => (smul_inv_smul₀ D1 _).symm,
      fun w ⟨_, W, e⟩ => ⟨pj.1, blockMatrixAction P' W, by
        rw [Nat.cast_one, one_smul] at e
        rw [LinearMap.smul_apply, smul_inv_smul₀ D1, ← e]; exact projectorAction_map (Int.castRingHom ℚ) P' W⟩⟩
  obtain ⟨p, s, hs, hw⟩ := (hShiftSpec g r T' mm.tgt).1
  obtain ⟨n₁, -, v1, hNOneSpec⟩ := group_action_mem_and_coordinates E (one_mem _) p hs mm.tgt
  have hTransport10 := (hShiftCompat g r _ (group_condition_of_symplectic_and_symm E (one_mem _) p hs)).2.2.1 ⊥ T' mm.tgt
  rw [show toR (1 : MatrixFamily g ℚ) = 1 from Special2.G.cast_one6, Matrix.one_mul] at v1 hNOneSpec
  generalize rationalSymplecticAction (jacobiBlockMatrix 1 p s) T' = T₁ at hw n₁ v1 hNOneSpec hTransport10
  have a₁ := ((hShiftAux g r).2.2 T₁ n₁).1
  obtain ⟨t₁, le₁, e₁, -⟩ := (hShiftSpec g r T₁ n₁).2.2.1 _ a₁.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, hWitness, hss⟩ := ((hShiftSpec g r T₁ n₁).2.1 _ _ _ t₁).1.1 (by rw [← e₁ hw]; exact a₁)
  have mem : ∀ (c : ℤ) v X, toSubmodule2 (c : ℚ) 0 (v + (c : ℚ) • p) (X + alternatingPairing ℚ p v + (2 * c : ℚ) • s) ∈ MixedShimura2.partner T₁ →
      toSubmodule2 (c : ℚ) 0 v X ∈ specialHull ⊥ T' := fun c v X h => (hTransport10 _).2 (by
    rw [conjugate_lie_block E (one_mem _) p hs c Special2.G.infinitesimal_symplectic_zero]
    simpa [pairing_eq_bilinear_pairing, specialHull] using le_sup_left (b := modular_uniform_below_budget g ⊥) h)
  have hLeComapB : weight_polynomial_matrix_bound (MixedShimura2.partner T₁) ≤ B'.comap (mulLeftLinearMap _ ℚ (intToRat γ.1)) := fun v h => (hB' v).2 (fixed_iff_projectorAction_eq_smul.2
    (sub_eq_zero.1 (Matrix.ext fun i j => eq_zero_of_forall_dvd3 fun N hPos13 => by
      obtain ⟨b, z, n, -, hz, -, e, -⟩ := k 0 v (-alternatingPairing ℚ p v) (mem _ _ _ (by
        simpa using le₁ ((mem_mk_false_iff E t₁).2 ⟨0, zero_mem _, v, h, 0, zero_mem _, rfl⟩))) N hPos13
      obtain ⟨x, hx⟩ := (lower_iff_exists_int_entries.1 hz).2 i j
      simp only [Int.cast_zero, zero_smul, sub_zero] at e
      exact ⟨x, by rw [e, hx]; simp⟩)).symm)
  have lL : two_pow_mono (MixedShimura2.partner T₁) ≤ L := fun S h => hMemLOfTraceZero S (t₁.2.1 S h) fun i j => eq_zero_of_forall_dvd3 fun N hPos13 => by
    obtain ⟨b, z, n, -, -, -, -, e⟩ := k 0 0 S (mem _ _ _ (by
      simpa using le₁ ((mem_mk_false_iff E t₁).2 ⟨0, zero_mem _, 0, zero_mem _, S, h, rfl⟩))) N hPos13
    simpa using e _ (hχ i j).2.2.2
  have hNegPSpec := k 1 (-p) (-((2 : ℚ) • s)) (mem _ _ _ (by simpa [alternating_pairing_self, lowerRightBlock2] using hw))
  simp only [Int.cast_one, one_smul, r2, ← smul_sub] at hNegPSpec
  obtain ⟨w, hWEq⟩ : ∃ w, -p - pr (-p) = w := ⟨_, rfl⟩
  have hSolveForB : ∀ b z (N : ℕ), (D : ℚ) • (-p - b - pr (-p - b)) = (N : ℚ) • z → b = w - (D : ℚ)⁻¹ • (N : ℚ) • z + pr b :=
    fun b z N e => by rw [← e, inv_smul_smul₀ D1, ← hWEq, map_sub]; abel
  have hWLower : Lower2 D w := by
    obtain ⟨b, z, -, hb, hz, -, e, -⟩ := hNegPSpec 1 one_pos
    have := ((hb.of_dvd2 pj.1 (one_dvd _)).sub2 (hProjectionSpec b hb)).add ((hz.inv_nat_smul pj.1).of_dvd2 pj.1 (by simp))
    nth_rewrite 1 [hSolveForB b z 1 e] at this
    simpa using this
  have hDSqPos := Nat.mul_pos pj.1 pj.1
  obtain ⟨X, hXEq⟩ : ∃ X, -((2 : ℚ) • s) + alternatingPairing ℚ (-p) w = X := ⟨_, rfl⟩
  have hXSymm : X.IsSymm := hXEq ▸ (hs.smul _).neg.add (hPairSymm _ _)
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = Ω := ⟨_, rfl⟩
  have hOmegaLower : Lower2 (D * D) Ω := eΩ ▸ lower_iff_exists_int_entries.2 ⟨hDSqPos, fun i j => by
    obtain ⟨q, q0, V, hVSpec⟩ := exists_denominator (-p)
    obtain ⟨b, z, n, hb, hz, hn, e, e'⟩ := hNegPSpec q q0
    obtain ⟨x, hx⟩ := e' _ (hχ i j).2.2.2
    obtain ⟨y, hy⟩ := (((hn.of_dvd2 hDSqPos (one_dvd _)).add ((((Lower2.int V).scaledBoxBudget hz).inv_nat_smul pj.1).of_dvd2 hDSqPos (by simp))).sub2
      (hWLower.scaledBoxBudget (hProjectionSpec b hb))).trace (χ i j)
    have : X = (-((2 : ℚ) • s) + alternatingPairing ℚ (-p) b - n) + (n + (D : ℚ)⁻¹ • alternatingPairing ℚ (V.map Int.cast) z - alternatingPairing ℚ w (pr b)) -
        alternatingPairing ℚ (pr (-p)) (pr b) := by
      rw [← hXEq, hVSpec]
      exact rearrange (hSolveForB b z q e) hWEq _ _
    refine ⟨(D * D : ℕ) * (q * x) + y, ?_⟩
    rw [of_apply, this, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, hx, hProjectionAux _ (hχ i j).2.2.2 _ _ (r1 _) (r1 _),
      sub_zero, mul_add, ← hy]
    push_cast
    rfl⟩
  obtain ⟨c₀, sc, hCZeroLower, hHalfXSubCZeroMemL⟩ : ∃ c₀ : ReducedFourVertexData r ℚ, c₀.IsSymm ∧ Lower2 (2 * D₀ * (D * D)) c₀ ∧ (2 : ℚ)⁻¹ • X - c₀ ∈ L := by
    refine ⟨((2 * D₀ : ℕ) : ℚ)⁻¹ • Ω, IsSymm.smul (eΩ ▸ IsSymm.ext fun i j => by rw [of_apply, of_apply, (hχ i j).2.1]) _,
      hOmegaLower.inv_nat_smul (by omega), ?_⟩
    have := L.smul_mem ((2 * D₀ : ℕ) : ℚ)⁻¹ (hq X hXSymm)
    rwa [eΩ, smul_sub, smul_smul, show ((2 * D₀ : ℕ) : ℚ)⁻¹ * D₀ = 2⁻¹ by push_cast; field_simp] at this
  have hGammaSymplectic := ((E.fr.hL2 g).2.1 γ).1
  have hGammaSymplEq := SymplecticGroup.mem_iff'.1 hGammaSymplectic
  have hBPrimeCompat : IsSplitGadget level14 B' L := ⟨hTail19.2.1, t.1.2.1, st, fun a x b y => by
    rw [← mul_nonsing_inv_cancel_left _ a (SymplecticGroup.symplectic_det hGammaSymplectic)] at x ⊢
    rw [← mul_nonsing_inv_cancel_left _ b (SymplecticGroup.symplectic_det hGammaSymplectic)] at y ⊢
    change altForm _ _ ∈ L
    rw [altForm_similitude (hGammaSymplEq.trans (one_smul ℚ _).symm), one_smul]
    exact bL _ _ ((hB' _).1 x) ((hB' _).1 y)⟩
  obtain ⟨n₂, t2, v2, hNTwoSpec⟩ := group_action_mem_and_coordinates E hGammaSymplectic (intToRat γ.1 * -w) sc.neg mm.tgt
  have hyPos : lowerUnit T' + cast2 ℝ (-w) ∈ baseChangeSubmodule ℝ (B'.comap (mulLeftLinearMap _ ℚ (intToRat γ.1))) := by
    have := add_mem (scalar_extension_mono hLeComapB hWitness) (rat_cast_mem_base_change (A := pr (-p)) ((hB' _).2 (r1 _)))
    rwa [v1, add_assoc, show realMatrix p = cast2 ℝ p from rfl, ← Special2.G.cast_add6, show p + pr (-p) = -w by rw [← hWEq]; abel] at this
  have hCastMulNegW : realMatrix (intToRat γ.1 * -w) = toR (intToRat γ.1) * cast2 ℝ (-w) := Special2.G.cast_mul5 _ _
  have up : (D + 2) ^ cS ≤ (Y + 2) ^ c := le_trans (by gcongr) ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc))
  refine ⟨_, _, level14, B', group_condition_of_symplectic_and_symm E hGammaSymplectic _ sc.neg, denom_unipotent_lift ((Lower2.int γ.1).of_dvd2 hCZeroLower.1 (one_dvd _))
    (((Lower2.int γ.1).mul hWLower.neg2).of_dvd2 hCZeroLower.1 ⟨2 * D₀ * D, by ring⟩) hCZeroLower.neg2,
    le_trans (by gcongr) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc)),
    ⟨hBPrimeCompat, generator_bound_mono s1 up, generator_bound_mono s2 up, generator_bound_mono t.2.2.2 (by omega)⟩, ((hShiftSpec g r _ n₂).2.1 _ _ _ hBPrimeCompat).1.2
      ⟨by rw [t2, ← (E.fr.hL2 g).1]; exact hTail19, ?_, ?_⟩⟩
  · rw [v2, hCastMulNegW, ← Matrix.mul_add]
    exact span_induction_cast (mulLeftLinearMap _ ℝ (toR (intToRat γ.1))) _ (fun a x => by
      have := rat_cast_mem_base_change (K := ℝ) (U := B') (A := intToRat γ.1 * a) x
      rwa [Special2.G.cast_mul5] at this) _ hyPos
  · have b1 : alternatingPairing ℝ (cast2 ℝ (pr (-p))) (lowerUnit T' + cast2 ℝ (-w)) ∈ baseChangeSubmodule ℝ L := span_induction_cast (alternatingPairing ℝ _) _
      (fun a x => map_altBilinear (K := ℝ) _ a ▸ rat_cast_mem_base_change (bL _ a (r1 _) ((hB' a).1 x))) _ hyPos
    have b2 := add_mem (scalar_extension_mono lL hss) (Special2.G.real_cast_mem_complex_span_iff.2 (add_mem (rat_cast_mem_base_change (K := ℝ) hHalfXSubCZeroMemL) (Submodule.smul_mem _ (2 : ℝ)⁻¹ b1)))
    have hPairMulEq : scaledBoxBudget (toR (intToRat γ.1) * cast2 ℝ (-w)) (toR (intToRat γ.1) * lowerUnit T') = alternatingPairing ℝ (cast2 ℝ (-w)) (lowerUnit T') :=
      (altForm_similitude (k := 1) (by
        have := congrArg (cast2 ℝ) hGammaSymplEq
        rw [Special2.G.cast_mul5, Special2.G.cast_mul5, Special2.G.cast_J] at this
        exact this.trans (one_smul _ _).symm) _ _).trans (one_smul _ _)
    rwa [hNTwoSpec, hCastMulNegW, hPairMulEq, rearrange_rules hWEq hXEq, ← add_assoc, ← hNOneSpec]
end MixedShimura2.PointedDifferentialAlgebra
end
section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast cast_mul5 cast_smul3 cast_sub2 cast_J lieOfPredicate commutator_mem scaledPairSpan HasBoundedIntegralEntries IsStrictHullCandidate Frame2 leftMulLinearMap rightMulLinearMap bounded_integral_entries_symplectic_form)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem bounded_product_decomposition_of_criterion (extInput : WeaklySpecialLatticeStatement) (hRegular18 : ProductCompatibilityStatement) : Ext → BoundedSymplecticIdempotentNormalForm → ProductDecompositionCriterion → PolynomialProductDecompositionBound := by
  intro E hS hD g r R₀ hR hg hr
  have F : Frame2 := ⟨E.fr.hOneLeL4, E.fr.hL2, E.zero_add_shift_eq_mixed_add_zero.1, E.zero_add_shift_eq_mixed_add_zero.2.1, E.zero_add_shift_eq_mixed_add_zero.2.2.1, E.zero_add_shift_eq_mixed_add_zero.2.2.2.1, E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.1, E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.2.1, extInput, hRegular18⟩
  obtain ⟨cS, hCSBound, hS⟩ := hS g R₀ hR hg
  have hGrowth := (((IsPowerBounded.const (Fintype.card (SymplecticIndex g))).add IsPowerBounded.eq_zero_of_zsmul_eq_zero).add (((IsPowerBounded.id2.pow 2).add IsPowerBounded.eq_zero_of_zsmul_eq_zero).pow cS)).add IsPowerBounded.id2
  obtain ⟨c, hCPoly, hc⟩ := ((hGrowth.pow 9).add (((IsPowerBounded.eq_zero_of_zsmul_eq_zero.mul hGrowth).mul hGrowth).mul ((IsPowerBounded.eq_zero_of_zsmul_eq_zero.mul IsPowerBounded.id2).mul IsPowerBounded.id2))).outputMatrix (GrowthBounds.le_E_succ_of_Le (k := 1) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  refine ⟨c, hCPoly, fun X T m ⟨γ, N, hγ, hN, hGammaNSpec⟩ => ?_⟩
  obtain ⟨β, ε, 𝔨, B, pβ, hBetaSpec, hEpsilonSpec, hEpsilonAux, e0, C⟩ := exists_block E F (F.action_mem_and_complexStructure m hγ).1 hGammaNSpec
  obtain ⟨k, hKSpec, α, s, ⟨D, A, hDSpec, hDLe22, hASpec, eA⟩, e⟩ := hS _ ε hEpsilonSpec hEpsilonAux C.adj
  obtain ⟨g₁, rfl⟩ := Nat.exists_eq_add_of_le hKSpec
  have dg : (diagonal fun i : SymplecticIndex (k + g₁) => if k ≤ ((Sum.elim id id i : Fin (k + g₁)) : ℕ) then (1 : ℚ) else 0) =
      up (Fin.natAdd k) 1 := by
    rw [← Matrix.mul_one (diagonal _), ← up_castAdd_add_up_natAdd k g₁, mul_add, mul_up_of_intertwines (diagonal_mul_incl _ _), mul_up_of_intertwines (diagonal_mul_incl _ _), mul_one,
      mul_one]
    refine (congrArg₂ _ ((congrArg _ ?_).trans up_zero) (congrArg _ ?_)).trans (zero_add _)
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_neg a.isLt.not_ge))).trans diagonal_zero
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_pos (Nat.le_add_right _ _)))).trans diagonal_one
  rw [dg] at e
  obtain ⟨P, hP⟩ : ∃ P, Fintype.card (SymplecticIndex (k + g₁)) + 2 + (N ^ 2 + 2) ^ cS + N = P := ⟨_, rfl⟩
  obtain ⟨T₀, m₀, T₁, m₁, kOne, B₁, eT, t, r1⟩ := exists_product_split_of_local_data E F hD (P := P) C s e hDSpec
    (HasBoundedIntegralEntries.up (show HasBoundedIntegralEntries ((N ^ 2 + 2) ^ cS) _ from ⟨A, hASpec, eA⟩) (by rw [pow_one]; omega)) (by omega) (by omega)
    (by rw [pow_one]; omega)
  have p := group_condition_of_symplectic_and_symm E s (0 : MixedShimura2.IsPowerProductForm _ r ℚ) isSymm_zero
  refine ⟨k, g₁, P ^ 9 + 2 * P * P * (2 * N * N), rfl, Nat.pos_of_ne_zero fun z => e0 ?_, ?_, jacobiBlockMatrix α 0 0 * β * intToRat γ.1,
    _, T₀, m₀, T₁, m₁, kOne, B₁, _, matrix_condition_mul (matrix_condition_mul p pβ) (F.matrix_condition_of_fixes_low_vectors hγ),
    ((denom_unipotent_lift ⟨hDSpec, A, eA⟩ (denom_zero2 hDSpec) (denom_zero2 hDSpec)).mul hBetaSpec).mul (Lower2.int γ.1), ?_, ?_, isBoundedSplitData_mono t (Nat.le_add_right _ _), r1⟩
  · subst z
    rw [Subsingleton.elim (1 : MatrixFamily 0 ℚ) 0, up_zero, zero_mul] at e
    rw [← nonsing_inv_mul_cancel_left _ ε (SymplecticGroup.symplectic_det s), e, mul_zero]
  · have hPos13 := Nat.cast_nonneg (α := ℝ) N
    refine le_trans ?_ ((hc (N + 2) (by linarith)).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) c))
    have : (N : ℝ) ≤ N + 2 := by linarith
    generalize (N : ℝ) + 2 = W at this
    have hTrans := hPos13.trans this
    rw [← hP]
    push_cast
    gcongr
  · have : D ≤ P := by omega
    rw [mul_one]
    exact le_add_left (by gcongr)
  · change rationalSymplecticAction _ T = _
    rw [((F.hPullData _ r T m).2.2.2 _ (F.matrix_condition_of_fixes_low_vectors hγ)).2.2 _ (matrix_condition_mul p pβ), ← F.arithmetic_action_of_mem,
      ((F.hPullData _ r _ (F.action_mem_and_complexStructure m hγ).1).2.2.2 _ pβ).2.2 _ p, eT]
end MixedShimura2.PointedDifferentialAlgebra
end
section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast mem_base_change_iff_forall_linear_map mem_of_cast_mem_span commutator_mem_span lieOfPredicate commutator_mem mem_normalizer_iff3 tailIndicator lowProjection pp IsSymplecticLieWithLowScalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem second_step_of_all_inputs : Ext → GaloisTransportUnique → GlobalSections2 → CorrespondenceTransportUnderAction → GaloisSplitDataTransport → ProductDecompositionCriterion → PolynomialProductDecompositionBound → SymplecticActionHeightBound → CornerReductionHeightBound → ProductPairBound → Special2.GenusDescentStep := by
  intro E g2 h0 hQ hL hD hN hH hP hB g M lv r R₀ hR hg hr hM
  obtain ⟨-, -, -, -, hAux, gc⟩ := E.b
  have M0 : 0 < M := (lv g le_rfl).elim fun _ x => x.elim fun _ y => y.grading_rep.1
  obtain ⟨cN, bN, hN⟩ := hN g r R₀ hR hg hr
  obtain ⟨cH, hCHBound, hH⟩ := hH g M (lv g le_rfl) r R₀ hR hg hr hM
  choose! sExp hRBound20 hP using fun a (ha : a ≤ g) => hP a M (lv a ha) (g - a) r R₀ hR ((Nat.sub_le g a).trans hg) (ha.trans hg) hr hM
  choose! lExp bL hL using fun a (ha : a ≤ g) => hL a r R₀ hR (ha.trans hg) hr
  choose! qExp bQ hQ using fun a (ha : a ≤ g) => hQ a r R₀ hR (ha.trans hg) hr
  obtain ⟨c1, b1, h1⟩ : ∃ c1 ≤ GrowthBounds.E 13 R₀, ∀ a ≤ g, sExp a + lExp a + qExp a + cH + Fintype.card (PreservesUpper a r M) ^ 2 ≤ c1 :=
    ⟨_, le_rfl, fun a ha => by
      have x1 := hRBound20 a ha
      have hLBound := bL a ha
      have hQBound := bQ a ha
      have hALeG := ha.trans hg
      exact (GrowthBounds.le_E_succ_of_Le (k := 12) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))⟩
  have hPowGrowth := (IsPowerBounded.id2.add IsPowerBounded.eq_zero_of_zsmul_eq_zero).pow cN
  have hNestedPowGrowth := (hPowGrowth.add IsPowerBounded.eq_zero_of_zsmul_eq_zero).pow c1
  obtain ⟨c, hCPoly, hc⟩ := ((((IsPowerBounded.const c1).mul (hNestedPowGrowth.mul (hNestedPowGrowth.add IsPowerBounded.one2))).add (hNestedPowGrowth.mul hNestedPowGrowth)).add
    ((((hPowGrowth.mul hNestedPowGrowth).add ((hNestedPowGrowth.add hPowGrowth).add (((IsPowerBounded.one2.add IsPowerBounded.id2).add IsPowerBounded.eq_zero_of_zsmul_eq_zero).pow c1))).add IsPowerBounded.eq_zero_of_zsmul_eq_zero).pow c1)).outputMatrix (GrowthBounds.le_E_succ_of_Le (k := 13) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  clear hRBound20 bL bQ bN hCHBound b1
  refine ⟨c, hCPoly, fun X T k _ y hY2 hT hYSpec => ?_⟩
  clear hCPoly hR hg hr hM
  obtain ⟨g₀, g₁, Y, rfl, g1, hY, α, D, T₀, m₀, T₁, m₁, 𝔨, B, L, pα, dα, hDLe22, eα, t, ad, hWitness, ins⟩ := hN X T hT.1 hYSpec
  have hP := hP g₁ (by omega)
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨_, _, hLevelSum⟩ := (lv (g₀ + g₁) (by omega))
  obtain ⟨_, _, hLevelZero⟩ := (lv g₀ (by omega))
  obtain ⟨_, _, hLevelOne⟩ := (lv g₁ (by omega))
  have b := h1 (g₀ + g₁) le_rfl
  have b₀ := h1 g₀ (by omega)
  have b₁ := h1 g₁ (by omega)
  change rationalSymplecticAction α T = _ at eα
  obtain ⟨k₁, l₁, d₁, p₁, t₁⟩ := hH T k α D ⟨hT.1, inferInstance, hT.2.1, fun i j => by
    have := (y (i, j)).2; rwa [hT.2.2] at this⟩ pα dα
  rw [eα] at p₁ t₁
  obtain ⟨S, k₂, hSSpec, hs, l₂, d₂, p₂, t₂⟩ := hP T₀ m₀ T₁ m₁ k₁ Y 𝔨 B L p₁ t ad hWitness
  have := p₂.2.1
  have := binaryEquiv k₂
  have up : ∀ (W : ℝ) (a e : ℕ), X ≤ W → a ≤ Y → e ≤ c1 → ((a : ℝ) + 2) ^ e ≤ ((W + 2) ^ cN + 2) ^ c1 := fun W a e w ha he => by
    have : (a : ℝ) ≤ (W + 2) ^ cN := (Nat.cast_le.2 ha).trans (hY.trans (by gcongr))
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) he).trans (by gcongr)
  have u1 := up X D cH le_rfl hDLe22 (by omega)
  have hUpperBound := up X Y (sExp g₁) le_rfl le_rfl (by omega)
  have hX := (hc X hY2).2
  beta_reduce at hX
  have hNestedPowNonneg : 0 ≤ ((X + 2) ^ cN + 2) ^ c1 := by positivity
  have hX1 : c1 * (((X + 2) ^ cN + 2) ^ c1 * (((X + 2) ^ cN + 2) ^ c1 + 1)) + ((X + 2) ^ cN + 2) ^ c1 *
    ((X + 2) ^ cN + 2) ^ c1 ≤ X ^ c := le_trans (le_add_of_nonneg_right (by positivity)) hX
  clear hX
  generalize ((X + 2) ^ cN + 2) ^ c1 = V at u1 hUpperBound hNestedPowNonneg hX1
  refine ⟨g₀, by omega, T₀ + idempotent_combination_mul g₀ S, L, k₂, this, fun i => ⟨_, p₂.2.2.2 i.1 i.2⟩, l₁.trans l₂, ?_,
    ⟨p₂.1, p₂.2.2.1, fun _ => rfl⟩, ?_, t.1.2.1, fun σ T' hTPrime 𝔲 Z hu z hTransport10 hZSpec nb => ?_⟩
  · have a₂ : (Module.finrank ℚ k₂ : ℝ) ≤ Module.finrank ℚ k * (D + 2) ^ cH * (Y + 2) ^ sExp g₁ := by
      exact_mod_cast d₂.trans (Nat.mul_le_mul_right _ d₁)
    calc _ ≤ (Module.finrank ℚ k : ℝ) * V * V := a₂.trans (by gcongr)
      _ = V * V * Module.finrank ℚ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (by positivity)) hX1) (Nat.cast_nonneg _)
  · have hyPos := ht_nonneg y
    have a := ((h0.1 _ _).2.2.2 k y (co_ne_zero2 (hAux _ r M _ _ hLevelSum) hT.1) hT.2.2).1
    have a₁ : projectiveHeight (co M (diagonalPullProduct T₀ T₁)) ≤ V * (ht y + 1) := t₁.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a 1) (by positivity)).trans (by gcongr))
    have a₂ : projectiveHeight (co M (T₀ + idempotent_combination_mul g₀ S)) ≤ V * ((V + 1) * (ht y + 1)) := t₂.trans
      ((mul_le_mul_of_nonneg_left (show _ ≤ (V + 1) * (ht y + 1) by linarith) (by positivity)).trans (by gcongr))
    have a₃ : (Fintype.card (PreservesUpper g₀ r M) : ℝ) ^ 2 ≤ c1 := by exact_mod_cast le_trans (Nat.le_add_left _ _) b₀
    refine ((h0.1 _ _).2.2.2 k₂ _ (co_ne_zero2 (hAux _ r M _ _ hLevelZero) p₂.1) fun _ => rfl).2.trans ?_
    calc _ ≤ (Fintype.card (PreservesUpper g₀ r M) : ℝ) ^ 2 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ ≤ c1 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ = c1 * (V * (V + 1)) * (ht y + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hX1) (by positivity)
  have hNBAux := pair_bound_nonneg nb
  obtain ⟨n₁, s1, s2, hShiftSpec2, -⟩ := shift E m₁ hSSpec.neg
  have hSCompat := ((hD g₀ g₁ r).1 _ m₀ _ m₁).2.2.2.2.2.1 S hSSpec
  have hShiftAdmissible : MixedShimura2.IsAdmissibleExtension (mk true 𝔨 B L) (T₁ + idempotent_combination_mul g₁ (-S)) := ((E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.2.2 g₁ r _ n₁).2.1 𝔨 B L t.1).1.2
    ⟨s1.symm ▸ ad, s2.symm ▸ hWitness, by rwa [hShiftSpec2, ← sub_eq_add_neg]⟩
  obtain ⟨U, u, mk, hUSpec⟩ := gc _ r M M0 hLevelSum.is_galois_of_algebraic_alg_closed σ (fixes_root_of_fixes_level_root M0 z) T hT.1
  obtain ⟨U₀, u₀, mk₀, hUZeroSpec⟩ := gc _ r M M0 hLevelZero.is_galois_of_algebraic_alg_closed σ (fixes_root_of_fixes_level_root M0 z) _ p₂.1
  obtain ⟨U₁, u₁, mk₁, -⟩ := gc _ r M M0 hLevelOne.is_galois_of_algebraic_alg_closed σ (fixes_root_of_fixes_level_root M0 z) _ n₁
  obtain ⟨γ, hGammaMem, hGammaSpec, rfl⟩ := exists_lowFixing_relating_conjugates E (hAux _ r M _ _ hLevelSum) hUSpec hTransport10
  obtain ⟨γ₀, hGammaZeroMem, hGammaZeroSpec, e₀⟩ := exists_lowFixing_relating_conjugates E (hAux _ r M _ _ hLevelZero) hZSpec hUZeroSpec
  have hGammaZeroBound := hQ g₀ (by omega) γ₀ 1 1 _ Z _ _ hGammaZeroMem lowFixing_one hGammaZeroSpec (CongruenceAndGaloisLifting.rat_matrix_one ▸ Lower2.int 1) (symmetric_subspace_sup hu t.1.2.1) nb
  rw [← e₀, ((E.fr.hL2 _).2.2.1 _).1] at hGammaZeroBound
  obtain ⟨uTwo, mk₂, -⟩ := ((E.is_galois_of_algebraic_alg_closed.2.1 _ _).1 σ _ _ _ (((E.is_galois_of_algebraic_alg_closed.2.1 _ _).1 σ _ _ _ mk₁).2.2.1 _ _ _ _ _ mk₀)).2.2.2 r (degree4 r)
  change GaloisThetaTransport2 σ (diagonalPullProduct _ _) (diagonalPullProduct _ _) _ at mk₂
  rw [hSCompat, ← eα] at mk₂
  obtain ⟨β, pβ, hBetaAux, eβ⟩ := g2 _ r σ T U _ u uTwo α pα mk mk₂
  obtain ⟨u', -, hUPrimeSpec⟩ := ((E.is_galois_of_algebraic_alg_closed.2.1 _ _).1 σ _ _ _ mk).1
  obtain ⟨β₁, D₁, level14, B', hBasis, hDegree, hDOneBound, t', hTail19⟩ := hL g₁ (by omega) σ _ _ _ Y 𝔨 B L mk₁ t hShiftAdmissible
  obtain ⟨β₂, hBetaTwoMem, hBetaTwoDegree, hBetaTwoSpec⟩ := ((hD g₀ g₁ r).1 _ mk₀.tgt _ mk₁.tgt).2.2.2.2.2.2.2 β₁ D₁ hBasis hDegree
  have hBSpec := hB g₀ g₁ r _ _ _ _ ((Y + 2) ^ lExp g₁ + Y) _ 𝔨 B level14 B' L 𝔲 (isBoundedSplitData_mono t (Nat.le_add_left _ _))
    (isBoundedSplitData_mono t' (Nat.le_add_right _ _)) hShiftAdmissible hTail19 hu (hSCompat.symm ▸ ins) hGammaZeroBound
  rw [hSCompat, ← eα, ← hBetaTwoSpec, eβ, ← ((E.zero_add_shift_eq_mixed_add_zero.2.2.2.1 _ r U mk.tgt).2.2.2 β pβ).2.2 _ hBetaTwoMem] at hBSpec
  have hBetaProdMem := matrix_condition_mul hBetaTwoMem pβ
  have hBetaProdInvMem := (E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.2.1 _ r _ hBetaProdMem).1
  have hGammaProdBound := hQ _ le_rfl (γ * (β₂ * β)⁻¹) α⁻¹ (D * D₁) 𝔲 _ _ _ (matrix_condition_mul hGammaMem hBetaProdInvMem) (E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.2.1 _ r _ pα).1
    (by simpa [mul_comm D₁] using hGammaSpec.mul ((hBetaTwoDegree.mul (dα.of_shared_interval hBetaAux hUPrimeSpec)).inv2 hBetaProdMem.1)) ((dα.inv2 pα.1).up hDegree.1) hu hBSpec
  rw [arithmetic_action_inv_apply2 E pα hT.1, ((E.zero_add_shift_eq_mixed_add_zero.2.2.2.1 _ r _ ((E.zero_add_shift_eq_mixed_add_zero.2.2.2.1 _ r U mk.tgt).2.2.2 _ hBetaProdMem).1).2.2.2 _ hBetaProdInvMem).2.2 _ hGammaMem,
    arithmetic_action_inv_apply2 E hBetaProdMem mk.tgt] at hGammaProdBound
  refine bound_mono2 hGammaProdBound (le_trans ?_ (le_trans (le_add_of_nonneg_left ?_) (hc (X + Z) (by linarith)).2))
  · have v1 := up (X + Z) Y (lExp g₁) (by linarith) le_rfl (by omega)
    have v2 : (Y : ℝ) ≤ (X + Z + 2) ^ cN := hY.trans (by gcongr; linarith)
    have v3 : (D : ℝ) ≤ (X + Z + 2) ^ cN := (Nat.cast_le.2 hDLe22).trans v2
    have hDOneRealBound : (D₁ : ℝ) ≤ ((X + Z + 2) ^ cN + 2) ^ c1 := le_trans (by exact_mod_cast hDOneBound) v1
    have hZPowBound : (1 + Z + 2) ^ qExp g₀ ≤ (1 + (X + Z) + 2) ^ c1 :=
      (pow_le_pow_right₀ (by linarith) (show _ ≤ c1 by omega)).trans (by gcongr; linarith)
    push_cast
    refine (pow_le_pow_right₀ (le_add_of_nonneg_of_le (by positivity) one_le_two) (show _ ≤ c1 by omega)).trans ?_
    gcongr
  · positivity
end MixedShimura2.PointedDifferentialAlgebra
end
