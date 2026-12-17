/- Reading edition
Combines perturbation, reduction and stabilizer hypotheses with the supplied auxiliary
estimates to obtain both stated Galois trace descent conclusions.
-/

import P.PureShimura.E.EffectivePadicCosetAndPrimeBounds
import P.PureShimura.D.DomainEffectiveConstantBounds
import P.PureShimura.E.EffectiveGaloisDescentWitnesses
import P.PureShimura.C.CombinedDescentWitnessBound
import P.PureShimura.T.TorusElementWitnessBound
import P.SpecialSubvarieties.Q.QuadraticCoreStatementBound
import P.PureShimura.R.RankReductionAssembly

set_option autoImplicit false
namespace PureShimuraBounds2.Setup6
open PureShimura2 EffectiveLieBound GeometricPointStabilizers
theorem combined_trace_descent_consequences : frameworkImpliesTowerBounds := fun lv hLvAux descentMap _ _ _ _ p r hPrimeInput S x rk ty => by
  have ne := LocalizedEtaleBounds.core_bound_two_mul_sq
  have hBaseLemma := number_field_galois_facts; have derivation_eq_fderiv_chart := B.derivation_eq_fderiv_chart; have main_step_holds := B.main_step_holds; have hAuxLemma := unipotent_criterion_holds; have mk := galois_rep_exists; have hFinalLemma := primitiveIdempotents_holds
  have := wellFormed_holds; have := EffectiveLieBound.A.centralizer_conjugation_statement; have := EffectiveLieBound.A.subspace_conjugation_statement; have := EffectiveLieBound.A.auxiliary_bound_of_function_estimate; have := EffectiveLieBound.A.nilpotent_bracket_of_nonabelian; have := CentralizersAndDiscriminants.root_system_of_toral; have := HasBoundedProjectiveCoords.spectrumCard; have log := padic_logVector_properties
  have hChain := PadicLevelBounds.HasBoundedProjectiveCoords.main_statement_of_inputs4; have := tangent_rank_well_defined
  have : BoundedIndexNonvanishingSubgroup := polynomialNonvanishing_of_unipotent hAuxLemma
  have hDerivedFact : BoundedDiagonalTorsion := by apply DiagonalTorsionFromInverse <;> with_reducible assumption
  have gen : PrimeToPTorsionGeneration := by apply GenerationFromBlock <;> with_reducible assumption
  have ta : FixesCombinedOffsets := by apply TransferLemmas.periodPoint2 <;> with_reducible assumption
  have exists_iterated_contraction : EffectiveLieBound.BoundedSymplecticDiagonalization := by apply CentralizersAndDiscriminants.exists_iterated_contraction <;> with_reducible assumption
  have hTraceFact : GenericElementIsStrip := by apply CentralizersAndDiscriminants.kernel_split_of_minimal <;> with_reducible assumption
  have hHeightFact : StripCentralizerStructure := by apply CentralizersAndDiscriminants.centralizer_split_of_minimal <;> with_reducible assumption
  have hDegreeFact : GaloisTwistNormalization := by apply PrimePowerGaloisDescent.finiteness_of_wellFormed <;> with_reducible assumption
  have hControlFact : UnipotentConjugationSeparation := by apply IsCheapDecodable.projection_conj_bound_of_inputs <;> with_reducible assumption
  have ch : ∀ {R}, Setup6.absoluteConstsBounded R → ∃ c ≤ A 9 R, globalConst c := fun a => exists_conductor_constant a.1 a.2.1 p a.2.2 r
  have hCBound : ∀ {D U₀ R}, Setup6.absoluteConstsBounded R → ParameterBoundsSetup S D U₀ R → ∃ c ≤ A 80 R, envelopeConst S D c := fun a i => ignoreExtra (E.galoisDescent2.exists_algebraic_root_constant a.1 S _ i.hFinMod.2)
  have hCNBound : ∀ {D U₀ R}, ParameterBoundsSetup S D U₀ R → ∃ c ≤ A 9 R, ∃ n ≤ A 9 R, conductorInertiaConst S D c n := fun i => i.x_of_ground_relation_and_m.imp fun _ h => ⟨standardProductBasis h.1, relativeMass h.2⟩
  have pl : ∀ {D U₀ D' shiftedIndexPrime R}, Setup6.absoluteConstsBounded R → ParameterBoundsSetup S D U₀ R → ParameterBoundsSetup S D' shiftedIndexPrime R → ∃ c ≤ A 80 R, pairComparisonConst S D D' c := fun a i i' =>
    flipFirstBlock (B.paired_galois_bound_of_prime_inputs (hundred_le_lam a.1) (ch a) hBaseLemma ne hAuxLemma log hFinalLemma (standardProductBasis i.sz.1) (standardProductBasis i'.sz.1) (hCNBound i) (hCNBound i'))
  have hNZetaBound : ∀ {D U₀ R}, Setup6.absoluteConstsBounded R → ParameterBoundsSetup S D U₀ R → ∃ N ≤ A 80 R, ∃ ζ, flagWeightsSatisfy (A 80 R) ζ ∧ ∃ c ≤ A 80 R, subspaceTripleConst S D U₀ c N ζ := fun a i => by
    have : E.BoundedFrobeniusPrime → EffectiveBoundStatement := fun _ => (ch a).imp fun _ h => h.2
    obtain ⟨r₀, b, _, r2, exists_model_with_given_periods, ⟨c, c', b', ζ, z, hIgnore⟩, -⟩ := i.hIgnore
    exact ⟨r₀, standardProductBasis b, ζ, height_bound_mono6 z (standardProductBasis le_rfl), flipFirstBlock (B.exists_subspace_triple_const_bound (hundred_le_lam (j := 15) a.1) descentMap HasBoundedProjectiveCoords.spectrumCard_bound_of_tangent_limit hAuxLemma log hFinalLemma main_step_holds hDerivedFact hTraceFact
      (by apply B.extension_of_inputs <;> with_reducible assumption) x rk i.selectionMatrix r2 exists_model_with_given_periods (standardProductBasis b') hIgnore (ignoreExtra (E.galoisDescent2.exists_bounded_constant3 a.1 S _ i.hFinMod.1))
        (flipFirstBlock (CentralizersAndDiscriminants.exists_discriminant_const_bound (hundred_le_lam a.1) hFinalLemma _ (standardProductBasis i.sz.1) (killing_det_le_ack a.1 i.sz))))⟩
  refine ⟨fun D U₀ R a i => flipFirstBlock (SubstitutionDerivativeSystem.heights_bound_uniform (hundred_le_lam a.1) hBaseLemma mk hChain hDerivedFact log hLvAux ty (hCBound a i) (pl a i i) (hNZetaBound a i)
    (flipFirstBlock (CentralizersAndDiscriminants.exists_bound_of_containsSpecialLinear (hundred_le_lam a.1) descentMap D (standardProductBasis i.sz.1) (killing_det_le_ack a.1 i.sz)))), fun D D' U₀ shiftedIndexPrime f R a i ⟨cr, hCrBound, lm, _⟩ i' hf => ?_⟩
  have c : E.BoundedFrobeniusPrime → EffectiveBoundStatement := fun _ => (ch a).imp fun _ h => h.2
  have : E.BoundedFrobeniusPrime → LocalGaloisTwistExistence := fun h => AuxiliaryBounds.level_input_of_grading wellFormed_holds (c h) hBaseLemma derivation_eq_fderiv_chart
  have st : PrimePowerGaloisDescent.N.ZetaZerosReduction S := by apply PrimePowerGaloisDescent.N.main_of_inputs5 <;> with_reducible assumption
  obtain ⟨r₀, b, _, r2, exists_model_with_given_periods, -, hIgnore⟩ := i.hIgnore
  obtain ⟨_, _, _, _, _, _, _, _, d⟩ := cr
  obtain ⟨c, c', b', hIgnore⟩ := hIgnore ⟨by_contra fun e => d.cut.chartData2.1.1 (funext fun i => absurd i.pos e), d.cut.chartData2.1.2⟩
  have hDimLe : QuantitativeReduction.mul_supported D.n ≤ A 4 R := segmentProfile a.1 (toPoint2 a.1 (scale2 a.1 (Setup6.ad a.1 (standardProductBasis i.sz.1) (constantLift a.1 (by decide))) (standardProductBasis i.sz.1))) (toPoint2 a.1 (standardProductBasis i.sz.1))
  have t := TransferLemmas.exists_height_const_bound a.1 D i.sz lm
  exact flipFirstBlock (SubstitutionDerivativeSystem.exists_combined_descent_witness_bound (hundred_le_lam a.1) hBaseLemma mk hChain (st x.ar.2.1 rk ty) (hCBound a i) (hCBound a i') (pl a i i') (hNZetaBound a i) (hNZetaBound a i') (standardProductBasis b)
    (flipFirstBlock (SubstitutionDerivativeSystem.exists_prime_reduction_witness_bound (hundred_le_lam a.1) hHeightFact weighted_simplex_statement log hBaseLemma hDerivedFact hChain ty (primeToPTorsion_of_core_inputs a.1 hLvAux descentMap hDerivedFact D hCrBound) (standardProductBasis b) r2 exists_model_with_given_periods (standardProductBasis b') hIgnore))
    (flipFirstBlock (PrimePowerGaloisDescent.exists_level_bound_witness (hundred_le_lam (j := 41) a.1) (ignoreExtra (ch a)) hBaseLemma derivation_eq_fderiv_chart hAuxLemma hDegreeFact main_step_holds gen hDerivedFact tangent_rank_well_defined exists_iterated_contraction EffectiveLieBound.A.subspace_conjugation_statement S ty (standardProductBasis hf) D (standardProductBasis i.sz.1)
      (flipFirstBlock (IsCheapDecodable.exists_galois_comparison_bound (hundred_le_lam (j := 29) a.1) hControlFact main_step_holds gen hDerivedFact S x.ar.2.2.2.2.2.2.2 ty D (standardProductBasis i.sz.1) (up (killing_det_le_ack a.1 i.sz)) (ignoreExtra t)
        (flipFirstBlock (exists_torus_element_witness_bound (hundred_le_lam (j := 15) a.1) D (standardProductBasis i.sz.1) (up hDimLe) (flipFirstBlock (hPrimeInput _ _ (hundred_le_lam (j := 6) a.1) (segmentProfile a.1 (Setup6.ad a.1 hDimLe (constantLift a.1 (by decide)))
          (Setup6.ad a.1 (Setup6.ad a.1 (constantLift a.1 (by decide)) (standardProductBasis i.sz.1)) (standardProductBasis i.sz.1))))))))) (ignoreExtra t)))
    (SubstitutionDerivativeSystem.transport_step_witness_one lv descentMap CentralizersAndDiscriminants.estimates_of_bounded_fibers discrete_value_height_bounds_holds main_step_holds log wellFormed_holds ta exists_iterated_contraction hDerivedFact gen hChain x.hIgnore.2.2.2.2.1 ty D' D _))
end PureShimuraBounds2.Setup6
