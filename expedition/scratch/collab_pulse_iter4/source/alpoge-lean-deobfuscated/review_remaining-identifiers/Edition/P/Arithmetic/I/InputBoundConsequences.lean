/- Reading edition
Derives the general, logarithmic and hyperbolic cases from a double
exponential input bound. The last argument uses dual bases and
algebraic relations to obtain a pair of equivariant filtrations.
-/

import P.Arithmetic.A.AckermannHeightBoundAssembly
import P.Arithmetic.I.IndependentMonomialsOfSections
import P.Arithmetic.O.OrderedLevelsFromDeterminantControl
import P.Arithmetic.V.ValuationBoundsForVolumeSums
import P.Arithmetic.H.HomogeneousEvaluationAndVolumeWitnesses
import P.Arithmetic.H.HyperbolicReductionByCoordinateLifts
import P.Arithmetic.T.TranscendentalLineSpecialization
import P.Hyperbolicity.H.HyperbolicProofInputAssemblyPart2
import P.Arithmetic.D.DerivationBasisFromTranscendence
import P.Vojta.S.SignedPolynomialEncodingCorrectness
import P.Vojta.R.RationalDerivationsFromDifferentials
import P.Vojta.D.DerivationCoordinatesForPluriForms
import P.Vojta.T.TranscendenceDegreeOverRationals

namespace ArithmeticCore.DoubleExpInput

open V.SchemeSetting2

theorem cases_of_input_bound (h : JacobianRatioFieldGenerationBound fun n => 2 ^ 2 ^ (n + 12)) : ImportedGeneralCase ∧ ImportedLogarithmicSpecialAck ∧ Hyperbolic2 := by
  have hBase := volume_bound_of_log_form_input pluriform_evaluation_of_basis
  obtain ⟨field, point, hyp⟩ := specialization_and_family_bounds_of_lift ProjectiveHeights2.monomial_section_criterion_holds (le_refl 16)
    (ordered_levels_from_controlled_ratios _ (fun _ => Nat.two_pow_pos _) h)
    (HyperbolicHeightReduction3 trdeg_over_rational Hyperbolic2.Log2.left_conclusion hBase)
  exact ⟨fun g M r e B X hd hX ne gen => field g M r B _ X hd hX ne fun n₀ =>
      volume_witnesses_of_general_bound hBase M r e X B n₀ (fun j => (hd.2.1 j).1) gen,
    fun g M r e B hd F _ _ y hy ne => (point g M r B _ hd F y hy ne).imp_right fun ⟨X, a, b, c, d, no⟩ =>
      ⟨X, a, b, c, d, fun gen => no (volume_witnesses_of_general_bound hBase M r e X B a (fun j => (hd.2.1 j).1) gen)⟩, hyp⟩

theorem dual_bound_exists : SearchHeights2.DualBasisAndAlgebraicRelations :=
  SearchHeights2.dual_derivation_basis_reduction signed_polynomial_correctness rational_derivation_basis

theorem final_consequence : EquivariantFiltrationPair := line_input_of_dual_derivations dual_bound_exists

end ArithmeticCore.DoubleExpInput
