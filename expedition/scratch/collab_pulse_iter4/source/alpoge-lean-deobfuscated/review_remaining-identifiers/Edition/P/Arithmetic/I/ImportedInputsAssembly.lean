/- Reading edition
Proves existence of smooth refinements and admissible local parameters, relates the
localization to the pole vanishing subgroup and maximal ideal, and assembles all imported
inputs into one bundle.
-/

import P.Arithmetic.W.WeightedSystemImportBridge
import P.Arithmetic.H.HeightAndFinitenessConclusions
import P.Hyperbolicity.L.LocallyPrincipalIdealSheafTools
import P.Hyperbolicity.M.ModelTransferAlongSchemeTowersPart2
import P.Hyperbolicity.S.SmoothModelsAndLocalMonomialGenerators
import P.Hyperbolicity.P.ProjectiveModelChartRealization
import P.Hyperbolicity.M.ModelChartIdealGeneration
import P.Vojta.H.HeightOneTestForLocalMembership
import P.Vojta.H.HeightOneLocalizationsAreDivisorial
import P.Vojta.R.RegularDomainsAreIntegrallyClosed
import R.AdditionalResults.S.SmoothSchemeStalksAndComponents

noncomputable section

open AlgebraicGeometry ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Hyperbolic2 ArithmeticCore.Hyperbolic2.Log2.LocalMonomialGenerators IsLocalRing

namespace ArithmeticCore.PluriformRegularity

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ImportedModel L K} {b : Fin (X.M + 1)}

theorem smooth_refinement_exists : SmoothRefinementExists := by
  intro L K _ _ _ _ Y
  obtain ⟨X₀, f₀, ι₀, hSpec, hc₀⟩ := extension_companion L K Y
  obtain ⟨t₀, ht₀, hT0Spec⟩ := exists_nonempty_smooth_tower Log2.resolution_exists ⟨ι₀, hSpec, hc₀⟩
  obtain ⟨Y₁, η₁, ⟨ι₁, hc₁⟩, -, hch₁⟩ := Log2.exists_model_at_tower_top compatible_chart_ideals_homogeneous_gen L K Y X₀ f₀ hSpec t₀ ⟨ι₀, hc₀⟩ ht₀
  exact ⟨Y₁, fun b => smooth_chart_of_smooth hc₁ hT0Spec b, hch₁⟩

theorem localization_mem_maximal_iff (q : PrimeSpectrum (X.chart2 b)) (t : Localization.AtPrime q.asIdeal) :
    localizationToField (X.chart2 b) q t ∈ localMaximalIdeal X b q ↔ t ∈ maximalIdeal (Localization.AtPrime q.asIdeal) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl t
  have h := congrArg (localizationToField (X.chart2 b) q) (IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) a s)
  rw [map_mul, localizationToField_algebraMap, localizationToField_algebraMap] at h
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff _ q.asIdeal]
  refine ⟨fun ⟨s', a', hs', ha', h'⟩ => ?_, fun ha => ⟨s, a, s.2, ha, h⟩⟩
  have e : s' * a = s * a' := Subtype.ext (by push_cast; rw [← h, ← h']; ring)
  exact (q.isPrime.mem_or_mem (e ▸ q.asIdeal.mul_mem_left _ ha')).resolve_left hs'

theorem localization_to_field_injective (q : PrimeSpectrum (X.chart2 b)) : Function.Injective (localizationToField (X.chart2 b) q) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl t
  have h := congrArg (localizationToField (X.chart2 b) q) (IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) a s)
  rw [map_mul, ht, mul_zero, localizationToField_algebraMap] at h
  rw [show a = 0 from Subtype.ext h.symm]
  exact IsLocalization.mk'_zero _

theorem span_eq_maximal_iff (q : PrimeSpectrum (X.chart2 b)) {n : ℕ} (z : Fin n → Localization.AtPrime q.asIdeal) :
    spanOver (X.localRing2 b q) (fun i => localizationToField (X.chart2 b) q (z i)) = localMaximalIdeal X b q ↔
      Ideal.span (Set.range z) = maximalIdeal (Localization.AtPrime q.asIdeal) := by
  have key : ∀ t, localizationToField (X.chart2 b) q t ∈ spanOver (X.localRing2 b q) (fun i => localizationToField (X.chart2 b) q (z i)) ↔
      t ∈ Ideal.span (Set.range z) := fun t => by
    rw [Ideal.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc, h⟩
      choose c' hc' using fun i => (mem_localRing_iff_exists_preimage X b q _).1 (hc i)
      exact ⟨c', localization_to_field_injective q (by simp [h, hc'])⟩
    · rintro ⟨c, rfl⟩
      exact ⟨fun i => localizationToField _ q (c i), fun i => (mem_localRing_iff_exists_preimage X b q _).2 ⟨_, rfl⟩, by simp⟩
  constructor
  · intro h
    ext t
    rw [← key, h, localization_mem_maximal_iff]
  · intro h
    ext w
    constructor
    · rintro ⟨c, hc, hw⟩
      have hR : w ∈ localRingSubalgebra q := hw ▸ sum_mem fun i _ => (localRingSubalgebra q).mul_mem (hc i) ((mem_localRing_iff_exists_preimage X b q _).2 ⟨_, rfl⟩)
      obtain ⟨t, rfl⟩ := (mem_localRing_iff_exists_preimage X b q _).1 hR
      rw [localization_mem_maximal_iff, ← h, ← key]
      exact ⟨c, hc, hw⟩
    · intro hw
      obtain ⟨t, rfl⟩ := (mem_localRing_iff_exists_preimage X b q _).1 (localIdeal_subset_localRing q hw)
      rwa [key, h, ← localization_mem_maximal_iff]

theorem admissible_parameters_exist : ExistsLocalParametersAtClosedPoint := by
  intro L K _ _ _ _ X n b q hn hX hq
  have := hX b
  have := chart_finiteType X b
  have : IsNoetherianRing (X.chart2 b) := Algebra.FiniteType.isNoetherianRing L _
  obtain ⟨s, hs, hCard⟩ := (IsNoetherian.noetherian
    (maximalIdeal (Localization.AtPrime q.asIdeal))).exists_span_finset_card_eq_spanFinrank
  rw [smooth_chart_maximalIdeal_spanFinrank X hn b q hq] at hs
  refine ⟨_, (span_eq_maximal_iff q fun i => ((s.equivFinOfCardEq hs).symm i : Localization.AtPrime q.asIdeal)).2 ?_⟩
  rw [← hCard]
  congr 1
  exact (Set.range_comp Subtype.val _).trans (by simp)

theorem local_differential_span : LocalDifferentialSpan := by
  intro L K _ _ _ _ X n b q z hq hz w hw
  choose z' hz' using fun i => (mem_localRing_iff_exists_preimage X b q _).1 (localIdeal_subset_localRing q (hz ▸ generator_mem_local_span q z i))
  obtain rfl : (fun i => localizationToField (X.chart2 b) q (z' i)) = z := funext hz'
  obtain ⟨t, rfl⟩ := (mem_localRing_iff_exists_preimage X b q _).1 hw
  obtain ⟨c, hc⟩ := field_differential_eq_local_sum X b q hq z' ((span_eq_maximal_iff q z').1 hz) t
  exact ⟨_, fun i => (mem_localRing_iff_exists_preimage X b q _).2 ⟨c i, rfl⟩, hc⟩

theorem regular_affine_charts : RegularAffineCharts := by
  intro L K _ _ _ _ X n hn hX b
  refine ⟨(Subalgebra.fg_iff_finiteType _).2 (chart_finiteType X b), exists_eq_div_of_mem_chart X b, fun q => ?_, fun q => ?_⟩
  · have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap L (X.chart2 b)))) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (hX b))
    have := SchemeGeometry.regular_stalk_of_smooth_over_field
      (Spec.map (CommRingCat.ofHom (algebraMap L (X.chart2 b)))) (show Spec (CommRingCat.of (X.chart2 b)) from q)
    exact IsRegularLocalRing.of_ringEquiv (R := (Spec (CommRingCat.of (X.chart2 b))).presheaf.stalk q)
      (StructureSheaf.stalkIso (X.chart2 b) q).toRingEquiv.symm
  · obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    have hle : X.localRing2 b ⟨m, hm.isPrime⟩ ⊆ localRingSubalgebra q := local_ring_antitone hqm
    obtain ⟨z, hz⟩ := admissible_parameters_exist L K X n b ⟨m, hm.isPrime⟩ hn hX hm
    have hD := local_differential_span L K X n b _ z hm hz
    refine ⟨z, fun i => hle (localIdeal_subset_localRing _ (hz ▸ generator_mem_local_span _ z i)), ?_⟩
    rintro w ⟨s, hs, ha⟩
    obtain ⟨c, hc, hca⟩ := hD _ (mem_local_ring_of_mem_chart _ ha)
    obtain ⟨c', hc', hcs⟩ := hD _ (mem_local_ring_of_mem_chart _ s.2)
    refine ⟨fun i => (s : K)⁻¹ * (c i - w * c' i), fun i => (localRingSubalgebra q).mul_mem (inv_mem_local_ring_of_not_mem_prime hs)
      ((localRingSubalgebra q).sub_mem (hle (hc i)) ((localRingSubalgebra q).mul_mem ⟨s, hs, ha⟩ (hle (hc' i)))), ?_⟩
    have hL := (KaehlerDifferential.D L K).leibniz (s : K) w
    rw [hca, hcs] at hL
    have : KaehlerDifferential.D L K w = (s : K)⁻¹ • ((s : K) • KaehlerDifferential.D L K w) := by
      rw [smul_smul, inv_mul_cancel₀ (ne_zero_of_notMem hs), one_smul]
    rw [this, eq_sub_of_add_eq hL.symm, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← sub_smul, smul_smul]

theorem inputs : Inputs where
  initialEstimate := smooth_refinement_exists
  height10 := regular_affine_charts
  parameters := admissible_parameters_exist
  generate := local_differential_span
  heightEstimate := height_one_divisorial
  heightReduction := height_one_reduction regular_implies_normal
  heightLeftTail := fun L K _ _ _ _ X Δ =>
    ImportedLogarithmicSpecialAck.local_jacobian_data_of_frame_and_wedge ImportedLogarithmicSpecialAck.local_normal_crossing_frame ImportedLogarithmicSpecialAck.wedge_independence_and_evaluation L K X Δ.toImported
  differentials := fun L K _ _ _ _ p => ⟨ImportedLogarithmicSpecialAck.MaximalJacobianDerivation.exists_dual_derivations4, fun _ hτ =>
    ⟨ImportedLogarithmicSpecialAck.PolynomialFibreFiniteness.span_kaehlerD_eq_top hτ, ImportedLogarithmicSpecialAck.PolynomialFibreFiniteness.pluriform_eq_power_of_trans_basis hτ⟩,
      (ImportedLogarithmicSpecialAck.wedge_independence_and_evaluation L K p).2⟩

end ArithmeticCore.PluriformRegularity
