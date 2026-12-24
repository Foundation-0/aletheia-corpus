/- Reading edition
Defines component branch divisors and proves their evaluation and degree formulas,
transfers nodal reduction data under parameter inversion, constructs divisor
specialization data with expected component degrees, and packages the results.
-/

import P.Arithmetic.L.LocalChartSelectionAndUnitRatio

noncomputable section
namespace ArithmeticCore.Pipeline.LocalChartSelection
open coordinateData.V IsLocalRing Polynomial IntermediateField Module PlaneChartConstruction
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]
  {W : ValuationSubring K} [H : ResidueFieldHypotheses W] {f x y z : L} {U U' : ValuationSubring L} {b b' : GoodReductionData L W} {V : ResidualTranscendentalValuation L W}
  {m : ℕ} {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q)

theorem irreducible_cover_inv_eq (hf : Transcendental K f) : residualTranscendenceLocus W f⁻¹ = residualTranscendenceLocus W f := (H.h.closure K L W H.rat f hf).2.2.1

theorem exists_nodal_reduction_inv (T : ν.HasSimpleMarkedFibersAndDivisor) : ∃ ν' : MarkedReductionData W f⁻¹ Q, ν'.N = ν.N ∧ ν'.points9 = ν.points9 ∧ ν'.HasSimpleMarkedFibersAndDivisor := by
  obtain ⟨ν', h1, h2⟩ := (H.h.exact K L W H.rat f m Q ν).2.2.2
  have u {V : ResidualTranscendentalValuation L W} (hV : V ∈ residualTranscendenceLocus W f) : V.reduce2 f ≠ 0 := by simpa using reduce_f_sub_const_ne_zero hV 0
  refine ⟨ν', h1, h2, fun b s => ?_, fun b hb => ?_⟩
  · rw [h1, h2] at s
    have hb : b.1 ∈ residualTranscendenceLocus W f := s.elim (ν.on b) fun ⟨j, e⟩ => e ▸ ν.memCover j
    obtain ⟨a, a1, o⟩ := T.1 b s
    refine ⟨a⁻¹, by simp [a1], ?_⟩
    lift a to W using (W.valuation_le_one_iff _).1 a1.le
    have a0 : residue W a ≠ 0 := by rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff, a1]; exact lt_irrefl _
    have a2 := b.2.2.2 _ a0
    have a3 : algebraMap _ b.1.residueField4 (residue W a) ≠ 0 := by simpa using a0
    have hRelMem := b.1.reduce_ne_zero_iff.1 (b.1.reduce_algebraMap3 a ▸ a3)
    rw [reduce_sub_algebraMap hb.1] at o
    have f1 := (b.2.1.map_eq_of_sub_lt ((order_one_properties o).2.2.trans_eq a2.symm)).trans a2
    rw [map_inv₀, b.1.reduce_sub5 (irreducible_cover_inv_eq (W := W) ν.tr ▸ hb :).1 (valuation_le_one_iff_mem.1 (by simp [hRelMem])), b.1.reduce_inv3 hRelMem,
      b.1.reduce_inv3 (b.1.reduce_ne_zero_iff.1 (u hb)), b.1.reduce_algebraMap3, inv_sub_inv (u hb) a3, ← o]
    exact order_eq_of_val_eq (by rw [map_div₀, map_mul, f1, a2, mul_one, div_one, Valuation.map_sub_swap])
  · rw [irreducible_cover_inv_eq ν.tr] at hb
    rw [b.1.reduce_inv3 (b.1.reduce_ne_zero_iff.1 (u hb)), ← zpow_neg_one, Place2.order_zpow2, neg_one_mul, abs_neg]
    exact T.2 b hb

variable {d : Derivation K L L} {C : Divisor3 K L}

theorem exists_local_generator_of_no_symmetry (T : ν.HasSimpleMarkedFibersAndDivisor) (hd : d ≠ 0) (hC : IsDerivationDivisor d C) (hU : LiesOver3 W U) (s : ∀ x, ¬ HasTranscendentalResidue K U x) :
    ∃ l, IsLocalLogGenerator ν d C (localizedCoordinateSubring W f U) l := by
  rcases U.mem_or_inv_mem f with hr | hr
  · obtain ⟨b, z, a, G, h, c, e⟩ := exists_chart_data_at_local_ring ν T hU (s _) hr
    exact ⟨_, e ▸ chart_differential_general ν c T hd hC⟩
  · obtain ⟨ν', h1, h2, T'⟩ := exists_nodal_reduction_inv ν T
    obtain ⟨b, z, a, G, h, c, e⟩ := exists_chart_data_at_local_ring ν' T' hU (s _) hr
    obtain ⟨g1, g2, hG3⟩ := chart_differential_general ν' c T' hd hC
    rw [e, local_ring_inv_eq ν.tr hU] at g2 hG3
    refine ⟨_, g1, fun P i => g2 P ((local_ring_inv_eq ν.tr (placeRing_above W P)).trans i), fun b' hb i => ?_⟩
    rw [← h1, ← h2]
    exact hG3 b' (irreducible_cover_inv_eq (W := W) ν.tr ▸ hb :) ((local_ring_inv_eq ν.tr (branch_ring_above b')).trans i)

def branchDivisor (V : ResidualTranscendentalValuation L W) (b : GoodReductionData L W) : Divisor3 (ResidueField W) V.residueField4 := if h : b.1 = V then point2 (h ▸ b.2) else 0

theorem branch_divisor_apply : branchDivisor b.1 b' b.2 = if b' = b then 1 else 0 := by
  obtain ⟨V, P⟩ := b
  obtain ⟨V', P'⟩ := b'
  rcases eq_or_ne V' V with rfl | n
  · simp [branchDivisor, Finsupp.single_apply]
  · simp [branchDivisor, n]

theorem branch_divisor_degree : (branchDivisor V b).degree = if b.1 = V then 1 else 0 := by
  rw [branchDivisor]; split_ifs <;> simp

theorem exists_divisor_specialization_deg (T : ν.HasSimpleMarkedFibersAndDivisor) (hd : d ≠ 0) (hC : IsDerivationDivisor d C) : ∃ c : Preliminaries5 W f,
    c.D = C + ∑ j, point2 (Q j) + principalDivisorOfFunction K (d f) ∧ ∀ V ∈ residualTranscendenceLocus W f, (c.E V).degree = 2 * V.g - 2 + ν.formally_smooth_special_fiber V := by
  have (V : ResidualTranscendentalValuation L W) : ∃ δ E, V ∈ residualTranscendenceLocus W f → IsInducedResidueDerivation d f V δ ∧ IsDerivationDivisor δ E := by
    by_cases hV : V ∈ residualTranscendenceLocus W f
    · obtain ⟨δ, -, D⟩ := exists_residue_derivation hd hV
      exact ⟨δ, _, fun _ => ⟨D, (exists_derivation_divisor D.1).choose_spec⟩⟩
    · exact ⟨0, 0, fun i => (hV i).elim⟩
  choose δ E hE using this
  have g (U) (hU : LiesOver3 W U) (s) := Classical.epsilon_spec (exists_local_generator_of_no_symmetry ν T hd hC hU s)
  refine ⟨⟨fun O => Classical.epsilon (fun l => IsLocalLogGenerator ν d C O l) / d f, _,
    fun V => E V + ∑ b ∈ ν.N, branchDivisor V b + ∑ j, branchDivisor V (ν.points9 j),
    fun b hb => (g _ (branch_ring_above b) (branch_ring_not_symmetric b)).valuation_div_derivation_eq_one ν hd hb rfl, fun P => ?_, fun b hb => ?_⟩,
    rfl, fun V hV => ?_⟩
  · have k := g _ (placeRing_above W P) (placeRing_not_symmetric W P)
    rw [order_div3 _ k.ne (derivation_ne_zero_of_transcendental3 hd ν.tr), k.generic2 P rfl, Finsupp.add_apply, principal_divisor_apply]; ring
  · refine Eq.trans ?_ (congrArg Neg.neg ((g _ (branch_ring_above b) (branch_ring_not_symmetric b)).closed b hb rfl f _ (hE _ hb).1).2).symm
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, branch_divisor_apply, (hE _ hb).2 b.2, Finset.sum_ite_eq']
    ring
  · simp only [map_add, map_sum, branch_divisor_degree, ((hE V hV).2.is_canonical_divisor (hE V hV).1.1).indexWeight.1, Finset.sum_boole, add_assoc]
    rfl

end ArithmeticCore.Pipeline.LocalChartSelection

namespace ArithmeticCore.Pipeline
open PlaneChartConstruction LocalChartSelection

theorem nodal_specialization_and_charts (h : HypMonicGeneratingModel) : DerivationDivisorSpecializationAndCharts := by
  intro K L _ _ _ _ _ _ W hW f m Q ν T d C hd hC
  have := residue_field_hypotheses_of_rat_mem L h.toHypPrimitiveModel hW
  exact ⟨exists_nodal_reduction_inv ν T, exists_divisor_specialization_deg ν T hd hC, fun k η hη U hU s hr => exists_good_chart_with_unit_ratio ν T hd hC hη hU s hr⟩

end ArithmeticCore.Pipeline
