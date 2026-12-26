/- Reading edition
Establishes an explicit inequality bounding a power of slot degrees and local constancy
quantities by a target function for large parameters, and assembles the top-level
statement from many component hypotheses.
-/

import P.SpecialPoints.T.ThetaCoordinateTransferCriteria
import P.SpecialPoints.T.TowerBoundsForUniformCoordinates
import P.SpecialPoints.P.PairedOrbitsAndTwoVarietyBounds

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds2.Closure3.right2
open PureShimura2 PureShimuraBounds2.K PureShimuraBounds2.U.isDefinedAtLevel PureShimuraBounds2.F.TowerBounds

theorem auxiliary_power_bounds {b₀ b k κ : ℕ} (n δ e : ℕ) (h : 16 ≤ b) (l₀ : b₀ ≤ b) (l₁ : k ≤ b) (l : 16 * b * b ≤ κ) :
    slotDegree 3 b * ((slotDegree 3 b₀ * (countingSlotDegree n b₀ (k * δ + 1) (16 * b₀ * (b * e)) + 1)) ^ 8 +
      (slotDegree 3 b₀ * (countingSlotDegree n b₀ (k * δ + 1) (16 * b₀ * 1) + 1)) ^ 8 + 1) ^ b ≤ SampleDomain n κ δ e := by
  unfold countingSlotDegree SampleDomain
  have q : 256 * b ≤ κ := le_trans (by nlinarith) l
  have hKDeltaLe : k * δ ≤ κ * δ := Nat.mul_le_mul_right δ (by omega)
  have hScaleLe : 16 * b₀ * (b * e) ≤ κ * e := (mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right e ((Nat.mul_le_mul_right b (Nat.mul_le_mul_left 16 l₀)).trans l))
  have hKappaLeSq : κ ≤ κ * κ := Nat.le_mul_self κ
  have hSumLeSq : κ * δ + κ * e + κ * κ ≤ (δ + e + κ) ^ 2 := by nlinarith [Nat.zero_le (δ * δ), Nat.zero_le (δ * e), Nat.zero_le (e * e)]
  have u : k * δ + 1 + 16 * b₀ * (b * e) + b₀ ≤ (δ + e + κ) ^ 2 := by omega
  have u' : k * δ + 1 + 16 * b₀ * 1 + b₀ ≤ (δ + e + κ) ^ 2 := by omega
  have hKappaLeSum : κ ≤ δ + e + κ := le_add_self
  generalize δ + e + κ = x at *
  have z := F.TowerBounds.exponent_le_slotDegree (2 + (n ^ 2 + 60)) x
  have w : slotDegree 3 b ≤ slotDegree (2 + (n ^ 2 + 60)) x := F.TowerBounds.slot_degree_mono (by omega) (by omega)
  have v : ∀ {t}, t ≤ x ^ 2 → (slotDegree 3 b₀ * (slotDegree (n ^ 2 + 60) t + 1)) ^ 8 ≤ slotDegree (2 + (n ^ 2 + 60)) x ^ 24 := fun u => by
    have v := (F.TowerBounds.slot_degree_mono (le_refl (n ^ 2 + 60)) (u.trans (F.TowerBounds.pow_le_slot_degree_two (by omega) (by omega)))).trans_eq (slotDegree_add ..).symm
    generalize slotDegree (2 + (n ^ 2 + 60)) x = y at *
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul ((slot_degree_mono_arg 3 l₀).trans w) ((Nat.succ_le_succ v).trans
      (by nlinarith : y + 1 ≤ y * y))) 8).trans_eq (by ring)
  have v1 := v u
  have v2 := v u'
  refine le_trans ?_ (((F.TowerBounds.pow_le_slot_degree_two (k := 1 + 25 * b) (by omega) (by omega)).trans_eq (slotDegree_add (2 + (n ^ 2 + 60)) 2 x).symm).trans
    (F.TowerBounds.slot_degree_mono (by omega) le_rfl))
  generalize slotDegree (2 + (n ^ 2 + 60)) x = y at *
  have p : 0 < y ^ 24 := pow_pos (by omega) _
  have p' : y ^ 24 * 3 ≤ y ^ 25 := Nat.mul_le_mul_left _ (by omega)
  rw [pow_add, pow_one, pow_mul]
  exact Nat.mul_le_mul w (Nat.pow_le_pow_left (by omega) b)

theorem top : uniformFromCore := fun sp fl _ fr mv integerLift scaleChain hDescentGalois F ok n L J M s m sl M0 hNilpotent l r θ ζ normExponent => by
  have g := ok.inducedMap.1.toMonotoneWithAckermannLowerBound
  have b : ScaleAtLeast65536 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (scaleOfGrowthBound g b).affineLineGrading i := fun i => le_self_add.trans ((scaleOfGrowthBound g b).up (Nat.zero_le i))
  have hGradingOk : ∀ i, Small2 L ((scaleOfGrowthBound g b).affineLineGrading i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', hFirstCond, hSum⟩ := ok.hyPos n L _ b (hGradingOk 0) J m
  obtain ⟨θ', normExponent, back⟩ := mv n L J m J' hFirstCond M s r θ ζ normExponent
  refine back _ _ ?_
  clear back
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Datum2, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ hFirstCond⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : isBoundedDatum D ((scaleOfGrowthBound g b).affineLineGrading 1) := ⟨(scaleOfGrowthBound g b).exists_model_with_given_periods 1, hGradingOk 1, hSum⟩
  have lv : logT M ((scaleOfGrowthBound g b).affineLineGrading 1) := ⟨M0, hNilpotent, l.trans (o 1)⟩
  obtain ⟨S, N, hSNSpec⟩ := exists_choice_with_source ok.hFinMod
  have e2 := (scaleOfGrowthBound g b).succ_of_scale_by_q 1
  have u0 : hFirstFamily ((scaleOfGrowthBound g b).affineLineGrading 1) ≤ (scaleOfGrowthBound g b).affineLineGrading 2 := (ok.inducedMap.1.hAtZero3 _).trans e2.ge
  obtain ⟨n1, ⟨k₀, hKZeroLe, bs⟩, -, hPeriod, -⟩ := N.nm D M _ sd lv
  have : levelPowerOperator (scaleOfGrowthBound g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) r 0 := ⟨normExponent.card.trans (o 0)⟩
  obtain ⟨Θ, k, a, hAdjointPairs, ch, hOneLeITwo, hThetaSpec⟩ := integerLift D M k₀ _ _ r θ' _ ζ M0 hNilpotent bs ((scaleOfGrowthBound g b).exists_model_with_given_periods 2) (hKZeroLe.trans u0) (imported_model_mono normExponent (o 2))
  have : levelPowerOperator (scaleOfGrowthBound g b) k 2 := ⟨hAdjointPairs⟩
  obtain ⟨α, a1, a2, a3⟩ := G.coordinate_map_of_bracket_preserving (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.inducedMap D D α 0 M M _ sd sd lv lv a1 (fun _ => bounded_polynomial_root_of_idempotent sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have hFlagGood : coeffBound2 ((scaleOfGrowthBound g b).affineLineGrading 9) (· ∈ natSmulCancels D.X ((S.C D).θ M)) := P.predicate_bound_mono ((((IsBoundedDefinable.of_dist_le2 (s := scaleOfGrowthBound g b) (P.predicate_bound_mono gp u0)).comp _
    (fun x => (x, x)) _).isFormula_congr fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((scaleOfGrowthBound g b).up (by decide))
  have B := ((S.C D).base M M0 hNilpotent).1
  obtain ⟨a', x1, hApprox⟩ := scaleChain D M _ _ _ M0 hNilpotent B _ k a ch.hom.1 ch.hom.2 hOneLeITwo _ ((scaleOfGrowthBound g b).exists_model_with_given_periods 9) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) hFlagGood
    (P.predicate_bound_mono hThetaSpec (ack_iterate_le g b 2 7 le_rfl))
  obtain ⟨-, -, ξ, hOrthoBound, topGram, hRatioBound, -⟩ := fl ((scaleOfGrowthBound g b).affineLineGrading 19) {z | flagWeightsSatisfy ((scaleOfGrowthBound g b).affineLineGrading 19) z} ((scaleOfGrowthBound g b).exists_model_with_given_periods 19) fun _ => id
  have hMemAdjoin : ∀ z, flagWeightsSatisfy ((scaleOfGrowthBound g b).affineLineGrading 19) z → z ∈ IntermediateField.adjoin ℚ {ξ} := fun z h => hRatioBound ▸ IntermediateField.subset_adjoin _ _ h
  have hGrowth := G.scale_at_ninety_nine_le_ack_bound g ok.inducedMap.2 s b
  have hLargeLevel : 65536 ≤ (scaleOfGrowthBound g b).affineLineGrading 2 := (scaleOfGrowthBound g b).exists_model_with_given_periods 2
  have chartData2 := ok.chartData2 D _ M _ sd (hSNSpec D) lv
  have hcLe2 := ok.hcLe2 D _ M _ sd (hSNSpec D) lv
  beta_reduce at chartData2 hcLe2
  rw [show F ((scaleOfGrowthBound g b).affineLineGrading 1) = (scaleOfGrowthBound g b).affineLineGrading 2 from e2.symm] at chartData2 hcLe2
  refine uniform_coordinate_bounds_mono (hDescentGalois D M _ r _ θ' Θ k _ a' ξ ζ ((scaleOfGrowthBound g b).affineLineGrading 20) _ _ _ ⟨ch.cone, ⟨ch.hom.1, fun m => (x1 m).1⟩,
    fun y u => G.projectively_equivalent_trans (ch.par y u) (hApprox y u), ch.inv⟩ (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) (bounded_polynomial_root_mono hOrthoBound (ack_iterate_le g b 19 1 le_rfl)) ?_
    (fun m i => hMemAdjoin _ (bounded_polynomial_root_mono ((x1 m).2.2 i) (ack_iterate_le g b 9 10 le_rfl)))
    (fr D M _ _ _ M0 hNilpotent B ξ _ _ topGram.tower_top.isAlgebraic (sp S D M M0 hNilpotent ξ (hMemAdjoin _ (bounded_polynomial_root_mono hPeriod (u0.trans (scaleOfGrowthBound g b).up)))) chartData2 hcLe2 (by omega)
      (le_affineLineGrading_of_le _ _ _)) fun δ e => auxiliary_power_bounds _ δ e (le_affineLineGrading_of_le _ _ _) (scaleOfGrowthBound g b).up (le_affineLineGrading_of_le _ _ _) ((le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 99).trans hGrowth)) (by omega)
    ((le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 99).trans hGrowth)
  obtain ⟨P, p0, -, p⟩ := normExponent.alg
  by_contra k
  exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
    fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)

end PureShimuraBounds2.Closure3.right2
