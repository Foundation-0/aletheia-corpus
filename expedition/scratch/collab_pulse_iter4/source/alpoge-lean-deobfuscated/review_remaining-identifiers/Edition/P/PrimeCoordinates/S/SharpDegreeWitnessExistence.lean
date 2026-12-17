/- Reading edition
Defines witnesses that fix the norm, generic fibres and degree formula of a filtration. It
proves that they exist for pairs dominated by an extremal pair and derives cross-pairing
lower bounds and coordinate decompositions.
-/

module

public import P.PrimeCoordinates.P.PrescribedPairingFiltrationFrames
public import P.PrimeCoordinates.C.CompatibilityScalingCrossPairing

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.AbcCriteria
open MetricCone CompleteCATZeroSpace LocalModels EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X G L P R T T' W : EquivariantFiltrationPair a} {η : FrobeniusProjectiveFiltration p M}

structure SharpDegreeWitness (L G : EquivariantFiltrationPair a) (η : FrobeniusProjectiveFiltration p M) : Prop where
  fin : η.HasFiniteDegree2
  norm_sq_eq_weighted_step_sum : norm2 η ^ 2 = pairing4 G G / 2
  fib : ∀ s, η.eval2 (embed2 p s) = G.coordinateSetoid s
  deg : ∀ Z, Compatible3 Z L → indexWeight Z η = (p - 1) * pairing4 L G / 2 - (p + 1) * crossPairing Z L G

theorem PrescribedPairingFiltration.to_sharp_degree_witness (h : PrescribedPairingFiltration L G η) : SharpDegreeWitness L G η :=
  ⟨h.fin, h.norm_sq_eq_weighted_step_sum, h.eval2, fun _ hDataZ => h.compatible_pairing_sum_formula hDataZ⟩

theorem SharpDegreeWitness.smul (h : SharpDegreeWitness L G η) (t : ℝ≥0) : SharpDegreeWitness L (t • G) (t • η) where
  fin := h.fin.smul t
  norm_sq_eq_weighted_step_sum := by rw [normOf_smul, pairing_smul_smul2, mul_pow, h.norm_sq_eq_weighted_step_sum]; ring
  fib s := by rw [ProjectiveFiltration.eval_smul_of_ne_zero, h.fib, smul_projective_coordinate]
  deg Z hDataZ := by
    rw [show AbcCriteria.indexWeight Z (t • η) = t * AbcCriteria.indexWeight Z η from ProjectiveFiltration.filtrationScore_smul _ _ _ _, h.deg Z hDataZ,
      pairing_smul_right, cross_pairing_smul_right]
    ring

theorem exists_witness_of_norm_ge (hL : L.IsExtremal) {c : ℝ≥0} (hG : Le G (c • L)) :
    ∃ η : FrobeniusProjectiveFiltration p M, SharpDegreeWitness L G η := by
  obtain ⟨w, hw, -⟩ := exists_self_pairing_filtration hL
  have hc : c + 1 ≠ 0 := by positivity
  obtain ⟨B, hB⟩ : Le ((c + 1)⁻¹ • G) L := by
    have := compatible_smul_right (compatible_of_le_smul hG) (c + 1)
    simpa only [EquivariantFiltrationPair.smul_smul2, inv_mul_cancel₀ hc, EquivariantFiltrationPair.one_smul3] using
      (hG.trans (le_smul L (by simp : c ≤ c + 1)) this).smul (c + 1)⁻¹
  have := ((prescribed_pairing_box_constantLift hw hB OnePoint.infty).to_sharp_degree_witness).smul (c + 1)
  exact ⟨_, by rwa [smul_inv_smul2 hc] at this⟩

variable [IsAlgClosed K] (hM : M.mass2 = 1)
include hM

theorem pairing_le_scaled_cross_pairing (hR : R.IsExtremal) (hP : P.IsExtremal) (hPR : Compatible3 P R) {c : ℝ≥0}
    (hG : Le G (c • R)) :
    (p - 1) * pairing4 R G / 2 ≤ crossPairing ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := exists_witness_of_norm_ge hR hG
  set Q := (2 / ((p : ℝ≥0) + 1)) • P
  have hip := (abs_le.mp (abs_inner_le_norm_mul_norm η (projectiveLimitFiltration Q))).2
  rw [norm_from_zero_lift_formula, hP.S_rescaled_eq_zero hM, mul_zero] at hip
  have hQ : (2 : ℝ≥0) • P = ((p : ℝ≥0) + 1) • Q := by
    rw [EquivariantFiltrationPair.smul_smul2, mul_div_cancel₀ _ (by positivity)]
  rw [hQ, cross_pairing_smul_both]
  push_cast
  linarith [hη.deg Q (compatible_smul_left hPR _), filtrationScore_le_genericInner Q hη.fin]

omit [IsAlgClosed K] hM in
theorem norm_sq_le_of_extremal (hR : R.IsExtremal) (h : Compatible3 X R) :
    X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * crossPairing X R R +
      2 * ((p + 1) * dist (X.coordinateSetoid OnePoint.infty) (R.coordinateSetoid OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, hwProp⟩ := exists_self_pairing_filtration hR
  have hd : ∀ Z : EquivariantFiltrationPair a, AbcCriteria.indexWeight Z (projectiveLimitFiltration R) = ((p : ℝ) - 1) * AbcCriteria.indexWeight Z w := fun Z => by
    rw [← hwProp, show AbcCriteria.indexWeight Z (((p : ℝ≥0) - 1) • w) = _ from ProjectiveFiltration.filtrationScore_smul _ _ _ _]
    simp [NNReal.coe_sub (Nat.one_le_cast.2 (Fact.out : p.Prime).pos), AbcCriteria.indexWeight]
  have h0 : crossPairing R R R = 0 := by simpa [EquivariantFiltrationPair.one_smul3] using cross_pairing_same_ray R.compatible_refl 1 1
  have he := norm_sq_variation_bounds h
  rw [hd, hd, hw.compatible_pairing_sum_formula h, hw.compatible_pairing_sum_formula R.compatible_refl, h0] at he
  linear_combination he

section ScaledLevelEstimates
variable (hc : Compatible3 T T') (hW : IsCompatibleSum (((p : ℝ≥0) + 1) • G) T' W)
  (hW' : IsCompatibleSum ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem compatible_with_both_summands : Compatible3 G T ∧ Compatible3 G T' := by
  have hp : ((p : ℝ≥0) + 1) ≠ 0 := by positivity
  exact ⟨compatible_of_smul_left hp (hW.symm.compatible_right_of_sum hc.symm (sum_compatible_right hW')),
    compatible_of_smul_left hp hW.1⟩

omit hc in
theorem pairing_balance_of_sum_certificates {Z : EquivariantFiltrationPair a} (hG : Compatible3 G Z) (hL : Compatible3 L Z) (hT : Compatible3 T Z)
    (hT' : Compatible3 T' Z) :
    (p + 1) * pairing4 G Z + pairing4 T' Z = 2 * pairing4 L Z + pairing4 T Z := by
  have h₁ := hW.pairing4 (compatible_smul_left hG _) hT'
  have h₂ := hW'.pairing4 (compatible_smul_left hL _) hT
  rw [pairing_smul_left] at h₁ h₂
  push_cast at h₁ h₂
  linarith

end ScaledLevelEstimates

theorem star_eq_add_of_orthogonal_certificates (hL : L.IsExtremal) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {c : ℝ≥0}
    (hT : Le T (c • L)) (hT' : Le T' (c • L)) (hc : Compatible3 T T') (h0 : pairing4 T T' = 0)
    (hW : IsCompatibleSum (((p : ℝ≥0) + 1) • G) T' W) (hW' : IsCompatibleSum ((2 : ℝ≥0) • L) T W) (s) :
    G.star 1 (embed2 p s) = T.coordinateSetoid s ⊞₂ T'.coordinateSetoid s := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨hCompatLeft, hCompatRight⟩ := compatible_with_both_summands hc hW hW'
  obtain ⟨hRealizCompat, hCompatT, hCompatiblePrime⟩ :=
    And.intro h₁.realizations_compatible (And.intro (compatible_of_le_smul hT) (compatible_of_le_smul hT'))
  have hGComparison := pairing_balance_of_sum_certificates hW hW' G.compatible_refl hRealizCompat.symm hCompatLeft.symm hCompatRight.symm
  have eL := pairing_balance_of_sum_certificates hW hW' hRealizCompat L.compatible_refl hCompatT hCompatiblePrime
  have eT := pairing_balance_of_sum_certificates hW hW' hCompatLeft hCompatT.symm T.compatible_refl hc.symm
  have hTPrimeProp := pairing_balance_of_sum_certificates hW hW' hCompatRight hCompatiblePrime.symm hc T'.compatible_refl
  rw [pairing_comm2 T' G, pairing_comm2 L G, pairing_comm2 T G] at hGComparison
  rw [pairing_comm2 T' L, pairing_comm2 T L] at eL
  rw [pairing_comm2 T' T, h0] at eT
  rw [h0] at hTPrimeProp
  obtain ⟨ξ, hξ⟩ := exists_witness_of_norm_ge hL hT
  have hIndexWeightXi : AbcCriteria.indexWeight G ξ = pairing4 T T / 2 := by
    rw [hξ.deg G hRealizCompat, crossPairing_comm, cross_pairing_eq_of_le h₁ hCompatLeft hCompatT.symm]
    linear_combination eT / 2
  have hL' : Le ((p : ℝ≥0)⁻¹ • L) G := by
    simpa only [EquivariantFiltrationPair.smul_smul2, inv_mul_cancel₀ hp0, EquivariantFiltrationPair.one_smul3] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨witness, hWitness⟩ := exists_witness_of_norm_ge (L := (p : ℝ≥0)⁻¹ • L)
    (by simpa [zpow_neg_one] using hL.smul_zpow_p hM (-1)) (c := c * p)
    (by rwa [EquivariantFiltrationPair.smul_smul2, mul_assoc, mul_inv_cancel₀ hp0, mul_one])
  have iL : pairing4 L T' = p * pairing4 ((p : ℝ≥0)⁻¹ • L) T' := by
    rw [pairing_smul_left, ← mul_assoc]; push_cast
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), one_mul]
  have hIndexWeightWitness : AbcCriteria.indexWeight G witness = pairing4 T' T' / 2 := by
    rw [hWitness.deg G hL'.realizations_compatible.symm, cross_pairing_eq_of_le hL' (compatible_smul_left hCompatiblePrime.symm _) hCompatRight]
    linear_combination -hTPrimeProp / 2 - iL
  have hf : pairing2 (ξ.eval2 (embed2 p s)) (witness.eval2 (embed2 p s)) = 0 := by
    rw [hξ.fib, hWitness.fib, gram_same_coordinate hc, h0, zero_div]
  have hS : norm2 (projectiveLimitFiltration G) ^ 2 ≤ scaledInftyDist G L ^ 2 := by
    rw [norm_from_zero_lift_formula]; exact pow_le_pow_left₀ (normOf_nonneg _) (S_le_scaled_coordinate_dist hM G hL) 2
  have hg := scaled_coordinate_dist_sq hRealizCompat
  rw [← pairing_self, ← pairing_self] at hg
  have hg' : scaledInftyDist G L ^ 2 = pairing4 T T / 2 + pairing4 T' T' / 2 := by
    linear_combination hg + ((p + 1) * hGComparison - 2 * eL + eT - hTPrimeProp) / 2
  have hn := normOf_box_sq ξ witness
  rw [hξ.norm_sq_eq_weighted_step_sum, hWitness.norm_sq_eq_weighted_step_sum] at hn
  have hD : AbcCriteria.indexWeight G ξ + AbcCriteria.indexWeight G witness ≤ AbcCriteria.indexWeight G (ξ ⊞₂ witness) :=
    ProjectiveFiltration.finiteDegree_box_and_score_le _ _ hξ.fin hWitness.fin
  have hi := ProjectiveFiltration.gram_le_gram_genericFiber ξ witness (embed2 p s)
  have heq : ξ ⊞₂ witness = projectiveLimitFiltration G := (model_satisfies_limit_condition G).eq_of_bound (hξ.fin.box hWitness.fin) (by
    change norm2 (projectiveLimitFiltration G) ^ 2 ≤ 2 * AbcCriteria.indexWeight G (ξ ⊞₂ witness) - norm2 (ξ ⊞₂ witness) ^ 2
    linarith)
  have hd := index_weight_model_eq_sq G
  rw [← norm_from_zero_lift_formula, ← heq] at hd
  rw [← model_generic_fiber_eq_star, ← heq, ProjectiveFiltration.genericFiber_box_of_gram_le ξ witness (embed2 p s) (by linarith), hξ.fib, hWitness.fib]

end AuxiliaryTheory.PrimeCoordinates.AbcCriteria
