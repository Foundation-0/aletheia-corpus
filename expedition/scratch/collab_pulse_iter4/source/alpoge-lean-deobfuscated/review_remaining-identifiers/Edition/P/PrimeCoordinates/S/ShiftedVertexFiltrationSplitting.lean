/- Reading edition
Sends Φ.shiftedVertexProduct and Φ.sig under affinely compatible maps to box sums
with ((p+1)/2)-scaled generators. Under algebraically closed K, unit masses, defect
and norm-pairing bounds, splits H₀ and sig with norm and index ≥ 1 orthogonality.
-/

module

public import P.PrimeCoordinates.O.OrthogonalityInProfileRealizations
public import P.PrimeCoordinates.S.StepFiberNormIdentities
public import P.PrimeCoordinates.W.WeightedFamiliesInClosedCones
import P.PrimeCoordinates.I.InvariantLimitCancellationAndOrthogonality
import P.PrimeCoordinates.C.CorrectedLiftAndRoundingBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProfileRealizations
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair ResidualDecomposition

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N} {d : EquivariantDimensionMap a b} {X Y : EquivariantFiltrationPair a}
  {X' : EquivariantFiltrationPair b} (Φ : EquivariantFamilyData Y 0) {B : ProfileRealization X'} {γ : BoundedProfile (p := p)}

theorem map_shifted_vertex_eq_box_half_h {Y' : EquivariantFiltrationPair b} (hY : d.MapsBasePair Y Y') :
    d.toFiltration3 Φ.shiftedVertexProduct = d.toFiltration3 Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  have h := map_cancellation_and_gram d.toDimensionPreservingMap hY.preservesOpposite (EquivariantFamilyData.HasDefectBound.hasDefectBound_b_cancels Φ Φ.defect_bound).1
  rw [hY.2, EquivariantFamilyData.shiftedVertexProduct, EquivariantDimensionMap.toFiltration3, EquivariantDimensionMap.toFiltration3, EquivariantDimensionMap.toFiltration3, toFiltration_box_of_gram_le, toFiltration_smul]
  rw [toFiltration_smul, inner_smul_right2, inner_smul_right2, h.2.2]
theorem map_sig_eq_box_scaled_VPrime {Y' : EquivariantFiltrationPair b} (hY : d.MapsBasePair Y Y') :
    d.toFiltration3 Φ.sig = d.toFiltration3 Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  obtain ⟨h₁, h₂⟩ := filtration_eq_of_rel hY
  have hOppositeV : Filtration2.IsOpposite (d.toFiltration3 Y.V) (d.toFiltration3 Y.V') := h₁.symm ▸ h₂.symm ▸ Y'.opposite_V
  have h := map_cancellation_and_gram d.toDimensionPreservingMap hOppositeV Φ.cancelsOnSteps_V_and_gram_H0.1
  rw [← h₂, EquivariantFamilyData.sig, EquivariantDimensionMap.toFiltration3, EquivariantDimensionMap.toFiltration3, EquivariantDimensionMap.toFiltration3, toFiltration_box_of_gram_le, toFiltration_smul]
  rw [toFiltration_smul, inner_smul_right2, inner_smul_right2, h.2.2]

variable [IsAlgClosed K] (hM : M.mass2 = 1) (hN : N.mass2 = 1)
include hN in
theorem map_b_ortho_generators_succ (hX : d.MapsBasePair X X') (hK : Φ.HasDefectBound X 0) (B : ProfileRealization X') (i : ℕ) :
    isOrthoToGenerators B (i + 1) (d.toFiltration3 Φ.b) := fun δ => by
  have hEvalPairingCancels := fun t => (B.reindex hN succEmbedding).eval_pairing_cancels hN ((d.toFiltration3 Φ.b).step t) (fun v φ hφ hV => by
    have hOppositeFH := isOpposite_F_H_succ X' hφ hV
    change Filtration2.IsCellSplit (X'.F (embedVector succEmbedding v)) (X'.H (embedForm succEmbedding φ)) _
    rw [hX.F (embedVector_ne_zero succEmbedding (ne_zero_of_form_ne_zero hV)), hX.H (hφ.embedForm succEmbedding)] at hOppositeFH ⊢
    exact (map_cancellation_and_gram d.toDimensionPreservingMap hOppositeFH ((hK.hasDefectBound_b_cancels Φ).2 v φ hφ hV).1).1 t) δ (e p i) (coordForm2 p i)
    (admissible_coordForm i) (by simp)
  simp only [B.reindex_realize, reindex_f, reindex_h, succEmbedding_apply] at hEvalPairingCancels
  exact ⟨fun t => by rw [Filtration2.IsCellSplit, (hEvalPairingCancels t).1, (hEvalPairingCancels t).2, add_zero],
    ExtremalProfileBounds.gram_eq_zero_of_steps_and_first_moment (fun t => (hEvalPairingCancels t).1) (firstMoment_F_eq_zero _ (e_ne_zero2 _))⟩

include hM in
theorem shifted_norm_and_split_of_ortho {P : N.F} (h0 : pairing2 (d.toFiltration3 Φ.b) P = 0) (h₁ : norm2 P ^ 2 ≤ pairing2 (d.toFiltration3 Φ.H₀) P)
    (h₂ : norm2 P ^ 2 = (p + 1) ^ 2 * norm2 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    norm2 Φ.shiftedVertexProduct ^ 2 = Y.S ^ 2 / 2 ∧ d.toFiltration3 Φ.H₀ = d.toFiltration3 Φ.b ⊞₂ P ∧ pairing2 (d.toFiltration3 Φ.H₀) (d.toFiltration3 Φ.b) = pairing2 Φ.H₀ Φ.b := by
  have hH : norm2 (d.toFiltration3 Φ.H₀) ^ 2 = (p + 1) ^ 2 * norm2 (Y.f 0) ^ 2 / 2 + Y.S ^ 2 := by
    rw [EquivariantDimensionMap.toFiltration3, norm_toFiltration, Φ.norm_H0_sq_eq_vectorStarNormSq, vectorStarNorm_sq_eq hM]
  have hw : norm2 (d.toFiltration3 Φ.b ⊞₂ P) ^ 2 = norm2 Φ.b ^ 2 + norm2 P ^ 2 := by
    rw [normOf_box_sq, h0, EquivariantDimensionMap.toFiltration3, norm_toFiltration, mul_zero, add_zero]
  have hb : pairing2 Φ.H₀ Φ.b = norm2 Φ.b ^ 2 := gram_H_base_eq_norm_sq Φ (e_ne_zero2 0)
  have h₃ : pairing2 Φ.H₀ Φ.b ≤ pairing2 (d.toFiltration3 Φ.H₀) (d.toFiltration3 Φ.b) := gram_le_gram_toFiltration _ _ _
  have h₄ := inner_add_le_inner_box (d.toFiltration3 Φ.H₀) (d.toFiltration3 Φ.b) P
  have h₅ := Φ.norm_b_sq_expansion
  have h₆ := Φ.half_S_sq_le_norm_shifted_sq hM
  have eq : d.toFiltration3 Φ.H₀ = d.toFiltration3 Φ.b ⊞₂ P := eq_of_norm_le_and_sq_le_gram (by linarith) (by linarith)
  rw [← eq] at hw
  rw [← eq, inner_self] at h₄
  exact ⟨by linarith, eq, by linarith⟩

omit [IsAlgClosed K] in
theorem reassoc_rounded_f_half_V {u : N.F} (h₁ : isOrthoToGenerators B 1 u) :
    u ⊞₂ (B.realize γ.roundedProfile).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.realize γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.realize γ).h 0 ⊞₂ B.profileDiff γ.roundingExcess γ.roundingDeficit 1 := by
  set t := ((p : ℝ≥0) + 1) / 2
  have hl := (isOrthoToGenerators_h_of_ne B γ zero_ne_one).smul t
  have o := (isOpposite_f_h (B.realize γ) 1).symm
  have hRoundedAux := isOpposite_f_h (B.realize γ.roundedProfile) 1
  have hSmulPair := o.compatible_smul_pair (cancelsAt_f_of_compatible2 (B.realizations_compatible γ.roundedProfile γ) 1 1).symm t
  have hCompatSmul : ∀ {v}, isOrthoToGenerators B 1 v → _ := fun h => o.compatible_smul_pair (h γ).1.symm t
  rw [← f_box_h_scale_eq_profileDiff, V', smul_box, ← (o.smul t).box_assoc_of_compatible ((o.smul t).compatible_box (hCompatSmul h₁) hSmulPair) (hCompatSmul hl),
    ← (o.smul t).box_assoc_of_compatible (hCompatSmul (h₁.box hl)) hSmulPair, box_comm _ (t • (B.realize γ).h 0),
    ← hRoundedAux.box_assoc_of_compatible (hl _).1 (h₁ _).1, box_comm (t • (B.realize γ).h 0)]

include hM hN in
theorem shifted_vertex_filtration_splitting (hX : d.MapsBasePair X X') (hK : Φ.HasDefectBound X 0) (hγ : d.MapsBasePair Y (B.realize γ))
    (h₁ : norm2 ((B.realize γ.roundedProfile).f 1) ^ 2 ≤ pairing2 (d.toFiltration3 Φ.H₀) ((B.realize γ.roundedProfile).f 1))
    (h₂ : norm2 ((B.realize γ.roundedProfile).f 1) ^ 2 = (p + 1) ^ 2 * norm2 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    norm2 Φ.shiftedVertexProduct ^ 2 = Y.S ^ 2 / 2 ∧ d.toFiltration3 Φ.H₀ = d.toFiltration3 Φ.b ⊞₂ (B.realize γ.roundedProfile).f 1 ∧
      pairing2 (d.toFiltration3 Φ.H₀) (d.toFiltration3 Φ.b) = pairing2 Φ.H₀ Φ.b ∧ d.toFiltration3 Φ.sig = d.toFiltration3 Φ.shiftedVertexProduct ⊞₂ B.profileDiff γ.roundingExcess γ.roundingDeficit 1 ∧
      ∀ δ i, 1 ≤ i → (B.realize δ).cancelsAt i (d.toFiltration3 Φ.shiftedVertexProduct) ∧ pairing2 (d.toFiltration3 Φ.shiftedVertexProduct) ((B.realize δ).f i) = 0 := by
  have hb := map_b_ortho_generators_succ Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := shifted_norm_and_split_of_ortho Φ hM (hb 0 γ.roundedProfile).2 h₁ h₂
  have e₄ := map_shifted_vertex_eq_box_half_h Φ hγ
  refine ⟨e₁, e₂, e₃, by rw [map_sig_eq_box_scaled_VPrime Φ hγ, e₂, e₄, reassoc_rounded_f_half_V (hb 0)], fun δ i hi => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact e₄ ▸ (hb i).box ((isOrthoToGenerators_h_of_ne B γ (Nat.succ_ne_zero i).symm).smul _) δ

end AuxiliaryTheory.PrimeCoordinates.ProfileRealizations
