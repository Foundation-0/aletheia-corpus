/- Reading edition
Computes pairings and squared norms for zero-error Φ. For M.mass2 = 1 over algebraically
closed K, proves X.S^2 / 2 ≤ norm2 Φ.shiftedVertexProduct^2 via a pencil bound, builds a
VectorFiltrationSystem at equality, and gives an IsExtremalWitness test.
-/

module

public import P.PrimeCoordinates.E.EquivariantStepFiberTransport
public import P.PrimeCoordinates.C.ConjugationLimitExtensions
import P.PrimeCoordinates.R.ResidualFamilyAndStarNormBound
import P.PrimeCoordinates.O.OrthogonalBoxSumsAndStarNormRigidity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {a₂ : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair ResidualDecomposition
namespace EquivariantFamilyData
variable {X G : EquivariantFiltrationPair a} (Φ : EquivariantFamilyData X 0)
theorem norm_H0_sq_eq_vectorStarNormSq : norm2 Φ.H₀ ^ 2 = X.vectorStarNormSq := by
  rw [vectorStarNormSq, sub_eq_zero.1 (abs_nonpos_iff.1 Φ.norm)]
private theorem HasDefectBound.cancels_at_of_zero_defect_bound (h : Φ.HasDefectBound G 0) {i : ℕ} (hi : i ≤ 2) : G.cancelsAt i Φ.H₀ :=
  cancelsAt_of_defect_nonpos (h i hi)
private theorem level_H0 {i : ℕ} (hi : i ≤ 2) : X.cancelsAt i Φ.H₀ := cancelsAt_of_defect_nonpos (Φ.defect_bound i hi)
theorem HasDefectBound.hasDefectBound_b_cancels (h : Φ.HasDefectBound G 0) :
    G.cancelsAt 0 Φ.b ∧ ∀ v ψ, IsAdmissibleForm p ψ → ψ v ≠ 0 → Filtration2.CancelsOnSteps (G.F (embedVector succEmbedding v)) (G.H (embedForm succEmbedding ψ)) Φ.b ∧
      pairing2 Φ.b (G.F (embedVector succEmbedding v)) = 0 ∧ pairing2 Φ.b (G.H (embedForm succEmbedding ψ)) = 0 :=
  ⟨cancelsAt_zero_base Φ (h.cancels_at_of_zero_defect_bound Φ (by norm_num)), fun _ _ hψ hEvalNeZero =>
    ⟨cancelsOnSteps_F_H_succ_base Φ (h.cancels_at_of_zero_defect_bound Φ le_rfl) hψ hEvalNeZero, gram_base_F_H_succ_eq_zero Φ (h.cancels_at_of_zero_defect_bound Φ le_rfl) hψ hEvalNeZero⟩⟩
theorem H0_cancels_of_defect_nonpos (h : sectionMassDefect (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : IsAdmissibleForm p ψ) (h0 : ψ (e p 0) = 0)
    (hEvalNeZero : ψ v ≠ 0) : Filtration2.CancelsOnSteps (G.F (embedVector succEmbedding v)) (G.H (embedForm succEmbedding ψ)) Φ.H₀ ∧ pairing2 Φ.H₀ (G.H (embedForm succEmbedding ψ)) = 0 :=
  cancelsOnSteps_and_gram_H_eq_zero Φ (cancelsAt_of_defect_nonpos h) (e_ne_zero2 0) hψ h0 hEvalNeZero
theorem levels_succ_of_defect_nonpos {ε : ℝ} (Φ : EquivariantFamilyData X ε) (hc : Compatible3 X G) (h : sectionMassDefect (G.f 2) (G.h 2) Φ.H₀ ≤ 0) (i : ℕ) :
    G.cancelsAt (i + 1) Φ.b ∧ G.cancelsAt (i + 1) Φ.shiftedVertexProduct := by
  have hb := cancelsAt_succ_base Φ (cancelsAt_of_defect_nonpos h) i
  have ho := isOpposite_f_h G (i + 1)
  exact ⟨hb, ho.compatible_box hb (ho.compatible_smul (hc.cancelsAt_h_of_ne G (Nat.succ_ne_zero i).symm) _)⟩
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem cancels_and_gram_split_of_levels {z : M.F} (h₀ : X.cancelsAt 0 z) (h₁ : X.cancelsAt 1 z) :
    Filtration2.CancelsOnSteps X.V X.V' z ∧ pairing2 z X.V = pairing2 z (X.f 0) + pairing2 z (X.f 1) := by
  have hf := cancelsAt_self_f_of_ne X (i := 1) (j := 0) one_ne_zero
  have hh := X.compatible_refl.cancelsAt_h_of_ne X (i := 1) (j := 0) zero_ne_one
  exact ⟨(isOpposite_f_h X 1).cancels_on_steps_box (isOpposite_f_h X 0) hf hh h₁ h₀, (isOpposite_f_h X 1).inner_box_right_of_cancelsOnSteps hf h₁⟩
private theorem gram_H0_f_sum : pairing2 Φ.H₀ (X.f 0) + pairing2 Φ.H₀ (X.f 1) = (p + 1) * norm2 (X.f 0) ^ 2 :=
  sub_eq_zero.1 (abs_nonpos_iff.1 Φ.compatibility)
theorem cancelsOnSteps_V_and_gram_H0 : Filtration2.CancelsOnSteps X.V X.V' Φ.H₀ ∧ pairing2 Φ.H₀ X.V = (p + 1) * norm2 (X.f 0) ^ 2 :=
  (cancels_and_gram_split_of_levels (Φ.level_H0 zero_le_two) (Φ.level_H0 one_le_two)).imp_right fun h => h.trans Φ.gram_H0_f_sum
theorem gram_H_zero_f_one : pairing2 Φ.H₀ (X.f 1) = (p + 1) * norm2 (X.f 0) ^ 2 / 2 - Φ.g := by
  rw [g]
  linarith [Φ.gram_H0_f_sum]
theorem gram_b_f0 : pairing2 Φ.b (X.f 0) = (p + 1) * norm2 (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [gram_base_f_zero_eq Φ (Φ.level_H0 zero_le_two), g]
  ring
private theorem b_level_zero : X.cancelsAt 0 Φ.b := cancelsAt_zero_base Φ (Φ.level_H0 zero_le_two)
private theorem gram_b_h0 : pairing2 Φ.b (X.h 0) = -((p + 1) * norm2 (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(isOpposite_f_h X 0).inner_opposite_eq_neg Φ.b_level_zero, gram_b_f0]
theorem shifted_add_half_f0_eq_b : Φ.shiftedVertexProduct ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((isOpposite_f_h X 0).symm.smul _).box_opposite_cancel ((isOpposite_f_h X 0).symm.compatible_smul_pair Φ.b_level_zero.symm _)
theorem norm_b_sq_expansion : norm2 Φ.b ^ 2 = (p + 1) ^ 2 * norm2 (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + norm2 Φ.shiftedVertexProduct ^ 2 := by
  rw [shiftedVertexProduct, normOf_box_sq, normOf_smul, inner_smul_right2, gram_b_h0, (isOpposite_f_h X 0).norm_eq2]
  push_cast
  ring
theorem gram_sig_shifted : pairing2 Φ.sig Φ.shiftedVertexProduct = norm2 Φ.shiftedVertexProduct ^ 2 := by
  have l := isOpposite_f_h X 0
  have V := X.opposite_V
  have hh := X.compatible_refl.cancelsAt_h_of_ne X (i := 1) (j := 0) zero_ne_one
  obtain ⟨hCancels, hGramSplitB⟩ := cancels_and_gram_split_of_levels Φ.b_level_zero (cancelsAt_succ_base Φ (Φ.level_H0 le_rfl) 0)
  obtain ⟨hCancelsH0, hGramSplitH0⟩ := cancels_and_gram_split_of_levels l.compatible_right hh
  have hCancelZero : X.cancelsAt 0 X.V' := l.compatible_box l.compatible_right (X.compatible_refl.cancelsAt_h_of_ne X one_ne_zero)
  have hSigCompat : X.cancelsAt 0 Φ.sig := l.compatible_box (Φ.level_H0 zero_le_two) (l.compatible_smul hCancelZero _)
  have h₁ : pairing2 (X.h 0) (X.f 1) = 0 := by
    rw [inner_comm, X.compatible_refl.gram_F_H_of_ne_zero (admissible_coordForm 0) (e_ne_zero2 1)]
    simp
  have h₂ : pairing2 (X.h 0) (X.f 0) = -norm2 (X.f 0) ^ 2 := (inner_comm _ _).trans (norm_inner_dist_of_box_eq_zero l).2.1
  have h₃ : pairing2 (X.h 0) Φ.H₀ = pairing2 Φ.b (X.h 0) := by
    rw [inner_comm, l.inner_opposite_eq_neg (Φ.level_H0 zero_le_two), l.inner_opposite_eq_neg Φ.b_level_zero, gram_base_f_zero_eq Φ (Φ.level_H0 zero_le_two)]
  have hGramB : pairing2 Φ.b Φ.sig = norm2 Φ.b ^ 2 + ((p : ℝ) + 1) / 2 * pairing2 Φ.b (X.h 0) := by
    rw [sig, V.symm.inner_box_smul_of_cancels Φ.cancelsOnSteps_V_and_gram_H0.1.symm hCancels.symm, V.inner_opposite_eq_neg hCancels, hGramSplitB, (gram_base_f_h_succ_eq_zero Φ (Φ.level_H0 le_rfl) 0).1,
      inner_comm, gram_H_base_eq_norm_sq Φ (e_ne_zero2 0), l.inner_opposite_eq_neg Φ.b_level_zero]
    push_cast
    ring
  have hGramH : pairing2 (X.h 0) Φ.sig = pairing2 Φ.b (X.h 0) + ((p : ℝ) + 1) / 2 * norm2 (X.f 0) ^ 2 := by
    rw [sig, V.symm.inner_box_smul_of_cancels Φ.cancelsOnSteps_V_and_gram_H0.1.symm hCancelsH0.symm, V.inner_opposite_eq_neg hCancelsH0, hGramSplitH0, h₁, h₂, h₃]
    push_cast
    ring
  have hId2 := Φ.norm_b_sq_expansion
  rw [shiftedVertexProduct, l.symm.inner_box_smul_of_cancels Φ.b_level_zero.symm hSigCompat.symm, inner_comm, hGramB, inner_comm Φ.sig, hGramH, gram_b_h0, ← shiftedVertexProduct]
  push_cast
  linarith
variable [IsAlgClosed K] (hM : M.mass2 = 1)
include hM
theorem norm_sig_sq : norm2 Φ.sig ^ 2 = X.S ^ 2 := by
  have hV : norm2 X.V' ^ 2 = 2 * norm2 (X.f 0) ^ 2 := by
    rw [X.opposite_V.norm_eq2, EquivariantFiltrationPair.V, normOf_box_sq, X.inner_zero_left3, X.norm_F_eq (e_ne_zero2 1)]
    ring
  rw [sig, normOf_box_sq, norm_H0_sq_eq_vectorStarNormSq, vectorStarNorm_sq_eq hM, normOf_smul, mul_pow, hV, inner_smul_right2, X.opposite_V.inner_opposite_eq_neg Φ.cancelsOnSteps_V_and_gram_H0.1,
    Φ.cancelsOnSteps_V_and_gram_H0.2]
  push_cast
  ring
section GroundRelation
variable {a' : GroupAction2 (finitaryGL p) N} {c : EquivariantDimensionMap (a.comp (reindexHom p succEmbedding)) a'} {b' : N.F}
  (hc : FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap Φ.b b')
include hc
private theorem pencil_norm_lower_bound : (p ^ 2 + 1) * norm2 (residualFiltration Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * norm2 Φ.shiftedVertexProduct ^ 2) ≤
    projectiveStarNorm (fun s => residualFiltration Φ c b' (projectiveVector s)) ^ 2 := by
  have h₁ := Φ.projectiveStarNorm_lower_bound.trans_eq (add_zero _)
  have h₂ := sq_projective_bound_le_residual_add Φ hc hM (Φ.level_H0 zero_le_two) ((p : ℝ≥0) / (p + 1))
  have hk : (p : ℝ) + 1 ≠ 0 := by positivity
  have h₃ : ((p : ℝ) + 1) ^ 2 * (norm2 Φ.b ^ 2 + (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) ^ 2 * norm2 (X.f 0) ^ 2 -
      2 * (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * pairing2 Φ.b (X.f 0)) =
      (p + 1) ^ 2 * norm2 Φ.b ^ 2 + p ^ 2 * norm2 (X.f 0) ^ 2 - 2 * p * (p + 1) * pairing2 Φ.b (X.f 0) := by
    push_cast
    field_simp
  rw [h₃, gram_b_f0, norm_b_sq_expansion] at h₂
  rw [vectorStarNorm_sq_eq hM] at h₁
  rw [normFromZero_sq_residual Φ hc (e_ne_zero2 0), norm_H0_sq_eq_vectorStarNormSq, vectorStarNorm_sq_eq hM, norm_b_sq_expansion]
  linarith
private theorem half_S_sq_le_shifted_add_gram (hb' : ∀ g, a'.toFiltration3 g b' = b') :
    X.S ^ 2 / 2 ≤ norm2 Φ.shiftedVertexProduct ^ 2 + pairing2 (residualFiltration Φ c b' (e p 0)) (residualFiltration Φ c b' (e p 1)) := by
  have h₁ := Φ.pencil_norm_lower_bound hM hc
  have h₂ := projectiveStarNorm_sq_le_of_gram ((mass_eq_of_dimensionMap c.toDimensionPreservingMap).trans hM) (fun s => residualFiltration Φ c b' (projectiveVector s))
    (fun s => normFromZero_sq_residual Φ hc (projectiveVector_ne_zero s)) fun _ _ h => gram_residual_projective_eq Φ hb' h
  rw [normFromZero_sq_residual Φ hc (e_ne_zero2 0)] at h₁
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine le_of_mul_le_mul_left ?_ hp
  linarith
end GroundRelation
theorem half_S_sq_le_norm_shifted_sq : X.S ^ 2 / 2 ≤ norm2 Φ.shiftedVertexProduct ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ := exists_fixed_asymptotic_ext ⟨M, a.comp (reindexHom p succEmbedding), hM⟩ Φ.b Φ.action_b_eq
  linarith [Φ.half_S_sq_le_shifted_add_gram hM hc hb', gram_residual_e_zero_e_one_nonpos Φ hc hb']
theorem exists_residual_vector_system (hb : norm2 Φ.shiftedVertexProduct ^ 2 ≤ X.S ^ 2 / 2) {a' : GroupAction2 (finitaryGL p) N} (c : EquivariantDimensionMap (a.comp (reindexHom p succEmbedding)) a')
    {b' : N.F} (hc : FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap Φ.b b') (hb' : ∀ g, a'.toFiltration3 g b' = b') :
    ∃ Q : VectorFiltrationSystem a', (∀ v, Q.F v = c.toFiltration3 (Φ.H v) ⊞₂ b') ∧ Q.NonposPairingOfSwapFixed ∧
      (p ^ 2 + 1) * norm2 (Q.F (e p 0)) ^ 2 ≤ projectiveStarNorm (fun s => Q.F (projectiveVector s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.toFiltration3 (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : EquivariantFiltrationPair a, Φ.HasDefectBound G 0 → ∃ G' : EquivariantFiltrationPair a', c.MapsBasePair (G.reindex succEmbedding) G' ∧ Q.CompatibleWith G' := by
  have hbl : norm2 Φ.shiftedVertexProduct ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (Φ.half_S_sq_le_norm_shifted_sq hM)
  have hGramZero : pairing2 (residualFiltration Φ c b' (e p 0)) (residualFiltration Φ c b' (e p 1)) = 0 :=
    le_antisymm (gram_residual_e_zero_e_one_nonpos Φ hc hb') (by linarith [Φ.half_S_sq_le_shifted_add_gram hM hc hb'])
  have star : (p ^ 2 + 1) * norm2 (residualFiltration Φ c b' (e p 0)) ^ 2 ≤ projectiveStarNorm (fun s => residualFiltration Φ c b' (projectiveVector s)) ^ 2 := by
    have := Φ.pencil_norm_lower_bound hM hc
    rw [hbl] at this
    linarith
  have flat : residualFiltration Φ c b' (e p 0 + e p 1) ⊞₂ residualFiltration Φ c b' (e p 1) = residualFiltration Φ c b' (e p 0) ⊞₂ residualFiltration Φ c b' (e p 1) := by
    have := box_eq_of_starNorm_sq_ge (fun s => residualFiltration Φ c b' (projectiveVector s))
      (fun s => (normFromZero_sq_residual Φ hc (projectiveVector_ne_zero s)).trans (normFromZero_sq_residual Φ hc (e_ne_zero2 0)).symm)
      (fun _ _ h => (gram_residual_projective_eq Φ hb' h).trans hGramZero) star (a := OnePoint.infty) (b := (1 : ZMod p))
      (s := (0 : ZMod p)) (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
    simp only [projectiveVector, _root_.one_smul, _root_.zero_smul, add_zero] at this
    rw [box_comm, this, box_comm]
  refine ⟨⟨residualFiltration Φ c b', fun g _ => action_residual Φ hb' g, fun r v hr => by rw [residualFiltration, Φ.H_smul_invariant r v hr, residualFiltration], firstMoment_residual_e_zero Φ hc, hGramZero,
    flat⟩, fun _ => rfl, fun _ => gram_residual_eventually_fixed_nonpos Φ hc hb', star, ?_, fun G hG => ?_⟩
  ·
    have hCancelTwo : X.cancelsAt 2 Φ.H₀ := Φ.level_H0 le_rfl
    have h₁ := (cancelsOnSteps_and_gram_residual Φ hc (isOpposite_f_h X 1) (cancelsAt_succ_base Φ hCancelTwo 0) (Φ.level_H0 one_le_two)).2
    rw [(gram_base_f_h_succ_eq_zero Φ hCancelTwo 0).1, gram_H_zero_f_one] at h₁
    change dist (residualFiltration Φ c b' (e p 0)) _ ^ 2 = _
    rw [EquivariantDimensionMap.toFiltration3, dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_right2, h₁, normFromZero_sq_residual Φ hc (e_ne_zero2 0), norm_H0_sq_eq_vectorStarNormSq, vectorStarNorm_sq_eq hM,
      norm_b_sq_expansion, hbl, norm_toFiltration, X.norm_F_eq (e_ne_zero2 1)]
    push_cast
    ring
  ·
    have hCancelTwo : G.cancelsAt 2 Φ.H₀ := hG.cancels_at_of_zero_defect_bound Φ le_rfl
    have hCancelBase := cancelsAt_succ_base Φ hCancelTwo 0
    have hCancelOne : G.cancelsAt 1 (Φ.H (e p 1)) := by
      simpa using (cancelsOnSteps_and_gram_H_eq_zero Φ hCancelTwo (v := e p 0) (e_ne_zero2 1) (admissible_coordForm 0) (by simp) (by simp)).1
    have hk : c.PreservesOpposite (G.reindex succEmbedding) := by
      rw [EquivariantDimensionMap.PreservesOpposite, reindex_f, reindex_h]
      exact (opposite_cancels_map hc (isOpposite_f_h G 1) hCancelBase).1
    have hWitness2 := mapsBasePair_of_preservesOpposite c hk
    refine ⟨_, hWitness2, ?_⟩
    rw [VectorFiltrationSystem.CompatibleWith, cancelsAt, cancelsAt, hWitness2.1, hWitness2.2, reindex_f, reindex_h]
    exact ⟨(cancelsOnSteps_and_gram_residual Φ hc (isOpposite_f_h G 1) hCancelBase (hG.cancels_at_of_zero_defect_bound Φ one_le_two)).1, (cancelsOnSteps_and_gram_residual Φ hc (isOpposite_f_h G 1) hCancelBase hCancelOne).1⟩
end EquivariantFamilyData
theorem refines_of_close_f0 [IsAlgClosed K] (hM : M.mass2 = 1) {X P : EquivariantFiltrationPair a} (hc : Compatible3 X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * norm2 (P.f 0) ^ 2 ≤ P.vectorStarNormSq)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : IsExtremalWitness X P := by
  have hu := extremal_of_vectorStarNorm_sq_ge hM hs
  refine ⟨hc, hu, le_antisymm (S_le_scaled_coordinate_dist hM X hu) ((sq_le_sq₀ dist_nonneg (normOf_nonneg _)).1 ?_)⟩
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_right2, inner_comm] at hd
  push_cast at hd
  change scaledCoordinateDist X P ^ 2 ≤ X.S ^ 2
  rw [scaled_coordinate_dist_sq hc]
  linarith

end AuxiliaryTheory.PrimeCoordinates
