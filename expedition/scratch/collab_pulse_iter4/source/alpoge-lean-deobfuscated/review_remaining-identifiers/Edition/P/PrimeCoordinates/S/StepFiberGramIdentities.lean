/- Reading edition
Derives Gram and norm identities for step fibers relating base vectors, shifted vertex
products and threshold quantities. These yield the half-square lower bound and an extremal
witness criterion over algebraically closed fields.
-/

module

public import P.PrimeCoordinates.S.StepFiberDefectData
public import P.PrimeCoordinates.C.ConjugationLimitExtensionsPart2
import P.PrimeCoordinates.R.ResidualShiftedRankDistance
import P.PrimeCoordinates.E.EqualNormOrthogonalBoxCollapse

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {a₂ : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair WeightedCopies
namespace EquivariantFamilyData
variable {X G : EquivariantFiltrationPair a} (Φ : EquivariantFamilyData X 0)
theorem norm_H0_sq_eq_doubleLowerThreshold : norm2 Φ.H₀ ^ 2 = X.doubleLowerThreshold := by
  have h := Φ.norm
  rw [abs_nonpos_iff, sub_eq_zero] at h
  rw [h, doubleLowerThreshold]

private theorem HasDefectBound.level_H0 (h : Φ.HasDefectBound G 0) {i : ℕ} (hi : i ≤ 2) : G.cancelsAt i Φ.H₀ :=
  cancelsAt_of_defect_nonpos (h i hi)

private theorem level_H0 {i : ℕ} (hi : i ≤ 2) : X.cancelsAt i Φ.H₀ :=
  cancelsAt_of_defect_nonpos (Φ.admissibleMultiplicityFamilies i hi)

theorem HasDefectBound.hasDefectBound_b_cancels (h : Φ.HasDefectBound G 0) :
    G.cancelsAt 0 Φ.b ∧ ∀ v ψ, IsAdmissibleForm p ψ → ψ v ≠ 0 →
      Filtration2.CancelsOnSteps (G.F (embedVector succEmbedding v)) (G.H (embedForm succEmbedding ψ)) Φ.b ∧
      pairing2 Φ.b (G.F (embedVector succEmbedding v)) = 0 ∧ pairing2 Φ.b (G.H (embedForm succEmbedding ψ)) = 0 :=
  ⟨cancelsAt_zero_base Φ (HasDefectBound.level_H0 Φ h (by norm_num)), fun _ _ hψ hWitness =>
    ⟨cancelsOnSteps_F_H_succ_base Φ (HasDefectBound.level_H0 Φ h le_rfl) hψ hWitness, gram_base_F_H_succ_eq_zero Φ (HasDefectBound.level_H0 Φ h le_rfl) hψ hWitness⟩⟩

theorem H0_cancels_of_defect_nonpos (h : sectionMassDefect (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : IsAdmissibleForm p ψ) (h0 : ψ (e p 0) = 0)
    (hWitness : ψ v ≠ 0) :
    Filtration2.CancelsOnSteps (G.F (embedVector succEmbedding v)) (G.H (embedForm succEmbedding ψ)) Φ.H₀ ∧ pairing2 Φ.H₀ (G.H (embedForm succEmbedding ψ)) = 0 :=
  cancelsOnSteps_and_gram_H_eq_zero Φ (cancelsAt_of_defect_nonpos h) (e_ne_zero2 0) hψ h0 hWitness

theorem levels_succ_of_defect_nonpos {ε : ℝ} (Φ : EquivariantFamilyData X ε) (hc : Compatible3 X G) (h : sectionMassDefect (G.f 2) (G.h 2) Φ.H₀ ≤ 0)
    (i : ℕ) :
    G.cancelsAt (i + 1) Φ.b ∧ G.cancelsAt (i + 1) Φ.shiftedVertexProduct := by
  have hb : G.cancelsAt (i + 1) Φ.b := cancelsAt_succ_base Φ (cancelsAt_of_defect_nonpos (G := G) (i := 2) h) i
  have hl : G.cancelsAt (i + 1) (X.h 0) := hc.cancelsAt_h_of_ne G (i := i + 1) (j := 0) (by omega)
  refine ⟨hb, ?_⟩
  rw [EquivariantFamilyData.shiftedVertexProduct]
  exact (isOpposite_f_h G (i + 1)).compatible_box hb ((isOpposite_f_h G (i + 1)).compatible_smul hl _)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem cancels_and_gram_split_of_levels {z : M.F} (h₀ : X.cancelsAt 0 z) (h₁ : X.cancelsAt 1 z) :
    Filtration2.CancelsOnSteps X.V X.V' z ∧ pairing2 z X.V = pairing2 z (X.f 0) + pairing2 z (X.f 1) := by
  have o₁ : Filtration2.IsOpposite (X.f 1) (X.h 1) := isOpposite_f_h X 1
  have k₀ : X.cancelsAt 1 (X.f 0) := cancelsAt_self_f_of_ne X (i := 1) (j := 0) (by norm_num)
  have k₀' : X.cancelsAt 1 (X.h 0) := X.compatible_refl.cancelsAt_h_of_ne X (i := 1) (j := 0) (by norm_num)
  have e := o₁.inner_box_smul_of_cancels k₀ h₁ 1
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [EquivariantFiltrationPair.V, EquivariantFiltrationPair.V']
  exact ⟨o₁.cancels_on_steps_box (isOpposite_f_h X 0) k₀ k₀' h₁ h₀, e⟩

private theorem gram_H0_f_sum : pairing2 Φ.H₀ (X.f 0) + pairing2 Φ.H₀ (X.f 1) = (p + 1) * norm2 (X.f 0) ^ 2 := by
  have h := Φ.tendsto_bound2
  rw [abs_nonpos_iff, sub_eq_zero] at h
  exact h

theorem cancels_on_steps_and_gram_properties : Filtration2.CancelsOnSteps X.V X.V' Φ.H₀ ∧ pairing2 Φ.H₀ X.V = (p + 1) * norm2 (X.f 0) ^ 2 := by
  obtain ⟨k, e⟩ := cancels_and_gram_split_of_levels (level_H0 Φ (by norm_num)) (level_H0 Φ (by norm_num))
  exact ⟨k, e.trans (gram_H0_f_sum Φ)⟩

theorem gram_H_zero_f_one : pairing2 Φ.H₀ (X.f 1) = (p + 1) * norm2 (X.f 0) ^ 2 / 2 - Φ.g := by
  have := gram_H0_f_sum Φ
  rw [g]
  linarith

theorem gram_b_f0 : pairing2 Φ.b (X.f 0) = (p + 1) * norm2 (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [gram_base_f_zero_eq Φ (level_H0 Φ (by norm_num)), g]
  ring

private theorem b_level_zero : X.cancelsAt 0 Φ.b := cancelsAt_zero_base Φ (level_H0 Φ (by norm_num))

private theorem gram_b_h0 : pairing2 Φ.b (X.h 0) = -((p + 1) * norm2 (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(isOpposite_f_h X 0).inner_opposite_eq_neg (b_level_zero Φ), gram_b_f0]

theorem shifted_add_half_f0_eq_b : Φ.shiftedVertexProduct ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((isOpposite_f_h X 0).symm.smul _).box_opposite_cancel ((isOpposite_f_h X 0).symm.compatible_smul_pair (b_level_zero Φ).symm _)

theorem norm_b_sq_expansion :
    norm2 Φ.b ^ 2 = (p + 1) ^ 2 * norm2 (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + norm2 Φ.shiftedVertexProduct ^ 2 := by
  rw [shiftedVertexProduct, normOf_box_sq, normOf_smul, inner_smul_right2, gram_b_h0, (isOpposite_f_h X 0).norm_eq2]
  push_cast
  ring

theorem gram_sig_shifted : pairing2 Φ.sig Φ.shiftedVertexProduct = norm2 Φ.shiftedVertexProduct ^ 2 := by
  set T : ℝ≥0 := ((p : ℝ≥0) + 1) / 2
  have o := isOpposite_f_h X 0
  have hHZeroCancelsAtZero : X.cancelsAt 0 Φ.H₀ := level_H0 Φ (by norm_num)
  have hPairZeroOne : X.cancelsAt 1 (X.h 0) := X.compatible_refl.cancelsAt_h_of_ne X (i := 1) (j := 0) (by norm_num)
  have hBCancellationConsequence := cancels_and_gram_split_of_levels (b_level_zero Φ) (cancelsAt_succ_base Φ (level_H0 Φ le_rfl) 0)
  have hCancellationAux := cancels_and_gram_split_of_levels o.compatible_right hPairZeroOne
  have hSigCancelsAtZero : X.cancelsAt 0 Φ.sig := o.compatible_box hHZeroCancelsAtZero (o.compatible_smul
    (o.compatible_box o.compatible_right (X.compatible_refl.cancelsAt_h_of_ne X (i := 0) (j := 1) (by norm_num))) T)
  have A : pairing2 Φ.sig Φ.shiftedVertexProduct = _ := o.symm.inner_box_smul_of_cancels (b_level_zero Φ).symm hSigCancelsAtZero.symm T
  have B : pairing2 Φ.b Φ.sig = _ := X.opposite_V.symm.inner_box_smul_of_cancels (cancels_on_steps_and_gram_properties Φ).1.symm hBCancellationConsequence.1.symm T
  have C : pairing2 (X.h 0) Φ.sig = _ := X.opposite_V.symm.inner_box_smul_of_cancels (cancels_on_steps_and_gram_properties Φ).1.symm hCancellationAux.1.symm T
  have D := (isOpposite_f_h X 1).inner_opposite_eq_neg hPairZeroOne
  have E := o.inner_opposite_eq_neg o.compatible_right
  rw [X.gram_H_H_eq_zero] at D
  rw [inner_self, o.norm_eq2] at E
  have hg : pairing2 Φ.H₀ (X.f 0) = Φ.g + (p + 1) * norm2 (X.f 0) ^ 2 / 2 := by unfold EquivariantFamilyData.g; ring
  rw [A, inner_comm Φ.sig, B, inner_comm Φ.sig, C, inner_comm Φ.b, gram_H_base_eq_norm_sq Φ (e_ne_zero2 0),
    X.opposite_V.inner_opposite_eq_neg hBCancellationConsequence.1, hBCancellationConsequence.2, X.opposite_V.inner_opposite_eq_neg hCancellationAux.1, hCancellationAux.2, inner_comm (X.h 0), o.inner_opposite_eq_neg hHZeroCancelsAtZero,
    (gram_base_f_h_succ_eq_zero Φ (level_H0 Φ le_rfl) 0).1,
    gram_b_f0 Φ, hg, norm_b_sq_expansion Φ]
  simp only [T]
  push_cast
  linear_combination -((↑p + 1) ^ 2 / 4) * E - (↑p + 1) ^ 2 / 4 * D

variable [IsAlgClosed K] (hM : M.mass2 = 1)
include hM
theorem norm_sig_sq : norm2 Φ.sig ^ 2 = X.S ^ 2 := by
  have e := (cancels_on_steps_and_gram_properties Φ).2
  rw [EquivariantFamilyData.sig, normOf_box_sq, normOf_smul, inner_smul_right2, X.opposite_V.inner_opposite_eq_neg (cancels_on_steps_and_gram_properties Φ).1, e, norm_H0_sq_eq_doubleLowerThreshold,
    EquivariantFiltrationPair.vectorStarNorm_sq_eq hM X, X.opposite_V.norm_eq2]
  have hV : norm2 X.V ^ 2 = 2 * norm2 (X.f 0) ^ 2 := by
    rw [EquivariantFiltrationPair.V, normOf_box_sq, X.gram_F_F_eq_zero, X.norm_from_zero_filtration_eq (e_ne_zero2 1)]
    ring
  push_cast
  nlinarith [hV]

section ShiftedGramEstimates
variable {a' : GroupAction2 (finitaryGL p) N} {c : EquivariantDimensionMap (a.comp (reindexHom p succEmbedding)) a'} {b' : N.F}
  (hc : FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap Φ.b b')
include hc
private theorem pencil_norm_lower_bound :
    (p ^ 2 + 1) * norm2 (Place2 Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * norm2 Φ.shiftedVertexProduct ^ 2) ≤
    projectiveStarNorm (fun s => Place2 Φ c b' (projectiveVector s)) ^ 2 := by
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have pl := Φ.projectiveStarNormBound
  have hEstimateAtT := sq_projective_bound_le_residual_add Φ hc hM (level_H0 Φ (by norm_num)) t
  have key : ((p : ℝ) + 1) ^ 2 * ((t : ℝ) ^ 2 * norm2 (X.f 0) ^ 2 - 2 * t * pairing2 Φ.b (X.f 0)) =
      p ^ 2 * norm2 (X.f 0) ^ 2 - 2 * p * (p + 1) * pairing2 Φ.b (X.f 0) := by
    have : (p : ℝ) + 1 ≠ 0 := by positivity
    simp only [t]
    push_cast
    field_simp
  rw [normFromZero_sq_residual Φ hc (e_ne_zero2 0), norm_H0_sq_eq_doubleLowerThreshold, vectorStarNorm_sq_eq hM X, norm_b_sq_expansion Φ]
  rw [vectorStarNorm_sq_eq hM X, add_zero] at pl
  rw [norm_b_sq_expansion Φ] at hEstimateAtT
  rw [gram_b_f0 Φ] at key hEstimateAtT
  linear_combination pl + hEstimateAtT + key

private theorem half_S_sq_le_shifted_add_gram (hb' : ∀ g, a'.toFiltration3 g b' = b') :
    X.S ^ 2 / 2 ≤ norm2 Φ.shiftedVertexProduct ^ 2 + pairing2 (Place2 Φ c b' (e p 0)) (Place2 Φ c b' (e p 1)) := by
  have st := pencil_norm_lower_bound Φ hM hc
  have up := projectiveStarNorm_sq_le_of_gram ((mass_eq_of_dimensionMap c.toDimensionPreservingMap).trans hM) (fun s => Place2 Φ c b' (projectiveVector s))
    (n := norm2 (Place2 Φ c b' (e p 0)) ^ 2) (t := pairing2 (Place2 Φ c b' (e p 0)) (Place2 Φ c b' (e p 1)))
    (fun s => by rw [normFromZero_sq_residual Φ hc (projective_vector_ne_zero s), normFromZero_sq_residual Φ hc (e_ne_zero2 0)])
    (fun s s' h => gram_residual_projective_eq Φ hb' h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith

end ShiftedGramEstimates
theorem half_S_sq_le_norm_shifted_sq : X.S ^ 2 / 2 ≤ norm2 Φ.shiftedVertexProduct ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ :=
    exists_fixed_asymptotic_ext (⟨M, a.comp (reindexHom p succEmbedding), hM⟩ : AdmissibleData K (finitaryGL p)) Φ.b fun g => Φ.action_b_eq g
  have h₁ := half_S_sq_le_shifted_add_gram Φ hM hc hb'
  have h₂ := gram_residual_e_zero_e_one_nonpos Φ hc hb'
  linarith

theorem exists_rounded_family (hb : norm2 Φ.shiftedVertexProduct ^ 2 ≤ X.S ^ 2 / 2) {a' : GroupAction2 (finitaryGL p) N}
    (c : EquivariantDimensionMap (a.comp (reindexHom p succEmbedding)) a')
    {b' : N.F} (hc : FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap Φ.b b') (hb' : ∀ g, a'.toFiltration3 g b' = b') :
    ∃ Q : VectorFiltrationSystem a', (∀ v, Q.F v = c.toFiltration3 (Φ.H v) ⊞₂ b') ∧ Q.AvoidsZeroDirection ∧
      (p ^ 2 + 1) * norm2 (Q.F (e p 0)) ^ 2 ≤ projectiveStarNorm (fun s => Q.F (projectiveVector s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.toFiltration3 (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : EquivariantFiltrationPair a, Φ.HasDefectBound G 0 →
        ∃ G' : EquivariantFiltrationPair a', c.AffineCompatible (G.upper_companion succEmbedding) G' ∧ Q.HasDefectBound G' := by
  have hbl : norm2 Φ.shiftedVertexProduct ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (half_S_sq_le_norm_shifted_sq Φ hM)
  have hPairZeroOne : pairing2 (Place2 Φ c b' (e p 0)) (Place2 Φ c b' (e p 1)) = 0 :=
    le_antisymm (gram_residual_e_zero_e_one_nonpos Φ hc hb') (by linarith [half_S_sq_le_shifted_add_gram Φ hM hc hb'])
  have star := pencil_norm_lower_bound Φ hM hc
  rw [hbl, show X.S ^ 2 - 2 * (X.S ^ 2 / 2) = 0 by ring, mul_zero, add_zero] at star
  have hn : ∀ s, norm2 (Place2 Φ c b' (projectiveVector s)) ^ 2 = norm2 (Place2 Φ c b' (e p 0)) ^ 2 := fun s => by
    rw [normFromZero_sq_residual Φ hc (projective_vector_ne_zero s), normFromZero_sq_residual Φ hc (e_ne_zero2 0)]
  have flat := box_eq_of_starNorm_sq_ge (fun s => Place2 Φ c b' (projectiveVector s)) hn
    (fun s s' h => (gram_residual_projective_eq Φ hb' h).trans hPairZeroOne) star (a := OnePoint.infty)
    (b := ((1 : ZMod p) : OnePoint (ZMod p))) (s := ((0 : ZMod p) : OnePoint (ZMod p)))
    (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
  simp only [projectiveVector, one_smul, zero_smul, add_zero] at flat
  let Q : VectorFiltrationSystem a' :=
    { F := Place2 Φ c b'
      F_equivariant2 := fun g d hd => action_residual Φ hb' g hd
      F_smul_weight := fun r d hr => by simp only [Place2, Φ.H_smul_weight r d hr]
      mean := firstMoment_residual_e_zero Φ hc
      gram_F_F_eq_zero := hPairZeroOne
      F_add_box_eq := by rw [box_comm, flat, box_comm] }
  refine ⟨Q, fun v => rfl, fun ξ hξ => gram_residual_eventually_fixed_nonpos Φ hc hb' hξ, star, ?_, ?_⟩
  · have hBCancelsAtOne : X.cancelsAt 1 Φ.b := cancelsAt_succ_base Φ (level_H0 Φ le_rfl) 0
    have e1 := (cancelsOnSteps_and_gram_residual Φ hc (isOpposite_f_h X 1) hBCancelsAtOne (level_H0 Φ (i := 1) (by norm_num))).2
    have hGramBAtOneEqZero : pairing2 Φ.b (X.f 1) = 0 := (gram_base_f_h_succ_eq_zero Φ (level_H0 Φ le_rfl) 0).1
    change dist (Place2 Φ c b' (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.toDimensionPreservingMap.toFiltration3 (X.f 1)) ^ 2 = _
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_right2, norm_toFiltration, X.norm_from_zero_filtration_eq (e_ne_zero2 1), e1, hGramBAtOneEqZero, gram_H_zero_f_one,
      normFromZero_sq_residual Φ hc (e_ne_zero2 0), norm_H0_sq_eq_doubleLowerThreshold, vectorStarNorm_sq_eq hM X, norm_b_sq_expansion Φ, hbl]
    push_cast
    ring
  · intro G hG
    have ho : Filtration2.IsOpposite ((G.upper_companion succEmbedding).f 0) ((G.upper_companion succEmbedding).h 0) := isOpposite_f_h _ 0
    have hBCancelsAtZero : (G.upper_companion succEmbedding).cancelsAt 0 Φ.b := by
      simpa [EquivariantFiltrationPair.cancelsAt] using
        ((HasDefectBound.hasDefectBound_b_cancels Φ hG).2 (e p 0) (coordForm2 p 0) (admissible_coordForm 0) (by simp)).1
    have hH : ∀ i ≤ 1, (G.upper_companion succEmbedding).cancelsAt 0 (Φ.H (e p i)) := fun i hi => by
      interval_cases i
      · simpa [EquivariantFiltrationPair.cancelsAt] using HasDefectBound.level_H0 Φ hG (i := 1) (by norm_num)
      · simpa [EquivariantFiltrationPair.cancelsAt] using (cancelsOnSteps_and_gram_H_eq_zero Φ (HasDefectBound.level_H0 Φ hG le_rfl) (e_ne_zero2 1)
          (admissible_coordForm 0) (v := e p 0) (by simp) (by simp)).1
    obtain ⟨o, -, -⟩ := opposite_cancels_map hc ho hBCancelsAtZero
    exact ⟨_, affine_compatible_map c o, (cancelsOnSteps_and_gram_residual Φ hc ho hBCancelsAtZero (hH 0 (by norm_num))).1,
      (cancelsOnSteps_and_gram_residual Φ hc ho hBCancelsAtZero (hH 1 le_rfl)).1⟩
end EquivariantFamilyData
theorem refines_of_close_f0 [IsAlgClosed K] (hM : M.mass2 = 1) {X P : EquivariantFiltrationPair a} (hc : Compatible3 X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * norm2 (P.f 0) ^ 2 ≤ P.doubleLowerThreshold)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : IsExtremalWitness X P := by
  classical
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have coordinateSetoid : norm2 (P.coordinateSetoid OnePoint.infty) ^ 2 = norm2 (P.f 0) ^ 2 / 2 := by
    rw [← inner_self, P.compatible_refl.gram_projective_midpoints, ite_eq_left rfl, pairing4, inner_self]
  have compat6 : P.IsExtremal := by
    apply extremal_of_le_S_sq hM
    rw [coordinateSetoid]
    rw [vectorStarNorm_sq_eq hM P] at hs
    nlinarith
  refine ⟨hc, compat6, le_antisymm (S_le_scaled_coordinate_dist hM X compat6) ?_⟩
  have g2 := scaled_coordinate_dist_sq hc
  have hScaledPairAux := dist_sq_eq_norm_sq_sub_inner (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0)
  rw [normOf_smul, inner_smul_right2, inner_comm] at hScaledPairAux
  rw [pairing4] at g2
  push_cast at hScaledPairAux
  have hDistXPNonneg : 0 ≤ scaledInftyDist X P := dist_nonneg
  have s0 : 0 ≤ X.S := normOf_nonneg _
  nlinarith

end AuxiliaryTheory.PrimeCoordinates
