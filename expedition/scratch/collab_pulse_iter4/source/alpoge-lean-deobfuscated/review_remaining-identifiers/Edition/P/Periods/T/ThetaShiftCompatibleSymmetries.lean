/- Reading edition
Constructs theta symmetries compatible with shift correspondences and torsion
translations, by permuting characteristic samples and tracking root-of-unity phases of
transformed theta series.
-/

import P.Periods.T.TriangularThetaDerivativeTransforms
import P.Periods.T.ThetaChangesAlongPeriodTransformations

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : ThetaEvaluationPoint g}

private theorem exists_permutation_of_reduction (hM : M ≠ 0) (f : V (Fin g) → V (Fin g))
    (h₁ : ∀ b : LayeredIndex (Fin g) M, CongruentModLattice M (f (point2 b)) 0)
    (h₂ : ∀ b : LayeredIndex (Fin g) M, ∃ b' : LayeredIndex (Fin g) M, CongruentModLattice 1 (f (point2 b')) (point2 b)) :
    ∃ (σ : LayeredIndex (Fin g) M → LayeredIndex (Fin g) M) (η : LayeredIndex (Fin g) M → ℂ), Function.Surjective σ ∧
      (∀ b, η b ^ (4 * M ^ 2) = 1) ∧ (∀ b, CongruentModLattice 1 (f (point2 b)) (point2 (σ b))) ∧ ∀ e Ω z b,
        thetaCharacteristicPhase b • weightedThetaSeries4 e Ω z (f (point2 b)) = η b • thetaCharacteristicPhase (σ b) • weightedThetaSeries4 e Ω z (point2 (σ b)) := by
  have h₃ (b : LayeredIndex (Fin g) M) : ∃ (b' : LayeredIndex (Fin g) M) (l : _), f (point2 b) = point2 b' + localShiftPoint l := by
    obtain ⟨b', l, e⟩ := (h₁ b).exists_point_of_nested_bound hM
    exact ⟨b', l, by simpa [scaledShiftPoint, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₃
  have h₄ (b) : CongruentModLattice 1 (f (point2 b)) (point2 (σ b)) := ⟨l b, by simp [hσ, scaledShiftPoint]⟩
  refine ⟨σ, fun b => thetaCharacteristicPhase b * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (point2 (σ b)) (localShiftPoint (l b))) / thetaCharacteristicPhase (σ b),
    fun b => (h₂ b).imp fun b' e => index_eq_of_reduces_to_mod_one ((h₄ b').symm.trans e), fun b => ?_, h₄, fun e Ω z b => ?_⟩
  · have k (b : LayeredIndex (Fin g) M) : thetaCharacteristicPhase b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, theta_phase_pow_eq_one2, one_pow]
    rw [div_pow, mul_pow, k, k, show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, phase_pow_eq_one2 hM]
    simp
  · rw [hσ, weighted_theta_sum_add_lattice, smul_smul, smul_smul, div_mul_cancel₀ _ (show thetaCharacteristicPhase (σ b) ≠ 0 from PiIExponential.ex_ne_zero _)]

theorem ShiftCompatibleCorrespondence.exists_jet_change_of_forward_steps (T : ShiftCompatibleCorrespondence (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : ThetaTransformation2 g M, ∀ Ω W κ a, CellAssignment Ω → CellAssignment W → T.IsThetaTransformation Ω W κ →
      s.AffineCompatible (Ω, remaining_condition Ω a) (W, remaining_condition W (T.map a)) := by
  obtain ⟨γ, hγ, hφ⟩ := T.exists_shift_transform
  obtain ⟨σ, η, hσ, hη, hc, hPhases⟩ := exists_permutation_of_reduction hM γ.map (fun b => ((γ.reducesTo_map M _ _).2
    (layered_point_reduces_to_zero_of_dvd hM dvd_rfl b)).trans (γ.map_zero.of_level_two_of_even h₂ hM))
    fun b => γ.exists_torsion_preimage_mod_lattice hM h₂ (layered_point_reduces_to_zero_of_dvd hM dvd_rfl b)
  have k (b : LayeredIndex (Fin g) M) : (γ.phase (point2 b) * η b) ^ (4 * M ^ 2) = 1 := by
    rw [mul_pow, hη, show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, PiIExponential.torsionPoint_eq_inv_smul, ← scaledShiftPoint, γ.hPhasePow M _ h₂, one_pow,
      one_mul]
  refine ⟨⟨σ, σ, Sum.elim (fun b => γ.phase (point2 b) * η b) fun b => γ.phase (point2 b) * η b, hσ, hσ,
    fun r => by cases r <;> exact k _, fun χ hχ q hq => ?_⟩, fun Ω W κ a hPos22 hW h => ?_⟩
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc'⟩ := hχ q ((γ.reducesTo_map 4 _ _).1 (hq.trans (γ.map_zero.of_level_two_of_even (by decide) four_ne_zero).symm))
    exact ⟨c, ((hc _).symm.of_dvd3 two_ne_zero (one_dvd 2)).trans ((γ.reducesTo_map 2 _ _).2 hc')⟩
  obtain ⟨d₁, B₁, d₁₀, t₁, e₁⟩ := exists_triangular_translation_matrix hPos22 0 a
  obtain ⟨B₂, t₂, e₂⟩ := h.exists_triangular_theta_jet_matrix hPos22 hW
  obtain ⟨d₃, B₃, hB3Spec, t₃, e₃⟩ := exists_triangular_translation_matrix hW (remaining_condition W (T.map a)) (-T.map a)
  have z₃ : remaining_condition W (T.map a) + remaining_condition W (-T.map a) = 0 := by
    rw [← neg_one_smul ℝ (T.map a), periodMap_smul]
    simp
  rw [zero_add] at e₁
  rw [z₃] at e₃
  refine ⟨κ, d₁ * κ * d₃, h.1, mul_ne_zero (mul_ne_zero d₁₀ h.1) hB3Spec, B₃ * B₂ * B₁, by simpa using (t₃.mul t₂).mul t₁,
    fun r => ?_⟩
  rcases r with b | b
  · change _ = κ • ((γ.phase (point2 b) * η b) • thetaJetEntry M _ (.inl (σ b))) ᵥ* _
    rw [left_jet_eq_weighted_theta_sum hPos22, left_jet_eq_weighted_theta_sum hW, mul_smul, ← hPhases, (e₁ _).1, e₂, (e₃ _).1, hφ, hγ]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change _ = (d₁ * κ * d₃) • ((γ.phase (point2 b) * η b) • thetaJetEntry M _ (.inr (σ b))) ᵥ* _
    rw [right_jet_eq_weighted_theta_sum hPos22, right_jet_eq_weighted_theta_sum hW, mul_smul (γ.phase _), ← hPhases, (e₁ _).2, e₂, (e₃ _).2, hφ, hγ, map_add,
      add_assoc, neg_add_cancel_left]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e : ex (sym (point2 b) a) * ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map a + T.map (point2 b))) *
        ex (sym (T.map a + (T.map (point2 b) + scaledShiftPoint 2 T.cellsFromWires)) (-T.map a)) =
        ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map (point2 b))) := by
      rw [← PiIExponential.ex_add, ← PiIExponential.ex_add, ← ofReal_add, ← ofReal_add, ← T.sym_map (point2 b)]
      congr 2
      simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_dotProduct, dotProduct_add,
        dotProduct_neg, dotProduct_comm (T.map a).2]
      ring
    linear_combination thetaCharacteristicPhase b * d₁ * κ * d₃ * e

theorem exists_shift_transformation (hM : M ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ s : ThetaTransformation2 g M,
    ∀ Ω z, CellAssignment Ω → s.AffineCompatible (Ω, z + remaining_condition Ω (scaledShiftPoint M l)) (Ω, z) := by
  have h₀ : CongruentModLattice M (scaledShiftPoint M l) 0 := ⟨l, sub_zero _⟩
  obtain ⟨σ, η, hσ, hη, -, hPhases⟩ := exists_permutation_of_reduction hM (scaledShiftPoint M l + ·) (fun b => (add_torsion_point_reduces_to _ b).trans h₀)
    fun b => (((layered_point_reduces_to_zero_of_dvd hM dvd_rfl b).trans h₀.symm).exists_point_of_nested_bound hM).imp fun _ => CongruentModLattice.symm
  refine ⟨⟨id, σ, Sum.elim (fun _ => 1) fun b => ex (sym (point2 b) (scaledShiftPoint M l)) * η b, Function.surjective_id, hσ,
    fun r => ?_, fun _ h => h⟩, fun Ω z hPos22 => ?_⟩
  · rcases r with b | b
    · exact one_pow _
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [Sum.elim_inr, mul_pow, hη, mul_one, PiIExponential.torsionPoint_eq_inv_smul, scaledShiftPoint, PiIExponential.sym_smul_left, PiIExponential.sym_smul_right, PiIExponential.sym_latticePoint]
    generalize (PiIExponential.up b).1 ⬝ᵥ l.2 - (PiIExponential.up b).2 ⬝ᵥ l.1 = k
    rw [ex, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (2 * k)]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨d, B, d₀, t, e⟩ := exists_triangular_translation_matrix hPos22 z (scaledShiftPoint M l)
  refine ⟨1, d, one_ne_zero, d₀, B, t, fun r => ?_⟩
  rcases r with b | b
  · change _ = (1 : ℂ) • ((1 : ℂ) • thetaJetEntry M _ (.inl b)) ᵥ* _
    rw [left_jet_eq_weighted_theta_sum hPos22, left_jet_eq_weighted_theta_sum hPos22, one_smul, one_smul, smul_vecMul, ← (e _).1]
  · change _ = d • ((ex (sym (point2 b) (scaledShiftPoint M l)) * η b) • thetaJetEntry M _ (.inr (σ b))) ᵥ* _
    rw [right_jet_eq_weighted_theta_sum hPos22, right_jet_eq_weighted_theta_sum hPos22, mul_smul, ← hPhases, (e _).2]
    simp only [smul_vecMul, smul_smul]
    congr 1
    ring

end PeriodLatticeRealization
