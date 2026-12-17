/- Reading edition
Expresses the polynomial norm by dehomogenizing a homogeneous resultant and transfers a
resultant coefficient estimate to degree and house bounds for the norm.
-/

import P.Arithmetic.W.WeightedCoefficientHomogenization
import P.Arithmetic.W.WeightedHomogeneityOfAdjoinRootNorm
import P.Arithmetic.A.AdjoinRootNormBaseChange

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open NumberField Polynomial LevelPolynomial

namespace normDegreeAndHouseBounds

theorem norm_eq_dehomogenized_resultant {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} {G H : R[X][X]} (hG : RectangleRepresentation a N G)
    (hH : H.natDegree ≤ N) (hc : ∀ i, (H.coeff i).natDegree ≤ a * (N - i)) :
    norm2 G H = MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (D.resultantNorm (LevelPolynomial.homogenizedFrame a N G) (LevelPolynomial.homogenizedFrame a N H)) := by
  have h := D.map_adjoin_root_norm_mk (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom (homogenized_is_homogeneous_monic hG).monic
    (LevelPolynomial.homogenizedFrame a N H)
  have hDehomG : (LevelPolynomial.homogenizedFrame a N G).map (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom = G :=
    dehomogenize_homogenized hG.deg.le hG.wt
  have hDehomH : (LevelPolynomial.homogenizedFrame a N H).map (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom = H := dehomogenize_homogenized hH hc
  rw [hDehomG, hDehomH] at h
  exact h.symm

theorem resultant_norm_isHomogeneous {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (𝓞 F)[X][X]} (hG : RectangleRepresentation a N G)
    (H : (𝓞 F)[X][X]) : (D.resultantNorm (LevelPolynomial.homogenizedFrame a N G) (LevelPolynomial.homogenizedFrame a N H)).IsHomogeneous (a * N ^ 2) := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have hDivisor := D.map_adjoin_root_norm_mk (MvPolynomial.map (algebraMap (𝓞 F) F)) (homogenized_is_homogeneous_monic hG).monic (LevelPolynomial.homogenizedFrame a N H)
  rw [map_homogenize_frame, map_homogenize_frame] at hDivisor
  have hMonicMap := homogenized_is_homogeneous_monic (hG.map (algebraMap (𝓞 F) F))
  have hres := D.adjoin_root_norm_is_homogeneous (w := a * N) (⟨hMonicMap.monic, hMonicMap.deg, hMonicMap.hom⟩ : D.WeightedMonicForm a N _)
    (H := LevelPolynomial.homogenizedFrame a N (H.map (mapRingHom (algebraMap (𝓞 F) F))))
    (fun i => by rw [← mul_tsub]; exact homogenized_coeff_isHomogeneous a N _ i)
    (fun i hi => by
      rw [coeff_homogenize_frame]
      split_ifs with upperScaleNN
      · exact absurd (Nat.mul_le_mul_left a upperScaleNN) (Nat.not_le.mpr hi)
      · rfl)
  rw [show a * N ^ 2 = N * (a * N) by ring]
  intro m hm
  apply hres
  have h2 : (MvPolynomial.map (algebraMap (𝓞 F) F) (D.resultantNorm (LevelPolynomial.homogenizedFrame a N G) (LevelPolynomial.homogenizedFrame a N H))).coeff m ≠ 0 := by
    rw [MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ hinj).mpr hm
  rw [D.resultantNorm, hDivisor] at h2
  exact h2

def normCoeffBoundFactor (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)

theorem norm_coeff_factor_le_base_pow_four {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    (normCoeffBoundFactor a N d : ℝ) ≤ base_proof a N 1 ^ 4 := by
  have hw : 1 ≤ a * N ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have hNLe : N ≤ a * N ^ 2 := hNN.trans (Nat.le_mul_of_pos_left _ (by omega))
  have haN : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left a hNN
  have h : normCoeffBoundFactor a N d ≤ (30 * a * N ^ 2 * 1) ^ 4 := by
    calc normCoeffBoundFactor a N d = 2 * (N + 1) ^ 2 * (a * N + N + 1) := rfl
      _ ≤ 2 * (2 * (a * N ^ 2)) ^ 2 * (3 * (a * N ^ 2)) := by
          gcongr <;> linarith
      _ = 24 * (a * N ^ 2) ^ 3 := by ring
      _ ≤ 30 ^ 4 * (a * N ^ 2) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hw (by norm_num))
      _ = (30 * a * N ^ 2 * 1) ^ 4 := by ring
  unfold base_proof
  exact_mod_cast h

end normDegreeAndHouseBounds

open normDegreeAndHouseBounds in
theorem norm_bounds_of_resultant_coeff_bound (hres : D.NormCoeffBoundStatement normCoeffBoundFactor) : normDegreeAndHouseBounds := by
  intro a N F _ _ parameterInputIndex H Λ ha hN hGMonic hH hc hGcd hLambda
  have hΛ : 0 ≤ Λ := hGcd.nonneg2
  have hP := resultant_norm_isHomogeneous hGMonic H
  have hcoeff : ∀ j, (norm2 parameterInputIndex H).coeff j = (D.resultantNorm (LevelPolynomial.homogenizedFrame a N parameterInputIndex) (LevelPolynomial.homogenizedFrame a N H)).coeff
      (Finsupp.single 0 (a * N ^ 2 - j) + Finsupp.single 1 j) := fun j => by
    rw [norm_eq_dehomogenized_resultant hGMonic hH hc]
    exact coeff_aeval_one_X_of_homogeneous2 hP j
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun j => ?_⟩
  · rw [hcoeff]
    by_contra hNonzero
    have hw := hP hNonzero
    rw [ArithmeticCore.D.weight_one_fin_two2] at hw
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hw
    generalize a * N ^ 2 = t at hw hj
    simp at hw
    omega
  · rw [hcoeff]
    have hs := hres a N (Module.finrank ℚ F) F rfl (LevelPolynomial.homogenizedFrame a N parameterInputIndex) (LevelPolynomial.homogenizedFrame a N H) Λ hΛ
      (homogenized_is_homogeneous_monic hGMonic) (homogenized_natDegree_le a N H)
      (fun i => (homogenized_coeff_isHomogeneous a N H i).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N i)))
      (hGcd.of_le_const_level a N) (hLambda.of_le_const_level a N) (Finsupp.single 0 (a * N ^ 2 - j) + Finsupp.single 1 j)
    exact le_trans (b := (normCoeffBoundFactor a N (Module.finrank ℚ F) : ℝ) * (1 + Λ)) hs
      (mul_le_mul_of_nonneg_right (norm_coeff_factor_le_base_pow_four ha hN) (by linarith))

end ArithmeticCore.EffectiveDiophantineBounds
