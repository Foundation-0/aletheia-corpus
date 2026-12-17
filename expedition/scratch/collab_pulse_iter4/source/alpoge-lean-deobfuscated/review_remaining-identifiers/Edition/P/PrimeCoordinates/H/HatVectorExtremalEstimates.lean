/- Reading edition
Builds a hat vector from a base vector plus a scaled companion, computes its norm and gram
pairings, and combines these estimates to bound class indices and identify the rounding
error integral.
-/

module

public import P.PrimeCoordinates.R.RoundedProfilesAndOffCoordinateLifts
public import P.PrimeCoordinates.S.StepFiberGramIdentities
public import P.PrimeCoordinates.P.ProfileRealizationClosedConeInvariance
import P.Auxiliary.G.GramPairingLayerCakeFormula

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PrimeWeights
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair

theorem gram_eq_zero_of_steps_and_first_moment {L : Type*} [CompleteValuedLattice L] {x y : Filtration2 L}
    (h : ∀ t, pairing2 (Filtration2.indicator2 (x.step t)) y = 0) (hy : y.mean2 = 0) : pairing2 x y = 0 := by
  rw [Filtration2.inner_eq_integral_centered_step]; simp [h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N} {Y : EquivariantFiltrationPair a} (Φ : EquivariantFamilyData Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem orthogonal_f_h_H_zero : Orthogonal2 (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h := Φ.admissibleMultiplicityFamilies 0 (by norm_num)
  rw [sectionMassDefect] at h; exact le_antisymm (Y.of_equiv2.inner_add_inner_nonpos _) (by linarith)

theorem scaled_norm_hat_sq : ((p : ℝ) + 1) ^ 2 * norm2 (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.doubleLowerThreshold -
    2 * p * (p + 1) * ((p + 1) * norm2 (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * norm2 (Y.f 0) ^ 2 := by
  have h : pairing2 Φ.H₀ (Y.f 0) + pairing2 Φ.H₀ (Y.h 0) = 0 := orthogonal_f_h_H_zero Φ
  rw [hat, normOf_box_sq, normOf_smul, inner_smul_right2, Φ.norm_H0_sq_eq_doubleLowerThreshold, Y.norm_H_eq (admissible_coordForm 0),
    eq_neg_of_add_eq_zero_right h, EquivariantFamilyData.g]
  push_cast; field_simp; ring

theorem reindex_projective_hat (s : OnePoint (ZMod p)) :
    a.toFiltration3 (reindexHom p succEmbedding (transportElement s)) (hat Φ) =
      Φ.H (projectiveVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  rw [hat, GroupAction2.toFiltration3, isoTransfer_add, isoTransfer_smul, ← GroupAction2.toFiltration3, ← GroupAction2.toFiltration3, Φ.H_equivariant _ _ (e_ne_zero2 0), transport_e0,
    Y.H_equivariant _ _ (admissible_coordForm 0)]
  exact congrArg (fun φ => _ ⊞₂ _ • Y.H φ) (reindexHom_fix_coordForm_off_range succEmbedding _ (by simp [succEmbedding]))

variable {d : EquivariantDimensionMap a b} {Y' : EquivariantFiltrationPair b} (hY : d.AffineCompatible Y Y')
include hY
theorem gram_hat_eq_of_cancels {u : N.F} (hu : Filtration2.CancelsOnSteps (Y'.f 0) (Y'.h 0) u) (h0 : pairing2 u (Y'.h 0) = 0) :
    pairing2 (d.toFiltration3 (hat Φ)) u = pairing2 (d.toFiltration3 Φ.H₀) u := by
  rw [hY.1, hY.2] at hu; rw [hY.2] at h0
  have ho : Filtration2.IsOpposite (d.toFiltration3 (Y.f 0)) (d.toFiltration3 (Y.h 0)) := by rw [← hY.1, ← hY.2]; exact Y'.of_equiv2
  have hp : pairing2 Φ.H₀ (Y.f 0) + pairing2 Φ.H₀ (Y.h 0) = 0 := orthogonal_f_h_H_zero Φ
  obtain ⟨-, e₁, e₂⟩ : _ ∧ pairing2 (d.toFiltration3 Φ.H₀) (d.toFiltration3 (Y.f 0)) = _ ∧
      pairing2 (d.toFiltration3 Φ.H₀) (d.toFiltration3 (Y.h 0)) = _ :=
    map_cancellation_and_gram d.toDimensionPreservingMap ho (Y.of_equiv2.compatible_iff_params_ok.2 hp)
  have hu' : pairing2 u (d.toFiltration3 (Y.f 0)) + pairing2 u (d.toFiltration3 (Y.h 0)) = 0 := ho.compatible_iff_params_ok.1 hu
  rw [hat]
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht := (ho.smul t).symm
  have key := ht.inner_box_left_of_compatible (x := d.toFiltration3 Φ.H₀) (z := u)
    (ht.compatible_iff_params_ok.2 (by simp only [Orthogonal2, inner_smul_right2]; linear_combination t * (e₁ + e₂ + hp)))
    (ht.compatible_iff_params_ok.2 (by simp only [Orthogonal2, inner_smul_right2]; linear_combination t * hu'))
  have hb := toFiltration_box_of_gram_le d.toDimensionPreservingMap (x := Φ.H₀) (y := t • Y.h 0) (by
    rw [toFiltration_smul, inner_smul_right2, inner_smul_right2]; exact (congrArg _ e₂).le)
  rw [toFiltration_smul] at hb
  rw [show d.toFiltration3 (Φ.H₀ ⊞₂ t • Y.h 0) = d.toFiltration3 Φ.H₀ ⊞₂ t • d.toFiltration3 (Y.h 0) from hb, inner_comm, key,
    inner_smul_right2, h0, mul_zero, add_zero, inner_comm]

theorem gram_hat_f_succ {W : EquivariantFiltrationPair b} (hW : Compatible3 W Y') (i : ℕ) :
    pairing2 (d.toFiltration3 (hat Φ)) (W.f (i + 1)) = pairing2 (d.toFiltration3 Φ.H₀) (W.f (i + 1)) := by
  have hn : (coordForm2 p 0) (e p (i + 1)) = 0 := by simp
  refine gram_hat_eq_of_cancels Φ hY (hW.cancelsOnSteps_F (admissible_coordForm 0) (by simp) (e_ne_zero2 _) (.inl hn)) ?_
  simpa only [hn, ↓reduceIte] using hW.gram_F_H_of_ne_zero (admissible_coordForm 0) (e_ne_zero2 (i + 1))

theorem gram_hat_h_succ {W : EquivariantFiltrationPair b} (hW : Compatible3 W Y') (i : ℕ) :
    pairing2 (d.toFiltration3 (hat Φ)) (W.h (i + 1)) = pairing2 (d.toFiltration3 Φ.H₀) (W.h (i + 1)) := by
  have hn : (coordForm2 p (i + 1)) (e p 0) = 0 := by simp
  have hk := hW.cancelsOnSteps_H (admissible_coordForm 0) (by simp) (admissible_coordForm (i + 1)) (.inl hn)
  refine gram_hat_eq_of_cancels Φ hY hk ?_
  have h := hW.symm.gram_F_H_of_ne_zero (admissible_coordForm (i + 1)) (e_ne_zero2 0)
  simp only [hn, ↓reduceIte] at h
  have hp : pairing2 (W.h (i + 1)) (Y'.f 0) + pairing2 (W.h (i + 1)) (Y'.h 0) = 0 := Y'.of_equiv2.compatible_iff_params_ok.1 hk
  rw [inner_comm] at h
  change pairing2 (W.h (i + 1)) (Y'.f 0) = 0 at h
  linarith

theorem lower_bound_gram_hat_f_one : (p + 1) * norm2 (Y.f 0) ^ 2 / 2 - Φ.g ≤ pairing2 (d.toFiltration3 (hat Φ)) (Y'.f 1) := by
  rw [gram_hat_f_succ Φ hY Y'.compatible_refl 0, show Y'.f (0 + 1) = d.toFiltration3 (Y.f 1) from hY.F (e_ne_zero2 1),
    ← Φ.gram_H_zero_f_one]
  exact gram_le_gram_toFiltration d.toDimensionPreservingMap _ _

omit hY
variable [IsAlgClosed K] (hM : M.mass2 = 1) (hN : N.mass2 = 1)
include hM in
theorem lower_bound_projectiveStarNorm_hat_sq : (p ^ 2 + p + 1) * (Y.doubleLowerThreshold - p * norm2 (Y.f 0) ^ 2) ≤
    projectiveStarNorm (transportTranslate (b.comp (reindexHom p succEmbedding)) (d.toFiltration3 (hat Φ))) ^ 2 := by
  refine (Φ.projectiveStarNormBound.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (normOf_nonneg _)
    ((projectiveStarNorm_le_map hM d.toDimensionPreservingMap _).trans_eq (congrArg projectiveStarNorm (funext fun s => ?_))) 2)
  rw [transportTranslate, GroupAction2.induced_comp, ← EquivariantDimensionMap.toFiltration_equivariant, reindex_projective_hat]; rfl

variable {X : EquivariantFiltrationPair a} {X' : EquivariantFiltrationPair b} (hX : d.AffineCompatible X X') (B : ProfileRealization X')
  (hK : sectionMassDefect (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem gram_H_zero_companion_weight_one (δ) : pairing2 (d.toFiltration3 Φ.H₀) (((B.upper_companion hN succEmbedding).weight3 δ).f 1) = 0 ∧
    pairing2 (d.toFiltration3 Φ.H₀) (((B.upper_companion hN succEmbedding).weight3 δ).h 1) = 0 := by
  have hPairingCancels := fun t => (B.upper_companion hN succEmbedding).eval_pairing_cancels_of_initial_vanish hN 1 ((d.toFiltration3 Φ.H₀).step t) (fun v φ hφ h0 hV => by
    have hu : embedVector succEmbedding v ≠ 0 := fun h => hV (by rw [← embedForm_embedVector succEmbedding, h, map_zero])
    have ho := X'.filtration_compatible (hφ.embedForm succEmbedding) (d := embedVector succEmbedding v) (by rwa [embedForm_embedVector])
    rw [hX.F hu, hX.H (hφ.embedForm succEmbedding)] at ho
    show Filtration2.IsCellSplit (X'.F (embedVector succEmbedding v)) (X'.H (embedForm succEmbedding φ)) _
    rw [hX.F hu, hX.H (hφ.embedForm succEmbedding)]
    exact (map_cancellation_and_gram d.toDimensionPreservingMap ho (Φ.H0_cancels_of_defect_nonpos hK hφ (h0 0 one_pos) hV).1).1 t)
    δ (e p 1) (coordForm2 p 1) (admissible_coordForm 1) (by simp) (by simp)
  exact ⟨gram_eq_zero_of_steps_and_first_moment (fun t => (hPairingCancels t).1) (degree_norm_embed _ (e_ne_zero2 1)),
    gram_eq_zero_of_steps_and_first_moment (fun t => (hPairingCancels t).2) (firstMoment_H_eq_zero _ (admissible_coordForm 1))⟩

include hM in
theorem classIndex_hat_le (d : EquivariantDimensionMap a b) (B₁ : ProfileRealization (X'.upper_companion succEmbedding)) (c) :
    profileDefect B₁ (transportTranslate (b.comp (reindexHom p succEmbedding)) (d.toFiltration3 (hat Φ))) c ≤
      p * ((p + 1) ^ 2 * norm2 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g -
        norm2 ((B₁.weight3 c).f 0) ^ 2) := by
  rw [mix_bound_symmetric, show norm2 (d.toFiltration3 (hat Φ)) = norm2 (hat Φ) from norm_toFiltration d.toDimensionPreservingMap _]
  nlinarith [lower_bound_projectiveStarNorm_hat_sq Φ hM (d := d), scaled_norm_hat_sq Φ, vectorStarNorm_sq_eq hM Y]

variable {γ : GaloisWeightFamily (p := p)} (hγ : d.AffineCompatible Y (B.weight3 γ))
include hX hK hγ in
theorem offCoordinateLift_hat : OffCoordinateLift (B.upper_companion hN succEmbedding) (d.toFiltration3 (hat Φ)) := by
  intro δ
  have h₀ := gram_H_zero_companion_weight_one Φ hN hX B hK δ
  simp only [ProfileRealization.reindex_realize, reindex_f, reindex_h] at h₀ ⊢
  exact ⟨(gram_hat_f_succ Φ hγ (B.realizations_compatible δ γ) 1).trans h₀.1, (gram_hat_h_succ Φ hγ (B.realizations_compatible δ γ) 1).trans h₀.2⟩

theorem companion_weight_f_zero (δ) : ((B.upper_companion hN succEmbedding).weight3 δ).f 0 = (B.weight3 δ).f 1 := by
  rw [ProfileRealization.reindex_realize, reindex_f]; rfl

include hγ in
theorem roundingErrorIntegral_eq_pairing : γ.roundingErrorIntegral B.m = (p + 1) ^ 2 * norm2 (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * pairing4 ((B.upper_companion hN succEmbedding).weight3 γ) ((B.upper_companion hN succEmbedding).weight3 γ.roundedProfile) +
      2 * norm2 (((B.upper_companion hN succEmbedding).weight3 γ.roundedProfile).f 0) ^ 2 := by
  have hf : norm2 (((B.upper_companion hN succEmbedding).weight3 γ).f 0) = norm2 (Y.f 0) := by
    rw [companion_weight_f_zero, norm_from_zero_filtration_eq _ (e_ne_zero2 1), hγ.1]
    exact norm_toFiltration d.toDimensionPreservingMap _
  have e : γ.roundingErrorIntegral B.m =
      2 * ∫ μ, (((p : ℝ) + 1) / 2 * γ.1 μ - 1 * γ.roundedProfile.1 μ) ^ 2 ∂B.m := by
    rw [GaloisWeightFamily.roundingErrorIntegral, ← integral_const_mul]
    exact B.integral_congr_on_interval fun μ hμ => by rw [roundedProfile_coe γ hμ]; ring
  have h := (B.upper_companion hN succEmbedding).integral_scaled_sub_sq_eq ((p + 1) / 2) 1 γ γ.roundedProfile
  rw [ProfileRealization.reindex_measure] at h; rw [e, h]; simp only [pairing4, inner_self, hf]; ring

include hM hN hX hK hγ
theorem size_sq_eq_weight_of_defect_nonpos : Y.S ^ 2 = γ.roundingErrorIntegral B.m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hSqLe : Y.S ^ 2 ≤ γ.roundingErrorIntegral B.m := by
    rw [← B.S_sq_eq_rounding_error_integral hN γ]
    exact pow_le_pow_left₀ (normOf_nonneg _) (S_le_of_affine_compatible hM hγ) 2
  have h₁ := (offCoordinateLift_hat Φ hN hX B hK hγ).scaled_defect_le hN γ
  have h₂ := classIndex_hat_le Φ hM d (B.upper_companion hN succEmbedding) γ.roundedProfile
  have h₃ := mul_le_mul_of_nonneg_left (lower_bound_gram_hat_f_one Φ hγ) (by positivity : (0 : ℝ) ≤ p + 1)
  have h₄ := roundingErrorIntegral_eq_pairing hN B hγ
  rw [companion_weight_f_zero hN B γ] at h₁
  have h₅ := le_of_mul_le_mul_left (h₁.trans h₂) hp
  exact le_antisymm hSqLe (by linarith)

omit hγ in
theorem constant_weight_fiber_gram_bounds {l : ℝ≥0} (hl : IsRegularRoundingLevel p B.m l) (hγ : d.AffineCompatible Y (B.weight3 (.const l))) :
    norm2 ((B.weight3 (GaloisWeightFamily.const l).roundedProfile).f 1) ^ 2 ≤
            pairing2 (d.toFiltration3 Φ.H₀) ((B.weight3 (GaloisWeightFamily.const l).roundedProfile).f 1) ∧
      norm2 ((B.weight3 (GaloisWeightFamily.const l).roundedProfile).f 1) ^ 2 =
        (p + 1) ^ 2 * norm2 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hS := size_sq_eq_weight_of_defect_nonpos Φ hM hN hX B hK hγ
  have hx := roundingErrorIntegral_eq_pairing hN B hγ
  have hI := lower_bound_gram_hat_f_one Φ hγ
  rw [← companion_weight_f_zero hN B] at hI
  have hl' : IsRegularRoundingLevel p (B.upper_companion hN succEmbedding).m l := by rwa [ProfileRealization.reindex_measure]
  have hcap := classIndex_hat_le Φ hM d (B.upper_companion hN succEmbedding) (GaloisWeightFamily.const l).roundedProfile
  have e := ((offCoordinateLift_hat Φ hN hX B hK hγ).norm_sq_le_and_excess_eq_zero hN hl'
    (E := (p + 1) * norm2 (Y.f 0) ^ 2 / 2 - Φ.g -
      pairing4 ((B.upper_companion hN succEmbedding).weight3 (.const l)) ((B.upper_companion hN succEmbedding).weight3 (GaloisWeightFamily.const l).roundedProfile)) (by linarith)
    (hcap.trans_eq (by rw [hS, hx]; ring)))
  rw [companion_weight_f_zero hN B, gram_hat_f_succ Φ hγ (B.realizations_compatible (GaloisWeightFamily.const l).roundedProfile _) 0] at e
  rw [companion_weight_f_zero hN B] at hx
  exact ⟨e.1, by rw [hS, hx]; linear_combination (-(p : ℝ) - 1) * e.2⟩

end AuxiliaryTheory.PrimeCoordinates.PrimeWeights
