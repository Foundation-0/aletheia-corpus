/- Reading edition
Defines binomial row factor matrices and scaling factors, factors the truncated Taylor
matrix through them, computes their logarithms, and assembles these into an upper bound on
rational volumes of jet subspaces.
-/

module

public import P.Auxiliary.B.BlockDiagonalAndJointVolumeBounds
import P.Auxiliary.R.RationalVolumeBlockMatrixBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} {y z : A.M.F} {R₀ R₁ e : ℕ}

def binomialRowFactor (x : ℚ) (R₀ e j : ℕ) : Matrix (Fin (2 * R₀ + 1)) (Fin e) ℚ := of fun k i =>
  if k.1 = 2 * R₀ - i.1 then i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) else 0
def scale_transfer_props (c x : ℚ) (R₀ e j : ℕ) : ℚ := 2 ^ e * c ^ ((e : ℤ) - 1 - j) * x ^ ((j : ℤ) - R₀)

theorem binomial_row_factor_bounded_one {x : ℚ} (hx : 1 ≤ x) (j : ℕ) : entriesBoundedBy (binomialRowFactor x R₀ e j) 1 := by
  intro k i
  simp only [binomialRowFactor, of_apply]
  split_ifs
  · have h : |(i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) : ℚ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_one₀ ((div_le_one (by positivity)).2 <| by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le))
        (by positivity)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx))
    exact_mod_cast h
  · simp
theorem map_binomial_row_factor_le (hy : LocalModels.IsIntegerStep y R₀) (x : ℚ) (j : ℕ) :
    (stepProductSub y R₀ e).map (binomialRowFactor x R₀ e j) ≤ stepTensor y R₀ := by
  refine map_const_product_le fun k i hk => ?_
  have hk' : k.1 = 2 * R₀ - i.1 := by
    by_contra h
    exact hk (by simp [binomialRowFactor, h])
  rcases le_or_gt i.1 (2 * R₀) with h | h
  · refine le_of_eq (congrArg _ ?_)
    rw [hk', Nat.cast_sub h]
    push_cast
    ring
  · rw [show ((k.1 : ℕ) : ℝ) - R₀ = -R₀ by rw [hk', Nat.sub_eq_zero_of_le h.le]; simp, hy.2.1]
    exact le_top
theorem binomial_entry_eq_scaled_product {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q : ℕ} (h : q ≤ e) (j : Fin q) (i : Fin e) :
    truncSymPowTriangular a c q e j i =
      scale_transfer_props c (c / a) R₀ e j * (laurentEvaluation (c / a) R₀ * binomialRowFactor (c / a) R₀ e j) () i := by
  have hx : (c / a : ℚ) ≠ 0 := div_ne_zero hc ha
  rw [truncSymPow_apply h, Matrix.mul_apply,
    Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩ (fun k _ hk => by
      simp only [binomialRowFactor, of_apply]
      rw [if_neg fun h' => hk (Fin.ext h'), mul_zero]) (by simp)]
  simp only [laurentEvaluation, binomialRowFactor, of_apply, if_true]
  rcases lt_or_ge i.1 j with hij | hij
  · rw [Nat.choose_eq_zero_of_lt hij]
    simp
  rw [mul_left_comm ((c / a) ^ (_ : ℤ)), inv_pow, ← zpow_natCast (c / a) (i.1 - 2 * R₀),
    ← _root_.zpow_neg, ← zpow_add₀ hx, scale_transfer_props, mul_mul_mul_comm, ← zpow_add₀ hx,
    show (e : ℤ) - 1 - j = ((e - 1 - i.1 + (i.1 - j) : ℕ) : ℤ) by omega,
    show ((j : ℕ) : ℤ) - R₀ + (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀ + -((i.1 - 2 * R₀ : ℕ) : ℤ)) =
      -((i.1 - j : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast, zpow_natCast, div_pow]
  field_simp
  ring
theorem log_row_scale {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (j : ℕ) : Real.log (scale_transfer_props c (c / a) R₀ e j) =
    e * Real.log 2 + (e - 1 - j) * Real.log c + (j - R₀) * Real.log (c / a) := by
  rw [scale_transfer_props]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_zpow, Real.log_zpow]
  push_cast
  ring
variable (d : DegreeTheory A) {Γ : A.M.Sub (Fin e)}

theorem exists_augmented_height_bound {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.Generated Γ)
    (compatibility_of_successive_data : A.isFiniteBasic y) (hy : LocalModels.IsIntegerStep y R₀) (hFixedPair : A.isFiniteBasic z) (le : Γ ≤ stepProductSub y R₀ e)
    (top : Γ.map (truncSymPowTriangular (a : ℚ) c (2 * R₁) e) ⊔ LocalModels.jetStepSpace z R₁ = ⊤) {m : ℝ}
    (hTower : d.rationalVolume (stepTensor y R₀) (laurentEvaluation (c / a) R₀) ≤ y.mean2 * Real.log (c / a) + m) :
    ∃ q : ℚ, 0 < q ∧
    d.rationalVolume (blockSum2 Γ (LocalModels.jetStepSpace z R₁)) (fromCols (truncSymPowTriangular (a : ℚ) c (2 * R₁) e) (q • 1)) -
        FiniteRankModel.size2 (LocalModels.jetStepSpace z R₁) * Real.log q ≤
      ∑ j, codimProfile z R₁ j *
          (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.mean2) * Real.log (c / a)) -
        d.laurentVolumeCorrection z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * sizeLogCost (4 * R₀ + 3)) +
        3 * sizeLogCost ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc : 0 < c := ha.trans_le hac
  have hx1 : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have hScaleTransferPos (j : Fin (2 * R₁)) : 0 < scale_transfer_props c (c / a) R₀ e j := by
    unfold scale_transfer_props
    positivity
  obtain ⟨q, hq, hn⟩ := exists_edge_slope_lower_bound (laurentEvaluation (c / a) R₀) hScaleTransferPos
  refine ⟨q, hq, ?_⟩
  have hRZeroAux := generated_of_integral_steps compatibility_of_successive_data R₀
  have ht := map_tower_eq_top hy (zero_lt_one.trans_le hx1).ne'
  have hU (j : Fin (2 * R₁)) : A.Generated (z.step (R₁ - j)) := hFixedPair.2 _
  have hGammaAux := rationalVolume_le_sum_row_volumes d hΓ hRZeroAux ht hU (q := q) (ne_of_gt <| hScaleTransferPos ·) (binomial_row_factor_bounded_one hx1 ·)
    (fun _ => (map_mono2 _ le).trans (map_binomial_row_factor_le hy _ _))
    (binomial_entry_eq_scaled_product (by positivity) (by positivity) he)
    (by rw [map_blockSum_fromCols, map_smul_of_isUnit hq.ne'.isUnit, SubmoduleModel.Sub.map_one2]; exact top)
  simp only [Fintype.card_fin] at hGammaAux
  rw [show 2 * R₀ + 1 + 1 = 2 * R₀ + 2 by omega] at hGammaAux
  rw [DegreeTheory.laurentVolumeCorrection]
  set S₀ := stepTensor y R₀
  set t := laurentEvaluation (c / a) R₀
  have hStepBound : ∀ j : Fin (2 * R₁),
      d.rationalVolume (blockSum2 S₀ (z.step (R₁ - j))) (fromCols (scale_transfer_props c (c / a) R₀ e j • t) (q • 1)) ≤
      codimProfile z R₁ j *
          (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.mean2) * Real.log (c / a)) -
        (d.restrictedVolume S₀ t (z.step (R₁ - j)) - FiniteRankModel.size2 (z.step (R₁ - j)) * (y.mean2 * Real.log (c / a))) +
        FiniteRankModel.size2 (z.step (R₁ - j)) * Real.log q + (m + 3 * sizeLogCost (4 * R₀ + 3)) := fun j => by
    have h := rationalVolume_scaled_row_bound d hRZeroAux ht (hU j) (hScaleTransferPos j) hq (hn j)
    rw [Fintype.card_fin, show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring, log_row_scale ha hc] at h
    rw [codimProfile]
    linear_combination h + hTower
  have key := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hStepBound j
  rw [sum_Ioc_eq_sum_fin R₁ fun s : ℝ =>
    d.restrictedVolume S₀ t (z.step s) - FiniteRankModel.size2 (z.step s) * (y.mean2 * Real.log |((c / a : ℚ) : ℝ)|)]
  simp only [LocalModels.jetStepSpace, LocalModels.rank_sigmaTensor, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul] at key ⊢
  push_cast [abs_of_nonneg (by positivity : (0 : ℝ) ≤ c / a)] at key ⊢
  linarith
end FourPointHeights
end AuxiliaryTheory
