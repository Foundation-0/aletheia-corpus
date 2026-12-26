/- Reading edition
Defines explicit level, coefficient and exponent functions and combines weighted tangent
height bounds with the theta height framework to prove the polynomial log-height bound for
theta constant ratios.
-/

import P.Siegel.S.SiegelThetaLevelConstants
import P.Siegel.T.ThetaCharacteristicHeightBoundsPart2

set_option autoImplicit false

noncomputable section
namespace Siegel2.N
open Siegel2.Relations2 ArithmeticCore.AbelianHeights2 Matrix Complex

section
open PeriodLatticeRealization NumberField Module

def heightLevel (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  reductionConstant g * (degree3 G (projectionBoundConstant g (reductionConstant g)) g (reductionConstant g)).factorial
def basicSubs (G : ℕ → ℕ) (g : ℕ) : ℕ := Bound3.bound G (size (projectionBoundConstant g (reductionConstant g)) g (reductionConstant g))
def heightExponent2 (G : ℕ → ℕ) (g : ℕ) : ℕ := ∑ n ∈ Finset.range (basicSubs G g), G n + 1
def heightCoefficient (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  basicSubs G g * (HeightConstants.logHeightComparisonConstant (combinedCoordinateBound g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (basicSubs G g), G n

theorem heightLevel_pos (G : ℕ → ℕ) (g : ℕ) : 0 < heightLevel G g := by unfold heightLevel reductionConstant; positivity

theorem theta_height_bound_of_weighted_tangent {G : ℕ → ℕ} (h : HeightFunctions.EliminationBound G fun n d => G n * d ^ (G n + 1)) (g M : ℕ) (M0 : M ≠ 0)
    (hM : heightLevel G g ∣ M) : ThetaHeightBound2 g M fun d => heightCoefficient G g M * d ^ heightExponent2 G g := by
  have hFactorNeZero : reductionConstant g ≠ 0 := by unfold reductionConstant; positivity
  have hFourDvdFactor : 4 ∣ reductionConstant g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have k := matrix_descent_of_tangent_bounds h relation_gradient_kernel theta_height_at_division_points simultaneous_torsion_nonvanishing
    (projective_chart_bounds_hold relation_gradient_kernel theta_height_at_division_points simultaneous_torsion_nonvanishing) (even_iff_two_dvd.2 (dvd_trans (by norm_num) hFourDvdFactor))
    ((theta_reduction_domain_explicit g).theta_nonvanishing_of_reduction theta_first_jet_translation_law exists_change_of_forward_steps hFactorNeZero) M0 hM
    ((theta_reduction_domain_explicit g).height_comparison_of_reduction_domain theta_first_jet_translation_law exists_change_of_forward_steps exists_nonzero_theta_level_two jet_norm_le_of_reduced bounded_theta_coordinate_expansion (by positivity) M0 hFourDvdFactor
      ((dvd_mul_right _ _).trans hM))
  refine fun L _ _ z => (k L z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L)))))
  beta_reduce
  rw [heightCoefficient, heightExponent2, ← basicSubs, add_mul, Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    (Finset.sum_le_sum fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right finrank_pos
      (Nat.succ_le_succ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn))))

end

theorem ratio_height_bound_of_theta_bounds {level2 B' : ℕ → ℕ} {A' : ℕ → ℕ → ℕ} (h0 : ∀ g, 0 < level2 g)
    (h : ∀ g M, M ≠ 0 → level2 g ∣ M → PeriodLatticeRealization.ThetaHeightBound2 g M fun d => A' g M * d ^ B' g) : ThetaRatioHeightBound2 level2 A' B' := by
  refine fun g => ⟨h0 g, fun M hM hd τ k _ c₀ y ⟨hτ, _, hζ, _⟩ hc₀ hy => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := h g M hM.ne' hd
  choose n hn using fun i => theta_eq_root_mul_null (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← ex_int_mul2]
    refine Eq.trans ?_ (ex_intCast 1)
    congr 1
    push_cast; field_simp
  have hb := hA k ⟨τ, algebraMap k ℂ, fun c => y (selectCoordinateBlock.symm c) / ζ ^ n (selectCoordinateBlock.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, Transcendence.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, thetaConstantAtLevel M τ c₀, hc₀, funext fun c => by
      obtain ⟨i, rfl⟩ := selectCoordinateBlock.surjective c
      have h1 : algebraMap k ℂ (y i) = thetaConstantAtLevel M τ i / thetaConstantAtLevel M τ c₀ := hy i
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := ex_ne_zero (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : ThetaCharacteristic g M => y (selectCoordinateBlock.symm c) / ζ ^ n (selectCoordinateBlock.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (selectCoordinateBlock (g := g) (M := M)).symm y]
    refine PeriodLatticeRealization.log_height_eq_of_abs_eq fun v c => ?_
    have hValZetaOne : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, hValZetaOne, one_pow, div_one]
    rfl
  rw [← he]
  exact_mod_cast hb

theorem ratio_height_bound_holds : ThetaRatioHeightBound2 (heightLevel PolynomialHeightBounds.size) (heightCoefficient PolynomialHeightBounds.size) (heightExponent2 PolynomialHeightBounds.size) :=
  ratio_height_bound_of_theta_bounds (heightLevel_pos _) (theta_height_bound_of_weighted_tangent PolynomialHeightBounds.polynomial_weighted_tangent_bound)

end Siegel2.N
