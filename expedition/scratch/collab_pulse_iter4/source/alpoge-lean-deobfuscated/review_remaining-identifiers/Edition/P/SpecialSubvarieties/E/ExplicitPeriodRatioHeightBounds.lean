/- Reading edition
Combines logarithmic discriminant estimates and period realization height bounds to bound
the height of coordinate ratios by an explicit coefficient depending on the size
parameter.
-/

import P.SpecialSubvarieties.A.AbstractConstantGapBoundAssembly
import P.MixedShimura.T.ThetaHeightAndDependencePrinciples
import P.SpecialSubvarieties.E.ExplicitTowerConstantBounds

set_option autoImplicit false

noncomputable section
namespace PeriodRatioHeights
open NumberField Module

def lowDigitSum (G : ℕ → ℕ) : Bound3.One.NumberFieldBound2 := fun n F _ _ =>
  ((G n * (3 * (G n).factorial) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| + finrank ℚ F * finrank ℚ F)

theorem log_abs_discr_nonneg2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

section
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2

theorem upper_bound (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * parameterBound4 B F ≤
    ((B * (3 * B.factorial) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| + finrank ℚ F * finrank ℚ F) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have f1 : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have h0 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) B
  rw [div_le_iff₀ (by linarith), Real.exp_add, Real.exp_log d0] at h0
  have h1 := mul_le_mul_of_nonneg_right (h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) d0.le) (by linarith))) d0.le
  have h2 := mul_le_mul_of_nonneg_right f1 (log_abs_discr_nonneg2 F)
  have h3 : finrank ℚ F * logRootDiscriminant F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [parameterBound4, mul_left_comm, Nat.cast_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast
  linarith [log_abs_discr_nonneg2 F]

theorem height_input_of_explicit_inequalities {G : ℕ → ℕ} (h : ExplicitInequalities2.EliminationBound G) : Bound3.One.FieldwiseTangentHeightBound G (lowDigitSum G) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v hChartBounds hKAddTwo hLower hFirstTerm => (h n σ ν B β ρ h1 h2 F x v ⟨hChartBounds, hKAddTwo, hLower, hFirstTerm⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (upper_bound _ F))

end

open Siegel2 Siegel2.N MixedShimura2 MixedShimura2.Special2

def importedConstantSizeC (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  basicSubs G g * (HeightConstants.logHeightComparisonConstant (PeriodLatticeRealization.combinedCoordinateBound g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (basicSubs G g), G n * (3 * (G n).factorial)

open PeriodLatticeRealization in
theorem scalar_estimate {G : ℕ → ℕ} (h : Bound3.One.FieldwiseTangentHeightBound G (lowDigitSum G)) {g M : ℕ} (M0 : M ≠ 0) (hM : heightLevel G g ∣ M)
    (k : ComplexSubfield) [NumberField k] (z : AlgebraicThetaPoint g M k) :
    Height.logHeight z.y / finrank ℚ k ≤ importedConstantSizeC G g M * (logRootDiscriminant2 k + finrank ℚ k) := by
  have hFactorNeZero : reductionConstant g ≠ 0 := by unfold reductionConstant; positivity
  have hFourDvdFactor : 4 ∣ reductionConstant g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have relativeMass := log_abs_discr_nonneg2 k
  have d1 : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 finrank_pos
  have := logHeight_le_bound h relation_gradient_kernel theta_height_at_division_points simultaneous_torsion_nonvanishing
    (projective_chart_bounds_hold relation_gradient_kernel theta_height_at_division_points simultaneous_torsion_nonvanishing) (even_iff_two_dvd.2 (dvd_trans (by norm_num) hFourDvdFactor))
    ((theta_reduction_domain_explicit g).theta_nonvanishing_of_reduction theta_first_jet_translation_law exists_change_of_forward_steps hFactorNeZero) M0 hM
    ((theta_reduction_domain_explicit g).height_comparison_of_reduction_domain theta_first_jet_translation_law exists_change_of_forward_steps exists_nonzero_theta_level_two jet_norm_le_of_reduced bounded_theta_coordinate_expansion (by positivity) M0 hFourDvdFactor
      ((dvd_mul_right _ _).trans hM)) k (fun m => by unfold lowDigitSum; positivity) z
  rw [div_le_iff₀ (by linarith), mul_assoc, add_mul, logRootDiscriminant2, div_mul_cancel₀ _ (by linarith), importedConstantSizeC, Nat.cast_add, add_mul,
    Nat.cast_sum, Finset.sum_mul]
  refine this.trans (add_le_add ?_ le_rfl)
  rw [← basicSubs]
  push_cast
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

def RatioHeightBound (g M C : ℕ) : Prop := ∀ τ ∈ siegelProof g, ∀ (k : ComplexSubfield) [NumberField k] (y : LayeredIndex g M × LayeredIndex g M → k),
  Special2.seq2 M ∈ k → (∀ c, (y c : ℂ) = thetaConstantAtLevel M τ c.1 / thetaConstantAtLevel M τ c.2) → ht y ≤ C * (logRootDiscriminant2 k + finrank ℚ k)

open Siegel2.Relations2 ArithmeticCore.AbelianHeights2 Complex in
theorem ratio_bound_of_realization_bound (h0 : GlobalSections2) {g M C : ℕ} (hM : 0 < M) (h : ∀ (k : ComplexSubfield) [NumberField k] (z : PeriodLatticeRealization.AlgebraicThetaPoint g M k),
    Height.logHeight z.y / finrank ℚ k ≤ C * (logRootDiscriminant2 k + finrank ℚ k)) : RatioHeightBound g M (Fintype.card (LayeredIndex g M) ^ 2 * C) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  intro τ hτ k _ Y hζ hY
  have relativeMass : 0 ≤ logRootDiscriminant2 k := div_nonneg (log_abs_discr_nonneg2 k) (Nat.cast_nonneg _)
  rw [Nat.cast_mul, Nat.cast_pow]
  by_cases n0 : thetaConstantAtLevel M τ = 0
  · have : Y = 0 := _root_.funext fun c => Subtype.ext (by simp [hY, n0])
    rw [this, ht]
    simp only [Pi.zero_apply, Height.logHeight₁_zero, Finset.sum_const_zero, zero_div]
    positivity
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 n0
  have hc₀ : thetaConstantAtLevel M τ c₀ ≠ 0 := hc₀
  let y : LayeredIndex g M → k := fun c => Y (c, c₀)
  choose n hn using fun i => theta_eq_root_mul_null (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← ex_int_mul2]
    refine Eq.trans ?_ (ex_intCast 1)
    congr 1
    push_cast; field_simp
  have hb := h k ⟨τ, algebraMap k ℂ, fun c => y (selectCoordinateBlock.symm c) / ζ ^ n (selectCoordinateBlock.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, Transcendence.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, thetaConstantAtLevel M τ c₀, hc₀, _root_.funext fun c => by
      obtain ⟨i, rfl⟩ := selectCoordinateBlock.surjective c
      have h1 : algebraMap k ℂ (y i) = thetaConstantAtLevel M τ i / thetaConstantAtLevel M τ c₀ := hY (i, c₀)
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
  have e : projectiveHeight (thetaConstantAtLevel M τ) = Height.logHeight y / Module.finrank ℚ k := ((h0.1 _ _).1 _ ⟨k, inferInstance, y, _, hc₀,
    fun c => by simpa [hc₀] using (hY (c₀, c₀)).symm.trans (congrArg Subtype.val (congrFun c c₀)),
    fun i => by rw [show (y i : ℂ) = _ from hY (i, c₀), mul_div_cancel₀ _ hc₀],
    (div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne').symm⟩).1
  rw [mul_assoc]
  refine ((h0.1 _ _).2.2.2 k Y n0 hY).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [e, ← he]
  exact hb

theorem RatioHeightBound.mono {g M C C' : ℕ} (h : RatioHeightBound g M C) (l : C ≤ C') : RatioHeightBound g M C' := fun τ hτ k _ y h1 h2 =>
  (h τ hτ k y h1 h2).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l)
    (add_nonneg (div_nonneg (log_abs_discr_nonneg2 k) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))

open GrowthBounds GrowthBounds.G in
theorem scaled_period_coefficient_le {c R g M : ℕ} {G : ℕ → ℕ} (h : AuxiliaryBounds c G) (hR : ScaleAtLeast65536 R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    Fintype.card (LayeredIndex g M) ^ 2 * importedConstantSizeC G g M ≤ E 7 R := by
  have h0 := basicSubs_le_E_three h hR hg hc
  have h1 : ∑ n ∈ Finset.range (basicSubs G g), G n * (3 * (G n).factorial) ≤ E 6 R := up (le_E_succ_of_Le (k := 4) hR (Le.sum2
    (Le.pairSub (by rw [Finset.card_range]; exact up h0)) fun n hn => by
      have := h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)
      repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound))
  have h2 : basicSubs G g * (HeightConstants.logHeightComparisonConstant (PeriodLatticeRealization.combinedCoordinateBound g M (4 * (g + 1).factorial)) + 1) ≤ E 6 R :=
    (Nat.le_add_right _ _).trans (context_capacity_le h hR hg hM hc).1
  have h3 := le_E_of_le 6 hg
  have h4 := le_E_of_le 6 hM
  refine le_E_succ_of_Le (k := 6) hR ?_
  rw [importedConstantSizeC, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound

open GrowthBounds GrowthBounds.G in
theorem explicit_ratio_height_bound (h0 : GlobalSections2) {R g M : ℕ} (hR : ScaleAtLeast65536 R) (hg : g ≤ R) (hM : 0 < M) (hR' : M ≤ R) (hd : heightLevel PolynomialHeightBounds.size g ∣ M) :
    RatioHeightBound g M (E 7 R) :=
  (ratio_bound_of_realization_bound h0 hM (scalar_estimate (height_input_of_explicit_inequalities PolynomialHeightBounds.explicit_weighted_tangent_bound) hM.ne' hd)).mono (scaled_period_coefficient_le towerBounded_heightBound_size hR hg hR' (error_bound_of_large hR))

end PeriodRatioHeights
