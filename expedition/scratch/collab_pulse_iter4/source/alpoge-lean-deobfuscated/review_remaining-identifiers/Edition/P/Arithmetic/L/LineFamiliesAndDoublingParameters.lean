/- Reading edition
Establishes interpolation estimates for joined rays, compares successive realized levels,
and proves the numerical bounds required for radius doubling and good prime line
parameters.
-/

import P.Arithmetic.L.LevelInductionApproximationFrameworkPart2
import P.PrimeCoordinates.L.LiftMonotonicityAndMatrixShifts
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem positive_index_cast_injective {p : ℕ} (K : Type*) [Ring K] [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ) + 1 : ℤ) : K) := fun v w h => by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

private theorem geodesic_dist_le_mul {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : X) : dist (geodesicPoint α x y) x ≤ α * dist y x := by
  have one : (1 - α).toNNReal + α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith [hα.2]) hα.1, sub_add_cancel, Real.toNNReal_one]
  calc dist (geodesicPoint α x y) x
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y)
            ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [smul_box_smul_same, one, one_smul, geodesicPoint]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y)
        (α.toNNReal • x) :=
        dist_box_le_add_dist _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, MetricCone.dist_smul_smul, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n j : ℕ} {t l η : ℝ}
  (T : TowerConstants2 W n l η) (hj : j < n)
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
include hj hE

private theorem line_norm_and_first_moment (hl : 0 ≤ lo η l) (σ : ℤ) :
    norm2 (joinedRays T j E₁ E₂ σ) = lineNorm η l j ∧ (joinedRays T j E₁ E₂ σ).firstMoment = 0 := by
  have hL := LevelStepLifting.uniform_linearCombo hE σ
  have h₂ := (uniform_pair_iff.1 hE).2.1
  have sq := WeightedStepFiberCompatibility.scaled_shift_norm_sq (T.G_equivariant (j + 1) hj) (T.G_equivariant j hj.le).eqv hE σ
  rw [(T.G_norm_sq_and_gaussian_moments (j + 1) hj E₁ (uniform_pair_iff.1 hE).1).1, (T.G_norm_sq_and_gaussian_moments j hj.le E₂ h₂).1] at sq
  have hsq : norm2 (T.G (j + 1) (linearCombo E₁ E₂ σ) ⊞₂ T.G j E₂) = √((2 * j + 1) * windowLogWidth η) := by
    rw [show (2 * j + 1) * windowLogWidth η = ((j + 1 : ℕ) : ℝ) * windowLogWidth η + j * windowLogWidth η by push_cast; ring, ← sq,
      Real.sqrt_sq (normOf_nonneg _)]
  have hSlotEq : joinedRays T j E₁ E₂ σ = lowerScaleNN η l • (T.G (j + 1) (linearCombo E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [joinedRays, LevelStepLifting.shiftedStep, LevelStepLifting.levelStep_one]
  refine ⟨by rw [hSlotEq, normOf_smul, lowerScaleNN, Real.coe_toNNReal _ hl, hsq, lineNorm], ?_⟩
  rw [hSlotEq, Filtration2.firstMoment_smul, Filtration2.firstMoment_box, first_moment_eq_zero_of_fixed_polar ((T.G_equivariant (j + 1) hj).inFixedPolar _ hL),
    first_moment_eq_zero_of_fixed_polar ((T.G_equivariant j hj.le).inFixedPolar _ h₂), add_zero, mul_zero]

private theorem line_norm_estimate_of_width_params (width_params_exist : HarmonicBalance p n t η l) :
    lineEstimates W t η l (lineNorm η l j) (joinedRays T j E₁ E₂) := by
  have hw := LevelStepLifting.windowScaleBounds_of_lt_quarter width_params_exist.par.eta_pos width_params_exist.par.eta_lt_quarter (by linarith [width_params_exist.par.two_le_l])
  have hLoPos : 0 < lo η l := by linarith [hw.lamLower, width_params_exist.par.two_le_l]
  have t1 : 1 ≤ t := by linarith [width_params_exist.hundred_le_lam]
  have hThreeLeL : (3 : ℝ) ≤ l := by
    have : t ≤ t ^ 20 := le_self_pow₀ t1 (by norm_num)
    linarith [width_params_exist.pow, width_params_exist.hundred_le_lam]
  have hThreeLeCeil : 3 ≤ ⌈l⌉₊ := by
    have : (3 : ℝ) ≤ ⌈l⌉₊ := hThreeLeL.trans (Nat.le_ceil l)
    exact_mod_cast this
  have hCeilLeP : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [width_params_exist.par.lp, width_params_exist.par.two_le_l])
  have hCeilPos : (0 : ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨hLineNorm, hFirstMoment6⟩ := line_norm_and_first_moment T hj hE hLoPos.le σ
  refine ⟨hLineNorm, hFirstMoment6, fun g hg => ?_⟩
  have hα : 2 * Real.exp (windowLogWidth η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one hCeilPos]
    have : (3 : ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast hThreeLeCeil
    linarith [hw.scaled_bound_le, hw.small]
  obtain ⟨norm, controlled_approx_of_same_point⟩ := T.row_interpolation_of_alpha_lower j hj ⌈l⌉₊ (fun v => ((v : ℕ) : ℤ) + 1) σ 1 E₁ E₂ hThreeLeCeil
    (positive_index_cast_injective (ZMod p) hCeilLeP) hα le_rfl hE
  have h₁ : ∀ v : Fin ⌈l⌉₊, (⌈l⌉₊ * norm2 (joinedRays T j E₁ E₂ (((v : ℕ) : ℤ) + 1))) ^ 2 - norm2 g ^ 2 ≤
      2 * ⌈l⌉₊ * lo η l * (upperWindow η l - lo η l) := by
    subst hg
    exact norm
  have h₂ : dist (((⌈l⌉₊ : ℝ≥0) * lowerScaleNN η l)⁻¹ • g)
      (T.interpolated j (1 - 1 / ⌈l⌉₊) (linearCombo E₁ E₂ σ) ⊞₂ T.interpolated j (1 / ⌈l⌉₊) E₂) ≤ η * √(2 * windowLogWidth η) / ⌈l⌉₊ := by
    subst hg
    exact controlled_approx_of_same_point
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(line_norm_and_first_moment T hj hE hLoPos.le _).1] at this
    rw [scaleGapProduct]
    linarith
  have hL := LevelStepLifting.uniform_linearCombo hE σ
  have hEProp := (uniform_pair_iff.1 hE).2.1
  have hInvCeilMem : (1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hCeilPos).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have hOneSubInvCeilMem : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hInvCeilMem.2], by linarith [hInvCeilMem.1]⟩
  have d₁ : dist (T.interpolated j (1 - 1 / ⌈l⌉₊) (linearCombo E₁ E₂ σ)) (T.interpolated j 1 (linearCombo E₁ E₂ σ)) =
      1 / ⌈l⌉₊ * √(windowLogWidth η) := by
    rw [LevelStepLifting.levelStep_one, LevelStepLifting.dist_levelStep_next T hj hOneSubInvCeilMem hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(windowLogWidth η) := by
    have := LevelStepLifting.dist_levelStep_next T hj (α := 0) ⟨le_rfl, zero_le_one⟩ hEProp
    rwa [show T.interpolated j 0 E₂ = T.G j E₂ by simp [TowerConstants2.interpolated, geodesicPoint], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.interpolated j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(windowLogWidth η) :=
    (geodesic_dist_le_mul hInvCeilMem _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * lowerScaleNN η l with hc
  have hCEq : (c : ℝ) = ⌈l⌉₊ * lo η l := by
    rw [hc, NNReal.coe_mul, lowerScaleNN, Real.coe_toNNReal _ hLoPos.le]; rfl
  have c0 : c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [hCEq, NNReal.coe_zero] at this
    exact (mul_pos hCeilPos hLoPos).ne' this
  have hq : (⌈l⌉₊ : ℝ≥0) • joinedRays T j E₁ E₂ σ = c • (T.interpolated j 1 (linearCombo E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [joinedRays, LevelStepLifting.shiftedStep, smul_smul]
  have hDistLe : dist (c⁻¹ • g) (T.interpolated j 1 (linearCombo E₁ E₂ σ) ⊞₂ T.G j E₂) ≤
      η * √(2 * windowLogWidth η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(windowLogWidth η) + 1 / ⌈l⌉₊ * √(windowLogWidth η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((dist_box_le_add_dist _ _ _ _).trans (add_le_add d₁.le d₂)))
  have hSqrtLeInv : √(windowLogWidth η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t)), ← width_params_exist.width]
    exact Real.sqrt_le_sqrt hw.windowLogWidth_le
  have hSqrtNonneg : 0 ≤ √(windowLogWidth η) := Real.sqrt_nonneg _
  have r2 : √(2 * windowLogWidth η) = √2 * √(windowLogWidth η) := Real.sqrt_mul (by norm_num) _
  have s2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs : η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • joinedRays T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (T.interpolated j 1 (linearCombo E₁ E₂ σ) ⊞₂ T.G j E₂)) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c * dist (c⁻¹ • g) (T.interpolated j 1 (linearCombo E₁ E₂ σ) ⊞₂ T.G j E₂) := MetricCone.dist_smul_smul _ _ _
    _ ≤ ⌈l⌉₊ * lo η l * (η * √(2 * windowLogWidth η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(windowLogWidth η) + 1 / ⌈l⌉₊ * √(windowLogWidth η))) := by
        rw [← hCEq]
        exact mul_le_mul_of_nonneg_left hDistLe c.coe_nonneg
    _ = lo η l * ((η * √2 + 2) * √(windowLogWidth η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l * (3 * t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) hSqrtNonneg)
          (by linarith [width_params_exist.par.two_le_l])
        nlinarith
    _ = 3 * l / t := by ring
end Tower

theorem level_induction_of_width_params : lineFamilyEstimates := by
  intro p _ _ target3 n j t η l S E₁ E₂ width_params_exist hj hE
  have weightedColumnBlocks := line_norm_estimate_of_width_params S.T hj hE width_params_exist
  refine ⟨weightedColumnBlocks, fun σ => ?_⟩
  obtain ⟨hLineNorm, hFirstMoment6, hBlockDist⟩ := weightedColumnBlocks σ
  refine ⟨by rw [(S.pushforward_firstMoment_and_norm _).2, hLineNorm], by rw [(S.pushforward_firstMoment_and_norm _).1, hFirstMoment6], fun g hg => ?_⟩
  have hCeilLeP : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [width_params_exist.par.lp, width_params_exist.par.two_le_l])
  obtain ⟨hundred_le_lam, controlled_approx_of_same_point⟩ := hBlockDist _ rfl
  rw [hg, ← S.pushforward_integer_family_operation (positive_index_cast_injective _ hCeilLeP), (S.pushforward_firstMoment_and_norm _).2, ← S.pushforward_smul, S.dist_pushforward]
  exact ⟨hundred_le_lam, controlled_approx_of_same_point⟩

end ArithmeticCore.E.Lifting6

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone AuxiliaryTheory.PrimeCoordinates.RowInterpolation

namespace successiveLevelComparison
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ}

theorem step_le_and_equivariant (h : WindowParams p η l) (L : OrderedLevels D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ EquivariantPolarFamily (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E =>
          L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := GrowthActionCompatibility.Lift.box (O := O) h hG hG' (O.lift_up_zero h hG)
  exact ⟨(O.lift_up_zero h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.symmetric2,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end successiveLevelComparison

theorem adjacent_level_order : successiveLevelComparison := by
  intro p _ _ target3 n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, symmetric2, flat⟩ := successiveLevelComparison.step_le_and_equivariant h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (up_up j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨le_up_of_le hj' le, ?_, ?_⟩
  · exact symmetric_up2 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' symmetric2
  · exact le_up_of_le (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end ArithmeticCore.E.Lifting6

end

end

noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

private theorem large_scale_mul_pow_thirty {u L : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 1 ≤ 2 * L * u ^ 40) :
    10 ^ 9 ≤ L * u ^ 30 := by
  by_contra h
  push Not at h
  have small : u ^ 10 ≤ (1 / 1000) ^ 10 := pow_le_pow_left₀ hu0.le hu 10
  have split : L * u ^ 40 = L * u ^ 30 * u ^ 10 := by ring
  have pos : 0 < u ^ 10 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h.le pos.le]

private theorem small_power_sum_le_self {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) :
    u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 ≤ u := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have h3 : u ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hu0.le hu 3
  have h6 : u ^ 6 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have hPowTenLeCube : u ^ 10 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have sum : u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10 ≤ 1 := by linarith
  have split : u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 = u * (u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10) := by ring
  rw [split]
  nlinarith [mul_le_mul_of_nonneg_left sum hu0.le]

private theorem scaled_gap_term_le {u M D X ν : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hM : 0 ≤ M)
    (hD0 : 0 ≤ D)
    (hD : D ≤ (1 + u ^ 4) * M) (hNuSubOnePos : 0 < ν - 1) (ratio : X - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1)) :
    X * (D / (ν - 1)) ≤ (1 + u) * M := by
  have h1 : X / (ν - 1) ≤ 1 + 4 * u ^ 7 := by rw [div_le_iff₀ hNuSubOnePos]; linarith
  have h4 := mul_le_mul_of_nonneg_left (small_power_sum_le_self hu0 hu) hM
  calc X * (D / (ν - 1)) = D * (X / (ν - 1)) := by ring
    _ ≤ D * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_left h1 hD0
    _ ≤ (1 + u ^ 4) * M * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = M + M * (u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11) := by ring
    _ ≤ (1 + u) * M := by linarith

private theorem scaled_linear_error_le {u L M X e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u)
    (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10) (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (4 * e) ≤
        u / 2 * M := by
  have hPowSixLe : u ^ 6 ≤ (1 / 1000) ^ 6 := pow_le_pow_left₀ hu0.le hu 6
  have h2 := mul_le_mul_of_nonneg_left hPowSixLe (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 2)
  calc X * (4 * e) ≤ 3 * L * u * (4 * (3 * L * u ^ 10)) :=
        mul_le_mul hX (by linarith) (by positivity) (by positivity)
    _ = 36 * (L ^ 2 * u ^ 5 * u ^ 6) := by ring
    _ ≤ u / 2 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 2 * M := h3

private theorem scaled_quadratic_error_le {u L M X ν K e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hNuPos2 : 0 < ν)
    (hX : X ≤ 2 * ν) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (K * e ^ 2 / ν) ≤ u / 4 * M := by
  have h1 : X / ν ≤ 2 := by rw [div_le_iff₀ hNuPos2]; linarith
  have h2 : e ^ 2 ≤ (3 * L * u ^ 10) ^ 2 := pow_le_pow_left₀ he0 he 2
  have h3 : K * e ^ 2 ≤ 18 * L ^ 2 * u ^ 6 :=
    calc K * e ^ 2 ≤ K * (3 * L * u ^ 10) ^ 2 := mul_le_mul_of_nonneg_left h2 hK0
      _ = 9 * L ^ 2 * u ^ 6 * (K * u ^ 14) := by ring
      _ ≤ 9 * L ^ 2 * u ^ 6 * 2 := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 18 * L ^ 2 * u ^ 6 := by ring
  have h5 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4)
  have h6 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  calc X * (K * e ^ 2 / ν) = X / ν * (K * e ^ 2) := by ring
    _ ≤ 2 * (18 * L ^ 2 * u ^ 6) := mul_le_mul h1 h3 (by positivity) (by norm_num)
    _ = 36 * (L ^ 2 * u ^ 5 * u) := by ring
    _ ≤ u / 4 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M := h5

private theorem scaled_node_error_le {u L M X K : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (hundred_le_lam : 864 ≤ L * u ^ 18)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (9 * (K + 2)) ≤ u / 4 * M := by
  have pos : 0 < u ^ 14 := by positivity
  refine le_of_mul_le_mul_right ?_ pos
  have hPowFourteenLeOne : u ^ 14 ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4 * u ^ 14)
  have h4 : 864 * (L * u) ≤ L * u ^ 18 * (L * u) := mul_le_mul_of_nonneg_right hundred_le_lam (by positivity)
  calc X * (9 * (K + 2)) * u ^ 14 = 9 * X * (K * u ^ 14 + 2 * u ^ 14) := by ring
    _ ≤ 9 * (3 * L * u) * 4 := mul_le_mul (by linarith) (by linarith) (by positivity)
        (by positivity)
    _ ≤ u / 4 * u ^ 14 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M * u ^ 14 := by linarith

private theorem combined_scaled_defect_bound {u L w ν e K D : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 1 ≤ 2 * L * u ^ 40)
    (hw : u ^ 4 / 2 ≤ w) (hD0 : 0 ≤ D) (hD : D ≤ (1 + u ^ 4) * (L ^ 2 * w))
    (hLineNormLower : L * u ^ 2 / 2 ≤ ν)
    (hLineNormUpper : ν ≤ 2 * L * u) (he0 : 0 ≤ e) (he : e ≤ 2 * L * u ^ 10 + 6) (hK0 : 0 ≤ K)
    (hK : K * u ^ 14 ≤ 2) :
    10 ≤ ν ∧ e ≤ ν / 5 ∧
      (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) ≤
          (1 + 3 * u) * (L ^ 2 * w) := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have hundred_le_lam := large_scale_mul_pow_thirty hu0 hu hL
  have hLNonneg7 : 0 ≤ L := by
    by_contra h
    have : L * u ^ 30 < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by positivity)
    linarith
  have lower (k : ℕ) (hk : k ≤ 30) : 10 ^ 9 ≤ L * u ^ k :=
    hundred_le_lam.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le u1 hk) hLNonneg7)
  have shift (k m : ℕ) : L * u ^ (k + m) ≤ L * u ^ k * (1 / 1000) ^ m := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu m) (by positivity)
  have p1 := lower 1 (by norm_num)
  have p2 := lower 2 (by norm_num)
  have hLowerNine := lower 9 (by norm_num)
  have hLowerTen := lower 10 (by norm_num)
  have hLowerEighteen := lower 18 (by norm_num)
  have s2 := shift 2 8
  have hShiftNineOne := shift 9 1
  have s1 := shift 1 9
  norm_num at s2 hShiftNineOne s1
  have hELe : e ≤ 3 * L * u ^ 10 := by linarith
  have e1 : e + 14 ≤ ν := by linarith
  have hν : 10 ≤ ν := by linarith
  refine ⟨hν, by linarith, ?_⟩
  have M0 : L ^ 2 * u ^ 4 / 2 ≤ L ^ 2 * w := by
    have := mul_le_mul_of_nonneg_left hw (sq_nonneg L)
    linarith
  have hLSqWNonneg : 0 ≤ L ^ 2 * w := le_trans (by positivity) M0
  have hULSqWNonneg : 0 ≤ u * (L ^ 2 * w) := mul_nonneg hu0.le hLSqWNonneg
  have hSumLe : ν + e + 14 ≤ 3 * L * u := by linarith
  have ratio : ν + e + 14 - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hLineNormLower (by positivity : (0 : ℝ) ≤ 4 * u ^ 7)
    have hPowSevenLeOne : u ^ 7 ≤ 1 := pow_le_one₀ hu0.le u1
    have h2 : 4 * u ^ 7 * (L * u ^ 2 / 2) = 2 * (L * u ^ 9) := by ring
    linarith
  have termA := scaled_gap_term_le hu0 hu hLSqWNonneg hD0 hD (by linarith) ratio
  have termB := scaled_linear_error_le hu0 hu hLNonneg7 hSumLe he0 hELe M0
  have termC := scaled_quadratic_error_le (ν := ν) (X := ν + e + 14) hu0 hu (by linarith)
      (by linarith) hK0 hK he0 hELe M0
  have termD := scaled_node_error_le (X := ν + e + 14) hu0 hu hLNonneg7 hSumLe hK0 hK (by linarith) M0
  have split : (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) =
      (ν + e + 14) * (D / (ν - 1)) + (ν + e + 14) * (4 * e) + (ν + e + 14) * (K * e ^ 2 / ν) +
        (ν + e + 14) * (9 * (K + 2)) := by ring
  rw [split]
  linarith

private theorem variance_bounds_of_small_width {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) : 3 * η / 4 ≤
    windowLogWidth η * (1 + η / 2) ∧ windowLogWidth η ≤ η := by
  have a0 : 0 < 1 + η / 2 := by linarith
  have hDenomPos5 : 0 < 1 - η / 4 := by linarith
  have q0 : 0 < (1 + η / 2) / (1 - η / 4) := div_pos a0 hDenomPos5
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos q0
    rw [inv_div] at h
    have split : 1 - (1 - η / 4) / (1 + η / 2) = 3 * η / 4 / (1 + η / 2) := by field_simp; ring
    rw [split, div_le_iff₀ a0] at h
    exact h
  · have h := Real.log_le_sub_one_of_pos q0
    have h2 : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ hDenomPos5]; nlinarith
    unfold windowLogWidth
    linarith

private theorem le_one_add_mul_sq_mul_dyadic_scale {η l : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) (hl : 0 ≤ l) :
    scaleGapProduct η l ≤ (1 + η) * (lo η l ^ 2 * windowLogWidth η) := by
  have hDenomPos5 : 0 < 1 - η / 4 := by linarith
  have hw := (variance_bounds_of_small_width h0 h1).1
  refine le_of_mul_le_mul_right ?_ hDenomPos5
  have hLNonneg7 : 0 ≤ lo η l := by unfold lo; positivity
  have h2 := mul_le_mul_of_nonneg_left hw (sq_nonneg (lo η l))
  have h3 : 0 ≤ lo η l ^ 2 * windowLogWidth η * (η / 4 - η ^ 2 / 4) := by
    have hNonneg79 : 0 ≤ windowLogWidth η := by nlinarith
    have : 0 ≤ η / 4 - η ^ 2 / 4 := by nlinarith
    positivity
  calc scaleGapProduct η l * (1 - η / 4) = lo η l ^ 2 * (3 * η / 4) := by unfold scaleGapProduct lo upperWindow; ring
    _ ≤ lo η l ^ 2 * (windowLogWidth η * (1 + η / 2)) := h2
    _ ≤ (1 + η) * (lo η l ^ 2 * windowLogWidth η) * (1 - η / 4) := by nlinarith

theorem line_norm_bounds : LineNormBounds := by
  intro p n j t η l ε width_params_exist hj ε0 hBoundCond
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) width_params_exist.hundred_le_lam
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  have s2 : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt t0.le
  have hThousandLeS : 1000 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) t0.le]; linarith [width_params_exist.hundred_le_lam]
  have s0 : 0 < s := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have us : u * s = 1 := by rw [hu]; exact inv_mul_cancel₀ s0.ne'
  have hULe : u ≤ 1 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left hThousandLeS u0.le]
  have hη : η = u ^ 4 := by rw [width_params_exist.width, ← s2, hu]; ring
  have eta_pos := width_params_exist.par.eta_pos
  have hParAux := width_params_exist.par.eta_lt_quarter
  have hl : 0 ≤ l := by linarith [width_params_exist.par.two_le_l]
  have hLNonneg7 : 0 ≤ lo η l := by unfold lo; nlinarith
  have L2 : l / 2 ≤ lo η l := by unfold lo; nlinarith
  have hTUPowEq : t ^ 20 * u ^ 40 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
  have hL : 1 ≤ 2 * lo η l * u ^ 40 := by
    have := mul_le_mul_of_nonneg_right width_params_exist.pow (by positivity : (0 : ℝ) ≤ u ^ 40)
    nlinarith [mul_le_mul_of_nonneg_right L2 (by positivity : (0 : ℝ) ≤ u ^ 40)]
  obtain ⟨hw1, hDyadicBound⟩ := variance_bounds_of_small_width eta_pos hParAux
  have hw : u ^ 4 / 2 ≤ windowLogWidth η := by rw [← hη]; nlinarith
  have hD := le_one_add_mul_sq_mul_dyadic_scale eta_pos hParAux hl
  have hOnePlusEta : 1 + η = 1 + u ^ 4 := by rw [hη]
  rw [hOnePlusEta] at hD
  have hD0 : 0 ≤ scaleGapProduct η l := by
    have e : scaleGapProduct η l = lo η l * (l * (3 * η / 4)) := by unfold scaleGapProduct lo upperWindow; ring
    rw [e]
    positivity
  have hNonneg79 : 0 ≤ windowLogWidth η := le_trans (by positivity) hw
  have hJSuccLeT : (j : ℝ) + 1 ≤ t := by
    have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    push_cast at this
    linarith [width_params_exist.order]
  have hSqrtLower : u ^ 2 / 2 ≤ √((2 * j + 1) * windowLogWidth η) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : windowLogWidth η ≤ (2 * j + 1) * windowLogWidth η := le_mul_of_one_le_left hNonneg79 (by linarith)
    nlinarith
  have hSqrtUpper : √((2 * j + 1) * windowLogWidth η) ≤ 2 * u := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : (2 * j + 1) * windowLogWidth η ≤ (2 * t) * η :=
      mul_le_mul (by linarith) hDyadicBound (by linarith) (by positivity)
    have h3 : 2 * t * η = 2 * u ^ 2 := by
      have e : s ^ 2 * u ^ 4 = u ^ 2 * (u * s) ^ 2 := by ring
      rw [hη, ← s2, mul_assoc, e, us]
      ring
    nlinarith
  have hLineNormLower : lo η l * u ^ 2 / 2 ≤ lineNorm η l j := by
    unfold lineNorm; nlinarith [mul_le_mul_of_nonneg_left hSqrtLower hLNonneg7]
  have hLineNormUpper : lineNorm η l j ≤ 2 * lo η l * u := by
    unfold lineNorm; nlinarith [mul_le_mul_of_nonneg_left hSqrtUpper hLNonneg7]
  have hε : ε ≤ 2 * u ^ 10 := by rw [← s2] at hBoundCond; rw [hu]; convert hBoundCond using 1; ring
  have he : lo η l * ε + 6 ≤ 2 * lo η l * u ^ 10 + 6 := by
    nlinarith [mul_le_mul_of_nonneg_left hε hLNonneg7]
  have hK : (ceilSeventhPower t : ℝ) * u ^ 14 ≤ 2 := by
    have h1 : (ceilSeventhPower t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : t ^ 7 * u ^ 14 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
    have h3 : u ^ 14 ≤ 1 := pow_le_one₀ u0.le (hULe.trans (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ u ^ 14)]
  have key := combined_scaled_defect_bound u0 hULe hL hw hD0 hD hLineNormLower hLineNormUpper (by positivity) he (by positivity) hK
  refine ⟨key.1, key.2.1, ?_⟩
  have h3 : 3 / √t = 3 * u := by rw [← hs, hu]; ring
  have hLineNormSubPos : 0 < lineNorm η l j - 1 := by linarith [key.1]
  have hBoundNonneg : 0 ≤ scaleGapProduct η l / (lineNorm η l j - 1) + 4 * (lo η l * ε + 6) +
      (ceilSeventhPower t : ℝ) * (lo η l * ε + 6) ^ 2 / lineNorm η l j + 9 * ((ceilSeventhPower t : ℝ) + 2) := by
    have h1 := div_nonneg hD0 hLineNormSubPos.le
    have h2 : 0 ≤ (ceilSeventhPower t : ℝ) * (lo η l * ε + 6) ^ 2 / lineNorm η l j :=
      div_nonneg (by positivity) (by linarith [key.1])
    have h4 : 0 ≤ lo η l * ε := by positivity
    have h5 : 0 ≤ (ceilSeventhPower t : ℝ) := by positivity
    linarith
  unfold normDefectBound
  rw [h3, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hBoundNonneg) key.2.2

end ArithmeticCore.E.Lifting6

end

noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem parameters_at_each_prime : goodPrimeLineParameters := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ ArithmeticCore.Scale3.tOfScale s := (ArithmeticCore.Scale3.le_T_of_le_million le_rfl).trans ok.1
  have hLeLam : ArithmeticCore.Scale3.tOfScale s ≤ s.lam := by
    simpa using ok.pow_le_lam (a := 1) (by have := w.exponent; omega)
  have hLamLeJ : s.lam ≤ s.J := by simpa using ok.lam_pow_le_J (a := 1) (by have := K.be_lower_bound; omega)
  have hTwoLeJ : 2 ≤ s.J := by linarith
  have hTwoJLePow : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < ArithmeticCore.Scale3.tOfScale s := by linarith
  refine ⟨⟨?_, by rw [ArithmeticCore.Scale3.etaOfScale]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (ArithmeticCore.Scale3.le_T (n : ℝ)).trans ok.1, ok.pow_le_lam w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [ArithmeticCore.Scale3.etaOfScale, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end ArithmeticCore.E.Lifting6

end
