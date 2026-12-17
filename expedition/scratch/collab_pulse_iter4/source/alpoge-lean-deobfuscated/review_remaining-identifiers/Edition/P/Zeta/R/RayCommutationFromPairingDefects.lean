/- Reading edition
Combines quadratic estimates for reversed Busemann increments and pairing defects to bound
the distance between two orders of ray application by a fourth-root error.
-/

module

public import P.Zeta.R.RayCompositionDefectBound

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates
open scoped NNReal

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]

namespace RayCommutationEstimates

theorem le_mul_sqrt_of_quadratic_bound {x ρ s : ℝ} (hρ : 1 ≤ ρ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → r * x ≤ r ^ 2 * ρ ^ 2 / 2 + s) :
    x ≤ 3 / 2 * ρ * √s := by
  have hRhoNonneg7 : 0 < ρ := by linarith
  rcases hs0.lt_or_eq with hs | hs
  · obtain ⟨t, ht⟩ : ∃ t, t = √s := ⟨_, rfl⟩
    rw [← ht]
    have hTPos : 0 < t := ht ▸ Real.sqrt_pos.mpr hs
    have hTLeOne : t ≤ 1 := ht ▸ Real.sqrt_le_one.mpr hs1
    have hTSqEqS : t ^ 2 = s := ht ▸ Real.sq_sqrt hs0
    have hr0 : 0 < t / ρ := div_pos hTPos hRhoNonneg7
    have hr1 : t / ρ ≤ 1 := (div_le_one hRhoNonneg7).mpr (by linarith)
    have key := h (t / ρ) hr0 hr1
    have e1 : (t / ρ) ^ 2 * ρ ^ 2 = t ^ 2 := by field_simp
    have e2 : t / ρ * x = t * (x / ρ) := by ring
    have hTMulDivLe : t * (x / ρ) ≤ t * (3 / 2 * t) := by
      rw [← e2]
      nlinarith [key, e1, hTSqEqS]
    have h3 : x / ρ ≤ 3 / 2 * t := le_of_mul_le_mul_left hTMulDivLe hTPos
    rw [div_le_iff₀ hRhoNonneg7] at h3
    linarith
  · subst hs
    rw [Real.sqrt_zero, mul_zero]
    by_contra hc
    push_neg at hc
    have hRhoSqPos : 0 < ρ ^ 2 := by positivity
    have hr0 : 0 < min 1 (x / ρ ^ 2) := lt_min one_pos (div_pos hc hRhoSqPos)
    have hr1 : min 1 (x / ρ ^ 2) ≤ 1 := min_le_left _ _
    have hrx : min 1 (x / ρ ^ 2) ≤ x / ρ ^ 2 := min_le_right _ _
    have key := h _ hr0 hr1
    have hMinRatioMulLe : min 1 (x / ρ ^ 2) * ρ ^ 2 ≤ x := by rwa [le_div_iff₀ hRhoSqPos] at hrx
    nlinarith [mul_le_mul_of_nonneg_left hMinRatioMulLe hr0.le, mul_pos hr0 hc]

end RayCommutationEstimates

namespace BusemannSystem

variable (S : BusemannSystem 𝔏 X)

theorem scaled_increment_le_of_defect {n : X} (hn : n ∈ S.baseSubmodule) {u z : Filtration2 𝔏} (hu : HasZeroFirstMoment u) (hz : HasZeroFirstMoment z)
    {r : ℝ≥0} (hr : r ≤ 1) :
    (r : ℝ) * S.busemannDifference n z (S.R n u) ≤
      (r : ℝ) ^ 2 * norm2 z ^ 2 / 2 + r * pairing2 u z + S.sectionMassDefect n u z := by
  have hNMemZ : n ∈ S.Z := S.hIndexSubset hn
  have hRUMemZ : S.R n u ∈ S.Z := S.hRMemZ n hn u hu
  have hSmulZWeightBound : HasZeroFirstMoment (r • z) := isCentered_smul hz r
  have hRSmulZMemZ : S.R n (r • z) ∈ S.Z := S.hRMemZ n hn _ hSmulZWeightBound
  have h0 : HasZeroFirstMoment (0 : Filtration2 𝔏) := Filtration2.first_moment_eq_zero2
  have hcmp := S.cmp n hn (S.R n u) hRUMemZ (r • z) hSmulZWeightBound
  rw [S.hDistREqNorm n hn u hu, normOf_smul, S.busemann_smul_shift _ hRUMemZ r z hz, S.busemann_smul_shift _ hNMemZ r z hz] at hcmp
  have hlip := S.mixed_difference_bound (S.R n u) hRUMemZ (S.R n (r • z)) hRSmulZMemZ u 0 hu h0
  rw [S.b_zero _ hRUMemZ, S.b_zero _ hRSmulZMemZ, sub_zero, sub_zero] at hlip
  have hBDiffLeDist : S.b u (S.R n u) - S.b u (S.R n (r • z)) ≤ norm2 u * dist (S.R n u) (S.R n (r • z)) :=
    (le_abs_self _).trans hlip
  have hR := S.hGramAddLe n hn u u hu hu
  rw [inner_self] at hR
  have hmono := S.section_mass_defect_smul_mono hn hu hz (s := r) (t := 1) hr
  rw [one_smul] at hmono
  have hDefectSmulEq : S.sectionMassDefect n u (r • z) = S.b u (S.R n (r • z)) - S.b u n - r * pairing2 u z := by
    unfold sectionMassDefect busemannDifference
    rw [inner_smul_right2]
  rw [hDefectSmulEq] at hmono
  have hDistNonneg := dist_nonneg (x := S.R n u) (y := S.R n (r • z))
  have hu0 := normOf_nonneg u
  unfold busemannDifference
  nlinarith [sq_nonneg (norm2 u - dist (S.R n u) (S.R n (r • z)))]

theorem reverse_increment_defect_bounds {n : X} (hn : n ∈ S.baseSubmodule) {u z : Filtration2 𝔏} (hu : HasZeroFirstMoment u) (hz : HasZeroFirstMoment z)
    {κ e ρ : ℝ} (hκ : |pairing2 u z| ≤ κ) (he : S.busemannDifference n u (S.R n z) ≤ e) (hzρ : norm2 z ≤ ρ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * S.busemannDifference n z (S.R n u) ≤ r ^ 2 * ρ ^ 2 / 2 + (e + κ) ∧
      r * S.sectionMassDefect n z u ≤ r ^ 2 * ρ ^ 2 / 2 + (e + κ) := by
  have hToNNRealLeOne : r.toNNReal ≤ 1 := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal hr1
  have key := S.scaled_increment_le_of_defect hn hu hz hToNNRealLeOne
  rw [Real.coe_toNNReal _ hr0.le] at key
  have hz2 : norm2 z ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (normOf_nonneg z) hzρ 2
  have hScaledNormSqLe : r ^ 2 * norm2 z ^ 2 ≤ r ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg r)
  have hδ : S.sectionMassDefect n u z = S.busemannDifference n u (S.R n z) - pairing2 u z := rfl
  have hNegAbsLeGram := neg_abs_le (pairing2 u z)
  have hKappaNonneg : 0 ≤ κ := (abs_nonneg _).trans hκ
  have hD : S.sectionMassDefect n z u = S.busemannDifference n z (S.R n u) - pairing2 u z := by
    unfold sectionMassDefect
    rw [inner_comm]
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ κ + pairing2 u z by linarith),
      mul_nonneg hr0.le hKappaNonneg]
  · rw [hD]
    nlinarith

theorem defect_nonneg_le_add {n : X} (hn : n ∈ S.baseSubmodule) {u z : Filtration2 𝔏} (hu : HasZeroFirstMoment u) (hz : HasZeroFirstMoment z)
    {κ e : ℝ} (hκ : |pairing2 u z| ≤ κ) (he : S.busemannDifference n u (S.R n z) ≤ e) :
    0 ≤ S.sectionMassDefect n u z ∧ S.sectionMassDefect n u z ≤ e + κ := by
  have h0 := S.section_mass_defect_nonneg2 hn hu hz
  have h1 : S.sectionMassDefect n u z = S.busemannDifference n u (S.R n z) - pairing2 u z := rfl
  have := neg_abs_le (pairing2 u z)
  exact ⟨h0, by linarith⟩

theorem reverse_defect_le_sqrt {n : X} (hn : n ∈ S.baseSubmodule) {u z : Filtration2 𝔏} (hu : HasZeroFirstMoment u) (hz : HasZeroFirstMoment z)
    {κ e ρ : ℝ} (hκ : |pairing2 u z| ≤ κ) (he : S.busemannDifference n u (S.R n z) ≤ e) (hSumLeOne2 : e + κ ≤ 1)
    (hzρ : norm2 z ≤ ρ) (hρ : 1 ≤ ρ) :
    S.sectionMassDefect n z u ≤ 3 / 2 * ρ * √(e + κ) := by
  obtain ⟨h0, h1⟩ := S.defect_nonneg_le_add hn hu hz hκ he
  exact RayCommutationEstimates.le_mul_sqrt_of_quadratic_bound hρ (h0.trans h1) hSumLeOne2 fun r hr0 hr1 =>
    (S.reverse_increment_defect_bounds hn hu hz hκ he hzρ hr0 hr1).2

theorem reverse_increment_le_sqrt {n : X} (hn : n ∈ S.baseSubmodule) {u z : Filtration2 𝔏} (hu : HasZeroFirstMoment u) (hz : HasZeroFirstMoment z)
    {κ e ρ : ℝ} (hκ : |pairing2 u z| ≤ κ) (he : S.busemannDifference n u (S.R n z) ≤ e) (hSumLeOne2 : e + κ ≤ 1)
    (hzρ : norm2 z ≤ ρ) (hρ : 1 ≤ ρ) :
    S.busemannDifference n z (S.R n u) ≤ 2 * ρ * √(e + κ) := by
  obtain ⟨h0, h1⟩ := S.defect_nonneg_le_add hn hu hz hκ he
  have h := RayCommutationEstimates.le_mul_sqrt_of_quadratic_bound hρ (h0.trans h1) hSumLeOne2 fun r hr0 hr1 =>
    (S.reverse_increment_defect_bounds hn hu hz hκ he hzρ hr0 hr1).1
  have : 0 ≤ ρ * √(e + κ) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  linarith

theorem dist_rays_commute_le {n : X} (hn : n ∈ S.baseSubmodule) {u z : Filtration2 𝔏} (hu : HasZeroFirstMoment u) (hz : HasZeroFirstMoment z)
    (hUValid : IsBoundedStep2 u) (hzb : IsBoundedStep2 z)
    {κ e ρ : ℝ} (hκ : |pairing2 u z| ≤ κ) (he : S.busemannDifference n u (S.R n z) ≤ e) (hSumLeOne2 : e + κ ≤ 1)
    (hzρ : norm2 z ≤ ρ) (hρ : 1 ≤ ρ) :
    dist (S.R (S.R n z) u) (S.R (S.R n u) z) ≤ 5 * √ρ * (e + κ) ^ (1 / 4 : ℝ) := by
  obtain ⟨hDeltaNonneg, hδ⟩ := S.defect_nonneg_le_add hn hu hz hκ he
  have hs0 : 0 ≤ e + κ := hDeltaNonneg.trans hδ
  have hA := S.dist_sq_ray_box_le_two_mul_defect hn hu hz hzb
  have hB := S.dist_sq_ray_box_le_two_mul_defect hn hz hu hUValid
  rw [box_comm z u] at hB
  have hD := S.reverse_defect_le_sqrt hn hu hz hκ he hSumLeOne2 hzρ hρ
  obtain ⟨q, hq⟩ : ∃ q, q = (e + κ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hq]
  have hQNonneg : 0 ≤ q := hq ▸ Real.rpow_nonneg hs0 _
  have hQSqEqSqrt : q ^ 2 = √(e + κ) := by
    rw [hq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs0]
    norm_num
  have hRhoNonneg7 : 0 ≤ ρ := by linarith
  have hSqrtRhoSq : √ρ ^ 2 = ρ := Real.sq_sqrt hRhoNonneg7
  have hSqrtRhoNonneg : 0 ≤ √ρ := Real.sqrt_nonneg ρ
  have hSqrtSumLeOne : √(e + κ) ≤ 1 := Real.sqrt_le_one.mpr hSumLeOne2
  have hSqrtSumNonneg : 0 ≤ √(e + κ) := Real.sqrt_nonneg _
  have hss : e + κ ≤ √(e + κ) := by
    have := Real.sq_sqrt hs0
    nlinarith
  have hTwoSqrtRhoQNonneg : 0 ≤ 2 * √ρ * q := by positivity
  have hTwoSqrtRhoQSq : (2 * √ρ * q) ^ 2 = 4 * ρ * √(e + κ) := by
    rw [show (2 * √ρ * q) ^ 2 = 4 * √ρ ^ 2 * q ^ 2 by ring, hSqrtRhoSq, hQSqEqSqrt]
  have hRhoMulSqrtNonneg : 0 ≤ ρ * √(e + κ) := mul_nonneg hRhoNonneg7 hSqrtSumNonneg
  have hA' : dist (S.R n (u ⊞₂ z)) (S.R (S.R n z) u) ≤ 2 * √ρ * q := by
    refine (pow_le_pow_iff_left₀ dist_nonneg hTwoSqrtRhoQNonneg two_ne_zero).mp ?_
    rw [hTwoSqrtRhoQSq]
    nlinarith
  have hB' : dist (S.R n (u ⊞₂ z)) (S.R (S.R n u) z) ≤ 2 * √ρ * q := by
    refine (pow_le_pow_iff_left₀ dist_nonneg hTwoSqrtRhoQNonneg two_ne_zero).mp ?_
    rw [hTwoSqrtRhoQSq]
    nlinarith
  calc dist (S.R (S.R n z) u) (S.R (S.R n u) z)
      ≤ dist (S.R (S.R n z) u) (S.R n (u ⊞₂ z)) + dist (S.R n (u ⊞₂ z)) (S.R (S.R n u) z) :=
        dist_triangle _ _ _
    _ ≤ 2 * √ρ * q + 2 * √ρ * q := add_le_add (by rw [dist_comm]; exact hA') hB'
    _ ≤ 5 * √ρ * q := by nlinarith [mul_nonneg hSqrtRhoNonneg hQNonneg]

end BusemannSystem

end ZetaTheory.ScalarExtensionEquiv
