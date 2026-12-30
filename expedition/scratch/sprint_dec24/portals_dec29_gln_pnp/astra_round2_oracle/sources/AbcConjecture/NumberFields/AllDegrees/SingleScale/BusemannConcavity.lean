import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.Effective.Exact.BusemannRayLemma
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationOperations
import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas
import AbcConjecture.Foundations.HadamardValuedLattices.GeodesicLemmas

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone Hadamard

namespace Midpoint
theorem center_boxSum {L : Type*} [RkLat L] (u w : Fil L) : (u ⊞₂ w).ctr = u.ctr ⊞₂ w.ctr := by
  symm
  rw [Fil.ctr, Fil.ctr, Fil.ctr, Fil.addConst_box, HCone.box_comm, Fil.addConst_box, HCone.box_comm,
    Fil.addConst_addConst, Fil.mean_box, neg_add_rev]

theorem sq_sub_le_sq {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [RkLat 𝔏] (v : Place 𝔏)
theorem dist_sq_sub_le {x x' : Fil 𝔏} {c : ℝ} (h : v.b x' (v.nu x) - ip x.ctr x'.ctr ≤ c)
    (h' : v.b x (v.nu x') - ip x'.ctr x.ctr ≤ c) :
    dist x.ctr x'.ctr ^ 2 - 6 * c - 4 * (nrm x.ctr * √c) ≤ dist (v.nu x) (v.nu x') ^ 2 := by
  have short : ∀ y z, dist (v.nu y) (v.nu z) ≤ dist y.ctr z.ctr := fun y z => (v.nu_ray_laws y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').ctr = x.ctr ⊞₂ (2 : ℝ≥0) • x'.ctr := by rw [center_boxSum, Fil.centering_smul]
  have ip2 : ip x.ctr x'.ctr + 2 * nrm x'.ctr ^ 2 ≤ ip x'.ctr (x.ctr ⊞₂ (2 : ℝ≥0) • x'.ctr) := by
    have := coneInner_box_superadditive x'.ctr x.ctr ((2 : ℝ≥0) • x'.ctr)
    rwa [coneInner_smul_right, coneInner_self, coneInner_comm, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.nu (x ⊞₂ x')) (v.nu x) ≤ nrm x'.ctr := E.Exact.dist_nu_box_le v x x'
  have d₁₂ : dist (v.nu (x ⊞₂ x')) (v.nu (x ⊞₂ (2 : ℝ≥0) • x')) ≤ nrm x'.ctr := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.ctr = x'.ctr ⊞₂ x'.ctr := by
      simpa only [one_smul, one_add_one_eq_two] using (smul_box_smul 1 1 x'.ctr).symm
    rw [two, center_boxSum, e]
    simpa only [dist_self, zero_add, dist_box_self] using dist_box x.ctr x'.ctr x.ctr (x'.ctr ⊞₂ x'.ctr)
  have d₀₂ : nrm x'.ctr ^ 2 - 2 * (c / 2) ≤ (dist (v.nu x) (v.nu (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine sq_sub_le_sq ?_
    have lip := (abs_le.1 (E.Exact.abs_b_sub_b_le v x' (v.nu x) (v.nu (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.busemann_nu_bounds x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have near : dist (v.nu (x ⊞₂ x')) (mid (v.nu x) (v.nu (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((dist_midpoint_sq_le₂ _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have far : nrm x.ctr ^ 2 - 2 * (c + nrm x.ctr * √c) ≤
      dist (v.nu x') (mid (v.nu x) (v.nu (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine sq_sub_le_sq ?_
    have lip := (abs_le.1 (E.Exact.abs_b_sub_b_le v x (v.nu x') (v.nu (x ⊞₂ x')))).1
    have low := (v.busemann_nu_bounds x (x ⊞₂ x')).1
    have sup := coneInner_box_superadditive x.ctr x.ctr x'.ctr
    have tri := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.nu x') (v.nu (x ⊞₂ x')) _).trans
      (add_le_add le_rfl near)) (nrm_nonneg x.ctr)
    rw [center_boxSum] at low
    rw [coneInner_self] at sup
    rw [coneInner_comm] at h'
    linarith
  have side : dist (v.nu x') (v.nu (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤ nrm x.ctr ^ 2 + nrm x'.ctr ^ 2 + 2 * ip x.ctr x'.ctr := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, dist_sq_eq, nrm_box_sq, nrm_smul, coneInner_smul_right, NNReal.coe_ofNat]
    linarith
  have cn := dist_midpoint_sq_le₂ (v.nu x) (v.nu (x ⊞₂ (2 : ℝ≥0) • x')) (v.nu x')
  rw [dist_sq_eq, dist_comm]
  linarith
end Midpoint

theorem midpointOf : MidpointOf := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.busemann_nu_bounds x x').1) (coneInner_comm x.ctr x'.ctr ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).ctr = mid x.ctr x'.ctr := by
    rw [Fil.centering_smul, Midpoint.center_boxSum, mid_eq_box, one_div]
  have half : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.nu ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.nu x) ≤ 1 / 2 * dist x.ctr x'.ctr := by
    refine (v.nu_ray_laws _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, dist_geo_left _ _ half]
  have d₂ : dist (v.nu ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.nu x') ≤ (1 - 1 / 2) * dist x.ctr x'.ctr := by
    refine (v.nu_ray_laws _ _).1.trans_eq ?_
    rw [mean, mid, dist_geo_right _ _ half]
  have near : dist (v.nu ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.nu x) (v.nu x')) ≤ √(2 * c + nrm x.ctr * √c) := by
    refine Real.le_sqrt_of_sq_le ((dist_midpoint_sq_le₂ _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := Midpoint.dist_sq_sub_le v h h'
    linarith
  have conc := v.b_concave T (v.nu x) (v.nu x') _ half
  have lip := (abs_le.1 (E.Exact.abs_b_sub_b_le v T (v.nu ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.nu x) (v.nu x')))).1
  have := mul_le_mul_of_nonneg_left near (nrm_nonneg T.ctr)
  rw [mid] at lip this
  linarith

end AbcNumberFields.DegreeFree.Layer
