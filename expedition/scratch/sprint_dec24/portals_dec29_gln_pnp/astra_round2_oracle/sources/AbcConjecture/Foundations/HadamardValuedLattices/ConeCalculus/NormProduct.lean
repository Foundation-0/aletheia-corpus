module

public import AbcConjecture.Foundations.HadamardValuedLattices.EuclideanCone
public import AbcConjecture.Foundations.HadamardValuedLattices.GeodesicLemmas

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AbcFoundations.HCone.ConeCalculus
open Hadamard

section Metric
variable {X : Type*} [MetricSpace X] [HCone X]

theorem smul_zero (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]

theorem nrm_nonneg (x : X) : 0 ≤ nrm x := dist_nonneg

theorem nrm_zero : nrm (0 : X) = 0 := dist_self _

theorem nrm_smul (a : ℝ≥0) (x : X) : nrm (a • x) = a * nrm x := by
  rw [nrm, nrm, ← dist_smul', smul_zero]

theorem cone_inner_symm (x y : X) : ip x y = ip y x := by rw [ip, ip, dist_comm, add_comm]

theorem cone_inner_self_eq_norm_sq (x : X) : ip x x = nrm x ^ 2 := by simp [ip]

theorem cone_inner_zero_right₂ (x : X) : ip x 0 = 0 := by simp [ip, nrm]

theorem cone_inner_zero_left₂ (x : X) : ip 0 x = 0 := by rw [cone_inner_symm, cone_inner_zero_right₂]

theorem dist_sq_eq (x y : X) : dist x y ^ 2 = nrm x ^ 2 + nrm y ^ 2 - 2 * ip x y := by rw [ip]; ring

theorem eq_of_norm_sq_add_le_inner {x y : X} (h : nrm x ^ 2 + nrm y ^ 2 ≤ 2 * ip x y) : x = y := by
  have h₁ : dist x y ^ 2 ≤ 0 := by rw [dist_sq_eq]; linarith
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _)))

theorem continuous_smul : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 :=
    fun q => by
      rw [← dist_smul', ← dist_ray]
      exact dist_triangle _ _ _
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  have hc : Continuous fun q : ℝ≥0 × X => q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 := by fun_prop
  simpa using hc.tendsto p

theorem product_smul_smul (a : ℝ≥0) (x y : X) : ip (a • x) (a • y) = a ^ 2 * ip x y := by
  rw [ip, ip, nrm_smul, nrm_smul, dist_smul']; ring

end Metric

variable {X : Type*} [MetricSpace X] [HCone X] [Hadamard X]

theorem smul_geo (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • geo x y t = geo (a • x) (a • y) t := by
  refine geo_unique ht (le_of_eq ?_) (le_of_eq ?_)
  · rw [dist_smul', dist_smul', dist_geo_left x y ht]; ring
  · rw [dist_smul', dist_smul', dist_geo_right x y ht]; ring

theorem geo_ray (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : (c : ℝ) = (1 - t) * a + t * b) :
    geo (a • x) (b • x) t = c • x := by
  refine (geo_unique ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · have : (a : ℝ) - c = t * (a - b) := by rw [hc]; ring
    rw [dist_ray, dist_ray, this, abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · have : (c : ℝ) - b = (1 - t) * (a - b) := by rw [hc]; ring
    rw [dist_ray, dist_ray, this, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), mul_assoc]

theorem geo_zero_left (x : X) {t : ℝ≥0} (ht : t ≤ 1) : geo 0 x t = t • x := by
  have := geo_ray x (a := 0) (b := 1) (c := t) (t := t) ⟨t.2, ht⟩ (by simp)
  rwa [zero_smul', one_smul] at this

theorem le_inner_smul {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * ip x y ≤ ip (a • x) y := by
  have h := dist_geodesic_sq_le 0 x y (t := a) ⟨a.2, ha⟩
  rw [geo_zero_left x ha, dist_comm 0 x, dist_comm y, dist_comm y x] at h
  rw [ip, ip, nrm_smul]
  simp only [nrm]
  linarith

theorem product_smul_of_le_one {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : ip (a • x) y = a * ip x y := by
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | h0
  · simp [zero_smul', cone_inner_zero_left₂]
  refine le_antisymm (le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h0)) (le_inner_smul ha x y)
  have h := le_inner_smul ha y (a • x)
  rw [product_smul_smul, cone_inner_symm y, cone_inner_symm y] at h
  linarith

theorem cone_inner_smul_left (a : ℝ≥0) (x y : X) : ip (a • x) y = a * ip x y := by
  rcases le_total a 1 with ha | ha
  · exact product_smul_of_le_one ha x y
  have h0 : a ≠ 0 := (one_pos.trans_le ha).ne'
  have h := product_smul_of_le_one (inv_le_one_of_one_le₀ ha) (a • x) y
  rw [← mul_smul, inv_mul_cancel₀ h0, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

theorem cone_inner_smul_right₂ (a : ℝ≥0) (x y : X) : ip x (a • y) = a * ip x y := by
  rw [cone_inner_symm, cone_inner_smul_left, cone_inner_symm]

theorem cone_inner_smul_smul (a b : ℝ≥0) (x y : X) : ip (a • x) (b • y) = a * b * ip x y := by
  rw [cone_inner_smul_left, cone_inner_smul_right₂, mul_assoc]

theorem nonpos_of_mul_le {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra hd
  have hd : 0 < d := not_le.1 hd
  have h0 : 0 ≤ C := by simpa using h 0
  have h₁ : (C + 1) / d * d ≤ C := h ⟨(C + 1) / d, by positivity⟩
  rw [div_mul_cancel₀ _ hd.ne'] at h₁
  linarith

theorem gconcave_inner (z : X) : GConcave (ip z) := fun x y t ht => by
  refine sub_nonpos.1 (nonpos_of_mul_le (C := ((1 - t) * nrm x ^ 2 + t * nrm y ^ 2 - t * (1 - t) * dist x y ^ 2
    - nrm (geo x y t) ^ 2) / 2) fun T => ?_)
  have h := dist_geodesic_sq_le x y (T • z) ht
  simp only [dist_sq_eq (T • z), cone_inner_smul_left] at h
  linarith

theorem nrm_geo_sq (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    nrm (geo x y t) ^ 2 = (1 - t) ^ 2 * nrm x ^ 2 + t ^ 2 * nrm y ^ 2 + 2 * t * (1 - t) * ip x y := by
  have hxy := dist_sq_eq x y
  apply le_antisymm
  · have h := dist_geodesic_sq_le x y 0 ht
    rw [dist_comm 0, dist_comm 0, dist_comm 0, hxy] at h
    simp only [nrm] at h ⊢
    linarith
  · have h₁ := gconcave_inner x x y t ht
    have h₂ := dist_sq_eq x (geo x y t)
    rw [dist_geo_left x y ht, mul_pow, hxy] at h₂
    rw [cone_inner_self_eq_norm_sq] at h₁
    linarith

end AbcFoundations.HCone.ConeCalculus
