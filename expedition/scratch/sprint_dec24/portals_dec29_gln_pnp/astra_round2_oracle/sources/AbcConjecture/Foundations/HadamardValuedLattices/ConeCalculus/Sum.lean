module

public import AbcConjecture.Foundations.HadamardValuedLattices.ConeCalculus.NormProduct

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AbcFoundations.HCone.ConeCalculus
open Hadamard

variable {X : Type*} [MetricSpace X] [HCone X] [Hadamard X]

theorem half_mem : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

theorem box_comm (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, mid_comm]

theorem add_inner_le_inner_box (z x y : X) : ip z x + ip z y ≤ ip z (x ⊞₂ y) := by
  have h := gconcave_inner z x y _ half_mem
  rw [box, cone_inner_smul_right₂, mid, NNReal.coe_ofNat]
  linarith

theorem nrm_box_sq (x y : X) : nrm (x ⊞₂ y) ^ 2 = nrm x ^ 2 + nrm y ^ 2 + 2 * ip x y := by
  rw [box, nrm_smul, mul_pow, mid, nrm_geo_sq x y half_mem, NNReal.coe_ofNat]; ring

theorem dist_box (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have h := dist_geo_geo x y x' y' half_mem
  rw [box, box, dist_smul', mid, mid, NNReal.coe_ofNat]
  linarith

theorem inner_box_self₃ (x y : X) : ip x (x ⊞₂ y) = nrm x ^ 2 + ip x y := by
  have h := dist_sq_eq x (geo x y (1 / 2))
  rw [dist_geo_left x y half_mem, mul_pow, dist_sq_eq x y, nrm_geo_sq x y half_mem] at h
  rw [box, cone_inner_smul_right₂, mid, NNReal.coe_ofNat]
  linarith

theorem dist_box_self (x y : X) : dist x (x ⊞₂ y) = nrm y := by
  rw [← pow_left_inj₀ dist_nonneg (nrm_nonneg y) two_ne_zero, dist_sq_eq, inner_box_self₃, nrm_box_sq]; ring

theorem ip_quadrilateral_le (x x' y y' : X) : ip x y - ip x' y - ip x y' + ip x' y' ≤ dist x x' * dist y y' := by
  have h := quad x x' y y'
  simp only [dist_sq_eq] at h
  linarith

theorem continuous_box : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (dist_box _ _ _ _).trans ?_).continuous
  have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have h₂ : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  rw [NNReal.coe_ofNat]
  linarith

theorem eq_box {w x y : X} (h : nrm w ≤ nrm (x ⊞₂ y)) (h' : nrm (x ⊞₂ y) ^ 2 ≤ ip w x + ip w y) : w = x ⊞₂ y := by
  have h₁ := pow_le_pow_left₀ (nrm_nonneg w) h 2
  have h₂ := add_inner_le_inner_box w x y
  exact eq_of_norm_sq_add_le_inner (by linarith)

theorem eq_box_of_sq {w x y : X} (h : nrm w ^ 2 ≤ nrm (x ⊞₂ y) ^ 2) (h' : nrm (x ⊞₂ y) ^ 2 ≤ ip w x + ip w y) :
    w = x ⊞₂ y := eq_box (le_of_sq_le_sq h (nrm_nonneg _)) h'

theorem smul_box (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [box, box, mid, mid, ← smul_geo a x y half_mem, ← mul_smul, ← mul_smul, mul_comm]

theorem smul_box_smul (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  rw [box, mid, geo_ray x (c := (a + b) / 2) half_mem (by push_cast; ring), ← mul_smul,
    mul_div_cancel₀ _ two_ne_zero]

theorem box_zero (x : X) : x ⊞₂ 0 = x := by
  simpa only [one_smul, zero_smul', add_zero] using smul_box_smul 1 0 x

theorem geo_eq_box (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    geo x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have h₁ : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have h₂ : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  have hn : nrm ((1 - t).toNNReal • x ⊞₂ t.toNNReal • y) ^ 2 =
      (1 - t) ^ 2 * nrm x ^ 2 + t ^ 2 * nrm y ^ 2 + 2 * t * (1 - t) * ip x y := by
    rw [nrm_box_sq, nrm_smul, nrm_smul, cone_inner_smul_smul, h₁, h₂]; ring
  refine eq_box_of_sq (by rw [hn, nrm_geo_sq x y ht]) ?_
  have hx := mul_le_mul_of_nonneg_left (gconcave_inner x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (gconcave_inner y x y t ht) ht.1
  rw [cone_inner_self_eq_norm_sq] at hx hy
  rw [cone_inner_symm y x] at hy
  rw [hn, cone_inner_smul_right₂, cone_inner_smul_right₂, h₁, h₂, cone_inner_symm (geo x y t) x, cone_inner_symm (geo x y t) y]
  linarith

theorem product_coneSum_ray (V x : X) (s : ℝ≥0) : ip V (x ⊞₂ s • V) = ip V x + s * nrm V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [zero_smul', box_zero]
  have h := inner_box_self₃ (s • V) x
  rw [box_comm, cone_inner_smul_left, cone_inner_smul_left, nrm_smul] at h
  refine mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs) ?_
  rw [h]; ring

theorem box_ray_box (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have hn : nrm (x ⊞₂ (s + r) • V) ^ 2 = nrm x ^ 2 + (s + r) ^ 2 * nrm V ^ 2 + 2 * (s + r) * ip V x := by
    rw [nrm_box_sq, nrm_smul, cone_inner_smul_right₂, cone_inner_symm x, NNReal.coe_add]; ring
  refine eq_box_of_sq (le_of_eq ?_) ?_
  · rw [hn, nrm_box_sq, nrm_box_sq, nrm_smul, nrm_smul, cone_inner_smul_right₂, cone_inner_smul_right₂, cone_inner_symm _ V, cone_inner_symm _ V,
      product_coneSum_ray]
    ring
  · have hx := add_inner_le_inner_box x (x ⊞₂ s • V) (r • V)
    rw [inner_box_self₃, cone_inner_smul_right₂, cone_inner_smul_right₂, cone_inner_symm x V] at hx
    rw [hn, cone_inner_smul_right₂, cone_inner_symm (_ ⊞₂ _) x, cone_inner_symm (_ ⊞₂ _) V, product_coneSum_ray, product_coneSum_ray, NNReal.coe_add]
    linarith

theorem antitone_dist_ray (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := fun s t hst => by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  simpa only [box_ray_box, dist_self, add_zero] using dist_box (x ⊞₂ s • V) (r • V) (y ⊞₂ s • V) (r • V)

theorem sum_ip_le_ip_boxSum (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, ip z (x i) ≤ ip z (boxSum x n) := by
  induction n with
  | zero => simp [boxSum, cone_inner_zero_right₂]
  | succ n ih =>
    rw [Finset.sum_range_succ, boxSum]
    exact (add_le_add_left ih _).trans (add_inner_le_inner_box _ _ _)

theorem indMean_eq (x : ℕ → X) (n : ℕ) : indMean x n = ((n : ℝ≥0) + 1)⁻¹ • boxSum x (n + 1) := by
  induction n with
  | zero => simp [indMean, boxSum, box_comm (0 : X), box_zero]
  | succ n ih =>
    have hn : (0 : ℝ) < n + 2 := by positivity
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have h₁ : (1 - 1 / (n + 2) : ℝ).toNNReal * ((n : ℝ≥0) + 1)⁻¹ = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]
      push_cast
      field_simp
      ring
    have h₂ : (1 / (n + 2) : ℝ).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ ht.1]
      push_cast
      rw [one_div, add_assoc, one_add_one_eq_two]
    rw [indMean, geo_eq_box _ _ ht, ih, ← mul_smul, h₁, h₂, ← smul_box, boxSum.eq_2 x (n + 1)]

section Flat
variable {K : Set X} {x y z : X}

theorem flat_assoc (h : FlatCone K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxy := h.box x hx y hy
  have hn : nrm (x ⊞₂ y ⊞₂ z) ^ 2 = nrm (x ⊞₂ (y ⊞₂ z)) ^ 2 := by
    rw [nrm_box_sq, nrm_box_sq, nrm_box_sq, nrm_box_sq, cone_inner_symm _ z, h.add x hx y hy z hz, h.add y hy z hz x hx,
      cone_inner_symm z x, cone_inner_symm z y]
    ring
  refine eq_box_of_sq hn.le (le_of_eq ?_)
  have hw := h.box _ hxy z hz
  rw [← hn, h.add y hy z hz _ hw, ← add_assoc, ← h.add x hx y hy _ hw, ← h.add _ hxy z hz _ hw, cone_inner_self_eq_norm_sq]

end Flat

end AbcFoundations.HCone.ConeCalculus
