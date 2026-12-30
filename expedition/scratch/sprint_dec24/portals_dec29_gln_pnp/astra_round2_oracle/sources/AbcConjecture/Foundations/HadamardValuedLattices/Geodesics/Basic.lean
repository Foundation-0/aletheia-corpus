module

public import AbcConjecture.Foundations.HadamardValuedLattices.Geodesic
public import AbcConjecture.Foundations.HadamardValuedLattices.Geodesics.Existence

@[expose] public section

open Filter Topology Set
namespace AbcFoundations.Hadamard.Geodesics
variable {X : Type*} [MetricSpace X] [Hadamard X]

theorem isPt_geo (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : IsPt x y t (geo x y t) := fun z => dist_geodesic_sq_le x y z ht

theorem half_mem : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem dist_geo_left (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist x (geo x y t) = t * dist x y :=
  (isPt_geo x y ht).left ht

theorem dist_geo_right (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist (geo x y t) y = (1 - t) * dist x y :=
  (isPt_geo x y ht).right ht

theorem dist_geo_same (x y : X) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (geo x y s) (geo x y t) = |s - t| * dist x y := (isPt_geo x y hs).dist_eq (isPt_geo x y ht) hs ht

theorem geo_unique {x y p : X} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = geo x y t := by
  have e₁ : dist p x = t * dist x y := by linarith [dist_triangle x p y, dist_comm p x]
  have e₂ : dist p y = (1 - t) * dist x y := by linarith [dist_triangle x p y]
  have h := dist_geodesic_sq_le x y p ht
  rw [e₁, e₂] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem geo_zero (x y : X) : geo x y 0 = x := (geo_unique (by simp) (by simp) (by simp)).symm

theorem geo_symm (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : geo x y t = geo y x (1 - t) := by
  refine geo_unique ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_ ?_
  · rw [dist_comm, dist_geo_right x y ht, dist_comm]
  · rw [dist_comm, dist_geo_left x y ht, dist_comm, sub_sub_cancel]

theorem mid_comm (x y : X) : mid x y = mid y x := by
  rw [mid, geo_symm x y half_mem, mid]
  norm_num

theorem dist_midpoint_sq_le_average_sub (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  linarith [show dist z (mid x y) ^ 2 ≤ _ from dist_geodesic_sq_le x y z half_mem]

theorem comb_mem {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (1 - t) * r + t * s ∈ Icc (0:ℝ) 1 :=
  convex_Icc (0:ℝ) 1 hr hs (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

theorem geo_geo_geo (x y : X) {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : geo (geo x y r) (geo x y s) t = geo x y ((1 - t) * r + t * s) := by
  have hu := comb_mem hr hs ht
  refine (geo_unique ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · rw [dist_geo_same x y hr hu, dist_geo_same x y hr hs, show r - ((1 - t) * r + t * s) = t * (r - s) by ring,
      abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [dist_geo_same x y hu hs, dist_geo_same x y hr hs,
      show (1 - t) * r + t * s - s = (1 - t) * (r - s) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2),
      mul_assoc]

theorem map_geo {Y : Type*} [MetricSpace Y] [Hadamard Y] {f : X → Y} (hf : LipschitzWith 1 f) {x y : X}
    (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : f (geo x y t) = geo (f x) (f y) t := by
  refine geo_unique ht ?_ ?_
  · simpa [h, dist_geo_left x y ht] using hf.dist_le_mul x (geo x y t)
  · simpa [h, dist_geo_right x y ht] using hf.dist_le_mul (geo x y t) y

theorem dist_geo_common (x y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (geo x y t) (geo x y' t) ≤ t * dist y y' := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ht.1 dist_nonneg)
  have h₁ := dist_geodesic_sq_le x y' (geo x y t) ht
  have h₂ := mul_le_mul_of_nonneg_left (dist_geodesic_sq_le x y y' ht) ht.1
  rw [dist_comm _ x, dist_geo_left x y ht, dist_comm _ y'] at h₁
  rw [dist_comm y' x, dist_comm y' y] at h₂
  linarith

theorem dist_geo_geo (x y x' y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (geo x y t) (geo x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  have h₁ := dist_geo_common x y y' ht
  have h₂ := dist_geo_common y' x x' (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [← geo_symm x y' ht, ← geo_symm x' y' ht] at h₂
  linarith [dist_triangle (geo x y t) (geo x y' t) (geo x' y' t)]

theorem tendsto_geo {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hτ : τ ∈ Icc (0:ℝ) 1) : Tendsto (fun i => geo (x i) (y i) (t i)) l (𝓝 (geo a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ⊢
  have hlim := (((ht.const_sub 1).mul hx).add (ht.mul hy)).add ((ht.sub_const τ).abs.mul_const (dist a b))
  simp only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hlim
  rw [← dist_geo_same a b (h i) hτ]
  linarith [dist_geo_geo (x i) (y i) a b (h i), dist_triangle (geo (x i) (y i) (t i)) (geo a b (t i)) (geo a b τ)]

theorem quad_weighted (x x' y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  have ht' := sub_nonneg.2 ht.2
  have h₁ := mul_le_mul_of_nonneg_left (dist_geodesic_sq_le x' y x ht) ht'
  have h₂ := mul_le_mul_of_nonneg_left (dist_geodesic_sq_le x' y y' ht) ht.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (geo x' y t)) 2)
    (mul_nonneg ht.1 ht')
  rw [dist_comm y' x', dist_comm y' y] at h₂
  linarith [sq_nonneg ((1 - t) * dist x (geo x' y t) - t * dist y' (geo x' y t))]

theorem four_point (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := quad_weighted a b d c half_mem
  rw [dist_comm a d, dist_comm d c] at h
  linarith

theorem quad (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hx
  · simp
  rcases eq_or_ne y y' with rfl | hy
  · simp
  have ha := dist_pos.2 hx
  have hb := dist_pos.2 hy
  have hab := add_pos ha hb
  have h := quad_weighted x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    ⟨by positivity, (div_le_one hab).2 (by linarith)⟩
  rw [show 1 - dist x x' / (dist x x' + dist y y') = dist y y' / (dist x x' + dist y y') by field_simp; ring] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (mul_pos (div_pos ha hab) (div_pos hb hab))
  ring

end AbcFoundations.Hadamard.Geodesics
