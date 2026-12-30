module

public import AbcConjecture.Foundations.HadamardValuedLattices.Geodesics.Basic

@[expose] public section

open Filter Topology Set
namespace AbcFoundations.Hadamard.Geodesics
variable {X : Type*} [MetricSpace X] [Hadamard X]

def Tight (z x y : X) (t : ℝ) : Prop :=
  dist z (geo x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem Tight.symm {z x y : X} {t : ℝ} (h : Tight z x y t) (ht : t ∈ Icc (0:ℝ) 1) : Tight z y x (1 - t) := by
  rw [Tight, ← geo_symm x y ht, h, dist_comm y x]
  ring

theorem Tight.of_le {z x y : X} {τ t : ℝ} (h : Tight z x y τ) (h0 : 0 < τ) (hle : τ ≤ t) (h1 : t ≤ 1) :
    Tight z x y t := by
  have htp : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨htp.le, h1⟩
  obtain ⟨r, rfl⟩ : ∃ r, τ = r * t := ⟨τ / t, by field_simp⟩
  have hr0 : 0 < r := (mul_pos_iff_of_pos_right htp).1 h0
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨hr0.le, le_of_mul_le_mul_right (by linarith) htp⟩
  have e := geo_geo_geo x y (left_mem_Icc.2 zero_le_one) ht hr
  rw [geo_zero, mul_zero, zero_add] at e
  have hcn := dist_geodesic_sq_le x (geo x y t) z hr
  rw [e, h, dist_geo_left x y ht] at hcn
  exact le_antisymm (dist_geodesic_sq_le x y z ht) (le_of_mul_le_mul_left (by linarith) hr0)

theorem Tight.all {z x y : X} {τ t : ℝ} (h : Tight z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    Tight z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.of_le hτ.1 hle ht.2
  · have h' := (h.symm (Ioo_subset_Icc_self hτ)).of_le (t := 1 - t) (by linarith [hτ.2]) (by linarith)
      (by linarith [ht.1])
    simpa using h'.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem Tight.median {z x y : X} (h : Tight z x y (1 / 2)) : Tight y z x (1 / 2) := by
  have third : (1 / 3 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm (dist_geodesic_sq_le z x y half_mem) ?_
  rw [Tight] at h
  have hzu := dist_geo_left z x half_mem
  have hxu := dist_geo_right z x half_mem
  generalize geo z x (1 / 2) = u at hzu hxu ⊢
  have hz := dist_geodesic_sq_le u y z third
  have hx := dist_geodesic_sq_le u y x third
  have hy := dist_geo_right u y third
  generalize geo u y (1 / 3) = q at hz hx hy
  have hq := dist_geodesic_sq_le x y q half_mem
  have htri := dist_triangle z q (geo x y (1 / 2))
  have hP : 0 ≤ dist z (geo x y (1 / 2)) := dist_nonneg
  generalize geo x y (1 / 2) = p at h hq htri hP
  rw [hzu] at hz
  rw [dist_comm x u, hxu, dist_comm x q] at hx
  rw [hy] at hq
  rw [dist_comm y u, dist_comm y z, dist_comm y x]
  have hsq := pow_le_pow_left₀ hP htri 2
  have hratio : dist z q - 2 * dist q p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have h3 := pow_le_pow_left₀ hP (show dist z p ≤ 3 * dist q p by linarith) 2
  linarith

theorem half_mem_Ioo : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem Tight.rotate {z x y : X} {τ t : ℝ} (h : Tight z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    Tight y z x t := (h.all hτ half_mem).median.all half_mem_Ioo ht

theorem flat_triangle {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : Tight z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (geo z x s) (geo z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have h₁ : Tight y z x s := h.rotate hτ hs
  have h₂ : Tight y z x (1 / 2 * s) := h.rotate hτ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e := geo_geo_geo z x (left_mem_Icc.2 zero_le_one) hs half_mem
  rw [geo_zero, mul_zero, zero_add] at e
  have h₃ : Tight y z (geo z x s) (1 / 2) := by
    rw [Tight, e, h₂, h₁, dist_geo_left z x hs]
    ring
  have h₄ := (h₃.rotate half_mem_Ioo (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [Tight, ← geo_symm z y ht, dist_comm (geo z x s) y, h₁, dist_comm (geo z x s) z,
    dist_geo_left z x hs] at h₄
  rw [h₄, dist_comm y z, dist_comm y x]
  ring

end AbcFoundations.Hadamard.Geodesics
