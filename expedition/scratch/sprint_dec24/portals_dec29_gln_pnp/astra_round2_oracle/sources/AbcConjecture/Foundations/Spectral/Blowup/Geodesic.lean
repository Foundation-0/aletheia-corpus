module

public import AbcConjecture.Foundations.Spectral.Flats

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

namespace Blowup
variable {P : Type}

theorem d_congr_left (F : PFun P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  have h1 := F.d_triangle x y w
  have h2 := F.d_triangle y x w
  rw [F.d_comm y x] at h2
  linarith

theorem d_congr_right (F : PFun P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.d_comm w x, F.d_comm w y, d_congr_left F h]

theorem d_eq_zero_of_sq_nonpos (F : PFun P) {x y : P} (h : F.d x y ^ 2 ≤ 0) : F.d x y = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))

theorem d_le_of_sq_le (F : PFun P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) : F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.d_nonneg x y) hb two_ne_zero).1 h

theorem d_div_le (F : PFun P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have hcn := F.cn hr h₁ h₂ z
  have t1 := F.d_triangle x v z
  have t2 := F.d_triangle v x z
  rw [F.d_comm v x] at t2
  have hsq : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hr.1 h0)
  refine d_le_of_sq_le F (add_nonneg (mul_nonneg h0 (F.d_nonneg ..)) (mul_nonneg hr.1 (F.d_nonneg ..))) ?_
  nlinarith

variable (G : GeoPFun P)

theorem d_left_geo (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d p (G.geo p q r) = r * G.d p q :=
  (G.geo_spec p q r hr).1

theorem d_geo_right (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d (G.geo p q r) q = (1 - r) * G.d p q :=
  (G.geo_spec p q r hr).2

theorem d_geo_zero (p q : P) : G.d (G.geo p q 0) p = 0 := by
  rw [G.d_comm, d_left_geo G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem cn_inequality_geodesic (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.geo p q r) z ^ 2 ≤ (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.cn hr (d_left_geo G p q hr) (d_geo_right G p q hr) z

theorem d_geo_eq_zero {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.geo p q r) = 0 := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have hcn := cn_inequality_geodesic G p q hr c
  rw [G.d_comm q c] at hcn
  have s1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.d_nonneg ..) h₁ 2) h0
  have s2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.d_nonneg ..) h₂ 2) hr.1
  rw [G.d_comm]
  exact d_eq_zero_of_sq_nonpos _ (by nlinarith)

theorem d_geo_geo (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geo p q r) (G.geo p q s) = |r - s| * G.d p q := by
  have hD := G.d_nonneg p q
  refine le_antisymm (d_le_of_sq_le _ (mul_nonneg (abs_nonneg _) hD) ?_) ?_
  · have hcn := cn_inequality_geodesic G p q hr (G.geo p q s)
    rw [d_left_geo G p q hs, G.d_comm q, d_geo_right G p q hs] at hcn
    rw [mul_pow, sq_abs]
    linarith
  · have t1 := G.d_triangle p (G.geo p q r) (G.geo p q s)
    have t2 := G.d_triangle p (G.geo p q s) (G.geo p q r)
    rw [d_left_geo G p q hs, d_left_geo G p q hr] at t1 t2
    rw [G.d_comm (G.geo p q s)] at t2
    rw [← abs_of_nonneg hD, ← abs_mul, abs_le]
    constructor <;> linarith

theorem d_geo_le_left (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geo p q r) (G.geo p q' r) ≤ r * G.d q q' := by
  have h1 := cn_inequality_geodesic G p q hr (G.geo p q' r)
  have h2 := mul_le_mul_of_nonneg_left (cn_inequality_geodesic G p q' hr q) hr.1
  rw [d_left_geo G p q' hr, G.d_comm q] at h1
  rw [G.d_comm q' q] at h2
  exact d_le_of_sq_le _ (mul_nonneg hr.1 (G.d_nonneg ..)) (by linarith)

theorem d_geo_le_right (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geo p q r) (G.geo p' q r) ≤ (1 - r) * G.d p p' := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h1 := cn_inequality_geodesic G p q hr (G.geo p' q r)
  have h2 := mul_le_mul_of_nonneg_left (cn_inequality_geodesic G p' q hr p) h0
  rw [G.d_comm q, d_geo_right G p' q hr, G.d_comm p] at h1
  rw [G.d_comm p' p, G.d_comm q p] at h2
  exact d_le_of_sq_le _ (mul_nonneg h0 (G.d_nonneg ..)) (by linarith)

theorem d_geo_le (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geo p q r) (G.geo p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  have t := G.d_triangle (G.geo p q r) (G.geo p q' r) (G.geo p' q' r)
  linarith [d_geo_le_left G p q q' hr, d_geo_le_right G p p' q' hr]

theorem convexOn_d_geo (a b q : P) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.geo a b s) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht α β hα hβ hsum => ?_⟩
  have hm : α • s + β • t ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hs ht hα hβ hsum
  obtain rfl : α = 1 - β := by linarith
  simp only [smul_eq_mul] at hm ⊢
  rw [G.d_comm q, G.d_comm q, G.d_comm q]
  refine d_div_le _ ⟨hβ, by linarith⟩ ?_ ?_ q
  · rw [d_geo_geo G a b hs hm, d_geo_geo G a b hs ht, show s - ((1 - β) * s + β * t) = β * (s - t) by ring,
      abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [d_geo_geo G a b hm ht, d_geo_geo G a b hs ht,
      show (1 - β) * s + β * t - t = (1 - β) * (s - t) by ring, abs_mul, abs_of_nonneg hα, mul_assoc]

theorem exists_differentiableAt (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁) (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.geo a b s)) r := by
  have hsub : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hlip : LipschitzOnWith ⟨G.d a b, G.d_nonneg a b⟩ (fun s => G.d q (G.geo a b s)) (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have t1 := G.d_triangle q (G.geo a b s) (G.geo a b t)
    have t2 := G.d_triangle q (G.geo a b t) (G.geo a b s)
    rw [G.d_comm (G.geo a b t)] at t2
    rw [d_geo_geo G a b (hsub hs) (hsub ht), mul_comm] at t1 t2
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    exact ⟨(by linarith : -(G.d a b * |s - t|) ≤ _), (by linarith : _ ≤ G.d a b * |s - t|)⟩
  have hpos : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0 := by simpa using h
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (MeasureTheory.ae_restrict_of_ae hlip.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, (hd hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)⟩

end Blowup

end AbcFoundations
