module

public import AbcConjecture.Foundations.Spectral.Blowup.Geodesic

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

namespace Blowup
variable {P : Type}

theorem dist_sq_E2 (p q : E2) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem cn_identity_euclideanPlane (p q z : E2) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [dist_sq_E2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem dist_axis (s t : ℝ) : dist (!₂[s, 0] : E2) !₂[t, 0] = |s - t| := by
  refine (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 ?_
  simp [dist_sq_E2]

theorem dist_div_left (p q : E2) {r : ℝ} (hr : 0 ≤ r) : dist p ((1 - r) • p + r • q) = r * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg hr dist_nonneg) two_ne_zero).1 ?_
  rw [dist_comm, cn_identity_euclideanPlane, dist_self, dist_comm q p]
  ring

theorem dist_div_right (p q : E2) {r : ℝ} (hr : r ≤ 1) : dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg (sub_nonneg.2 hr) dist_nonneg) two_ne_zero).1 ?_
  rw [cn_identity_euclideanPlane, dist_self]
  ring

def Sees (F : PFun P) (γ : ℝ → P) (x : P) (X : E2) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem sees_of_le (F : PFun P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : E2}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ) (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    Sees F γ x X := fun t => by
  refine (pow_left_inj₀ (F.d_nonneg ..) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  have hfar : |t - (2 * s - t)| = 2 * |t - s| := by
    rw [show t - (2 * s - t) = 2 * (t - s) by ring, abs_mul, abs_two]
  have hcn := F.cn (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2) (by norm_num)
    (by rw [hγ, hγ, hfar]; ring)
    (by rw [hγ, hγ, hfar, show s - (2 * s - t) = t - s by ring]; ring) x
  have hopp := hle (2 * s - t)
  rw [F.d_comm (γ s), F.d_comm (γ t), F.d_comm (γ _) x, hs, hγ, sq_abs] at hcn
  simp only [dist_sq_E2, Matrix.cons_val_zero, Matrix.cons_val_one] at hcn hopp ⊢
  linarith

variable (G : GeoPFun P) {γ : ℝ → P}

theorem Sees.geo (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : E2} (hq : Sees G.toPFun γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    Sees G.toPFun γ (G.geo (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine sees_of_le _ hγ (fun t => ?_) s ?_
  · have := cn_inequality_geodesic G (γ s) q hl (γ t)
    rwa [hγ, hq, G.d_comm (γ s) q, hq, ← dist_axis, dist_comm Q !₂[s, 0], ← cn_identity_euclideanPlane] at this
  · rw [G.d_comm, d_left_geo G _ _ hl, G.d_comm, hq, dist_comm _ !₂[s, 0], dist_comm _ !₂[s, 0],
      dist_div_left _ _ hl.1]

theorem Sees.d_of_axis {F : PFun P} {x y : P} {X Y : E2} (hx : Sees F γ x X) (hy : Sees F γ y Y) (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  have hz : F.d x (γ (X 0)) = 0 := by rw [hx, ← hX, dist_self]
  rw [d_congr_left F hz, F.d_comm, hy, ← hX, dist_comm]

theorem Sees.dist_le (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : E2} (hx : Sees G.toPFun γ x X)
    (hy : Sees G.toPFun γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with hX | hX
  · exact (hx.d_of_axis hy hX.symm).ge
  rcases hY.eq_or_lt with hY | hY
  · rw [dist_comm, G.d_comm]; exact (hy.d_of_axis hx hY.symm).ge
  obtain ⟨σ, h0, h1, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, by rw [div_lt_one (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have hcross : (1 - σ) • X + σ • !₂[u, 0] = (1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : E2) := by
    ext i; fin_cases i <;> simp [hσ, hu]
  have hσ1 : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  have hσ2 : 1 - σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have c0 := cn_inequality_geodesic G x (γ u) hσ1 (G.geo y (γ 0) (1 - σ))
  have c1 := mul_le_mul_of_nonneg_left (cn_inequality_geodesic G y (γ 0) hσ2 x) hσ2.1
  have c2 := mul_le_mul_of_nonneg_left (cn_inequality_geodesic G y (γ 0) hσ2 (γ u)) h0.le
  rw [G.d_comm x (G.geo ..), G.d_comm (γ u), hx] at c0
  rw [G.d_comm (γ 0), hx, hy, G.d_comm y x] at c1
  rw [hy, hy, hγ, ← dist_axis] at c2
  have e0 := cn_identity_euclideanPlane X !₂[u, 0] ((1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : E2)) σ
  rw [hcross, dist_self, dist_comm X, dist_comm !₂[u, 0], cn_identity_euclideanPlane, cn_identity_euclideanPlane, dist_comm Y X, dist_comm _ X] at e0
  have hdef : 0 ≤ (1 - σ) * σ * (G.d x y ^ 2 - dist X Y ^ 2) := by
    have := sq_nonneg (G.d (G.geo x (γ u) σ) (G.geo y (γ 0) (1 - σ)))
    linarith
  have hsq := sub_nonneg.1 (nonneg_of_mul_nonneg_right hdef (mul_pos (sub_pos.2 h1) h0))
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.d_nonneg ..) two_ne_zero).1 hsq

theorem flat_strip (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : E2} (hQ : 0 ≤ Q 1)
    (hq : Sees G.toPFun γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geo (γ s) q l) (G.geo (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : E2) ((1 - m) • !₂[t, 0] + m • Q) := by
  have h1 := hq.geo G hγ s hl
  have h2 := hq.geo G hγ t hm
  refine le_antisymm (d_le_of_sq_le _ dist_nonneg ?_)
    (h1.dist_le G hγ h2 (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  have hcn := cn_inequality_geodesic G (γ s) q hl (G.geo (γ t) q m)
  rw [G.d_comm (γ s), h2, G.d_comm q, d_geo_right G _ _ hm, G.d_comm (γ t), G.d_comm (γ s), hq, hq] at hcn
  rw [cn_identity_euclideanPlane, dist_comm Q, dist_div_right _ _ hm.2, dist_comm !₂[t, 0], dist_comm !₂[s, 0], dist_comm !₂[s, 0]]
  exact hcn

theorem exists_strip (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : E2} (hQ : 0 < Q 1)
    (hq : Sees G.toPFun γ q Q) : ∃ f : E2 → P,
      (∀ p ∈ {w : E2 | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : E2 | 0 ≤ w 1 ∧ w 1 < Q 1}, G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.geo (γ s) q l := by
  refine ⟨fun w => G.geo (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_, fun s l hl => ?_⟩
  · have key : ∀ w : E2, 0 ≤ w 1 ∧ w 1 < Q 1 → w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - w 1 / Q 1) • !₂[(w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1), 0] + (w 1 / Q 1) • Q = w := fun w hw => by
      have h1 : w 1 / Q 1 < 1 := (div_lt_one hQ).2 hw.2
      refine ⟨⟨div_nonneg hw.1 hQ.le, h1.le⟩, ?_⟩
      ext i
      fin_cases i
      · simp [mul_div_cancel₀ _ (sub_pos.2 h1).ne']
      · simp [hQ.ne']
    intro p hp p' hp'
    rw [flat_strip G hγ hQ.le hq _ _ (key p hp).1 (key p' hp').1, (key p hp).2, (key p' hp').2]
  · have h1 : ((1 - l) • !₂[s, 0] + l • Q : E2) 1 / Q 1 = l := by simp [hQ.ne']
    have h2 : ((1 - l) • !₂[s, 0] + l • Q : E2) 0 - l * Q 0 = (1 - l) * s := by simp
    simp only [h1, h2, mul_div_cancel_left₀ _ (sub_pos.2 hl).ne']

theorem variance {ι : Type} [Fintype ι] (F : PFun P) (f : E2 → P) (H : Set E2) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → E2) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤ ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j with hw
  have hconv : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun u hu v hv α β hα hβ hsum => ?_⟩
    have hm := hH hu hv hα hβ hsum
    obtain rfl : α = 1 - β := by linarith
    have hβ1 : β ≤ 1 := by linarith
    have hcn := F.cn (x := f u) (v := f v) (c := f ((1 - β) • u + β • v)) ⟨hβ, hβ1⟩
      (by rw [hf _ hu _ hm, hf _ hu _ hv, dist_div_left _ _ hβ])
      (by rw [hf _ hm _ hv, hf _ hu _ hv, dist_div_right _ _ hβ1]) p
    rw [hf _ hu _ hv] at hcn
    simp only [smul_eq_mul, cn_identity_euclideanPlane]
    linarith
  have hj := hconv.map_sum_le (t := univ) (fun i _ => hl i) hl1 fun i _ => hA i
  simp only [← hw, dist_self, smul_eq_mul] at hj
  simpa only [F.d_comm p, dist_comm w, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using hj

end Blowup

end AbcFoundations
