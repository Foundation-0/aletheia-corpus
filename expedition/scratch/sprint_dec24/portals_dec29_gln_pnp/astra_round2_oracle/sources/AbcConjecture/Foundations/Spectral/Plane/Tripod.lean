module

public import AbcConjecture.Foundations.Spectral.Plane.TangentInequalities

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations.Plane

variable {P : Type} (G : GeoPFun P)

def NoAngle : Prop :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.geo a b r) →
    HasDerivAt (fun s => G.d q (G.geo a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem NoAngle.dist_geodesic_le_max_of_differentiable (h : NoAngle G) (a b q : P) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : DifferentiableAt ℝ (fun s => G.d q (G.geo a b s)) r) :
    G.d q (G.geo a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  rcases (G.d_nonneg q (G.geo a b r)).eq_or_lt with h0 | h0
  · have h1 := G.d_triangle a q (G.geo a b r)
    rw [(G.geo_spec a b r (Set.Ioo_subset_Icc_self hr)).1, G.d_comm a q] at h1
    exact le_max_of_le_left (by linarith)
  obtain ⟨k, hk⟩ := exists_slope G hab hd
  have ht := tangent_le (G.convexOn_d_geo a b q) hr hk
  simp only [d_geo_zero, d_geo_one] at ht
  rcases le_abs.1 (h a b q r k hr hab h0 hk) with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos hr.1 hab).le
    exact le_max_of_le_left (by linarith [ht.1])
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos (sub_pos.2 hr.2) hab).le
    exact le_max_of_le_right (by linarith [ht.2])

theorem NoAngle.dist_geodesic_le_max (h : NoAngle G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.geo a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.d_nonneg a b).eq_or_lt with hab | hab
  · have h1 := G.d_triangle q a (G.geo a b s)
    rw [(G.geo_spec a b s hs).1] at h1
    rw [← hab] at h1 ⊢
    exact le_max_of_le_left (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, 2 * (η * G.d a b) = ε := ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.exists_differentiableAt a b q (r₀ := max 0 (s - η)) (r₁ := min 1 (s + η))
    (le_max_left ..) (by simp only [max_lt_iff, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2])
    (min_le_left ..)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.1, hr.2.1⟩
  have hrs : |r - s| ≤ η := abs_le.2 ⟨by linarith [hr.1.2], by linarith [hr.2.2]⟩
  have h1 := G.d_triangle q (G.geo a b r) (G.geo a b s)
  rw [G.d_geo_geo a b (Set.Ioo_subset_Icc_self hr01) hs] at h1
  have h2 := mul_le_mul_of_nonneg_right hrs hab.le
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (r - s)) hab.le
  have h4 := mul_le_mul_of_nonneg_right (neg_abs_le (r - s)) hab.le
  rcases le_max_iff.1 (h.dist_geodesic_le_max_of_differentiable a b q hr01 hab hd) with h5 | h5
  · linarith [le_max_left (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]
  · linarith [le_max_right (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]

theorem NoAngle.four_point (h : NoAngle G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have hap := G.d_triangle p a b
  have hbp := G.d_triangle p b a
  rw [G.d_comm b a] at hbp
  obtain ⟨s, hs, hfoot⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, G.d p a - s * G.d a b = G.d p b - (1 - s) * G.d a b := by
    rcases (G.d_nonneg a b).eq_or_lt with hab | hab
    · exact ⟨0, Set.left_mem_Icc.2 zero_le_one, by linarith⟩
    · refine ⟨(G.d a b + G.d p a - G.d p b) / 2 / G.d a b,
        ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩, ?_⟩
      rw [sub_mul, div_mul_cancel₀ _ hab.ne']
      ring
  have hp := h.dist_geodesic_le_max a b p hs
  rw [← hfoot, max_self] at hp
  have hpq := G.d_triangle p (G.geo a b s) q
  rw [G.d_comm (G.geo a b s) q] at hpq
  rw [G.d_comm a p, G.d_comm b q, G.d_comm a q]
  rcases le_max_iff.1 (h.dist_geodesic_le_max a b q hs) with hq | hq
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem plane_of_angle (h : ¬NoAngle G) {O : ThresholdClass} (hG : G.Mod O) : PlaneMod O := by
  simp only [NoAngle, not_forall, not_le] at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := exists_angle hk
  obtain ⟨F, -, hF, -⟩ := G.halfPlane a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end AbcFoundations.Plane
