module

public import AbcConjecture.Foundations.Spectral.RuledSurface.FlatSquare

@[expose] public section

open Set

namespace AbcFoundations

namespace Ruled
variable {P : Type} {F : PFun P} {G : GeoPFun P} {L : ℝ} {A B C D : P}

def surf (G : GeoPFun P) (A B C D : P) (x y : ℝ) : P := G.geo (G.geo A B x) (G.geo D C x) y

theorem ruling_le (bc : G.d B C ≤ L) (da : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.geo A B x) (G.geo D C x) ≤ L := by
  have h := G.d_geo_le A B D C hx
  rw [G.d_comm A D] at h
  nlinarith [hx.1, hx.2]

theorem surf_lipschitz (ab : G.d A B ≤ L) (bc : G.d B C ≤ L) (cd : G.d C D ≤ L) (da : G.d D A ≤ L)
    {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (surf G A B C D x y) (surf G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  refine (G.d_triangle _ (surf G A B C D x' y) _).trans (add_le_add ?_ ?_)
  · have h := G.d_geo_le (G.geo A B x) (G.geo D C x) (G.geo A B x') (G.geo D C x') hy
    rw [G.d_geo_geo A B hx hx', G.d_geo_geo D C hx hx', G.d_comm D C] at h
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ab (abs_nonneg (x - x'))) (sub_nonneg.2 hy.2)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cd (abs_nonneg (x - x'))) hy.1
    unfold surf
    linarith
  · rw [surf, surf, G.d_geo_geo _ _ hy hy']
    exact mul_le_mul_of_nonneg_left (ruling_le bc da hx') (abs_nonneg _)

theorem geo_sq_le {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v) (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h)) (hv : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.geo u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have hcn := G.cn hr (G.geo_spec u v r hr).1 (G.geo_spec u v r hr).2 p
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hr.2)
  have h₂ := mul_le_mul_of_nonneg_left hv hr.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 (sub_nonneg.2 hr.2))
  linarith

structure Near (F : PFun P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

namespace IsSquare

theorem ruling (h : IsSquare G.toPFun L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.geo A B x) (G.geo D C x) = L := by
  have dc : G.d D C = L := G.d_comm C D ▸ h.cd
  refine le_antisymm (ruling_le h.bc.le h.da.le hx) (h.le_ruling hx.2 ?_ ?_ ?_ ?_)
  exacts [h.ab ▸ (G.geo_spec A B x hx).1, h.ab ▸ (G.geo_spec A B x hx).2, dc ▸ (G.geo_spec D C x hx).1,
    dc ▸ (G.geo_spec D C x hx).2]

theorem surf_le (h : IsSquare G.toPFun L A B C D) {p : P} {ξ η x y : ℝ} (hp : Near G.toPFun L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (surf G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have h₁ := geo_sq_le h.nonneg h.ab.ge hx hp.a hp.b
  have h₂ := geo_sq_le h.nonneg (G.d_comm C D ▸ h.cd.ge) hx hp.d hp.c
  rw [add_comm] at h₁ h₂ ⊢
  exact geo_sq_le h.nonneg (h.ruling hx).ge hy h₁ h₂

theorem near_a (h : IsSquare F L A B C D) : Near F L A B C D A 0 0 :=
  ⟨by simp [F.d_self], by simp [F.d_comm B A, h.ab], by rw [F.d_comm, h.ac]; linarith, by simp [h.da]⟩

theorem near_b (h : IsSquare F L A B C D) : Near F L A B C D B 1 0 :=
  ⟨by simp [h.ab], by simp [F.d_self], by simp [F.d_comm C B, h.bc], by rw [F.d_comm, h.bd]; linarith⟩

theorem near_c (h : IsSquare F L A B C D) : Near F L A B C D C 1 1 :=
  ⟨by rw [h.ac]; linarith, by simp [h.bc], by simp [F.d_self], by simp [F.d_comm D C, h.cd]⟩

theorem near_d (h : IsSquare F L A B C D) : Near F L A B C D D 0 1 :=
  ⟨by simp [F.d_comm A D, h.da], by rw [h.bd]; linarith, by simp [h.cd], by simp [F.d_self]⟩

theorem near_surf (h : IsSquare G.toPFun L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    Near G.toPFun L A B C D (surf G A B C D x y) x y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [G.d_comm]
  · exact (h.surf_le h.near_a hx hy).trans_eq (by ring)
  · exact (h.surf_le h.near_b hx hy).trans_eq (by ring)
  · exact (h.surf_le h.near_c hx hy).trans_eq (by ring)
  · exact (h.surf_le h.near_d hx hy).trans_eq (by ring)

theorem le_middle (h : IsSquare G.toPFun L A B C D) :
    L ≤ G.d (surf G A B C D 0 (1 / 2)) (surf G A B C D 1 (1 / 2)) := by
  have hL := h.nonneg
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hl := h.near_surf (left_mem_Icc.2 zero_le_one) hm
  have hr := h.near_surf (right_mem_Icc.2 zero_le_one) hm
  have half : ∀ {u v m : P}, G.d u v = L → G.d u m ^ 2 ≤ (L / 2) ^ 2 → G.d v m ^ 2 ≤ (L / 2) ^ 2 →
      G.d u m = 1 / 2 * L ∧ G.d m v = (1 - 1 / 2) * L := fun {u v m} huv hu hv => by
    have h₁ := le_of_sq_le_sq hu (by positivity)
    have h₂ := le_of_sq_le_sq hv (by positivity)
    have h₃ := G.d_triangle u m v
    rw [G.d_comm v m] at h₂
    constructor <;> linarith
  obtain ⟨l₁, l₂⟩ := half h.da (hl.d.trans_eq (by ring)) (hl.a.trans_eq (by ring))
  obtain ⟨r₁, r₂⟩ := half (G.d_comm B C ▸ h.bc) (hr.c.trans_eq (by ring)) (hr.b.trans_eq (by ring))
  exact h.rotate.rotate.rotate.le_ruling (by norm_num) l₁ l₂ r₁ r₂

theorem le_middle_sq (h : IsSquare G.toPFun L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (surf G A B C D x (1 / 2)) (surf G A B C D x' (1 / 2)) ^ 2 := by
  wlog hle : x ≤ x' generalizing x x'
  · rw [G.d_comm, ← neg_sub, neg_sq]
    exact this hx' hx (not_le.1 hle).le
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₀ := surf_lipschitz h.ab.le h.bc.le h.cd.le h.da.le (left_mem_Icc.2 zero_le_one) hm hx hm
  have h₁ := surf_lipschitz h.ab.le h.bc.le h.cd.le h.da.le hx' hm (right_mem_Icc.2 zero_le_one) hm
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx.1])] at h₀
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx'.2])] at h₁
  have t₁ := G.d_triangle (surf G A B C D 0 (1 / 2)) (surf G A B C D x (1 / 2)) (surf G A B C D 1 (1 / 2))
  have t₂ := G.d_triangle (surf G A B C D x (1 / 2)) (surf G A B C D x' (1 / 2)) (surf G A B C D 1 (1 / 2))
  have := pow_le_pow_left₀ (mul_nonneg h.nonneg (sub_nonneg.2 hle))
    (show L * (x' - x) ≤ G.d (surf G A B C D x (1 / 2)) (surf G A B C D x' (1 / 2)) by linarith [h.le_middle]) 2
  linarith

theorem le_column (h : IsSquare G.toPFun L A B C D) {p : P} {ξ η x y : ℝ} (hp : Near G.toPFun L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (surf G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (surf G A B C D x y) p ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have col : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      G.d (surf G A B C D x s) (surf G A B C D x t) = |s - t| * L := fun hs ht => by
    rw [surf, surf, G.d_geo_geo _ _ hs ht, h.ruling hx]
  rcases h.nonneg.eq_or_lt with rfl | hL
  · simpa using sq_nonneg _
  obtain ⟨e, he, s, hs, h₁, h₂, h₃, hid⟩ : ∃ e ∈ Icc (0 : ℝ) 1, ∃ s ≥ 0, |y - 1 / 2| = s ∧ |1 / 2 - e| = 1 / 2 ∧
      |y - e| = s + 1 / 2 ∧
      (s + 1 / 2) * (1 / 2 - η) ^ 2 = (y - η) ^ 2 / 2 + s * (e - η) ^ 2 - s * (s + 1 / 2) / 2 := by
    rcases le_total y (1 / 2) with hle | hle
    · refine ⟨1, right_mem_Icc.2 zero_le_one, 1 / 2 - y, by linarith, ?_, by norm_num, ?_, by ring⟩
      · rw [abs_of_nonpos (by linarith), neg_sub]
      · rw [abs_of_nonpos (by linarith [hy.2])]; ring
    · refine ⟨0, left_mem_Icc.2 zero_le_one, y - 1 / 2, by linarith, abs_of_nonneg (by linarith), by norm_num, ?_,
        by ring⟩
      rw [abs_of_nonneg (by linarith [hy.1])]; ring
  have key := cn_inequality_stewart G.toPFun (col hy hm) (col hm he) (by rw [col hy he, h₁, h₂, h₃]; ring) p
  rw [h₁, h₂] at key
  have key' : (s + 1 / 2) * G.d (surf G A B C D x (1 / 2)) p ^ 2 ≤ G.d (surf G A B C D x y) p ^ 2 / 2 +
      s * G.d (surf G A B C D x e) p ^ 2 - s * (s + 1 / 2) * L ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) hL
  have h₄ := mul_le_mul_of_nonneg_left (h.surf_le hp hx he) hs
  have h₅ := mul_le_mul_of_nonneg_left hmid (show 0 ≤ s + 1 / 2 by linarith)
  have h₆ := congrArg (L ^ 2 * ·) hid
  beta_reduce at h₆
  linarith

theorem le_surf (h : IsSquare G.toPFun L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤ G.d (surf G A B C D x y) (surf G A B C D x' y') ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine h.le_column (h.near_surf hx' hy') hx hy ?_
  have := h.le_column (h.near_surf hx hm) hx' hy' (by simpa using h.le_middle_sq hx' hx)
  rw [G.d_comm]
  linarith

theorem surf_sq_eq (h : IsSquare G.toPFun L A B C D) {p : P} {ξ η x y : ℝ} (hp : Near G.toPFun L A B C D p ξ η)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (surf G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.surf_le hp hx hy) ((h.le_surf hx hy hξ hη).trans (pow_le_pow_left₀ (G.d_nonneg _ _) ?_ 2))
  have h0 : G.d (surf G A B C D ξ η) p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h.surf_le hp hξ hη) (sq_nonneg _))
  have := G.d_triangle (surf G A B C D x y) p (surf G A B C D ξ η)
  rwa [G.d_comm p, h0, add_zero] at this

end IsSquare

end Ruled

end AbcFoundations
