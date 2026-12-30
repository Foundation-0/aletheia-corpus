module

public import AbcConjecture.Foundations.Spectral.Blowup

@[expose] public section

open Set

namespace AbcFoundations

namespace Ruled
variable {P : Type}

theorem cn_inequality_stewart (F : PFun P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q) (h : F.d x v = p + q)
    (z : P) : (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp : 0 ≤ p := h₁ ▸ F.d_nonneg _ _
  have hq : 0 ≤ q := h₂ ▸ F.d_nonneg _ _
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 (by linarith)⟩
  have key := F.cn (x := x) (v := v) (c := c) hr (by rw [h₁, h]; field_simp)
    (by rw [h₂, h]; field_simp; ring) z
  have := mul_le_mul_of_nonneg_left key h0.le
  refine this.trans_eq ?_
  rw [h]
  field_simp
  ring

structure IsSquare (F : PFun P) (L : ℝ) (A B C D : P) : Prop where
  ab : F.d A B = L
  bc : F.d B C = L
  cd : F.d C D = L
  da : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  bd : F.d B D ^ 2 = 2 * L ^ 2

theorem isSquare_of_le (F : PFun P) {L : ℝ} {A B C D : P} (ab : F.d A B ≤ L) (bc : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (da : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) : IsSquare F L A B C D := by
  have hL : 0 ≤ L := (F.d_nonneg _ _).trans ab
  have hq := F.quad A B C D
  have hs : 8 * L ^ 2 ≤ (F.d A C + F.d B D) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, show (2 : ℝ) ^ 2 * 2 = 8 by norm_num] at this
  have h1 := pow_le_pow_left₀ (F.d_nonneg _ _) ab 2
  have h2 := pow_le_pow_left₀ (F.d_nonneg _ _) bc 2
  have h3 := pow_le_pow_left₀ (F.d_nonneg _ _) cd 2
  have h4 := pow_le_pow_left₀ (F.d_nonneg _ _) da 2
  have hd : (F.d A C - F.d B D) ^ 2 ≤ 0 := by nlinarith
  have he : F.d A C = F.d B D := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg _)))
  rw [he] at hq hs
  have side : ∀ {s : ℝ}, 0 ≤ s → s ≤ L → L ^ 2 ≤ s ^ 2 → s = L := fun h0 h1 h2 =>
    le_antisymm h1 (le_of_sq_le_sq h2 h0)
  refine ⟨side (F.d_nonneg _ _) ab ?_, side (F.d_nonneg _ _) bc ?_, side (F.d_nonneg _ _) cd ?_,
    side (F.d_nonneg _ _) da ?_, ?_, ?_⟩
  all_goals try rw [he]
  all_goals nlinarith

namespace IsSquare
variable {F : PFun P} {G : GeoPFun P} {L : ℝ} {A B C D : P}

theorem nonneg (h : IsSquare F L A B C D) : 0 ≤ L := h.ab ▸ F.d_nonneg _ _

theorem rotate (h : IsSquare F L A B C D) : IsSquare F L B C D A :=
  ⟨h.bc, h.cd, h.da, h.ab, h.bd, F.d_comm A C ▸ h.ac⟩

theorem reflect (h : IsSquare F L A B C D) : IsSquare F L B A D C :=
  ⟨F.d_comm A B ▸ h.ab, F.d_comm D A ▸ h.da, F.d_comm C D ▸ h.cd, F.d_comm B C ▸ h.bc, h.bd, h.ac⟩

theorem le_mid (h : IsSquare G.toPFun L A B C D) : L ^ 2 / 2 ≤ G.d (G.geo A C (1 / 2)) B ^ 2 := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h₁, h₂⟩ := G.geo_spec A C _ hr
  have hD := G.cn hr h₁ h₂ D
  have ht := G.d_triangle B (G.geo A C (1 / 2)) D
  rw [G.d_comm A D, h.da, h.cd, h.ac] at hD
  rw [G.d_comm B (G.geo A C (1 / 2))] at ht
  have := pow_le_pow_left₀ (G.d_nonneg _ _) ht 2
  rw [h.bd] at this
  nlinarith [sq_nonneg (G.d (G.geo A C (1 / 2)) B - G.d (G.geo A C (1 / 2)) D)]

theorem le_diag (h : IsSquare G.toPFun L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.geo A C t) B := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hL := h.nonneg
  rcases hL.eq_or_lt with rfl | hL'
  · simpa using G.d_nonneg _ _
  have he : 0 < G.d A C := by
    refine (G.d_nonneg _ _).lt_of_ne' fun h0 => ?_
    have := h.ac
    rw [h0] at this
    nlinarith
  have e₁ : G.d (G.geo A C t) (G.geo A C (1 / 2)) = (1 / 2 - t) * G.d A C := by
    rw [G.d_geo_geo A C ht hr, abs_of_nonpos (by linarith), neg_sub]
  have key := cn_inequality_stewart G.toPFun e₁ (G.geo_spec A C _ hr).2 (by rw [(G.geo_spec A C t ht).2]; ring) B
  rw [G.d_comm C B, h.bc] at key
  have hm := mul_le_mul_of_nonneg_left h.le_mid (show 0 ≤ 1 - t by linarith)
  have key' : (1 - t) * G.d (G.geo A C (1 / 2)) B ^ 2 ≤ G.d (G.geo A C t) B ^ 2 / 2 + (1 / 2 - t) * L ^ 2 -
      (1 / 2 - t) * (1 - t) * G.d A C ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) he
  rw [h.ac] at key'
  refine le_of_sq_le_sq ?_ (G.d_nonneg _ _)
  nlinarith [sq_nonneg (t * L)]

theorem le_corner (h : IsSquare G.toPFun L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r) (h₁ : G.d A u = r * L)
    (h₂ : G.d u B = (1 - r) * L) : L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.nonneg
  have key : ∀ t, 0 < t → t ≤ 1 / 2 → L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := fun t h0 h1 => by
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le, by linarith⟩
    have hcn := G.cn ht (G.geo_spec A C t ht).1 (G.geo_spec A C t ht).2 u
    have htr := G.d_triangle (G.geo A C t) u B
    have hB := h.le_diag h0.le h1
    rw [h₁, h.ac, G.d_comm C u] at hcn
    have hu : (r - t) * L ≤ G.d (G.geo A C t) u := by linarith
    have := mul_le_mul_of_nonneg_left hu (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [sq_nonneg (G.d (G.geo A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < 2 * L ^ 2 + 1 := by positivity
  refine (key (min (1 / 2) (ε / (2 * L ^ 2 + 1))) (by positivity) (min_le_left ..)).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith

theorem le_ruling (h : IsSquare G.toPFun L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1) (z₁ : G.d A z = r * L)
    (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L) (u₂ : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have hz := h.reflect.le_corner (u := z) (r := 1 - r) (by linarith) (G.d_comm z B ▸ z₂)
    (by rw [G.d_comm, z₁]; ring)
  have hu := h.rotate.rotate.le_corner (u := u) (r := 1 - r) (by linarith) (G.d_comm u C ▸ u₂)
    (by rw [G.d_comm, u₁]; ring)
  have hq := G.quad A z u D
  rw [z₁, G.d_comm u D, u₁, h.da, G.d_comm A u] at hq
  refine le_of_sq_le_sq ?_ (G.d_nonneg _ _)
  nlinarith

end IsSquare

end Ruled

end AbcFoundations
