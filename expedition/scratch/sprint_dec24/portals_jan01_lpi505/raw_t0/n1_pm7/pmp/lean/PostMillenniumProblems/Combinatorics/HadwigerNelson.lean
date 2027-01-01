/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Hadwiger-Nelson Problem (Problem 13)

Formalizes the unit-distance graph on `ℝ × ℝ`, `IsUnitDistColoring`,
`HadwigerNelsonChromaticNumber`, and proves (`sorry`-free):
1. `not_two_colorable`: `ℝ²` cannot be 2-colored without a monochromatic unit-distance pair
   (witnessed by the equilateral triangle `(0, 0)`, `(1, 0)`, `(1/2, √3 / 2)`).
-/

namespace PostMillenniumProblems.Combinatorics

/-- Two points in `ℝ × ℝ` are at Euclidean distance `1`. -/
def unitDist (p q : ℝ × ℝ) : Prop :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1

/-- A `k`-coloring of `ℝ × ℝ` with no monochromatic unit-distance pair. -/
def IsUnitDistColoring (k : ℕ) (c : ℝ × ℝ → Fin k) : Prop :=
  ∀ p q : ℝ × ℝ, unitDist p q → c p ≠ c q

/-- `k` is the chromatic number of the unit-distance graph of `ℝ²`. -/
def HadwigerNelsonChromaticNumber (k : ℕ) : Prop :=
  (∃ c : ℝ × ℝ → Fin k, IsUnitDistColoring k c) ∧
  (∀ m < k, ¬ ∃ c : ℝ × ℝ → Fin m, IsUnitDistColoring m c)

/-- **Lower bound `χ(ℝ², 1) ≥ 3`:** the unit-distance graph of `ℝ²` is not 2-colorable,
witnessed by the unit equilateral triangle `(0, 0)`, `(1, 0)`, `(1/2, √3 / 2)`. -/
theorem not_two_colorable :
    ¬ ∃ c : ℝ × ℝ → Fin 2, IsUnitDistColoring 2 c := by
  rintro ⟨c, hc⟩
  let p₁ : ℝ × ℝ := (0, 0)
  let p₂ : ℝ × ℝ := (1, 0)
  let p₃ : ℝ × ℝ := (1 / 2, Real.sqrt 3 / 2)
  have h12 : unitDist p₁ p₂ := by unfold unitDist; norm_num
  have h13 : unitDist p₁ p₃ := by
    unfold unitDist
    simp only [p₁, p₃]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h23 : unitDist p₂ p₃ := by
    unfold unitDist
    simp only [p₂, p₃]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hc12 : c p₁ ≠ c p₂ := hc p₁ p₂ h12
  have hc13 : c p₁ ≠ c p₃ := hc p₁ p₃ h13
  have hc23 : c p₂ ≠ c p₃ := hc p₂ p₃ h23
  omega

/-- **Lower bound `χ(ℝ², 1) ≥ 4` (Moser spindle):** the unit-distance graph of `ℝ²` is not
3-colorable, witnessed by the 7-vertex, 11-edge Moser spindle. -/
theorem not_three_colorable :
    ¬ ∃ c : ℝ × ℝ → Fin 3, IsUnitDistColoring 3 c := by
  rintro ⟨c, hc⟩
  let cosT : ℝ := 5 / 6
  let sinT : ℝ := Real.sqrt 11 / 6
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs : cosT ^ 2 + sinT ^ 2 = 1 := by
    simp only [cosT, sinT]; nlinarith
  let rot : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1 * cosT - p.2 * sinT, p.1 * sinT + p.2 * cosT)
  have hrot_dist : ∀ p q : ℝ × ℝ, unitDist p q → unitDist (rot p) (rot q) := by
    intro p q hpq
    unfold unitDist at hpq ⊢
    simp only [rot]
    nlinarith
  let p0 : ℝ × ℝ := (0, 0)
  let p1 : ℝ × ℝ := (1, 0)
  let p2 : ℝ × ℝ := (1 / 2, Real.sqrt 3 / 2)
  let p3 : ℝ × ℝ := (3 / 2, Real.sqrt 3 / 2)
  have hp01 : unitDist p0 p1 := by unfold unitDist; norm_num
  have hp02 : unitDist p0 p2 := by unfold unitDist; simp only [p0, p2]; nlinarith
  have hp12 : unitDist p1 p2 := by unfold unitDist; simp only [p1, p2]; nlinarith
  have hp13 : unitDist p1 p3 := by unfold unitDist; simp only [p1, p3]; nlinarith
  have hp23 : unitDist p2 p3 := by unfold unitDist; simp only [p2, p3]; norm_num
  have hq01 : unitDist p0 (rot p1) := by
    have : rot p0 = p0 := by simp [rot, p0]
    rw [← this]; exact hrot_dist p0 p1 hp01
  have hq02 : unitDist p0 (rot p2) := by
    have : rot p0 = p0 := by simp [rot, p0]
    rw [← this]; exact hrot_dist p0 p2 hp02
  have hq12 : unitDist (rot p1) (rot p2) := hrot_dist p1 p2 hp12
  have hq13 : unitDist (rot p1) (rot p3) := hrot_dist p1 p3 hp13
  have hq23 : unitDist (rot p2) (rot p3) := hrot_dist p2 p3 hp23
  have hp3q3 : unitDist p3 (rot p3) := by
    unfold unitDist
    simp only [rot, p3, cosT, sinT]
    nlinarith
  have c01 := hc _ _ hp01
  have c02 := hc _ _ hp02
  have c12 := hc _ _ hp12
  have c13 := hc _ _ hp13
  have c23 := hc _ _ hp23
  have d01 := hc _ _ hq01
  have d02 := hc _ _ hq02
  have d12 := hc _ _ hq12
  have d13 := hc _ _ hq13
  have d23 := hc _ _ hq23
  have cpq := hc _ _ hp3q3
  omega

/-- Any `k` realizing `HadwigerNelsonChromaticNumber k` satisfies `4 ≤ k`. -/
theorem four_le_of_HadwigerNelsonChromaticNumber {k : ℕ}
    (hk : HadwigerNelsonChromaticNumber k) : 4 ≤ k := by
  by_contra hlt
  have hle : k ≤ 3 := by omega
  obtain ⟨c, hc⟩ := hk.1
  apply not_three_colorable
  refine ⟨fun p => Fin.castLE hle (c p), fun p q hpq h_eq => ?_⟩
  exact hc p q hpq (Fin.ext (by simpa using congrArg Fin.val h_eq))

private noncomputable def hexSide : ℝ := 9 / 20

private noncomputable def latCenter (i j : ℤ) : ℝ × ℝ :=
  ((i : ℝ) * (Real.sqrt 3 * hexSide) + (j : ℝ) * (Real.sqrt 3 * hexSide / 2),
   (j : ℝ) * (3 * hexSide / 2))

private noncomputable def distSq (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private lemma hex_quadrant {s r3 dx dy : ℝ} (hs : 0 ≤ s) (hr3 : r3 ^ 2 = 3)
    (h1 : s ^ 2 < dx ^ 2 + dy ^ 2) (h2 : dx ≤ r3 * s / 2) (h3 : dy ≤ 3 * s / 4)
    (h4 : 0 ≤ dx) (h5 : 0 ≤ dy) :
    (dx - r3 * s / 2) ^ 2 + (dy - 3 * s / 2) ^ 2 ≤ s ^ 2 := by
  have hdx_lo : s / 2 < dx := by nlinarith
  have hdy_lo : s / 2 < dy := by nlinarith
  nlinarith [sq_nonneg (dx - r3 * s / 2), sq_nonneg (dy - 3 * s / 4)]

private lemma hex_covering (p : ℝ × ℝ) :
    ∃ ij : ℤ × ℤ, distSq p (latCenter ij.1 ij.2) ≤ hexSide ^ 2 := by
  let s := hexSide
  have hs : 0 < s := by norm_num [s, hexSide]
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let j0 : ℤ := round (2 * p.2 / (3 * s))
  let dy : ℝ := p.2 - (j0 : ℝ) * (3 * s / 2)
  have hdy : |dy| ≤ 3 * s / 4 := by
    have h := abs_sub_round (2 * p.2 / (3 * s))
    have h_eq : dy = (3 * s / 2) * (2 * p.2 / (3 * s) - (j0 : ℝ)) := by
      simp only [dy]; field_simp
    rw [h_eq, abs_mul, abs_of_nonneg (by linarith)]
    linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 3 * s / 2)]
  let i0 : ℤ := round (p.1 / (Real.sqrt 3 * s) - (j0 : ℝ) / 2)
  let dx : ℝ := p.1 - ((i0 : ℝ) * (Real.sqrt 3 * s) + (j0 : ℝ) * (Real.sqrt 3 * s / 2))
  have hdx : |dx| ≤ Real.sqrt 3 * s / 2 := by
    have h := abs_sub_round (p.1 / (Real.sqrt 3 * s) - (j0 : ℝ) / 2)
    have h_eq : dx = (Real.sqrt 3 * s) * (p.1 / (Real.sqrt 3 * s) - (j0 : ℝ) / 2 - (i0 : ℝ)) := by
      simp only [dx]; field_simp; ring
    rw [h_eq, abs_mul, abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.sqrt 3 * s)]
  by_cases h0 : distSq p (latCenter i0 j0) ≤ s ^ 2
  · exact ⟨(i0, j0), h0⟩
  · push Not at h0
    unfold distSq latCenter at h0
    have h0' : s ^ 2 < dx ^ 2 + dy ^ 2 := h0
    have hdx2 : dx ^ 2 ≤ 3 * s ^ 2 / 4 := by
      rw [← sq_abs dx]; nlinarith [abs_nonneg dx]
    have hdy2 : dy ^ 2 ≤ 9 * s ^ 2 / 16 := by
      rw [← sq_abs dy]; nlinarith [abs_nonneg dy]
    rcases le_or_gt 0 dx with hdx_pos | hdx_neg <;> rcases le_or_gt 0 dy with hdy_pos | hdy_neg
    · refine ⟨(i0, j0 + 1), ?_⟩
      unfold distSq latCenter
      have h_eq1 : p.1 - ((i0 : ℝ) * (Real.sqrt 3 * s) + ((j0 + 1 : ℤ) : ℝ) * (Real.sqrt 3 * s / 2)) =
          dx - Real.sqrt 3 * s / 2 := by simp only [dx]; push_cast; ring
      have h_eq2 : p.2 - ((j0 + 1 : ℤ) : ℝ) * (3 * s / 2) = dy - 3 * s / 2 := by
        simp only [dy]; push_cast; ring
      rw [h_eq1, h_eq2]
      have hdx_hi : dx ≤ Real.sqrt 3 * s / 2 := le_trans (le_abs_self _) hdx
      have hdy_hi : dy ≤ 3 * s / 4 := le_trans (le_abs_self _) hdy
      have hdx_lo : s / 2 < dx := by nlinarith
      have hdy_lo : s / 2 < dy := by nlinarith
      nlinarith [sq_nonneg (dx - Real.sqrt 3 * s / 2), sq_nonneg (dy - 3 * s / 4)]
    · refine ⟨(i0 + 1, j0 - 1), ?_⟩
      unfold distSq latCenter
      have h_eq1 : p.1 - (((i0 + 1 : ℤ) : ℝ) * (Real.sqrt 3 * s) + ((j0 - 1 : ℤ) : ℝ) * (Real.sqrt 3 * s / 2)) =
          dx - Real.sqrt 3 * s / 2 := by simp only [dx]; push_cast; ring
      have h_eq2 : p.2 - ((j0 - 1 : ℤ) : ℝ) * (3 * s / 2) = dy + 3 * s / 2 := by
        simp only [dy]; push_cast; ring
      rw [h_eq1, h_eq2]
      have hdx_hi : dx ≤ Real.sqrt 3 * s / 2 := le_trans (le_abs_self _) hdx
      have hdy_lo : -(3 * s / 4) ≤ dy := by linarith [neg_abs_le dy]
      have hdx_lo : s / 2 < dx := by nlinarith
      have hdy_hi : dy < -s / 2 := by nlinarith
      nlinarith [sq_nonneg (dx - Real.sqrt 3 * s / 2), sq_nonneg (dy + 3 * s / 4)]
    · refine ⟨(i0 - 1, j0 + 1), ?_⟩
      unfold distSq latCenter
      have h_eq1 : p.1 - (((i0 - 1 : ℤ) : ℝ) * (Real.sqrt 3 * s) + ((j0 + 1 : ℤ) : ℝ) * (Real.sqrt 3 * s / 2)) =
          -((-dx) - Real.sqrt 3 * s / 2) := by
        rw [Int.cast_sub, Int.cast_add, Int.cast_one]; dsimp only [dx]; ring
      have h_eq2 : p.2 - ((j0 + 1 : ℤ) : ℝ) * (3 * s / 2) = dy - 3 * s / 2 := by
        rw [Int.cast_add, Int.cast_one]; dsimp only [dy]; ring
      rw [h_eq1, h_eq2, neg_sq]
      exact hex_quadrant (le_of_lt hs) h3sq (by linarith) (by linarith [neg_abs_le dx])
        (le_trans (le_abs_self _) hdy) (by linarith) hdy_pos
    · refine ⟨(i0, j0 - 1), ?_⟩
      unfold distSq latCenter
      have h_eq1 : p.1 - ((i0 : ℝ) * (Real.sqrt 3 * s) + ((j0 - 1 : ℤ) : ℝ) * (Real.sqrt 3 * s / 2)) =
          -((-dx) - Real.sqrt 3 * s / 2) := by
        rw [Int.cast_sub, Int.cast_one]; dsimp only [dx]; ring
      have h_eq2 : p.2 - ((j0 - 1 : ℤ) : ℝ) * (3 * s / 2) = -((-dy) - 3 * s / 2) := by
        rw [Int.cast_sub, Int.cast_one]; dsimp only [dy]; ring
      rw [h_eq1, h_eq2, neg_sq, neg_sq]
      exact hex_quadrant (le_of_lt hs) h3sq (by linarith) (by linarith [neg_abs_le dx])
        (by linarith [neg_abs_le dy]) (by linarith) (by linarith)

private lemma lat_same_color_dist_gt {i₁ j₁ i₂ j₂ : ℤ}
    (hne : (i₁, j₁) ≠ (i₂, j₂))
    (hcol : (i₁ + 3 * j₁) % 7 = (i₂ + 3 * j₂) % 7) :
    (1701 : ℝ) / 400 ≤ distSq (latCenter i₁ j₁) (latCenter i₂ j₂) := by
  let a : ℤ := i₁ - i₂
  let b : ℤ := j₁ - j₂
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext <;> omega
  have hdiv : (7 : ℤ) ∣ a + 3 * b := by
    have : (a + 3 * b) % 7 = 0 := by omega
    exact Int.dvd_of_emod_eq_zero this
  obtain ⟨m, hm⟩ := hdiv
  have ha : a = 7 * m - 3 * b := by omega
  have h_norm : (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 ≥ 7 := by
    have hm_ne_or_b : m ≠ 0 ∨ b ≠ 0 := by
      rcases hab_ne with ha0 | hb0
      · by_cases hm0 : m = 0
        · right; omega
        · exact Or.inl hm0
      · exact Or.inr hb0
    have h_int : 7 ≤ a ^ 2 + a * b + b ^ 2 := by
      rw [ha]
      have h_id : (7 * m - 3 * b) ^ 2 + (7 * m - 3 * b) * b + b ^ 2 =
          7 * (7 * m ^ 2 - 5 * m * b + b ^ 2) := by ring
      rw [h_id]
      rcases eq_or_ne m 0 with rfl | hm0
      · have hb0 : b ≠ 0 := by rcases hm_ne_or_b with h | h <;> [exact absurd rfl h; exact h]
        have : 1 ≤ b ^ 2 := by
          have : b ≤ -1 ∨ 1 ≤ b := by omega
          rcases this with h | h <;> nlinarith
        linarith
      · have hm1 : 1 ≤ m ^ 2 := by
          have : m ≤ -1 ∨ 1 ≤ m := by omega
          rcases this with h | h <;> nlinarith
        have h_id2 : 4 * (7 * m ^ 2 - 5 * m * b + b ^ 2) =
            (2 * b - 5 * m) ^ 2 + 3 * m ^ 2 := by ring
        have h_sq : 0 ≤ (2 * b - 5 * m) ^ 2 := sq_nonneg _
        have h_pos : 1 ≤ 7 * m ^ 2 - 5 * m * b + b ^ 2 := by omega
        linarith
    exact_mod_cast h_int
  unfold distSq latCenter
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h_eq : ((i₁ : ℝ) * (Real.sqrt 3 * hexSide) + (j₁ : ℝ) * (Real.sqrt 3 * hexSide / 2) -
      ((i₂ : ℝ) * (Real.sqrt 3 * hexSide) + (j₂ : ℝ) * (Real.sqrt 3 * hexSide / 2))) ^ 2 +
      ((j₁ : ℝ) * (3 * hexSide / 2) - (j₂ : ℝ) * (3 * hexSide / 2)) ^ 2 =
      3 * hexSide ^ 2 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) := by
    simp only [a, b]; push_cast
    nlinarith
  rw [h_eq]
  have hs2 : hexSide ^ 2 = 81 / 400 := by norm_num [hexSide]
  rw [hs2]
  nlinarith

/-- **Upper bound `χ(ℝ², 1) ≤ 7`:** the unit-distance graph of `ℝ²` is 7-colorable
via a 7-coloring of the hexagonal Voronoi lattice with side length `9 / 20`. -/
theorem seven_colorable :
    ∃ c : ℝ × ℝ → Fin 7, IsUnitDistColoring 7 c := by
  let pick : ℝ × ℝ → ℤ × ℤ := fun p => Classical.choose (hex_covering p)
  have hpick : ∀ p, distSq p (latCenter (pick p).1 (pick p).2) ≤ hexSide ^ 2 :=
    fun p => Classical.choose_spec (hex_covering p)
  let c : ℝ × ℝ → Fin 7 := fun p =>
    ⟨(((pick p).1 + 3 * (pick p).2) % 7).toNat, by
      have h0 : 0 ≤ ((pick p).1 + 3 * (pick p).2) % 7 := Int.emod_nonneg _ (by omega)
      have h7 : ((pick p).1 + 3 * (pick p).2) % 7 < 7 := Int.emod_lt_of_pos _ (by omega)
      omega⟩
  refine ⟨c, fun p q hpq hc => ?_⟩
  have hcol : ((pick p).1 + 3 * (pick p).2) % 7 = ((pick q).1 + 3 * (pick q).2) % 7 := by
    have hv := congrArg Fin.val hc
    simp only [c] at hv
    have hp0 : 0 ≤ ((pick p).1 + 3 * (pick p).2) % 7 := Int.emod_nonneg _ (by omega)
    have hq0 : 0 ≤ ((pick q).1 + 3 * (pick q).2) % 7 := Int.emod_nonneg _ (by omega)
    omega
  by_cases hsame : pick p = pick q
  · have hp : distSq p (latCenter (pick p).1 (pick p).2) ≤ hexSide ^ 2 := hpick p
    have hq : distSq q (latCenter (pick p).1 (pick p).2) ≤ hexSide ^ 2 := by
      rw [hsame]; exact hpick q
    unfold unitDist at hpq
    unfold distSq at hp hq
    have hs : hexSide = 9 / 20 := rfl
    rw [hs] at hp hq
    nlinarith [sq_nonneg (p.1 + q.1 - 2 * (latCenter (pick p).1 (pick p).2).1),
      sq_nonneg (p.2 + q.2 - 2 * (latCenter (pick p).1 (pick p).2).2)]
  · have h_lat : (1701 : ℝ) / 400 ≤ distSq (latCenter (pick p).1 (pick p).2) (latCenter (pick q).1 (pick q).2) :=
      lat_same_color_dist_gt hsame hcol
    have hp := hpick p
    have hq := hpick q
    unfold unitDist at hpq
    unfold distSq at hp hq h_lat
    have hs : hexSide = 9 / 20 := rfl
    rw [hs] at hp hq
    let c1 := latCenter (pick p).1 (pick p).2
    let c2 := latCenter (pick q).1 (pick q).2
    nlinarith [sq_nonneg ((c1.1 - p.1) - (p.1 - q.1)), sq_nonneg ((p.1 - q.1) - (q.1 - c2.1)),
      sq_nonneg ((q.1 - c2.1) - (c1.1 - p.1)),
      sq_nonneg ((c1.2 - p.2) - (p.2 - q.2)), sq_nonneg ((p.2 - q.2) - (q.2 - c2.2)),
      sq_nonneg ((q.2 - c2.2) - (c1.2 - p.2))]

/-- Any `k` realizing `HadwigerNelsonChromaticNumber k` satisfies `k ≤ 7`. -/
theorem le_seven_of_HadwigerNelsonChromaticNumber {k : ℕ}
    (hk : HadwigerNelsonChromaticNumber k) : k ≤ 7 := by
  by_contra hgt
  have hlt : 7 < k := by omega
  exact hk.2 7 hlt seven_colorable

/-- Combined Hadwiger-Nelson bracket: `4 ≤ k ≤ 7`. -/
theorem four_le_and_le_seven {k : ℕ}
    (hk : HadwigerNelsonChromaticNumber k) : 4 ≤ k ∧ k ≤ 7 :=
  ⟨four_le_of_HadwigerNelsonChromaticNumber hk, le_seven_of_HadwigerNelsonChromaticNumber hk⟩

/-- Bridge for finite 5-chromatic unit-distance graphs (such as de Grey's 1581-vertex
graph): if a finite configuration `f : Fin m → ℝ × ℝ` has no proper 4-coloring under
`unitDist`, then any `k` realizing `HadwigerNelsonChromaticNumber k` satisfies `5 ≤ k`. -/
theorem five_le_of_finite_non_four_colorable {m k : ℕ} (f : Fin m → ℝ × ℝ)
    (hnf : ¬ ∃ c : Fin m → Fin 4, ∀ i j : Fin m, unitDist (f i) (f j) → c i ≠ c j)
    (hk : HadwigerNelsonChromaticNumber k) : 5 ≤ k := by
  by_contra hlt
  have hk4 : k ≤ 4 := by omega
  obtain ⟨c, hc⟩ := hk.1
  apply hnf
  refine ⟨fun i => Fin.castLE hk4 (c (f i)), fun i j hij heq => ?_⟩
  exact hc (f i) (f j) hij (Fin.castLE_injective hk4 heq)

/-- A literal `(v, b)` asserts that variable `v` has truth value `b`. -/
abbrev SatLit := ℕ × Bool

/-- A clause is a disjunction of literals. -/
abbrev SatClause := List SatLit

/-- A CNF formula is a conjunction of clauses. -/
abbrev SatCNF := List SatClause

/-- Evaluate a literal under an assignment `σ`. -/
def evalSatLit (σ : ℕ → Bool) (l : SatLit) : Bool :=
  σ l.1 == l.2

/-- Evaluate a clause under an assignment `σ`. -/
def evalSatClause (σ : ℕ → Bool) (c : SatClause) : Bool :=
  c.any (evalSatLit σ)

/-- Evaluate a CNF formula under an assignment `σ`. -/
def evalSatCNF (σ : ℕ → Bool) (F : SatCNF) : Bool :=
  F.all (evalSatClause σ)

/-- Check if a partial assignment `a` (list of `(var, val)`) is consistent with `σ`. -/
def assignAgrees (σ : ℕ → Bool) (a : List SatLit) : Bool :=
  a.all (evalSatLit σ)

/-- Status of a clause under a partial assignment `a`:
`none` if already satisfied, `some []` if falsified (conflict),
`some [l]` if unit, or `some (_ :: _ :: _)` if unresolved. -/
def reduceClause (a : List SatLit) : SatClause → Option SatClause
  | [] => some []
  | l :: ls =>
    if a.any (fun p => p.1 == l.1 && p.2 == l.2) then none
    else if a.any (fun p => p.1 == l.1 && p.2 != l.2) then reduceClause a ls
    else match reduceClause a ls with
      | none => none
      | some rest => some (l :: rest)

private lemma reduceClause_sound {σ : ℕ → Bool} {a : List SatLit} {c : SatClause}
    (ha : assignAgrees σ a = true) (hc : evalSatClause σ c = true) :
    reduceClause a c = none ∨ ∃ r, reduceClause a c = some r ∧ evalSatClause σ r = true := by
  induction c with
  | nil => simp [evalSatClause] at hc
  | cons l ls ih =>
    simp only [evalSatClause, List.any_cons, Bool.or_eq_true] at hc
    simp only [reduceClause]
    split_ifs with h1 h2
    · left; rfl
    · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
      obtain ⟨p, hp, hp1, hp2⟩ := h2
      simp only [assignAgrees, List.all_eq_true] at ha
      have hpa := ha p hp
      simp only [evalSatLit, beq_iff_eq] at hpa
      rcases hc with hl | hls
      · simp only [evalSatLit, beq_iff_eq] at hl
        rw [hp1] at hpa
        exact absurd (hpa.symm.trans hl) hp2
      · exact ih hls
    · cases hrec : reduceClause a ls with
      | none => left; rfl
      | some rest =>
        right
        refine ⟨l :: rest, rfl, ?_⟩
        simp only [evalSatClause, List.any_cons, Bool.or_eq_true]
        rcases hc with hl | hls
        · left; exact hl
        · right
          rcases ih hls with hnone | ⟨r', hr', hev⟩
          · rw [hnone] at hrec; cases hrec
          · rw [hr'] at hrec; cases hrec; exact hev

/-- One RUP propagation pass over `F` under partial assignment `a`:
returns `none` if a conflict (`some []`) is found, `some a'` if a unit literal was added,
or `some a` if no unit clause was found. -/
def rupPass (a : List SatLit) : SatCNF → Option (List SatLit)
  | [] => some a
  | c :: cs =>
    match reduceClause a c with
    | some [] => none
    | some [l] => rupPass (l :: a) cs
    | _ => rupPass a cs

private lemma rupPass_sound {σ : ℕ → Bool} {a : List SatLit} {F : SatCNF}
    (ha : assignAgrees σ a = true) (hF : evalSatCNF σ F = true) :
    ∃ a', rupPass a F = some a' ∧ assignAgrees σ a' = true := by
  induction F generalizing a with
  | nil => exact ⟨a, rfl, ha⟩
  | cons c cs ih =>
    simp only [evalSatCNF, List.all_cons, Bool.and_eq_true] at hF
    simp only [rupPass]
    rcases reduceClause_sound ha hF.1 with hnone | ⟨r, hr, hev⟩
    · rw [hnone]; exact ih ha hF.2
    · rw [hr]
      cases r with
      | nil => simp [evalSatClause] at hev
      | cons l ls =>
        cases ls with
        | nil =>
          simp only [evalSatClause, List.any_cons, List.any_nil, Bool.or_false] at hev
          have ha' : assignAgrees σ (l :: a) = true := by
            simp only [assignAgrees, List.all_cons, Bool.and_eq_true, List.all_eq_true]
            exact ⟨hev, fun x hx => List.all_eq_true.mp ha x hx⟩
          exact ih ha' hF.2
        | cons l2 ls2 => exact ih ha hF.2

/-- Run up to `fuel` RUP passes on `F` starting from `a`; returns `true` iff a conflict is reached. -/
def rupLoop (F : SatCNF) (a : List SatLit) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    match rupPass a F with
    | none => true
    | some a' => rupLoop F a' fuel

private lemma rupLoop_sound {σ : ℕ → Bool} {F : SatCNF} {a : List SatLit} {fuel : ℕ}
    (ha : assignAgrees σ a = true) (hF : evalSatCNF σ F = true) :
    rupLoop F a fuel = false := by
  induction fuel generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [rupLoop]
    obtain ⟨a', ha', hag⟩ := rupPass_sound ha hF
    rw [ha']
    exact ih hag

/-- Check that clause `c` is RUP-implied by `F` within `fuel` passes. -/
def rupImplies (F : SatCNF) (c : SatClause) (fuel : ℕ) : Bool :=
  rupLoop F (c.map (fun l => (l.1, !l.2))) fuel

private lemma rupImplies_sound {σ : ℕ → Bool} {F : SatCNF} {c : SatClause} {fuel : ℕ}
    (hF : evalSatCNF σ F = true) (hrup : rupImplies F c fuel = true) :
    evalSatClause σ c = true := by
  by_contra hc
  have hc' : evalSatClause σ c = false := Bool.eq_false_iff.mpr hc
  have ha : assignAgrees σ (c.map (fun l => (l.1, !l.2))) = true := by
    simp only [assignAgrees, List.all_map, List.all_eq_true, Function.comp_apply, evalSatLit]
    intro l hl
    simp only [evalSatClause, List.any_eq_false, evalSatLit] at hc'
    have := hc' l hl
    cases hσ : σ l.1 <;> cases hb : l.2 <;> simp_all
  have hfalse := rupLoop_sound (fuel := fuel) ha hF
  rw [rupImplies] at hrup
  rw [hrup] at hfalse
  cases hfalse

/-- Check a RUP unsatisfiability proof `proof` for `F` with `fuel` passes per step. -/
def checkRUP (F : SatCNF) (proof : List SatClause) (fuel : ℕ) : Bool :=
  match proof with
  | [] => false
  | c :: cs =>
    if rupImplies F c fuel then
      if c.isEmpty then true else checkRUP (c :: F) cs fuel
    else false

/-- **Soundness of the RUP clausal unsatisfiability checker:** if `checkRUP F proof fuel = true`,
then `F` has no satisfying assignment. -/
theorem checkRUP_unsat (F : SatCNF) (proof : List SatClause) (fuel : ℕ)
    (h : checkRUP F proof fuel = true) : ¬ ∃ σ : ℕ → Bool, evalSatCNF σ F = true := by
  rintro ⟨σ, hσ⟩
  induction proof generalizing F with
  | nil => simp [checkRUP] at h
  | cons c cs ih =>
    simp only [checkRUP] at h
    split_ifs at h with h1 h2
    · have hc : evalSatClause σ c = true := rupImplies_sound hσ h1
      cases c with
      | nil => simp [evalSatClause] at hc
      | cons _ _ => simp at h2
    · have hc : evalSatClause σ c = true := rupImplies_sound hσ h1
      have hσ' : evalSatCNF σ (c :: F) = true := by
        simp only [evalSatCNF, List.all_cons, Bool.and_eq_true, List.all_eq_true]
        exact ⟨hc, fun x hx => List.all_eq_true.mp hσ x hx⟩
      exact ih (c :: F) h hσ'

/-- Resolvent of `c` and `d` on pivot `l`: removes `l` from `c` and `(l.1, !l.2)` from `d`. -/
def resolvent (c : SatClause) (l : SatLit) (d : SatClause) : SatClause :=
  (c.filter (· != l)) ++ (d.filter (· != (l.1, !l.2)))

/-- Check that `c` is RAT on literal `l` with respect to `F` within `fuel` RUP passes. -/
def ratImplies (F : SatCNF) (c : SatClause) (l : SatLit) (fuel : ℕ) : Bool :=
  (F.filterMap fun d => if d.contains (l.1, !l.2) then some (resolvent c l d) else none).all
    (fun r => rupImplies F r fuel)

private lemma rat_sound {σ : ℕ → Bool} {F : SatCNF} {c : SatClause} {l : SatLit} {fuel : ℕ}
    (hl : l ∈ c) (hF : evalSatCNF σ F = true) (hrat : ratImplies F c l fuel = true) :
    ∃ σ' : ℕ → Bool, evalSatCNF σ' (c :: F) = true := by
  by_cases hc : evalSatClause σ c = true
  · refine ⟨σ, ?_⟩
    simp only [evalSatCNF, List.all_cons, Bool.and_eq_true, List.all_eq_true]
    exact ⟨hc, fun x hx => List.all_eq_true.mp hF x hx⟩
  · have hc' : evalSatClause σ c = false := Bool.eq_false_iff.mpr hc
    have hσl : σ l.1 = !l.2 := by
      simp only [evalSatClause, List.any_eq_false, evalSatLit] at hc'
      have := hc' l hl
      cases h1 : σ l.1 <;> cases h2 : l.2 <;> simp_all
    let σ' : ℕ → Bool := fun v => if v == l.1 then l.2 else σ v
    refine ⟨σ', ?_⟩
    simp only [evalSatCNF, List.all_cons, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, fun d hd => ?_⟩
    · simp only [evalSatClause, List.any_eq_true]
      refine ⟨l, hl, ?_⟩
      simp [evalSatLit, σ']
    · by_cases hneg : d.contains (l.1, !l.2) = true
      · simp only [ratImplies, List.all_eq_true, List.mem_filterMap] at hrat
        have hrup : rupImplies F (resolvent c l d) fuel = true :=
          hrat (resolvent c l d) ⟨d, hd, by simp [List.contains_iff_mem.mp hneg]⟩
        have hres : evalSatClause σ (resolvent c l d) = true := rupImplies_sound hF hrup
        simp only [resolvent, evalSatClause, List.any_append, Bool.or_eq_true] at hres
        rcases hres with hleft | hright
        · exfalso
          simp only [List.any_eq_true, List.mem_filter, bne_iff_ne, ne_eq] at hleft
          obtain ⟨m, ⟨hm, _⟩, hmev⟩ := hleft
          simp only [evalSatClause, List.any_eq_false] at hc'
          exact absurd hmev (by simp [hc' m hm])
        · simp only [List.any_eq_true, List.mem_filter, bne_iff_ne, ne_eq] at hright
          obtain ⟨m, ⟨hm, hmne⟩, hmev⟩ := hright
          simp only [evalSatClause, List.any_eq_true]
          refine ⟨m, hm, ?_⟩
          simp only [evalSatLit, beq_iff_eq] at hmev ⊢
          dsimp [σ']
          split_ifs with hv
          · have hv' : m.1 = l.1 := beq_iff_eq.mp hv
            have hm2 : m.2 = !l.2 := by rw [← hmev, hv', hσl]
            have hm_eq : m = (l.1, !l.2) := by
              cases m; simp only at hv' hm2; subst hv'; subst hm2; rfl
            exact absurd hm_eq hmne
          · exact hmev
      · have hdσ : evalSatClause σ d = true := List.all_eq_true.mp hF d hd
        simp only [evalSatClause, List.any_eq_true] at hdσ ⊢
        obtain ⟨m, hm, hmev⟩ := hdσ
        refine ⟨m, hm, ?_⟩
        simp only [evalSatLit, beq_iff_eq] at hmev ⊢
        dsimp [σ']
        split_ifs with hv
        · exfalso
          have hv' : m.1 = l.1 := beq_iff_eq.mp hv
          have hm2 : m.2 = !l.2 := by rw [← hmev, hv', hσl]
          have hm_eq : m = (l.1, !l.2) := by
            cases m; simp only at hv' hm2; subst hv'; subst hm2; rfl
          have hmem : (l.1, !l.2) ∈ d := hm_eq ▸ hm
          exact hneg (List.contains_iff_mem.mpr hmem)
        · exact hmev

/-- Check a DRAT unsatisfiability proof `proof` for `F` with `fuel` RUP passes per step:
each clause is accepted if it is RUP-implied by `F`, or RAT on its first literal. -/
def checkDRAT (F : SatCNF) (proof : List SatClause) (fuel : ℕ) : Bool :=
  match proof with
  | [] => false
  | c :: cs =>
    let ok := rupImplies F c fuel ||
      match c with
      | [] => false
      | l :: _ => ratImplies F c l fuel
    if ok then
      if c.isEmpty then true else checkDRAT (c :: F) cs fuel
    else false

/-- **Soundness of the DRAT clausal unsatisfiability checker:** if `checkDRAT F proof fuel = true`,
then `F` has no satisfying assignment. -/
theorem checkDRAT_unsat (F : SatCNF) (proof : List SatClause) (fuel : ℕ)
    (h : checkDRAT F proof fuel = true) : ¬ ∃ σ : ℕ → Bool, evalSatCNF σ F = true := by
  rintro ⟨σ, hσ⟩
  induction proof generalizing F σ with
  | nil => simp [checkDRAT] at h
  | cons c cs ih =>
    simp only [checkDRAT] at h
    split_ifs at h with hok hEmpty
    · cases c with
      | nil =>
        simp only [Bool.or_false] at hok
        have hc : evalSatClause σ [] = true := rupImplies_sound hσ hok
        simp [evalSatClause] at hc
      | cons _ _ => simp at hEmpty
    · cases c with
      | nil => simp at hEmpty
      | cons l ls =>
        simp only [Bool.or_eq_true] at hok
        rcases hok with hrup | hrat
        · have hc : evalSatClause σ (l :: ls) = true := rupImplies_sound hσ hrup
          have hσ' : evalSatCNF σ ((l :: ls) :: F) = true := by
            simp only [evalSatCNF, List.all_cons, Bool.and_eq_true, List.all_eq_true]
            exact ⟨hc, fun x hx => List.all_eq_true.mp hσ x hx⟩
          exact ih ((l :: ls) :: F) h σ hσ'
        · obtain ⟨σ', hσ'⟩ := rat_sound List.mem_cons_self hσ hrat
          exact ih ((l :: ls) :: F) h σ' hσ'

/-- Primitive 42nd root of unity `ζ₄₂ = exp(π i / 21)` in `ℂ`. -/
noncomputable def ζ₄₂ : ℂ :=
  Complex.exp (Real.pi * Complex.I / 21)

/-- Embed an element `(c₀ + c₁ ζ₄₂ + ⋯ + c₁₁ ζ₄₂¹¹) / 49` of `ℤ[ζ₄₂] / 49` into `ℝ × ℝ`. -/
noncomputable def embedZ42 (c : Fin 12 → ℤ) : ℝ × ℝ :=
  let z : ℂ := (∑ k : Fin 12, (c k : ℂ) * ζ₄₂ ^ (k : ℕ)) / 49
  (z.re, z.im)

/-- **Algebraic-to-Euclidean unit-distance bridge:** if `(z₁ - z₂) * star (z₁ - z₂) = 1` in `ℂ`,
then `(z₁.re, z₁.im)` and `(z₂.re, z₂.im)` are at Euclidean distance `1`. -/
theorem unitDist_of_normSq_eq_one {z₁ z₂ : ℂ} (h : (z₁ - z₂) * star (z₁ - z₂) = 1) :
    unitDist (z₁.re, z₁.im) (z₂.re, z₂.im) := by
  have hns : (Complex.normSq (z₁ - z₂) : ℂ) = 1 := by
    rw [← Complex.mul_conj]
    exact h
  have hnsR : Complex.normSq (z₁ - z₂) = 1 := by exact_mod_cast hns
  simpa [unitDist, Complex.normSq_apply, sq] using hnsR

/-- `ζ₄₂` satisfies `Φ₄₂(ζ₄₂) = 0`. -/
theorem phi42_root :
    ζ₄₂ ^ 12 + ζ₄₂ ^ 11 - ζ₄₂ ^ 9 - ζ₄₂ ^ 8 + ζ₄₂ ^ 6 - ζ₄₂ ^ 4 - ζ₄₂ ^ 3 + ζ₄₂ + 1 = 0 := by
  have h21 : ζ₄₂ ^ 21 = -1 := by
    rw [ζ₄₂, ← Complex.exp_natCast_mul]
    have harg : ((21 : ℕ) : ℂ) * (↑Real.pi * Complex.I / 21) = ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  have h7 : ζ₄₂ ^ 7 + 1 ≠ 0 := by
    rw [ζ₄₂, ← Complex.exp_natCast_mul]
    have harg : ((7 : ℕ) : ℂ) * (↑Real.pi * Complex.I / 21) = ↑(Real.pi / 3) * Complex.I := by
      push_cast; ring
    rw [harg]
    intro h
    have hre := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three] at hre
    norm_num at hre
  have h3 : ζ₄₂ ^ 3 + 1 ≠ 0 := by
    rw [ζ₄₂, ← Complex.exp_natCast_mul]
    have harg : ((3 : ℕ) : ℂ) * (↑Real.pi * Complex.I / 21) = ↑(Real.pi / 7) * Complex.I := by
      push_cast; ring
    rw [harg]
    intro h
    have him := congrArg Complex.im h
    rw [Complex.add_im, Complex.one_im, add_zero, Complex.exp_ofReal_mul_I_im, Complex.zero_im] at him
    have hpos : 0 < Real.sin (Real.pi / 7) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have h6 : ζ₄₂ ^ 2 - ζ₄₂ + 1 ≠ 0 := by
    intro h
    apply h3
    calc ζ₄₂ ^ 3 + 1 = (ζ₄₂ + 1) * (ζ₄₂ ^ 2 - ζ₄₂ + 1) := by ring
      _ = 0 := by rw [h, mul_zero]
  have hfac1 : (ζ₄₂ ^ 7 + 1) * (ζ₄₂ ^ 14 - ζ₄₂ ^ 7 + 1) = ζ₄₂ ^ 21 + 1 := by ring
  have h14 : ζ₄₂ ^ 14 - ζ₄₂ ^ 7 + 1 = 0 := by
    have hzero : (ζ₄₂ ^ 7 + 1) * (ζ₄₂ ^ 14 - ζ₄₂ ^ 7 + 1) = 0 := by rw [hfac1, h21]; ring
    exact (mul_eq_zero.mp hzero).resolve_left h7
  have hfac2 : (ζ₄₂ ^ 2 - ζ₄₂ + 1) *
      (ζ₄₂ ^ 12 + ζ₄₂ ^ 11 - ζ₄₂ ^ 9 - ζ₄₂ ^ 8 + ζ₄₂ ^ 6 - ζ₄₂ ^ 4 - ζ₄₂ ^ 3 + ζ₄₂ + 1) =
      ζ₄₂ ^ 14 - ζ₄₂ ^ 7 + 1 := by ring
  have hzero2 : (ζ₄₂ ^ 2 - ζ₄₂ + 1) *
      (ζ₄₂ ^ 12 + ζ₄₂ ^ 11 - ζ₄₂ ^ 9 - ζ₄₂ ^ 8 + ζ₄₂ ^ 6 - ζ₄₂ ^ 4 - ζ₄₂ ^ 3 + ζ₄₂ + 1) = 0 := by
    rw [hfac2, h14]
  exact (mul_eq_zero.mp hzero2).resolve_left h6

/-- `ζ₄₂ ^ 21 = -1`. -/
theorem z42_pow_21 : ζ₄₂ ^ 21 = -1 := by
  rw [ζ₄₂, ← Complex.exp_natCast_mul]
  have harg : ((21 : ℕ) : ℂ) * (↑Real.pi * Complex.I / 21) = ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

/-- `star ζ₄₂ = ζ₄₂⁻¹ = -ζ₄₂ ^ 20`. -/
theorem star_z42 : star ζ₄₂ = -(ζ₄₂ ^ 20) := by
  have hnorm : ‖ζ₄₂‖ = 1 := by
    rw [ζ₄₂]
    have harg : (↑Real.pi * Complex.I / 21 : ℂ) = ↑(Real.pi / 21) * Complex.I := by
      push_cast; ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I (Real.pi / 21)
  have hmul : ζ₄₂ * star ζ₄₂ = 1 := by
    change ζ₄₂ * starRingEnd ℂ ζ₄₂ = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hmul2 : ζ₄₂ * -(ζ₄₂ ^ 20) = 1 := by
    calc ζ₄₂ * -(ζ₄₂ ^ 20) = -(ζ₄₂ ^ 21) := by ring
      _ = -(-1) := by rw [z42_pow_21]
      _ = 1 := by norm_num
  have hne : ζ₄₂ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hmul2.symm)

/-- Complex value of `(c₀ + c₁ ζ₄₂ + ⋯ + c₁₁ ζ₄₂¹¹) / 49`. -/
noncomputable def z42Complex (c : Fin 12 → ℤ) : ℂ :=
  (∑ k : Fin 12, (c k : ℂ) * ζ₄₂ ^ (k : ℕ)) / 49

/-- Difference of two `embedZ42` points is the `embedZ42` of the coefficient difference. -/
theorem embedZ42_sub (a b : Fin 12 → ℤ) :
    ((embedZ42 a).1 - (embedZ42 b).1, (embedZ42 a).2 - (embedZ42 b).2) =
      embedZ42 (fun k => a k - b k) := by
  have hsub : z42Complex a - z42Complex b = z42Complex (fun k => a k - b k) := by
    simp only [z42Complex, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  have hre : (z42Complex a).re - (z42Complex b).re = (z42Complex (fun k => a k - b k)).re := by
    rw [← Complex.sub_re, hsub]
  have him : (z42Complex a).im - (z42Complex b).im = (z42Complex (fun k => a k - b k)).im := by
    rw [← Complex.sub_im, hsub]
  exact Prod.ext hre him

/-- Coefficient delta for one reduction step modulo `Φ₄₂` at degree `deg`. -/
def z42ArrayDelta (deg : ℕ) (c : ℤ) (i : ℕ) : ℤ :=
  (if i = deg then -c else 0) +
  (if i = deg - 1 then -c else 0) +
  (if i = deg - 3 then c else 0) +
  (if i = deg - 4 then c else 0) +
  (if i = deg - 6 then -c else 0) +
  (if i = deg - 8 then c else 0) +
  (if i = deg - 9 then c else 0) +
  (if i = deg - 11 then -c else 0) +
  (if i = deg - 12 then -c else 0)

/-- One computable reduction step modulo `Φ₄₂` at degree `deg < 21`. -/
def z42ArrayStep (deg : ℕ) (hdeg : deg < 21) (p : Fin 21 → ℤ) : Fin 21 → ℤ :=
  let c := p ⟨deg, hdeg⟩
  fun i => p i + z42ArrayDelta deg c i.1

/-- Fuel-driven computable reduction of `p` from `deg = 20` down to `12` modulo `Φ₄₂`. -/
def z42ArrayReduce : ℕ → (deg : ℕ) → deg < 21 → (Fin 21 → ℤ) → (Fin 21 → ℤ)
  | 0, _, _, p => p
  | n + 1, deg, hdeg, p => z42ArrayReduce n (deg - 1) (by omega) (z42ArrayStep deg hdeg p)

/-- Computable check that `∑ k l, d k * d l * ζ₄₂^(k + 42 - l) = 2401` by reducing
mod `ζ₄₂^21 = -1` and `Φ₄₂(ζ₄₂) = 0`. -/
def z42NormSqEq49Sq (d : Fin 12 → ℤ) : Bool :=
  let s42 : Fin 42 → ℤ := fun m =>
    ∑ k : Fin 12, ∑ l : Fin 12, if (k.1 + 42 - l.1) % 42 == m.1 then d k * d l else 0
  let s21 : Fin 21 → ℤ := fun m => s42 ⟨m.1, by omega⟩ - s42 ⟨m.1 + 21, by omega⟩
  let res := z42ArrayReduce 9 20 (by omega) s21
  res 0 == 2401 && ∀ i : Fin 21, i.1 ≠ 0 → res i == 0

/-- Evaluation of a `Fin 21 → ℤ` vector at `ζ₄₂`. -/
noncomputable def z42Eval21 (p : Fin 21 → ℤ) : ℂ :=
  ∑ i : Fin 21, (p i : ℂ) * ζ₄₂ ^ (i : ℕ)

private lemma sum_ite_eq_z42 (k : ℕ) (hk : k < 21) (a : ℂ) :
    (∑ i : Fin 21, (if i.1 = k then a else 0) * ζ₄₂ ^ (i : ℕ)) = a * ζ₄₂ ^ k := by
  have : (∑ i : Fin 21, (if i.1 = k then a else 0) * ζ₄₂ ^ (i : ℕ)) =
      ∑ i : Fin 21, if i = ⟨k, hk⟩ then a * ζ₄₂ ^ k else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i = ⟨k, hk⟩
    · subst h; simp
    · have h1 : i.1 ≠ k := fun heq => h (Fin.ext heq)
      simp [h, h1]
  rw [this, Finset.sum_ite_eq']
  simp

private lemma z42Eval21_step (deg : ℕ) (h12 : 12 ≤ deg) (hdeg : deg < 21) (p : Fin 21 → ℤ) :
    z42Eval21 (z42ArrayStep deg hdeg p) = z42Eval21 p := by
  simp only [z42Eval21, z42ArrayStep]
  have hadd : (∑ i : Fin 21, ((p i + z42ArrayDelta deg (p ⟨deg, hdeg⟩) i.1 : ℤ) : ℂ) * ζ₄₂ ^ (i : ℕ)) =
      (∑ i : Fin 21, (p i : ℂ) * ζ₄₂ ^ (i : ℕ)) +
      (∑ i : Fin 21, (z42ArrayDelta deg (p ⟨deg, hdeg⟩) i.1 : ℂ) * ζ₄₂ ^ (i : ℕ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [hadd]
  suffices hzero : (∑ i : Fin 21, (z42ArrayDelta deg (p ⟨deg, hdeg⟩) i.1 : ℂ) * ζ₄₂ ^ (i : ℕ)) = 0 by
    rw [hzero, add_zero]
  set c : ℂ := (p ⟨deg, hdeg⟩ : ℂ)
  have hsplit : (∑ i : Fin 21, (z42ArrayDelta deg (p ⟨deg, hdeg⟩) i.1 : ℂ) * ζ₄₂ ^ (i : ℕ)) =
      (∑ i : Fin 21, (if i.1 = deg then -c else 0) * ζ₄₂ ^ (i : ℕ)) +
      (∑ i : Fin 21, (if i.1 = deg - 1 then -c else 0) * ζ₄₂ ^ (i : ℕ)) +
      (∑ i : Fin 21, (if i.1 = deg - 3 then c else 0) * ζ₄₂ ^ (i : ℕ)) +
      (∑ i : Fin 21, (if i.1 = deg - 4 then c else 0) * ζ₄₂ ^ (i : ℕ)) +
      (∑ i : Fin 21, (if i.1 = deg - 6 then -c else 0) * ζ₄₂ ^ (i : ℕ)) +
      (∑ i : Fin 21, (if i.1 = deg - 8 then c else 0) * ζ₄₂ ^ (i : ℕ)) +
      (∑ i : Fin 21, (if i.1 = deg - 9 then c else 0) * ζ₄₂ ^ (i : ℕ)) +
      (∑ i : Fin 21, (if i.1 = deg - 11 then -c else 0) * ζ₄₂ ^ (i : ℕ)) +
      (∑ i : Fin 21, (if i.1 = deg - 12 then -c else 0) * ζ₄₂ ^ (i : ℕ)) := by
    simp only [z42ArrayDelta]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_zero]
    simp only [add_mul, Finset.sum_add_distrib]
    rfl
  rw [hsplit,
    sum_ite_eq_z42 deg hdeg (-c),
    sum_ite_eq_z42 (deg - 1) (by omega) (-c),
    sum_ite_eq_z42 (deg - 3) (by omega) c,
    sum_ite_eq_z42 (deg - 4) (by omega) c,
    sum_ite_eq_z42 (deg - 6) (by omega) (-c),
    sum_ite_eq_z42 (deg - 8) (by omega) c,
    sum_ite_eq_z42 (deg - 9) (by omega) c,
    sum_ite_eq_z42 (deg - 11) (by omega) (-c),
    sum_ite_eq_z42 (deg - 12) (by omega) (-c)]
  have e0 : deg = (deg - 12) + 12 := by omega
  generalize hk : deg - 12 = k at e0
  subst e0
  have s1 : k + 12 - 1 = k + 11 := by omega
  have s3 : k + 12 - 3 = k + 9 := by omega
  have s4 : k + 12 - 4 = k + 8 := by omega
  have s6 : k + 12 - 6 = k + 6 := by omega
  have s8 : k + 12 - 8 = k + 4 := by omega
  have s9 : k + 12 - 9 = k + 3 := by omega
  have s11 : k + 12 - 11 = k + 1 := by omega
  rw [s1, s3, s4, s6, s8, s9, s11]
  simp only [pow_add]
  have hfac : -c * (ζ₄₂ ^ k * ζ₄₂ ^ 12) + -c * (ζ₄₂ ^ k * ζ₄₂ ^ 11) +
      c * (ζ₄₂ ^ k * ζ₄₂ ^ 9) + c * (ζ₄₂ ^ k * ζ₄₂ ^ 8) +
      -c * (ζ₄₂ ^ k * ζ₄₂ ^ 6) + c * (ζ₄₂ ^ k * ζ₄₂ ^ 4) +
      c * (ζ₄₂ ^ k * ζ₄₂ ^ 3) + -c * (ζ₄₂ ^ k * ζ₄₂ ^ 1) +
      -c * ζ₄₂ ^ k =
      -c * ζ₄₂ ^ k *
        (ζ₄₂ ^ 12 + ζ₄₂ ^ 11 - ζ₄₂ ^ 9 - ζ₄₂ ^ 8 + ζ₄₂ ^ 6 - ζ₄₂ ^ 4 - ζ₄₂ ^ 3 + ζ₄₂ + 1) := by
    ring
  rw [hfac, phi42_root, mul_zero]

private lemma z42Eval21_reduce (n deg : ℕ) (h12 : 12 ≤ deg + 1 - n) (hdeg : deg < 21) (p : Fin 21 → ℤ) :
    z42Eval21 (z42ArrayReduce n deg hdeg p) = z42Eval21 p := by
  induction n generalizing deg p with
  | zero => rfl
  | succ k ih =>
    simp only [z42ArrayReduce]
    rw [ih (deg - 1) (by omega) (by omega), z42Eval21_step deg (by omega) hdeg p]

private lemma z42_pow_42 : ζ₄₂ ^ 42 = 1 := by
  calc ζ₄₂ ^ 42 = (ζ₄₂ ^ 21) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [z42_pow_21]
    _ = 1 := by norm_num

private lemma z42_pow_mod_42 (n : ℕ) : ζ₄₂ ^ (n % 42) = ζ₄₂ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 42]
  rw [pow_add, pow_mul, z42_pow_42, one_pow, one_mul]

private lemma z42_mul_star : ζ₄₂ * star ζ₄₂ = 1 := by
  rw [star_z42]
  calc ζ₄₂ * -(ζ₄₂ ^ 20) = -(ζ₄₂ ^ 21) := by ring
    _ = -(-1) := by rw [z42_pow_21]
    _ = 1 := by norm_num

private lemma z42_pow_mul_star_pow (k l : Fin 12) :
    ζ₄₂ ^ (k : ℕ) * (star ζ₄₂) ^ (l : ℕ) = ζ₄₂ ^ (k.1 + 42 - l.1) := by
  have hl : l.1 ≤ k.1 + 42 := by omega
  have h1 : ζ₄₂ ^ (k.1 + 42 - l.1) * ζ₄₂ ^ l.1 = ζ₄₂ ^ (k.1 + 42) := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  have h2 : ζ₄₂ ^ (k.1 + 42) = ζ₄₂ ^ k.1 := by
    rw [pow_add, z42_pow_42, mul_one]
  calc ζ₄₂ ^ k.1 * (star ζ₄₂) ^ l.1
      = (ζ₄₂ ^ (k.1 + 42 - l.1) * ζ₄₂ ^ l.1) * (star ζ₄₂) ^ l.1 := by rw [h1, h2]
    _ = ζ₄₂ ^ (k.1 + 42 - l.1) * (ζ₄₂ * star ζ₄₂) ^ l.1 := by rw [mul_pow]; ring
    _ = ζ₄₂ ^ (k.1 + 42 - l.1) := by rw [z42_mul_star, one_pow, mul_one]

private lemma z42Eval21_s21_eq_sum42 (f : Fin 42 → ℤ) :
    z42Eval21 (fun m : Fin 21 => f ⟨m.1, by omega⟩ - f ⟨m.1 + 21, by omega⟩) =
      ∑ m : Fin 42, (f m : ℂ) * ζ₄₂ ^ (m : ℕ) := by
  simp only [z42Eval21]
  have h42 : (∑ m : Fin 42, (f m : ℂ) * ζ₄₂ ^ (m : ℕ)) =
      (∑ m : Fin 21, (f ⟨m.1, by omega⟩ : ℂ) * ζ₄₂ ^ m.1) +
      (∑ m : Fin 21, (f ⟨m.1 + 21, by omega⟩ : ℂ) * ζ₄₂ ^ (m.1 + 21)) := by
    let g : ℕ → ℂ := fun m => if hm : m < 42 then (f ⟨m, hm⟩ : ℂ) * ζ₄₂ ^ m else 0
    have hg42 : (∑ m : Fin 42, (f m : ℂ) * ζ₄₂ ^ (m : ℕ)) = ∑ m ∈ Finset.range 42, g m := by
      rw [← Fin.sum_univ_eq_sum_range g 42]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [g, m.2]
    have hg21a : (∑ m : Fin 21, (f ⟨m.1, by omega⟩ : ℂ) * ζ₄₂ ^ m.1) = ∑ m ∈ Finset.range 21, g m := by
      rw [← Fin.sum_univ_eq_sum_range g 21]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [g, show m.1 < 42 by omega]
    have hg21b : (∑ m : Fin 21, (f ⟨m.1 + 21, by omega⟩ : ℂ) * ζ₄₂ ^ (m.1 + 21)) =
        ∑ m ∈ Finset.range 21, g (21 + m) := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => g (21 + m)) 21]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [g, Nat.add_comm]
    rw [hg42, hg21a, hg21b, show (42 : ℕ) = 21 + 21 from rfl, Finset.sum_range_add]
  rw [h42]
  have h1 : (∑ m : Fin 21, ((f ⟨m.1, by omega⟩ - f ⟨m.1 + 21, by omega⟩ : ℤ) : ℂ) * ζ₄₂ ^ m.1) =
      ∑ m : Fin 21, ((f ⟨m.1, by omega⟩ : ℂ) * ζ₄₂ ^ m.1 + (f ⟨m.1 + 21, by omega⟩ : ℂ) * ζ₄₂ ^ (m.1 + 21)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have hp : ζ₄₂ ^ (m.1 + 21) = -(ζ₄₂ ^ m.1) := by
      rw [pow_add, z42_pow_21]; ring
    rw [hp]; push_cast; ring
  rw [h1, Finset.sum_add_distrib]

/-- Soundness of `z42NormSqEq49Sq`: if `z42NormSqEq49Sq (fun k => a k - b k) = true`,
then `embedZ42 a` and `embedZ42 b` are at unit distance. -/
theorem unitDist_embedZ42_of_normSqEq (a b : Fin 12 → ℤ)
    (h : z42NormSqEq49Sq (fun k => a k - b k) = true) :
    unitDist (embedZ42 a) (embedZ42 b) := by
  set d : Fin 12 → ℤ := fun k => a k - b k
  set s42 : Fin 42 → ℤ := fun m =>
    ∑ k : Fin 12, ∑ l : Fin 12, if (k.1 + 42 - l.1) % 42 == m.1 then d k * d l else 0
  set s21 : Fin 21 → ℤ := fun m => s42 ⟨m.1, by omega⟩ - s42 ⟨m.1 + 21, by omega⟩
  set res := z42ArrayReduce 9 20 (by omega) s21
  have hres : res 0 = 2401 ∧ ∀ i : Fin 21, i.1 ≠ 0 → res i = 0 := by
    dsimp only [z42NormSqEq49Sq] at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, fun i hi => beq_iff_eq.mp (decide_eq_true_eq.mp h.2 i hi)⟩
  have heval_res : z42Eval21 res = 2401 := by
    simp only [z42Eval21]
    have h0 : (∑ i : Fin 21, (res i : ℂ) * ζ₄₂ ^ (i : ℕ)) = (res 0 : ℂ) * ζ₄₂ ^ 0 := by
      refine Finset.sum_eq_single 0 ?_ ?_
      · intro i _ hi0
        have hi1 : i.1 ≠ 0 := fun h0 => hi0 (Fin.ext h0)
        rw [hres.2 i hi1]; simp
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    rw [h0, hres.1]; norm_num
  have heval_s21 : z42Eval21 s21 = 2401 := by
    have hr := z42Eval21_reduce 9 20 (by omega) (by omega) s21
    change z42Eval21 res = z42Eval21 s21 at hr
    rw [← hr, heval_res]
  have hs21_s42 : z42Eval21 s21 = ∑ m : Fin 42, (s42 m : ℂ) * ζ₄₂ ^ (m : ℕ) :=
    z42Eval21_s21_eq_sum42 s42
  have hs42_sum : (∑ m : Fin 42, (s42 m : ℂ) * ζ₄₂ ^ (m : ℕ)) =
      ∑ k : Fin 12, ∑ l : Fin 12, (d k : ℂ) * (d l : ℂ) * ζ₄₂ ^ (k.1 + 42 - l.1) := by
    simp only [s42, Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_zero, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hmod : (k.1 + 42 - l.1) % 42 < 42 := Nat.mod_lt _ (by omega)
    have hite : (∑ m : Fin 42, (if (k.1 + 42 - l.1) % 42 == m.1 then (d k : ℂ) * (d l : ℂ) else 0) * ζ₄₂ ^ m.1) =
        ∑ m : Fin 42, if m = ⟨(k.1 + 42 - l.1) % 42, hmod⟩ then (d k : ℂ) * (d l : ℂ) * ζ₄₂ ^ ((k.1 + 42 - l.1) % 42) else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m = ⟨(k.1 + 42 - l.1) % 42, hmod⟩
      · subst hm; simp
      · have hm1 : ((k.1 + 42 - l.1) % 42 == m.1) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro heq; exact hm (Fin.ext heq.symm)
        simp [hm, hm1]
    rw [hite, Finset.sum_ite_eq']
    simp [z42_pow_mod_42]
  have hnorm_sq : z42Complex d * star (z42Complex d) = 1 := by
    have hmul : (49 : ℂ) ^ 2 * (z42Complex d * star (z42Complex d)) = 2401 := by
      have hstar : star (z42Complex d) = (∑ l : Fin 12, (d l : ℂ) * (star ζ₄₂) ^ (l : ℕ)) / 49 := by
        rw [z42Complex, star_div₀, Complex.star_def, map_sum (starRingEnd ℂ)]
        simp only [map_mul, map_pow, map_intCast, map_ofNat]
      rw [hstar, z42Complex]
      have h49 : (49 : ℂ) ^ 2 * ((∑ k : Fin 12, (d k : ℂ) * ζ₄₂ ^ (k : ℕ)) / 49 *
          ((∑ l : Fin 12, (d l : ℂ) * (star ζ₄₂) ^ (l : ℕ)) / 49)) =
          ∑ k : Fin 12, ∑ l : Fin 12, (d k : ℂ) * (d l : ℂ) * (ζ₄₂ ^ (k : ℕ) * (star ζ₄₂) ^ (l : ℕ)) := by
        have hring : (49 : ℂ) ^ 2 * ((∑ k : Fin 12, (d k : ℂ) * ζ₄₂ ^ (k : ℕ)) / 49 *
            ((∑ l : Fin 12, (d l : ℂ) * (star ζ₄₂) ^ (l : ℕ)) / 49)) =
            (∑ k : Fin 12, (d k : ℂ) * ζ₄₂ ^ (k : ℕ)) * (∑ l : Fin 12, (d l : ℂ) * (star ζ₄₂) ^ (l : ℕ)) := by
          ring
        rw [hring, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h49]
      simp_rw [z42_pow_mul_star_pow]
      rw [← hs42_sum, ← hs21_s42, heval_s21]
    have h49ne : (49 : ℂ) ^ 2 ≠ 0 := by norm_num
    exact mul_left_cancel₀ h49ne (by rw [hmul]; norm_num)
  have hsub_c : z42Complex a - z42Complex b = z42Complex d := by
    simp only [z42Complex, d, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  have hnorm_ab : (z42Complex a - z42Complex b) * star (z42Complex a - z42Complex b) = 1 := by
    rw [hsub_c]; exact hnorm_sq
  exact unitDist_of_normSq_eq_one hnorm_ab

end PostMillenniumProblems.Combinatorics
