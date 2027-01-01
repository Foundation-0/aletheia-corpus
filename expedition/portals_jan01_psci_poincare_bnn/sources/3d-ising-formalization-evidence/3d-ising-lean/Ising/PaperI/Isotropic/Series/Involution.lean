import Ising.Shared.Foundations.Prelude

/-!
# The involution on pairs of positive odd integers (audit EP3)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:eta`, l.2928-2945. On pairs
`(r, t)` of positive odd integers the manuscript considers

`(r, t) ↦ (|r - 3t|/2, (r + t)/2)` if `r ≡ t (mod 4)`, and
`(r, t) ↦ ((r + 3t)/2, |r - t|/2)` otherwise.

This file defines the map (`combQX_invol`, on `ℤ × ℤ`) and proves every assertion of the
passage:

* `combQX_invol_mem`: the image of a pair of positive odd integers is such a pair (l.2936);
* `combQX_invol_invol`: the map is an involution on these pairs (l.2936-2940), with the
  branch bookkeeping of the manuscript in `combQX_invol_branch`;
* `combQX_invol_identity_one`, `combQX_invol_identity_two`: the displayed identities
  `(r - 3t)² + 3(r + t)² = 4(r² + 3t²)` and `(r + 3t)² + 3(r - t)² = 4(r² + 3t²)` (l.2941-2944);
* `combQX_invol_form`: the map preserves `r² + 3t²` (l.2945);
* `combQX_invol_fixed_iff`: the fixed points are `r = t` (first branch) and `r = 3t` (second
  branch), and the two fixed sets are disjoint (`combQX_invol_fixed_disjoint`);
* `combQX_invol_fixed_exponent`: on the fixed sets the exponent `(r² + 3t² - 4)/8` is
  `(r² - 1)/2`, respectively `(3t² - 1)/2` (l.2945).

The library obtains `AB = A⁴ + sB⁴` by another route (`modTwoJacobi_dissection`,
`ThetaTowerEta.lean`); nothing here is used there. Everything in this file is proved.
-/

set_option autoImplicit false

namespace Ising3D

/-- The manuscript's map on pairs of integers (l.2929-2934):
`(r, t) ↦ (|r - 3t|/2, (r + t)/2)` if `r ≡ t (mod 4)` and `((r + 3t)/2, |r - t|/2)`
otherwise. -/
def combQX_invol (x : ℤ × ℤ) : ℤ × ℤ :=
  if (x.1 - x.2) % 4 = 0 then (|x.1 - 3 * x.2| / 2, (x.1 + x.2) / 2)
  else ((x.1 + 3 * x.2) / 2, |x.1 - x.2| / 2)

/-- The pairs of positive odd integers. -/
def combQX_oddPairs : Set (ℤ × ℤ) :=
  {x | 0 < x.1 ∧ x.1 % 2 = 1 ∧ 0 < x.2 ∧ x.2 % 2 = 1}

/-- First branch, explicitly: for `r ≡ t (mod 4)` the image `(a, b)` has `2a = |r - 3t|` and
`2b = r + t`. -/
theorem combQX_invol_first {r t : ℤ} (h : (r - t) % 4 = 0) :
    2 * (combQX_invol (r, t)).1 = |r - 3 * t| ∧ 2 * (combQX_invol (r, t)).2 = r + t := by
  simp only [combQX_invol, h, ↓reduceIte]
  rcases abs_cases (r - 3 * t) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> omega

/-- Second branch, explicitly: for `r ≢ t (mod 4)`, both odd, the image `(a, b)` has
`2a = r + 3t` and `2b = |r - t|`. -/
theorem combQX_invol_second {r t : ℤ} (hr : r % 2 = 1) (ht : t % 2 = 1) (h : (r - t) % 4 ≠ 0) :
    2 * (combQX_invol (r, t)).1 = r + 3 * t ∧ 2 * (combQX_invol (r, t)).2 = |r - t| := by
  simp only [combQX_invol, h, ↓reduceIte]
  rcases abs_cases (r - t) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> omega

/-- **The image is again a pair of positive odd integers** (l.2936: "by the respective
congruences modulo four, both coordinates are positive odd integers"). -/
theorem combQX_invol_mem {x : ℤ × ℤ} (hx : x ∈ combQX_oddPairs) :
    combQX_invol x ∈ combQX_oddPairs := by
  obtain ⟨r, t⟩ := x
  obtain ⟨hr0, hr, ht0, ht⟩ := hx
  simp only at hr0 hr ht0 ht
  by_cases h : (r - t) % 4 = 0
  · obtain ⟨h1, h2⟩ := combQX_invol_first h
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rcases abs_cases (r - 3 * t) with ⟨h3, h6⟩ | ⟨h3, h6⟩ <;> rw [h3] at h1 <;> omega
  · obtain ⟨h1, h2⟩ := combQX_invol_second hr ht h
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rcases abs_cases (r - t) with ⟨h3, h6⟩ | ⟨h3, h6⟩ <;> rw [h3] at h2 <;> omega

/-- **The branch bookkeeping of l.2936-2940.** Write `(a, b)` for the image of a pair `(r, t)`
of positive odd integers. In the first branch (`r ≡ t mod 4`): if `r > 3t` then
`a - b = -2t ≡ 2 (mod 4)`, and if `r < 3t` then `a - b = t - r ≡ 0 (mod 4)`. In the second
branch: if `r > t` then `a - b = 2t ≡ 2 (mod 4)`, and if `r < t` then
`a - b = r + t ≡ 0 (mod 4)`. -/
theorem combQX_invol_branch {r t : ℤ} (hx : (r, t) ∈ combQX_oddPairs) :
    ((r - t) % 4 = 0 → 3 * t < r →
      (combQX_invol (r, t)).1 - (combQX_invol (r, t)).2 = -2 * t) ∧
    ((r - t) % 4 = 0 → r < 3 * t →
      (combQX_invol (r, t)).1 - (combQX_invol (r, t)).2 = t - r) ∧
    ((r - t) % 4 ≠ 0 → t < r →
      (combQX_invol (r, t)).1 - (combQX_invol (r, t)).2 = 2 * t) ∧
    ((r - t) % 4 ≠ 0 → r < t →
      (combQX_invol (r, t)).1 - (combQX_invol (r, t)).2 = r + t) := by
  obtain ⟨hr0, hr, ht0, ht⟩ := hx
  simp only at hr0 hr ht0 ht
  refine ⟨fun h hlt ↦ ?_, fun h hlt ↦ ?_, fun h hlt ↦ ?_, fun h hlt ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := combQX_invol_first h
    rw [abs_of_pos (by omega)] at h1
    omega
  · obtain ⟨h1, h2⟩ := combQX_invol_first h
    rw [abs_of_neg (by omega)] at h1
    omega
  · obtain ⟨h1, h2⟩ := combQX_invol_second hr ht h
    rw [abs_of_pos (by omega)] at h2
    omega
  · obtain ⟨h1, h2⟩ := combQX_invol_second hr ht h
    rw [abs_of_neg (by omega)] at h2
    omega

/-- **The map is an involution on pairs of positive odd integers** (l.2936-2940). -/
theorem combQX_invol_invol {x : ℤ × ℤ} (hx : x ∈ combQX_oddPairs) :
    combQX_invol (combQX_invol x) = x := by
  obtain ⟨r, t⟩ := x
  have hmem := combQX_invol_mem hx
  obtain ⟨hr0, hr, ht0, ht⟩ := hx
  simp only at hr0 hr ht0 ht
  obtain ⟨a, b, hab⟩ : ∃ a b, combQX_invol (r, t) = (a, b) := ⟨_, _, rfl⟩
  rw [hab] at hmem ⊢
  obtain ⟨ha0, ha, hb0, hb⟩ := hmem
  simp only at ha0 ha hb0 hb
  by_cases h : (r - t) % 4 = 0
  · obtain ⟨h1, h2⟩ := combQX_invol_first h
    rw [hab] at h1 h2
    simp only at h1 h2
    rcases abs_cases (r - 3 * t) with ⟨h3, h6⟩ | ⟨h3, h6⟩ <;> rw [h3] at h1
    · -- `r ≥ 3t`: `a - b = -2t ≡ 2 (mod 4)`, second branch
      have h' : (a - b) % 4 ≠ 0 := by omega
      obtain ⟨h4, h5⟩ := combQX_invol_second ha hb h'
      rw [abs_of_neg (by omega)] at h5
      exact Prod.ext (by omega) (by omega)
    · -- `r < 3t`: `a - b = t - r ≡ 0 (mod 4)`, first branch
      have h' : (a - b) % 4 = 0 := by omega
      obtain ⟨h4, h5⟩ := combQX_invol_first h'
      rw [abs_of_neg (by omega)] at h4
      exact Prod.ext (by omega) (by omega)
  · obtain ⟨h1, h2⟩ := combQX_invol_second hr ht h
    rw [hab] at h1 h2
    simp only at h1 h2
    rcases abs_cases (r - t) with ⟨h3, h6⟩ | ⟨h3, h6⟩ <;> rw [h3] at h2
    · -- `r ≥ t`: `a - b = 2t ≡ 2 (mod 4)`, second branch
      have h' : (a - b) % 4 ≠ 0 := by omega
      obtain ⟨h4, h5⟩ := combQX_invol_second ha hb h'
      rw [abs_of_pos (by omega)] at h5
      exact Prod.ext (by omega) (by omega)
    · -- `r < t`: `a - b = r + t ≡ 0 (mod 4)`, first branch
      have h' : (a - b) % 4 = 0 := by omega
      obtain ⟨h4, h5⟩ := combQX_invol_first h'
      rw [abs_of_pos (by omega)] at h4
      exact Prod.ext (by omega) (by omega)

/-- The first displayed identity (l.2942): `(r - 3t)² + 3(r + t)² = 4(r² + 3t²)`. -/
theorem combQX_invol_identity_one (r t : ℤ) :
    (r - 3 * t) ^ 2 + 3 * (r + t) ^ 2 = 4 * (r ^ 2 + 3 * t ^ 2) := by
  ring

/-- The second displayed identity (l.2943): `(r + 3t)² + 3(r - t)² = 4(r² + 3t²)`. -/
theorem combQX_invol_identity_two (r t : ℤ) :
    (r + 3 * t) ^ 2 + 3 * (r - t) ^ 2 = 4 * (r ^ 2 + 3 * t ^ 2) := by
  ring

/-- **The involution preserves `r² + 3t²`** (l.2945). -/
theorem combQX_invol_form {x : ℤ × ℤ} (hx : x ∈ combQX_oddPairs) :
    (combQX_invol x).1 ^ 2 + 3 * (combQX_invol x).2 ^ 2 = x.1 ^ 2 + 3 * x.2 ^ 2 := by
  obtain ⟨r, t⟩ := x
  obtain ⟨hr0, hr, ht0, ht⟩ := hx
  simp only at hr0 hr ht0 ht
  by_cases h : (r - t) % 4 = 0
  · obtain ⟨h1, h2⟩ := combQX_invol_first h
    have h3 : (2 * (combQX_invol (r, t)).1) ^ 2 = (r - 3 * t) ^ 2 := by rw [h1, sq_abs]
    have h4 : (2 * (combQX_invol (r, t)).2) ^ 2 = (r + t) ^ 2 := by rw [h2]
    have h5 := combQX_invol_identity_one r t
    show (combQX_invol (r, t)).1 ^ 2 + 3 * (combQX_invol (r, t)).2 ^ 2 = r ^ 2 + 3 * t ^ 2
    nlinarith
  · obtain ⟨h1, h2⟩ := combQX_invol_second hr ht h
    have h3 : (2 * (combQX_invol (r, t)).1) ^ 2 = (r + 3 * t) ^ 2 := by rw [h1]
    have h4 : (2 * (combQX_invol (r, t)).2) ^ 2 = (r - t) ^ 2 := by rw [h2, sq_abs]
    have h5 := combQX_invol_identity_two r t
    show (combQX_invol (r, t)).1 ^ 2 + 3 * (combQX_invol (r, t)).2 ^ 2 = r ^ 2 + 3 * t ^ 2
    nlinarith

/-- **The fixed points** (l.2945): a pair `(r, t)` of positive odd integers is fixed iff
`r = t` (the fixed-point condition `(r + t)/2 = t` of the first branch) or `r = 3t` (the
condition `(r + 3t)/2 = r` of the second branch). -/
theorem combQX_invol_fixed_iff {r t : ℤ} (hx : (r, t) ∈ combQX_oddPairs) :
    combQX_invol (r, t) = (r, t) ↔ r = t ∨ r = 3 * t := by
  obtain ⟨hr0, hr, ht0, ht⟩ := hx
  simp only at hr0 hr ht0 ht
  by_cases h : (r - t) % 4 = 0
  · obtain ⟨h1, h2⟩ := combQX_invol_first h
    constructor
    · intro hfix
      rw [hfix] at h2
      left
      simp only at h2
      omega
    · rintro (rfl | rfl)
      · rw [abs_of_neg (by omega)] at h1
        exact Prod.ext (by show (combQX_invol (r, r)).1 = r; omega)
          (by show (combQX_invol (r, r)).2 = r; omega)
      · omega
  · obtain ⟨h1, h2⟩ := combQX_invol_second hr ht h
    constructor
    · intro hfix
      rw [hfix] at h1
      right
      simp only at h1
      omega
    · rintro (rfl | rfl)
      · omega
      · rw [abs_of_pos (by omega)] at h2
        exact Prod.ext (by show (combQX_invol (3 * t, t)).1 = 3 * t; omega)
          (by show (combQX_invol (3 * t, t)).2 = t; omega)

/-- The branch of a fixed point: `r = t` lies in the first branch and `r = 3t` (`t` odd) in
the second. -/
theorem combQX_invol_fixed_branch {t : ℤ} (ht : t % 2 = 1) :
    (t - t) % 4 = 0 ∧ (3 * t - t) % 4 ≠ 0 := by
  constructor <;> omega

/-- **The two fixed sets are disjoint** (l.2945): no pair of positive integers has both
`r = t` and `r = 3t`. -/
theorem combQX_invol_fixed_disjoint {r t : ℤ} (ht : 0 < t) : ¬ (r = t ∧ r = 3 * t) := by
  rintro ⟨h1, h2⟩
  omega

/-- **The exponents contributed by the fixed sets** (l.2945): for odd `r`,
`(r² + 3r² - 4)/8 = (r² - 1)/2`, and for odd `t`, `((3t)² + 3t² - 4)/8 = (3t² - 1)/2`. -/
theorem combQX_invol_fixed_exponent {r : ℤ} (hr : r % 2 = 1) :
    (r ^ 2 + 3 * r ^ 2 - 4) / 8 = (r ^ 2 - 1) / 2 ∧
      ((3 * r) ^ 2 + 3 * r ^ 2 - 4) / 8 = (3 * r ^ 2 - 1) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
  have h1 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
  have h2 : (3 * (2 * k + 1)) ^ 2 = 36 * (k * k + k) + 9 := by ring
  rw [h2, h1]
  constructor <;> omega

end Ising3D
