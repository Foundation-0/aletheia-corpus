import Ising.Shared.LowTemperature.Expansion.Definitions

/-!
# Quadratic arithmetic of `d(m) = ⌊m²/4⌋` (helpers for `LowTQuad` and `LowTGeom`)

* `4 d(m) + (m mod 2) = m²`, so `d(2k) = k²` and `d(2k + 1) = k² + k`.
* `d(t) = d(t - 1) + ⌊t/2⌋`; `d` is monotone and strictly increasing on `t ≥ 1`.
* Superadditivity `d(a) + d(b) ≤ d(a + b)`, strict by `2` when `a, b ≥ 2`, and its finite-sum
  versions.
* `r s ≤ d(r + s)`, with equality exactly when `|r - s| ≤ 1` (the balanced case).
* The capped convexity bound via the profile `g_M(s) = d(s)` (`s ≤ M`), `d(M) + d(s - M)` (`s > M`).
-/

namespace Ising3D

/-- Exact form of the floor: `4 d(m) + (m mod 2) = m²`. -/
theorem lowTG_d_sq (m : ℕ) : 4 * lowT_d m + m % 2 = m ^ 2 := by
  unfold lowT_d
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [show (2 * k) ^ 2 = 4 * (k * k) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · rw [show (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 by ring]
    omega

/-- `d(2k) = k²`. -/
theorem lowTG_d_two_mul (k : ℕ) : lowT_d (2 * k) = k * k := by
  have h := lowTG_d_sq (2 * k)
  rw [show (2 * k) ^ 2 = 4 * (k * k) by ring] at h
  omega

/-- `d(2k + 1) = k² + k`. -/
theorem lowTG_d_two_mul_add_one (k : ℕ) : lowT_d (2 * k + 1) = k * k + k := by
  have h := lowTG_d_sq (2 * k + 1)
  rw [show (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 by ring] at h
  omega

/-- `d(t) - d(t - 1) = ⌊t/2⌋` for `t ≥ 1`. -/
theorem lowTG_quad_diff (t : ℕ) (ht : 1 ≤ t) : lowT_d t = lowT_d (t - 1) + t / 2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' t
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, lowTG_d_two_mul, lowTG_d_two_mul_add_one,
      show 2 * (j + 1) / 2 = j + 1 by omega]
    ring
  · rw [show 2 * k + 1 - 1 = 2 * k by omega, lowTG_d_two_mul, lowTG_d_two_mul_add_one,
      show (2 * k + 1) / 2 = k by omega]

/-- `d` is monotone. -/
theorem lowTG_d_mono {a b : ℕ} (h : a ≤ b) : lowT_d a ≤ lowT_d b :=
  Nat.div_le_div_right (Nat.pow_le_pow_left h 2)

/-- `d` is strictly increasing on the integers `≥ 1`. -/
theorem lowTG_d_strictMono {a b : ℕ} (ha : 1 ≤ a) (h : a < b) : lowT_d a < lowT_d b := by
  have h1 := lowTG_quad_diff b (by omega)
  have h2 := lowTG_d_mono (show a ≤ b - 1 by omega)
  have h3 : 1 ≤ b / 2 := by omega
  omega

/-- Superadditivity: `d(a) + d(b) ≤ d(a + b)`. -/
theorem lowTG_d_add_le (a b : ℕ) : lowT_d a + lowT_d b ≤ lowT_d (a + b) := by
  have ha := lowTG_d_sq a
  have hb := lowTG_d_sq b
  have hab := lowTG_d_sq (a + b)
  have hsq : (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
  have h2a := Nat.mod_lt a two_pos
  have h2b := Nat.mod_lt b two_pos
  omega

/-- Strict superadditivity: `d(a) + d(b) + 2 ≤ d(a + b)` for `a, b ≥ 2`. -/
theorem lowTG_quad_superadd (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    lowT_d a + lowT_d b + 2 ≤ lowT_d (a + b) := by
  have ea := lowTG_d_sq a
  have eb := lowTG_d_sq b
  have eab := lowTG_d_sq (a + b)
  have hsq : (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
  have hab : 4 ≤ a * b := by nlinarith
  have h2a := Nat.mod_lt a two_pos
  have h2b := Nat.mod_lt b two_pos
  omega

/-- Superadditivity over a finite sum: `Σ_j d(f_j) ≤ d(Σ_j f_j)`. -/
theorem lowTG_sum_d_le {ι : Type*} [DecidableEq ι] (X : Finset ι) (f : ι → ℕ) :
    ∑ j ∈ X, lowT_d (f j) ≤ lowT_d (∑ j ∈ X, f j) := by
  induction X using Finset.induction_on with
  | empty => simp [lowT_d]
  | insert j X hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (Nat.add_le_add_left ih _).trans (lowTG_d_add_le _ _)

/-- Strict superadditivity over a finite sum with two distinct indices, all values `≥ 2`:
`Σ_j d(f_j) + 2 ≤ d(Σ_j f_j)`. -/
theorem lowTG_sum_d_strict {ι : Type*} [DecidableEq ι] (X : Finset ι) (f : ι → ℕ)
    (hf : ∀ j ∈ X, 2 ≤ f j) {j₁ j₂ : ι} (h₁ : j₁ ∈ X) (h₂ : j₂ ∈ X) (hne : j₁ ≠ j₂) :
    ∑ j ∈ X, lowT_d (f j) + 2 ≤ lowT_d (∑ j ∈ X, f j) := by
  have e1 : ∑ j ∈ X, lowT_d (f j) = lowT_d (f j₁) + ∑ j ∈ X.erase j₁, lowT_d (f j) :=
    (Finset.add_sum_erase X _ h₁).symm
  have e2 : ∑ j ∈ X, f j = f j₁ + ∑ j ∈ X.erase j₁, f j := (Finset.add_sum_erase X _ h₁).symm
  have hmem : j₂ ∈ X.erase j₁ := Finset.mem_erase.2 ⟨hne.symm, h₂⟩
  have hge : 2 ≤ ∑ j ∈ X.erase j₁, f j :=
    (hf j₂ h₂).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
  have h3 := lowTG_sum_d_le (X.erase j₁) f
  have h4 := lowTG_quad_superadd (f j₁) (∑ j ∈ X.erase j₁, f j) (hf j₁ h₁) hge
  rw [e1, e2]
  omega

/-- The product bound `r s ≤ d(r + s)`. -/
theorem lowTG_mul_le_d (r s : ℕ) : r * s ≤ lowT_d (r + s) := by
  have e := lowTG_d_sq (r + s)
  have h2 := Nat.mod_lt (r + s) two_pos
  have key : 4 * (r * s) ≤ (r + s) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((r : ℤ) - s)]
  omega

/-- Equality `r s = d(r + s)` holds exactly in the balanced case `|r - s| ≤ 1`. -/
theorem lowTG_mul_eq_d_iff (r s : ℕ) : r * s = lowT_d (r + s) ↔ r ≤ s + 1 ∧ s ≤ r + 1 := by
  constructor
  · intro h
    have e := lowTG_d_sq (r + s)
    rw [← h] at e
    have h2 := Nat.mod_lt (r + s) two_pos
    have key : ((r : ℤ) - s) ^ 2 < 4 := by
      have : ((r + s) ^ 2 : ℕ) < 4 * (r * s) + 2 := by omega
      zify at this
      nlinarith
    constructor
    · by_contra hc
      have : (2 : ℤ) ≤ r - s := by omega
      nlinarith
    · by_contra hc
      have : (2 : ℤ) ≤ s - r := by omega
      nlinarith
  · rintro ⟨h1, h2⟩
    rcases (show r = s ∨ r = s + 1 ∨ s = r + 1 by omega) with rfl | rfl | rfl
    · rw [show r + r = 2 * r by ring, lowTG_d_two_mul]
    · rw [show s + 1 + s = 2 * s + 1 by ring, lowTG_d_two_mul_add_one]
      ring
    · rw [show r + (r + 1) = 2 * r + 1 by ring, lowTG_d_two_mul_add_one]
      ring

/-- `lowT_Balanced (r + s) r s` is the condition `|r - s| ≤ 1`. -/
theorem lowTG_balanced_iff (r s : ℕ) : lowT_Balanced (r + s) r s ↔ r ≤ s + 1 ∧ s ≤ r + 1 := by
  unfold lowT_Balanced
  omega

/-- The exchange inequality: if `c ≤ a, b ≤ M` and `a + b = M + c`, then
`d(a) + d(b) ≤ d(M) + d(c)`. -/
theorem lowTG_d_exchange {a b c M : ℕ} (hca : c ≤ a) (haM : a ≤ M) (hcb : c ≤ b) (hbM : b ≤ M)
    (hs : a + b = M + c) : lowT_d a + lowT_d b ≤ lowT_d M + lowT_d c := by
  rcases Nat.eq_or_lt_of_le hca with h | h
  · subst h
    have : b = M := by omega
    subst this
    omega
  rcases Nat.eq_or_lt_of_le haM with h' | h'
  · subst h'
    have : b = c := by omega
    subst this
    omega
  have ea := lowTG_d_sq a
  have eb := lowTG_d_sq b
  have eM := lowTG_d_sq M
  have ec := lowTG_d_sq c
  have key : a ^ 2 + b ^ 2 + 2 ≤ M ^ 2 + c ^ 2 := by
    have hb : (b : ℤ) = M + c - a := by omega
    have hp : (1 : ℤ) ≤ ((a : ℤ) - c) * ((M : ℤ) - a) := by
      have : (1 : ℤ) ≤ (a : ℤ) - c := by omega
      have : (1 : ℤ) ≤ (M : ℤ) - a := by omega
      nlinarith
    zify
    rw [hb]
    nlinarith
  have h2a := Nat.mod_lt a two_pos
  have h2b := Nat.mod_lt b two_pos
  have h2M := Nat.mod_lt M two_pos
  have h2c := Nat.mod_lt c two_pos
  omega

/-- The capped profile `g_M(s)`: `d(s)` for `s ≤ M` and `d(M) + d(s - M)` for `s > M`. -/
def lowTG_capProfile (M s : ℕ) : ℕ := if s ≤ M then lowT_d s else lowT_d M + lowT_d (s - M)

/-- Adding one entry `x ≤ M` to a list: `d(x) + g_M(s) ≤ g_M(x + s)`. -/
theorem lowTG_capProfile_step {M x : ℕ} (hx : x ≤ M) (s : ℕ) :
    lowT_d x + lowTG_capProfile M s ≤ lowTG_capProfile M (x + s) := by
  unfold lowTG_capProfile
  by_cases hs : s ≤ M
  · by_cases hxs : x + s ≤ M
    · simp only [hs, hxs, ↓reduceIte]
      exact lowTG_d_add_le x s
    · simp only [hs, hxs, ↓reduceIte]
      exact lowTG_d_exchange (c := x + s - M) (by omega) hx (by omega) hs (by omega)
  · have hxs : ¬ x + s ≤ M := by omega
    simp only [hs, hxs, ↓reduceIte]
    have := lowTG_d_add_le x (s - M)
    rw [show x + (s - M) = x + s - M by omega] at this
    omega

/-- For a list with entries `≤ M`: `Σ d(l_j) ≤ g_M(Σ l_j)`. -/
theorem lowTG_capProfile_list (M : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x ≤ M) :
    (l.map lowT_d).sum ≤ lowTG_capProfile M l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := hl x (List.mem_cons_self ..)
    have := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    exact (Nat.add_le_add_left this _).trans (lowTG_capProfile_step hx _)

/-- **Capped convexity.** If every entry of `l` is at most `M` and `Σ l ≤ M + R`, then
`Σ d(l_j) ≤ d(M) + d(R)` (the hypothesis `R ≤ M` of the contract is not needed). -/
theorem lowTG_quad_capped (M R : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x ≤ M)
    (hsum : l.sum ≤ M + R) : (l.map lowT_d).sum ≤ lowT_d M + lowT_d R := by
  refine (lowTG_capProfile_list M l hl).trans ?_
  unfold lowTG_capProfile
  by_cases h : l.sum ≤ M
  · simp only [h, ↓reduceIte]
    exact (lowTG_d_mono h).trans (Nat.le_add_right _ _)
  · simp only [h, ↓reduceIte]
    exact Nat.add_le_add_left (lowTG_d_mono (by omega)) _

end Ising3D
