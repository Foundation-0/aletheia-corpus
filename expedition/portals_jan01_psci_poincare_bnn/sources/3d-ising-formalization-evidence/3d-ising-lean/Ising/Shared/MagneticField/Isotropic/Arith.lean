import Ising.Shared.MagneticField.Isotropic.Definitions

/-!
# The bound function `φ(m) = (m/3)^{3/2}` (locked statements)

`φ` is convex and increasing with `φ(0) = 0`, so for indices `n_i ≤ M` with `Σ n_i ≤ M + r`,
`r ≤ M`, `Σ φ(n_i) ≤ φ(M) + φ(r)` (two parts `x, y` are merged if `x + y ≤ M` and replaced by
`M, x + y - M` otherwise; neither step decreases the sum). At `N = 3k²`, `φ(N) = k³` and
`φ(N) - φ(N - 1)` grows like `k/2`, which gives the gap.
-/

namespace Ising3D

/-- Increasing increments of a convex function on `[0, ∞)`: for `0 ≤ u ≤ v` and `0 ≤ d`,
`f(u + d) + f(v) ≤ f(u) + f(v + d)`. -/
theorem isoFldA_convex_incr {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) {u v d : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hd : 0 ≤ d) : f (u + d) + f v ≤ f u + f (v + d) := by
  rcases eq_or_lt_of_le (add_nonneg (sub_nonneg.2 huv) hd) with hD | hD
  · have h1 : d = 0 := by linarith
    have h2 : v = u := by linarith
    subst h1 h2
    simp
  · have hD0 : v - u + d ≠ 0 := hD.ne'
    have hu' : u ∈ Set.Ici (0 : ℝ) := hu
    have hv' : v + d ∈ Set.Ici (0 : ℝ) := by
      show (0 : ℝ) ≤ v + d
      linarith
    have ha : 0 ≤ (v - u) / (v - u + d) := div_nonneg (sub_nonneg.2 huv) hD.le
    have hb : 0 ≤ d / (v - u + d) := div_nonneg hd hD.le
    have hab : (v - u) / (v - u + d) + d / (v - u + d) = 1 := by
      rw [← add_div, div_self hD0]
    have hba : d / (v - u + d) + (v - u) / (v - u + d) = 1 := by linarith
    have e1 : (v - u) / (v - u + d) * u + d / (v - u + d) * (v + d) = u + d := by
      field_simp
      ring
    have e2 : d / (v - u + d) * u + (v - u) / (v - u + d) * (v + d) = v := by
      field_simp
      ring
    have c1 := hf.2 hu' hv' ha hb hab
    have c2 := hf.2 hu' hv' hb ha hba
    simp only [smul_eq_mul] at c1 c2
    rw [e1] at c1
    rw [e2] at c2
    have key : (v - u) / (v - u + d) * f u + d / (v - u + d) * f (v + d) +
        (d / (v - u + d) * f u + (v - u) / (v - u + d) * f (v + d)) = f u + f (v + d) := by
      have e3 : (v - u) / (v - u + d) * f u + d / (v - u + d) * f (v + d) +
          (d / (v - u + d) * f u + (v - u) / (v - u + d) * f (v + d)) =
          ((v - u) / (v - u + d) + d / (v - u + d)) * (f u + f (v + d)) := by ring
      rw [e3, hab, one_mul]
    linarith

/-- `φ(m) = m^{3/2} / √27`. -/
theorem isoFldA_phi_eq_rpow (m : ℕ) :
    isoFld_phi m = (m : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt 27 := by
  unfold isoFld_phi
  rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg m)]
  norm_num

/-- Two-point exchange for `φ`: if `a, b ≤ M ≤ a + b` then `φ(a) + φ(b) ≤ φ(M) + φ(a + b - M)`. -/
theorem isoFldA_phi_exchange {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hM : M ≤ a + b) :
    isoFld_phi a + isoFld_phi b ≤ isoFld_phi M + isoFld_phi (a + b - M) := by
  have hcast : ((a + b - M : ℕ) : ℝ) = (a : ℝ) + b - M := by
    rw [Nat.cast_sub hM]
    push_cast
    ring
  have h1 : (0 : ℝ) ≤ ((a + b - M : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : ((a + b - M : ℕ) : ℝ) ≤ a := by
    rw [hcast]
    have : (b : ℝ) ≤ M := by exact_mod_cast hb
    linarith
  have h3 : (0 : ℝ) ≤ (M : ℝ) - a := by
    have : (a : ℝ) ≤ M := by exact_mod_cast ha
    linarith
  have key : (((a + b - M : ℕ) : ℝ) + ((M : ℝ) - a)) ^ (3 / 2 : ℝ) + (a : ℝ) ^ (3 / 2 : ℝ) ≤
      ((a + b - M : ℕ) : ℝ) ^ (3 / 2 : ℝ) + ((a : ℝ) + ((M : ℝ) - a)) ^ (3 / 2 : ℝ) :=
    isoFldA_convex_incr (f := fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) (convexOn_rpow (by norm_num))
      h1 h2 h3
  have e1 : ((a + b - M : ℕ) : ℝ) + ((M : ℝ) - a) = b := by
    rw [hcast]
    ring
  have e2 : (a : ℝ) + ((M : ℝ) - a) = M := by ring
  rw [e1, e2] at key
  simp only [isoFldA_phi_eq_rpow]
  have hs : 0 < Real.sqrt 27 := by positivity
  rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hs]
  linarith

/-- `φ(0) = 0`. -/
theorem isoFldA_phi_zero : isoFld_phi 0 = 0 := by
  simp [isoFld_phi]

/-- `φ` is nonnegative. -/
theorem isoFldA_phi_nonneg (m : ℕ) : 0 ≤ isoFld_phi m :=
  Real.sqrt_nonneg _

/-- `φ` is monotone: `a ≤ b` gives `φ(a) ≤ φ(b)`. -/
theorem isoFldA_phi_mono {a b : ℕ} (hab : a ≤ b) : isoFld_phi a ≤ isoFld_phi b := by
  unfold isoFld_phi
  have : (a : ℝ) ≤ b := by exact_mod_cast hab
  gcongr

/-- Superadditivity of `φ`: `φ(a) + φ(b) ≤ φ(a + b)`. -/
theorem isoFldA_phi_superadd (a b : ℕ) : isoFld_phi a + isoFld_phi b ≤ isoFld_phi (a + b) := by
  have := isoFldA_phi_exchange (a := a) (b := b) (M := a + b) (by omega) (by omega) le_rfl
  rwa [Nat.sub_self, isoFldA_phi_zero, add_zero] at this

/-- Capped superadditivity: for indices `n_i ≤ M` with `s = Σ n_i ≤ 2M`, `Σ φ(n_i) ≤ φ(s)` if
`s ≤ M` and `Σ φ(n_i) ≤ φ(M) + φ(s - M)` otherwise. -/
theorem isoFldA_cap (M : ℕ) : ∀ l : List ℕ, (∀ n ∈ l, n ≤ M) → l.sum ≤ 2 * M →
    (l.map isoFld_phi).sum ≤
      if l.sum ≤ M then isoFld_phi l.sum else isoFld_phi M + isoFld_phi (l.sum - M)
  | [], _, _ => by simp [isoFldA_phi_zero]
  | n :: l, hl, hs => by
    have hn : n ≤ M := hl n (by simp)
    have hl' : ∀ m ∈ l, m ≤ M := fun m hm ↦ hl m (by simp [hm])
    simp only [List.sum_cons] at hs
    simp only [List.map_cons, List.sum_cons]
    have ih := isoFldA_cap M l hl' (by omega)
    by_cases h1 : l.sum ≤ M
    · simp only [h1, ↓reduceIte] at ih
      by_cases h2 : n + l.sum ≤ M
      · simp only [h2, ↓reduceIte]
        have := isoFldA_phi_superadd n l.sum
        linarith
      · simp only [h2, ↓reduceIte]
        have := isoFldA_phi_exchange hn h1 (by omega)
        linarith
    · simp only [h1, ↓reduceIte] at ih
      have h2 : ¬ n + l.sum ≤ M := by omega
      simp only [h2, ↓reduceIte]
      have := isoFldA_phi_superadd n (l.sum - M)
      have e : n + l.sum - M = n + (l.sum - M) := by omega
      rw [e]
      linarith

/-- `φ(3k² - 1) ≤ k³ - k/3`: indeed `(k³ - k/3)² - (3k² - 1)³/27 = (3k² - 1)²/27`. -/
theorem isoFldA_phi_pred {k : ℕ} (hk : 1 ≤ k) :
    isoFld_phi (3 * k ^ 2 - 1) ≤ (k : ℝ) ^ 3 - k / 3 := by
  unfold isoFld_phi
  have h1 : 1 ≤ 3 * k ^ 2 := by nlinarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := le_self_pow₀ hk1 (by norm_num)
  rw [Nat.cast_sub h1]
  push_cast
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg (3 * (k : ℝ) ^ 2 - 1)]

/-- `27 n² ≤ m³` means `n ≤ φ(m)`. -/
theorem isoFld_le_phi {n m : ℕ} (h : 27 * n ^ 2 ≤ m ^ 3) : (n : ℝ) ≤ isoFld_phi m := by
  unfold isoFld_phi
  have h' : (27 : ℝ) * (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by exact_mod_cast h
  rw [Real.le_sqrt (Nat.cast_nonneg n) (by positivity)]
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- **The gap at `N = 3k²`.** For every `C` and `h` there is `k ≥ 1` with `C ≤ 3k²` such that
every list of indices below `3k²` with sum at most `3k² + h` has `Σ φ(n_i) + C < k³`. -/
theorem isoFld_phi_gap (C : ℝ) (h : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ C ≤ ((3 * k ^ 2 : ℕ) : ℝ) ∧
    ∀ l : List ℕ, (∀ n ∈ l, n < 3 * k ^ 2) → l.sum ≤ 3 * k ^ 2 + h →
      (l.map isoFld_phi).sum + C < ((k ^ 3 : ℕ) : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (3 * (isoFld_phi (h + 1) + |C|))
  have hph := isoFldA_phi_nonneg (h + 1)
  have hC : C ≤ |C| := le_abs_self C
  have hkK : (K : ℝ) ≤ ((K + h + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hk1 : 1 ≤ K + h + 2 := by omega
  have hksq : K + h + 2 ≤ (K + h + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  refine ⟨K + h + 2, hk1, ?_, ?_⟩
  · have : ((K + h + 2 : ℕ) : ℝ) ≤ ((3 * (K + h + 2) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (show K + h + 2 ≤ 3 * (K + h + 2) ^ 2 by omega)
    linarith [abs_nonneg C]
  · intro l hl hs
    have hM : ∀ n ∈ l, n ≤ 3 * (K + h + 2) ^ 2 - 1 := fun n hn ↦ by
      have := hl n hn
      omega
    have hs2 : l.sum ≤ 2 * (3 * (K + h + 2) ^ 2 - 1) := by omega
    have cap := isoFldA_cap _ l hM hs2
    have hbound : (l.map isoFld_phi).sum ≤
        isoFld_phi (3 * (K + h + 2) ^ 2 - 1) + isoFld_phi (h + 1) := by
      split_ifs at cap with hc
      · have := isoFldA_phi_mono hc
        linarith
      · have := isoFldA_phi_mono (show l.sum - (3 * (K + h + 2) ^ 2 - 1) ≤ h + 1 by omega)
        linarith
    have hpred := isoFldA_phi_pred hk1
    push_cast at hpred hkK ⊢
    linarith

end Ising3D
