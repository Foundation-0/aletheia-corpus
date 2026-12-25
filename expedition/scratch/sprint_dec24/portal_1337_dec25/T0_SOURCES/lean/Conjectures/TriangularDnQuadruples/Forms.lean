import Conjectures.TriangularDnQuadruples.Approx

/-!
# Five explicit linear forms (Section 7.2 of the written proof)

With `x = 1/M`, `θ₁ = √(1-x)`, `θ₂ = √(1+x)`, `t = θ₁ + θ₂` and `u = 2 - t`, the written proof's
functions are `f₀ = -u`, `g₁ = x u / t`, `f₁ = x u² / t`, `f₂ = -u⁴ (7t + 16) / 4` and
`f₃ = x u⁵ (11t + 30) / (4t)` (identities `idJ`, `id1`, `id2`, `id3`), and
`x²/4 ≤ u ≤ 0.2500001 x²` (`u_bounds`).  This replaces the power series of Lemma 7.1.

`window_real` is the real-variable core of Steps 1–5: given the integrality properties of the five
forms `I₀, J₁, I₁, I₂, I₃` and the bound `q ≤ 157 M⁸` (from the gap principle), the common
denominator `q` lies in the window `15.5 M² T < q < 0.501 p² M²`.
-/

namespace TriangularDnQuadruples

noncomputable section

/-! ### Algebraic identities -/

section Identities

variable {x a b : ℝ}

theorem idJ (h1 : a ^ 2 = 1 - x) (h2 : b ^ 2 = 1 + x) :
    (b - a - x) * (a + b) = x * (2 - (a + b)) := by
  linear_combination (-1 : ℝ) * h1 + h2

theorem id1 (h1 : a ^ 2 = 1 - x) (h2 : b ^ 2 = 1 + x) :
    (-4 * x + (x - 2) * a + (x + 2) * b) * (a + b) = x * (2 - (a + b)) ^ 2 := by
  linear_combination (-2 : ℝ) * h1 + 2 * h2

theorem id2 (h1 : a ^ 2 = 1 - x) (h2 : b ^ 2 = 1 + x) :
    4 * ((-64 - 40 * x ^ 2) + (32 - 34 * x + 7 * x ^ 2) * a + (32 + 34 * x + 7 * x ^ 2) * b) =
      -((2 - (a + b)) ^ 4 * (16 + 7 * (a + b))) := by
  linear_combination (-7 * x * a - 35 * x * b + 40 * x + 7 * a ^ 3 + 35 * a ^ 2 * b - 40 * a ^ 2 +
      70 * a * b ^ 2 - 160 * a * b + 47 * a + 70 * b ^ 3 - 240 * b ^ 2 + 155 * b + 120) * h1 +
    (-35 * x * a - 63 * x * b + 200 * x + 35 * a * b ^ 2 - 160 * a * b + 225 * a + 7 * b ^ 3 -
      40 * b ^ 2 + 117 * b - 120) * h2

theorem id3 (h1 : a ^ 2 = 1 - x) (h2 : b ^ 2 = 1 + x) :
    4 * (a + b) * ((-512 * x - 80 * x ^ 3) + (-120 + 196 * x - 92 * x ^ 2 + 11 * x ^ 3) * a +
      (120 + 196 * x + 92 * x ^ 2 + 11 * x ^ 3) * b) =
      x * (2 - (a + b)) ^ 5 * (11 * (a + b) + 30) := by
  linear_combination (55 * x ^ 3 - 11 * x ^ 2 * a ^ 2 - 66 * x ^ 2 * a * b + 80 * x ^ 2 * a -
      165 * x ^ 2 * b ^ 2 + 400 * x ^ 2 * b - 530 * x ^ 2 + 11 * x * a ^ 4 + 66 * x * a ^ 3 * b -
      80 * x * a ^ 3 + 165 * x * a ^ 2 * b ^ 2 - 400 * x * a ^ 2 * b + 151 * x * a ^ 2 +
      220 * x * a * b ^ 3 - 800 * x * a * b ^ 2 + 626 * x * a * b + 240 * x * a +
      165 * x * b ^ 4 - 800 * x * b ^ 3 + 1005 * x * b ^ 2 + 560 * x * b - 585 * x - 480) * h1 +
    (55 * x ^ 3 - 154 * x ^ 2 * a * b + 400 * x ^ 2 * a - 154 * x ^ 2 * b ^ 2 + 720 * x ^ 2 * b -
      640 * x ^ 2 + 66 * x * a * b ^ 3 - 400 * x * a * b ^ 2 + 846 * x * a * b - 240 * x * a +
      11 * x * b ^ 4 - 80 * x * b ^ 3 + 316 * x * b ^ 2 - 560 * x * b + 585 * x + 480) * h2

end Identities

/-! ### Size of `u = 2 - θ₁ - θ₂` -/

theorem u_bounds (x a b : ℝ) (hx0 : 0 < x) (hx : x ≤ 1 / 10 ^ 7) (h1 : a ^ 2 = 1 - x)
    (h2 : b ^ 2 = 1 + x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x ^ 2 / 4 ≤ 2 - (a + b) ∧ 2 - (a + b) ≤ 0.2500001 * x ^ 2 ∧ 1.9999999 ≤ a + b ∧
      a + b ≤ 2 := by
  set r := a * b with hr
  have hr0 : 0 ≤ r := mul_nonneg ha hb
  have hr2 : r ^ 2 = 1 - x ^ 2 := by rw [hr, mul_pow, h1, h2]; ring
  have hr1 : r ≤ 1 := by nlinarith
  have hrr : 1 - x ^ 2 ≤ r := by nlinarith
  have hb1 : 1 ≤ b := by nlinarith
  set t := a + b with ht
  have ht2 : t ^ 2 = 2 + 2 * r := by rw [ht]; linear_combination h1 + h2
  have ht0 : 0 ≤ t := by positivity
  have htle : t ≤ 2 := by nlinarith
  have ht1 : 1 ≤ t := by linarith
  set u := 2 - t with hu
  have key : u * (4 - u) * (1 + r) = 2 * x ^ 2 := by
    rw [hu]; linear_combination (-(1 + r)) * ht2 - 2 * hr2
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hxx : x ^ 2 ≤ 1 / 10 ^ 14 := by
    calc x ^ 2 ≤ (1 / 10 ^ 7) ^ 2 := by gcongr
      _ = 1 / 10 ^ 14 := by norm_num
  -- lower bound
  have low : x ^ 2 / 4 ≤ u := by
    have : u * (4 - u) * (1 + r) ≤ u * 4 * 2 := by
      have h4 : 4 - u ≤ 4 := by linarith
      have h5 : 1 + r ≤ 2 := by linarith
      have := mul_le_mul h4 h5 (by linarith) (by norm_num)
      calc u * (4 - u) * (1 + r) = u * ((4 - u) * (1 + r)) := by ring
        _ ≤ u * (4 * 2) := mul_le_mul_of_nonneg_left this hu0
        _ = u * 4 * 2 := by ring
    linarith
  -- crude upper bound
  have up0 : u ≤ x ^ 2 := by
    have : u * 3 * 1 ≤ u * (4 - u) * (1 + r) := by
      have h4 : (3 : ℝ) ≤ 4 - u := by linarith
      have h5 : (1 : ℝ) ≤ 1 + r := by linarith
      have := mul_le_mul h4 h5 (by norm_num) (by linarith)
      calc u * 3 * 1 = u * (3 * 1) := by ring
        _ ≤ u * ((4 - u) * (1 + r)) := mul_le_mul_of_nonneg_left this hu0
        _ = u * (4 - u) * (1 + r) := by ring
    linarith
  -- fine upper bound
  have up : u ≤ 0.2500001 * x ^ 2 := by
    have : u * (4 - x ^ 2) * (2 - x ^ 2) ≤ u * (4 - u) * (1 + r) := by
      have h4 : 4 - x ^ 2 ≤ 4 - u := by linarith
      have h5 : 2 - x ^ 2 ≤ 1 + r := by linarith
      have := mul_le_mul h4 h5 (by linarith) (by linarith)
      calc u * (4 - x ^ 2) * (2 - x ^ 2) = u * ((4 - x ^ 2) * (2 - x ^ 2)) := by ring
        _ ≤ u * ((4 - u) * (1 + r)) := mul_le_mul_of_nonneg_left this hu0
        _ = u * (4 - u) * (1 + r) := by ring
    have h8 : 7.9999998 ≤ (4 - x ^ 2) * (2 - x ^ 2) := by nlinarith
    have : u * 7.9999998 ≤ 2 * x ^ 2 := by
      calc u * 7.9999998 ≤ u * ((4 - x ^ 2) * (2 - x ^ 2)) := mul_le_mul_of_nonneg_left h8 hu0
        _ ≤ 2 * x ^ 2 := by linarith
    nlinarith
  refine ⟨low, up, ?_, htle⟩
  nlinarith

/-! ### The approximation errors -/

/-- Bounds for an error `e = qθ - p` with `(qθ)² - p² = A`. -/
theorem err_bounds (q θ A e : ℝ) (hq : 0 < q) (hθ : 0 < θ) (hA : 0 ≤ A)
    (he : e * (2 * q * θ - e) = A) (hp : 0 ≤ q * θ - e) :
    0 ≤ e ∧ A ≤ 2 * q * θ * e ∧ e * (q * θ) ≤ A ∧ 2 * q * θ * e = A + e ^ 2 := by
  have hpos : 0 < 2 * q * θ - e := by nlinarith [mul_pos hq hθ]
  have he0 : 0 ≤ e := by
    by_contra hc; push Not at hc
    have : e * (2 * q * θ - e) < 0 := mul_neg_of_neg_of_pos hc hpos
    linarith
  refine ⟨he0, by nlinarith, by nlinarith, by linear_combination he⟩

/-- `e² ≤ 10⁻⁹ A` when `q` is large. -/
theorem err_sq (q θ A e M c : ℝ) (hq : 0 < q) (hM : 65918161 ≤ M) (hc : 0.98 ≤ c)
    (hθ : c ≤ θ) (hA : 0 ≤ A) (he0 : 0 ≤ e) (hle : e * (q * θ) ≤ A)
    (hqA : A * (16.98 * M) ≤ q ^ 2) : e ^ 2 ≤ A / 10 ^ 9 := by
  have h1 : c * q * e ≤ A := by
    have : c * q * e ≤ e * (q * θ) := by nlinarith [mul_nonneg he0 hq.le]
    linarith
  have h2 : (c * q * e) ^ 2 ≤ A ^ 2 := by gcongr
  have h3 : A ^ 2 * (16.98 * M) ≤ A * q ^ 2 := by nlinarith
  have hq2 : 0 < q ^ 2 := by positivity
  have h4 : c ^ 2 * e ^ 2 * (16.98 * M) * q ^ 2 ≤ A * q ^ 2 := by nlinarith
  have h5 : c ^ 2 * e ^ 2 * (16.98 * M) ≤ A := le_of_mul_le_mul_right h4 hq2
  have h6 : 0.9604 * 16.98 * 65918161 * e ^ 2 ≤ c ^ 2 * e ^ 2 * (16.98 * M) := by
    have hc2 : 0.9604 ≤ c ^ 2 := by nlinarith
    have := mul_le_mul hc2 (show 16.98 * 65918161 ≤ 16.98 * M by linarith) (by norm_num)
      (by positivity)
    nlinarith [sq_nonneg e]
  nlinarith

/-- Bounds on the errors `e1 = q θ₁ - p₁` and `e2 = q θ₂ - p₂` used in Steps 1–5, where
`(q θ₁)² - p₁² = 16 p² K - 16 n²` and `(q θ₂)² - p₂² = p² (8K + 1)`. -/
theorem err_package (p n K M q θ₁ θ₂ e1 e2 x : ℝ) (hp : 3 ≤ p) (hn : 1 ≤ n)
    (hpn : p ^ 2 = 8 * n + 1) (hK : n ≤ K) (hM : M = 16 * K + 1) (hM0 : 65918161 ≤ M)
    (hq0 : 0 < q) (hqlow : 16.98 * p ^ 2 * M ^ 2 ≤ q ^ 2) (hx0 : 0 < x)
    (hxs : x ≤ 1 / 65918161) (hθ₁1 : θ₁ ≤ 1) (hθ₁x : 1 - x ≤ θ₁) (hθ₂1 : 1 ≤ θ₂)
    (hθ₂x : θ₂ ≤ 1 + x / 2)
    (he1 : e1 * (2 * q * θ₁ - e1) = 16 * p ^ 2 * K - 16 * n ^ 2) (he1p : 0 ≤ q * θ₁ - e1)
    (he2 : e2 * (2 * q * θ₂ - e2) = p ^ 2 * (8 * K + 1)) (he2p : 0 ≤ q * θ₂ - e2) :
    q * (e1 + e2) ≤ 0.7500001 * p ^ 2 * M ∧ q * (e1 - e2) ≤ 0.2500001 * p ^ 2 * M ∧
      0 < e1 - e2 ∧ e1 + e2 ≤ 4 * (e1 - e2) ∧ 0 ≤ e1 ∧ 0 ≤ e2 := by
  set A1 := 16 * p ^ 2 * K - 16 * n ^ 2 with hA1
  set A2 := p ^ 2 * (8 * K + 1) with hA2
  have hn0 : 0 ≤ n := by linarith
  have hp2 : 9 ≤ p ^ 2 := by nlinarith
  have hpK : 0 ≤ p ^ 2 * K := mul_nonneg (by positivity) (by linarith)
  have hpM' : p ^ 2 * M = 16 * (p ^ 2 * K) + p ^ 2 := by rw [hM]; ring
  have hA1le' : A1 ≤ 16 * (p ^ 2 * K) := by
    have : 0 ≤ 16 * n ^ 2 := by positivity
    rw [hA1]; linarith
  have hA1le : A1 ≤ p ^ 2 * M := by linarith
  have hA2e : A2 = 8 * (p ^ 2 * K) + p ^ 2 := by rw [hA2]; ring
  have hA2le : A2 ≤ p ^ 2 * M := by linarith
  have hA1ge : 14 * (p ^ 2 * K) + 2 * K ≤ A1 := by
    have h1 : n * n ≤ n * K := mul_le_mul_of_nonneg_left hK hn0
    have h2 : p ^ 2 * K = 8 * (n * K) + K := by rw [hpn]; ring
    have h3 : n ^ 2 = n * n := by ring
    rw [hA1]; linarith
  have hKM : 4000000 ≤ K := by linarith
  have hpK4 : p ^ 2 * 4000000 ≤ p ^ 2 * K := mul_le_mul_of_nonneg_left hKM (by positivity)
  have hA1pos : 0 ≤ A1 := by linarith
  have hA2pos : 0 ≤ A2 := by positivity
  have hqA1 : A1 * (16.98 * M) ≤ q ^ 2 := by
    have := mul_le_mul_of_nonneg_right hA1le (by positivity : (0 : ℝ) ≤ 16.98 * M)
    nlinarith
  have hqA2 : A2 * (16.98 * M) ≤ q ^ 2 := by
    have := mul_le_mul_of_nonneg_right hA2le (by positivity : (0 : ℝ) ≤ 16.98 * M)
    nlinarith
  have hθ₁0 : 0 < θ₁ := by linarith
  obtain ⟨E1a, E1b, E1c, E1d⟩ := err_bounds q θ₁ A1 e1 hq0 hθ₁0 hA1pos he1 he1p
  obtain ⟨E2a, E2b, E2c, E2d⟩ := err_bounds q θ₂ A2 e2 hq0 (by linarith) hA2pos he2 he2p
  have sq1 := err_sq q θ₁ A1 e1 M (1 - x) hq0 hM0 (by linarith) hθ₁x hA1pos E1a E1c hqA1
  have sq2 := err_sq q θ₂ A2 e2 M 1 hq0 hM0 (by norm_num) hθ₂1 hA2pos E2a E2c hqA2
  have hqe1 : 0 ≤ 2 * q * e1 := by positivity
  have hqe2 : 0 ≤ 2 * q * e2 := by positivity
  have B1u : 2 * q * e1 ≤ 1.0000001 * A1 := by
    have h0 : 2 * q * e1 * (1 - x) ≤ 2 * q * θ₁ * e1 := by
      have := mul_le_mul_of_nonneg_left hθ₁x hqe1
      linarith
    have h : 2 * q * e1 * (1 - x) ≤ A1 + A1 / 10 ^ 9 := by linarith
    have hAx : A1 * x ≤ A1 * (1 / 65918161) := mul_le_mul_of_nonneg_left hxs hA1pos
    have : A1 + A1 / 10 ^ 9 ≤ 1.0000001 * A1 * (1 - x) := by linarith
    have hx1 : 0 < 1 - x := by linarith
    exact le_of_mul_le_mul_right (by linarith) hx1
  have B1l : A1 ≤ 2 * q * e1 := by
    have := mul_le_mul_of_nonneg_left hθ₁1 hqe1
    linarith
  have B2u : 2 * q * e2 ≤ 1.0000001 * A2 := by
    have := mul_le_mul_of_nonneg_left hθ₂1 hqe2
    linarith
  have B2l : 0.9999999 * A2 ≤ 2 * q * e2 := by
    have h0 := mul_le_mul_of_nonneg_left hθ₂x hqe2
    have hqe : 0 ≤ q * e2 := by positivity
    have h1 : q * e2 ≤ A2 := by
      have := mul_le_mul_of_nonneg_left hθ₂1 hqe
      linarith
    have h2 : q * e2 * x ≤ A2 * x := mul_le_mul_of_nonneg_right h1 hx0.le
    have h3 : A2 * x ≤ A2 * (1 / 65918161) := mul_le_mul_of_nonneg_left hxs hA2pos
    linarith
  have Es : q * (e1 + e2) ≤ 0.7500001 * p ^ 2 * M := by linarith
  have Ed : q * (e1 - e2) ≤ 0.2500001 * p ^ 2 * M := by linarith
  have Edpos' : 0 < q * (e1 - e2) := by linarith
  have Edpos : 0 < e1 - e2 := pos_of_mul_pos_right Edpos' hq0.le
  have Eratio : e1 + e2 ≤ 4 * (e1 - e2) := by
    have : q * (e1 + e2) ≤ q * (4 * (e1 - e2)) := by linarith
    exact le_of_mul_le_mul_left this hq0
  exact ⟨Es, Ed, Edpos, Eratio, E1a, E2a⟩

/-! ### Steps 1–5 -/

/-- Step 1: `I₀` excludes `q ≤ 0.6 p M²`. -/
theorem step1_core (p q u x M s : ℝ) (hp : 3 ≤ p) (hq0 : 0 < q) (hM1 : 0 < M)
    (hMx : M * x = 1) (hu2 : u ≤ 0.2500001 * x ^ 2) (hqp : 4.1206 * p * M ≤ q)
    (Es : q * s ≤ 0.7500001 * p ^ 2 * M) (hs0 : 0 ≤ s) (hq : q ≤ 0.6 * p * M ^ 2)
    (hge : p - 1 ≤ 2 * (q * u + s)) : False := by
  have hp0 : 0 < p := by linarith
  have f1 : q * u ≤ 0.15000006 * p := by
    have h1 : q * u ≤ q * (0.2500001 * x ^ 2) := mul_le_mul_of_nonneg_left hu2 hq0.le
    have h2 : q * x ^ 2 ≤ 0.6 * p * (M * x) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hq (sq_nonneg x)
      linarith [show 0.6 * p * M ^ 2 * x ^ 2 = 0.6 * p * (M * x) ^ 2 by ring]
    rw [hMx] at h2
    nlinarith
  have f2 : s * 4.1206 ≤ 0.7500001 * p := by
    have h1 : s * (4.1206 * p * M) ≤ s * q := mul_le_mul_of_nonneg_left hqp hs0
    have hpM : 0 < p * M := by positivity
    have : s * 4.1206 * (p * M) ≤ 0.7500001 * p * (p * M) := by nlinarith
    exact le_of_mul_le_mul_right this hpM
  nlinarith

/-- Step 2: `J₁` excludes `0.6 p M² < q ≤ 15.5 M² T`. -/
theorem step2_core (p q x M T d g : ℝ) (hp : 3 ≤ p) (hM0 : 65918161 ≤ M)
    (hMx : M * x = 1) (hT : 0 < T) (hTM : T ^ 2 = M) (hPM : 2 * p ^ 2 ≤ M + 1)
    (hg0 : 0 < g) (hgx : g ≤ 0.1250001 * x ^ 3) (Ed : q * d ≤ 0.2500001 * p ^ 2 * M)
    (hd : 0 < d) (hqa : 0.6 * p * M ^ 2 < q) (hqb : q ≤ 15.5 * M ^ 2 * T)
    (hge : 2 ≤ T * (q * g + d)) : False := by
  have hM1 : 0 < M := by linarith
  have hp0 : 0 < p := by linarith
  have hT3 : T ^ 2 * M ^ 2 * x ^ 3 = 1 := by
    rw [hTM, show M * M ^ 2 * x ^ 3 = (M * x) ^ 3 by ring, hMx, one_pow]
  have hpT : p ≤ 0.7072 * T := by nlinarith
  by_cases hq3 : q ≤ 3 * M ^ 2 * T
  · have f1 : T * (q * g) ≤ 0.3750003 := by
      have : T * (q * g) ≤ T * (3 * M ^ 2 * T * (0.1250001 * x ^ 3)) := by gcongr
      have e : T * (3 * M ^ 2 * T * (0.1250001 * x ^ 3)) = 0.3750003 * (T ^ 2 * M ^ 2 * x ^ 3) := by
        ring
      rw [hT3] at e; linarith
    have f2 : T * d ≤ 0.295 := by
      have h1 : d * (0.6 * p * M ^ 2) ≤ d * q := mul_le_mul_of_nonneg_left hqa.le hd.le
      have hpM : 0 < p * M := by positivity
      have h' : d * (0.6 * M) ≤ 0.2500001 * p := by
        have : d * (0.6 * M) * (p * M) ≤ 0.2500001 * p * (p * M) := by nlinarith
        exact le_of_mul_le_mul_right this hpM
      have : T * d * (0.6 * T ^ 2) ≤ 0.2500001 * p * T := by
        rw [hTM]; nlinarith
      have : T * d * 0.6 * T ≤ 0.2500001 * p := by
        have : T * d * 0.6 * T * T ≤ 0.2500001 * p * T := by nlinarith
        exact le_of_mul_le_mul_right this hT
      nlinarith
    nlinarith
  · push Not at hq3
    have f1 : T * (q * g) ≤ 1.93750155 := by
      have : T * (q * g) ≤ T * (15.5 * M ^ 2 * T * (0.1250001 * x ^ 3)) := by gcongr
      have e : T * (15.5 * M ^ 2 * T * (0.1250001 * x ^ 3)) =
          1.93750155 * (T ^ 2 * M ^ 2 * x ^ 3) := by ring
      rw [hT3] at e; linarith
    have f2 : T * d ≤ 0.0417 := by
      have h1 : d * (3 * M ^ 2 * T) ≤ d * q := mul_le_mul_of_nonneg_left hq3.le hd.le
      have : T * d * (3 * M) * M ≤ 0.2500001 * p ^ 2 * M := by nlinarith
      have : T * d * (3 * M) ≤ 0.2500001 * p ^ 2 := le_of_mul_le_mul_right this hM1
      nlinarith
    nlinarith

/-- Step 3: `I₁` excludes `0.501 p² M² ≤ q ≤ 31.9 M⁴`. -/
theorem step3_core (p q x M F d s : ℝ) (hq0 : 0 < q) (hM0 : 65918161 ≤ M) (hMx : M * x = 1)
    (hPM : p ^ 2 ≤ M) (_hF0 : 0 < F) (hFx : F ≤ 0.0312501 * x ^ 5)
    (Ed : q * d ≤ 0.2500001 * p ^ 2 * M) (hd : 0 < d) (hs0 : 0 ≤ s)
    (hqa : 0.501 * p ^ 2 * M ^ 2 ≤ q) (hqb : q ≤ 31.9 * M ^ 4)
    (hge : 1 ≤ q * M * F + (2 * M * d - s)) : False := by
  have hM1 : 0 < M := by linarith
  have hx0 : 0 < x := by
    by_contra h; push Not at h; nlinarith
  have hpow : ∀ k : ℕ, M ^ k * x ^ k = 1 := fun k => by rw [← mul_pow, hMx, one_pow]
  have hqMF : q * M * F ≤ 0.0312501 * (q * x ^ 4) := by
    have : q * M * F ≤ q * M * (0.0312501 * x ^ 5) := by gcongr
    have e : q * M * (0.0312501 * x ^ 5) = 0.0312501 * (q * x ^ 4) * (M * x) := by ring
    rw [hMx, mul_one] at e; linarith
  by_cases hq5 : q ≤ 0.05 * M ^ 4
  · have h1 : q * x ^ 4 ≤ 0.05 := by
      have := mul_le_mul_of_nonneg_right hq5 (by positivity : (0 : ℝ) ≤ x ^ 4)
      have e := hpow 4
      nlinarith
    rcases eq_or_lt_of_le (sq_nonneg p) with hp | hp
    · -- `p = 0` is impossible here, since then `q * d ≤ 0`
      rw [← hp] at Ed; nlinarith
    have hEd : 2 * M * d * 0.501 ≤ 0.5000002 := by
      have h2 : d * (0.501 * p ^ 2 * M ^ 2) ≤ d * q := mul_le_mul_of_nonneg_left hqa hd.le
      have hpM : 0 < p ^ 2 * M := by positivity
      have : 2 * M * d * 0.501 * (p ^ 2 * M) ≤ 0.5000002 * (p ^ 2 * M) := by nlinarith
      exact le_of_mul_le_mul_right this hpM
    nlinarith
  · push Not at hq5
    have h1 : q * x ^ 4 ≤ 31.9 := by
      have := mul_le_mul_of_nonneg_right hqb (by positivity : (0 : ℝ) ≤ x ^ 4)
      have e := hpow 4
      nlinarith
    have h2 : d * M ^ 2 ≤ 5.000002 := by
      have h3 : d * (0.05 * M ^ 4) ≤ d * q := mul_le_mul_of_nonneg_left hq5.le hd.le
      have : d * M ^ 2 * (0.05 * M ^ 2) ≤ 5.000002 * (0.05 * M ^ 2) := by nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    have h3 : 2 * M * d ≤ 0.000001 := by
      have h4 : 2 * M * d * M ≤ 10.000004 := by nlinarith
      have h5 : 2 * M * d * 65918161 ≤ 2 * M * d * M := by
        have : 0 ≤ 2 * M * d := by positivity
        gcongr
      nlinarith
    nlinarith

/-- Step 4: `I₂` excludes `31.9 M⁴ ≤ q ≤ 33 M⁶`. -/
theorem step4_core (p q x M B e1 e2 : ℝ) (hq0 : 0 < q) (hM0 : 65918161 ≤ M) (hMx : M * x = 1)
    (hPM : p ^ 2 ≤ M) (_hB0 : 0 ≤ B) (hBx : B ≤ 0.0293 * x ^ 8)
    (Es : q * (e1 + e2) ≤ 0.7500001 * p ^ 2 * M) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (hqa : 31.9 * M ^ 4 ≤ q) (hqb : q ≤ 33 * M ^ 6)
    (hge : 1 ≤ q * M ^ 2 * B + ((32 * M ^ 2 - 34 * M + 7) * e1 + (32 * M ^ 2 + 34 * M + 7) * e2)) :
    False := by
  have hM1 : 0 < M := by linarith
  have hx0 : 0 < x := by
    by_contra h; push Not at h; nlinarith
  have hpow : ∀ k : ℕ, M ^ k * x ^ k = 1 := fun k => by rw [← mul_pow, hMx, one_pow]
  have hs0 : 0 ≤ e1 + e2 := by linarith
  have hf : q * M ^ 2 * B ≤ 0.0293 * (q * x ^ 6) := by
    have : q * M ^ 2 * B ≤ q * M ^ 2 * (0.0293 * x ^ 8) := by gcongr
    have e : q * M ^ 2 * (0.0293 * x ^ 8) = 0.0293 * (q * x ^ 6) * (M ^ 2 * x ^ 2) := by ring
    rw [hpow 2, mul_one] at e; linarith
  have herr : (32 * M ^ 2 - 34 * M + 7) * e1 + (32 * M ^ 2 + 34 * M + 7) * e2 ≤
      32.000001 * M ^ 2 * (e1 + e2) := by
    have h1 : (32 * M ^ 2 - 34 * M + 7) * e1 ≤ (32 * M ^ 2 + 34 * M + 7) * e1 := by
      gcongr; linarith
    have h2 : (32 * M ^ 2 + 34 * M + 7) * (e1 + e2) ≤ 32.000001 * M ^ 2 * (e1 + e2) := by
      gcongr; nlinarith
    nlinarith
  by_cases hq6 : q ≤ M ^ 6
  · have h1 : q * x ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hq6 (by positivity : (0 : ℝ) ≤ x ^ 6)
      rw [hpow 6] at this; linarith
    have h2 : (e1 + e2) * M ^ 3 ≤ 0.0236 := by
      have h3 : (e1 + e2) * (31.9 * M ^ 4) ≤ (e1 + e2) * q := mul_le_mul_of_nonneg_left hqa hs0
      have : (e1 + e2) * M ^ 3 * (31.9 * M) ≤ 0.0236 * (31.9 * M) := by nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    have h3 : 32.000001 * M ^ 2 * (e1 + e2) ≤ 0.76 := by
      have : 32.000001 * M ^ 2 * (e1 + e2) * M ≤ 0.76 * M := by nlinarith
      exact le_of_mul_le_mul_right this hM1
    nlinarith
  · push Not at hq6
    have h1 : q * x ^ 6 ≤ 33 := by
      have := mul_le_mul_of_nonneg_right hqb (by positivity : (0 : ℝ) ≤ x ^ 6)
      have e := hpow 6
      nlinarith
    have h2 : (e1 + e2) * M ^ 5 ≤ 0.7500001 * M := by
      have h3 : (e1 + e2) * M ^ 6 ≤ (e1 + e2) * q := mul_le_mul_of_nonneg_left hq6.le hs0
      have : (e1 + e2) * M ^ 5 * M ≤ 0.7500001 * M * M := by nlinarith
      exact le_of_mul_le_mul_right this hM1
    have h3 : 32.000001 * M ^ 2 * (e1 + e2) ≤ 0.001 := by
      have hM2 : (65918161 : ℝ) ^ 2 ≤ M ^ 2 := by gcongr
      have h4 : 32.000001 * M ^ 2 * (e1 + e2) * M ^ 2 ≤ 25 := by
        have : (e1 + e2) * M ^ 4 ≤ 0.7500001 := by
          have : (e1 + e2) * M ^ 4 * M ≤ 0.7500001 * M := by nlinarith
          exact le_of_mul_le_mul_right this hM1
        nlinarith
      have : 0 ≤ 32.000001 * M ^ 2 * (e1 + e2) := by positivity
      nlinarith
    nlinarith

/-- Step 5: `I₃` excludes `33 M⁶ ≤ q ≤ 157 M⁸`. -/
theorem step5_core (p q x M B d s : ℝ) (hq0 : 0 < q) (hM0 : 65918161 ≤ M) (hMx : M * x = 1)
    (hPM : p ^ 2 ≤ M) (_hB0 : 0 < B) (hBx : B ≤ 0.006348 * x ^ 11)
    (Ed : q * d ≤ 0.2500001 * p ^ 2 * M) (hd : 0 < d) (hs0 : 0 ≤ s)
    (hqa : 33 * M ^ 6 ≤ q) (hqb : q ≤ 157 * M ^ 8)
    (hge : 1 ≤ q * M ^ 3 * B + ((120 * M ^ 3 + 92 * M) * d - (196 * M ^ 2 + 11) * s)) :
    False := by
  have hM1 : 0 < M := by linarith
  have hx0 : 0 < x := by
    by_contra h; push Not at h; nlinarith
  have hpow : ∀ k : ℕ, M ^ k * x ^ k = 1 := fun k => by rw [← mul_pow, hMx, one_pow]
  have hf : q * M ^ 3 * B ≤ 0.006348 * 157 := by
    have : q * M ^ 3 * B ≤ q * M ^ 3 * (0.006348 * x ^ 11) := by gcongr
    have e : q * M ^ 3 * (0.006348 * x ^ 11) = 0.006348 * (q * x ^ 8) * (M ^ 3 * x ^ 3) := by ring
    rw [hpow 3, mul_one] at e
    have : q * x ^ 8 ≤ 157 := by
      have := mul_le_mul_of_nonneg_right hqb (by positivity : (0 : ℝ) ≤ x ^ 8)
      have e := hpow 8
      nlinarith
    nlinarith
  have herr : (120 * M ^ 3 + 92 * M) * d ≤ 0.001 := by
    have h1 : d * M ^ 4 ≤ 0.0076 := by
      have h2 : d * (33 * M ^ 6) ≤ d * q := mul_le_mul_of_nonneg_left hqa hd.le
      have h3 : 0.2500001 * p ^ 2 * M ≤ 0.2500001 * M * M := by nlinarith
      have : d * M ^ 4 * (33 * M ^ 2) ≤ 0.0076 * (33 * M ^ 2) := by nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hc : 120 * M ^ 3 + 92 * M ≤ 121 * M ^ 3 := by nlinarith
    have h3 : (120 * M ^ 3 + 92 * M) * d * M ≤ 121 * 0.0076 := by
      calc (120 * M ^ 3 + 92 * M) * d * M ≤ 121 * M ^ 3 * d * M := by gcongr
        _ = 121 * (d * M ^ 4) := by ring
        _ ≤ 121 * 0.0076 := by gcongr
    have : 0 ≤ (120 * M ^ 3 + 92 * M) * d := by positivity
    nlinarith
  have : 0 ≤ (196 * M ^ 2 + 11) * s := by positivity
  nlinarith

/-! ### The window -/

set_option maxHeartbeats 1000000 in
/-- **Steps 1–5.** Under the integrality properties `hI0`–`hI3` of the forms `I₀, J₁, I₁, I₂, I₃`
(with `p₁, p₂` the numerators, `T² = M`) and `16.98 p² M² ≤ q²`, `q ≤ 157 M⁸`, the common
denominator lies in Zone 2: `15.5 M² T < q < 0.501 p² M²`. -/
theorem window_real (p n K M T q p₁ p₂ : ℝ) (hp : 3 ≤ p) (hn : 1 ≤ n) (hpn : p ^ 2 = 8 * n + 1)
    (hK : n ≤ K) (hM : M = 16 * K + 1) (hM0 : 65918161 ≤ M) (hT : 0 < T) (hTM : T ^ 2 = M)
    (hq0 : 0 < q) (hqlow : 16.98 * p ^ 2 * M ^ 2 ≤ q ^ 2) (hqhigh : q ≤ 157 * M ^ 8)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (e₁ : (q * Real.sqrt (1 - 1 / M)) ^ 2 - p₁ ^ 2 = 16 * p ^ 2 * K - 16 * n ^ 2)
    (e₂ : (q * Real.sqrt (1 + 1 / M)) ^ 2 - p₂ ^ 2 = p ^ 2 * (8 * K + 1))
    (hI0 : 0 < 2 * q - p₁ - p₂ → p - 1 ≤ 2 * (2 * q - p₁ - p₂))
    (hJ1 : 0 < T * (p₂ - p₁ - q / M) → 2 ≤ T * (p₂ - p₁ - q / M))
    (hI1 : 0 < -4 * q + (1 - 2 * M) * p₁ + (2 * M + 1) * p₂ →
      1 ≤ -4 * q + (1 - 2 * M) * p₁ + (2 * M + 1) * p₂)
    (hI2 : (-64 * M ^ 2 - 40) * q + (32 * M ^ 2 - 34 * M + 7) * p₁ +
        (32 * M ^ 2 + 34 * M + 7) * p₂ < 0 →
      (-64 * M ^ 2 - 40) * q + (32 * M ^ 2 - 34 * M + 7) * p₁ +
        (32 * M ^ 2 + 34 * M + 7) * p₂ ≤ -1)
    (hI3 : 0 < (-512 * M ^ 2 - 80) * q + (-120 * M ^ 3 + 196 * M ^ 2 - 92 * M + 11) * p₁ +
        (120 * M ^ 3 + 196 * M ^ 2 + 92 * M + 11) * p₂ →
      1 ≤ (-512 * M ^ 2 - 80) * q + (-120 * M ^ 3 + 196 * M ^ 2 - 92 * M + 11) * p₁ +
        (120 * M ^ 3 + 196 * M ^ 2 + 92 * M + 11) * p₂) :
    15.5 * M ^ 2 * T < q ∧ q < 0.501 * p ^ 2 * M ^ 2 := by
  have hM1 : 0 < M := by linarith
  set x := 1 / M with hxdef
  have hxM : x * M = 1 := by rw [hxdef]; field_simp
  have hMx : M * x = 1 := by rw [mul_comm]; exact hxM
  have hx0 : 0 < x := by positivity
  have hxs : x ≤ 1 / 65918161 := by rw [hxdef]; gcongr
  have hx7 : x ≤ 1 / 10 ^ 7 := le_trans hxs (by norm_num)
  set θ₁ := Real.sqrt (1 - x) with hθ₁
  set θ₂ := Real.sqrt (1 + x) with hθ₂
  have h1 : θ₁ ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have h2 : θ₂ ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hθ₁0 : 0 ≤ θ₁ := Real.sqrt_nonneg _
  have hθ₂0 : 0 ≤ θ₂ := Real.sqrt_nonneg _
  have hθ₁1 : θ₁ ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hθ₁x : 1 - x ≤ θ₁ := (Real.le_sqrt (by linarith) (by linarith)).mpr (by nlinarith)
  have hθ₂1 : 1 ≤ θ₂ := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hθ₂x : θ₂ ≤ 1 + x / 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  obtain ⟨hu1, hu2, ht1, ht2⟩ := u_bounds x θ₁ θ₂ hx0 hx7 h1 h2 hθ₁0 hθ₂0
  set t := θ₁ + θ₂ with ht
  set u := 2 - t with hu
  have hupos : 0 < u := by
    have : 0 < x ^ 2 / 4 := by positivity
    linarith
  have htpos : 0 < t := by linarith
  have hP : 2 * p ^ 2 ≤ M + 1 := by linarith
  have hPM : p ^ 2 ≤ M := by linarith
  have hp0 : 0 < p := by linarith
  have hqp : 4.1206 * p * M ≤ q := by
    by_contra h
    push Not at h
    have h1 : q ^ 2 < (4.1206 * p * M) ^ 2 := by gcongr
    have e : (4.1206 * p * M) ^ 2 = 16.97934436 * (p ^ 2 * M ^ 2) := by ring
    have : 0 < p ^ 2 * M ^ 2 := by positivity
    linarith
  set e1 := q * θ₁ - p₁ with he1d
  set e2 := q * θ₂ - p₂ with he2d
  obtain ⟨Es, Ed, Edpos, Eratio, he1, he2⟩ := err_package p n K M q θ₁ θ₂ e1 e2 x hp hn hpn hK hM
    hM0 hq0 hqlow hx0 hxs hθ₁1 hθ₁x hθ₂1 hθ₂x (by rw [he1d]; linear_combination e₁)
    (by rw [he1d]; linarith) (by rw [he2d]; linear_combination e₂) (by rw [he2d]; linarith)
  have hs0 : 0 ≤ e1 + e2 := by linarith
  -- Step 1
  have step1 : ¬ q ≤ 0.6 * p * M ^ 2 := by
    intro hq
    have hI : 2 * q - p₁ - p₂ = q * u + (e1 + e2) := by rw [hu, ht, he1d, he2d]; ring
    have hpos : 0 < 2 * q - p₁ - p₂ := by rw [hI]; positivity
    have hge := hI0 hpos
    rw [hI] at hge
    exact step1_core p q u x M (e1 + e2) hp hq0 hM1 hMx hu2 hqp Es hs0 hq hge
  -- Step 2
  have step2 : ¬ (0.6 * p * M ^ 2 < q ∧ q ≤ 15.5 * M ^ 2 * T) := by
    rintro ⟨hqa, hqb⟩
    set g := θ₂ - θ₁ - x with hg
    have hgt : g * t = x * u := idJ h1 h2
    have hg0 : 0 < g := by
      have : 0 < x * u := mul_pos hx0 hupos
      rw [← hgt] at this
      exact pos_of_mul_pos_left this htpos.le
    have hgx : g ≤ 0.1250001 * x ^ 3 := by
      have : g * 1.9999999 ≤ x * (0.2500001 * x ^ 2) := by
        calc g * 1.9999999 ≤ g * t := by gcongr
          _ = x * u := hgt
          _ ≤ x * (0.2500001 * x ^ 2) := by gcongr
      nlinarith
    have hJ : T * (p₂ - p₁ - q / M) = T * (q * g + (e1 - e2)) := by
      rw [hg, he1d, he2d, ← one_div_mul_eq_div, ← hxdef]; ring
    have hpos : 0 < T * (p₂ - p₁ - q / M) := by rw [hJ]; positivity
    have hge := hJ1 hpos
    rw [hJ] at hge
    exact step2_core p q x M T (e1 - e2) g hp hM0 hMx hT hTM hP hg0 hgx Ed Edpos hqa hqb hge
  -- Step 3
  have step3 : ¬ (0.501 * p ^ 2 * M ^ 2 ≤ q ∧ q ≤ 31.9 * M ^ 4) := by
    rintro ⟨hqa, hqb⟩
    set F := -4 * x + (x - 2) * θ₁ + (x + 2) * θ₂ with hF
    have hFt : F * t = x * u ^ 2 := id1 h1 h2
    have hF0 : 0 < F := by
      have : 0 < x * u ^ 2 := by positivity
      rw [← hFt] at this
      exact pos_of_mul_pos_left this htpos.le
    have hFx : F ≤ 0.0312501 * x ^ 5 := by
      have hu2' : u ^ 2 ≤ (0.2500001 * x ^ 2) ^ 2 := by gcongr
      have : F * 1.9999999 ≤ x * (0.2500001 * x ^ 2) ^ 2 := by
        calc F * 1.9999999 ≤ F * t := by gcongr
          _ = x * u ^ 2 := hFt
          _ ≤ x * (0.2500001 * x ^ 2) ^ 2 := by gcongr
      nlinarith
    have hI : -4 * q + (1 - 2 * M) * p₁ + (2 * M + 1) * p₂ =
        q * M * F + (2 * M * (e1 - e2) - (e1 + e2)) := by
      rw [hF, he1d, he2d, hxdef]; field_simp; ring
    have hpos : 0 < -4 * q + (1 - 2 * M) * p₁ + (2 * M + 1) * p₂ := by
      rw [hI]; have : 0 < q * M * F := by positivity
      have : 4 * (e1 - e2) < 2 * M * (e1 - e2) :=
        mul_lt_mul_of_pos_right (by linarith) Edpos
      linarith
    have hge := hI1 hpos
    rw [hI] at hge
    exact step3_core p q x M F (e1 - e2) (e1 + e2) hq0 hM0 hMx hPM hF0 hFx Ed Edpos hs0 hqa hqb hge
  -- Step 4
  have step4 : ¬ (31.9 * M ^ 4 ≤ q ∧ q ≤ 33 * M ^ 6) := by
    rintro ⟨hqa, hqb⟩
    set B := (-64 - 40 * x ^ 2) + (32 - 34 * x + 7 * x ^ 2) * θ₁ + (32 + 34 * x + 7 * x ^ 2) * θ₂
      with hB
    have hB4 : 4 * B = -(u ^ 4 * (16 + 7 * t)) := id2 h1 h2
    have hBn : -B ≤ 0.0293 * x ^ 8 := by
      have hu4 : u ^ 4 ≤ (0.2500001 * x ^ 2) ^ 4 := by gcongr
      have hm : u ^ 4 * (16 + 7 * t) ≤ (0.2500001 * x ^ 2) ^ 4 * 30 :=
        mul_le_mul hu4 (by linarith only [ht2]) (by positivity) (by positivity)
      have e : (0.2500001 * x ^ 2) ^ 4 * 30 = (0.2500001 : ℝ) ^ 4 * 30 * x ^ 8 := by ring
      have c : (0.2500001 : ℝ) ^ 4 * 30 ≤ 4 * 0.0293 := by norm_num
      have hx8 : 0 ≤ x ^ 8 := by positivity
      have h6 := mul_le_mul_of_nonneg_right c hx8
      linarith only [hB4, hm, e, h6]
    have hB0 : 0 ≤ -B := by
      have : 0 ≤ u ^ 4 * (16 + 7 * t) := by positivity
      linarith only [hB4, this]
    have hI : (-64 * M ^ 2 - 40) * q + (32 * M ^ 2 - 34 * M + 7) * p₁ +
        (32 * M ^ 2 + 34 * M + 7) * p₂ =
        -(q * M ^ 2 * (-B) + ((32 * M ^ 2 - 34 * M + 7) * e1 + (32 * M ^ 2 + 34 * M + 7) * e2)) := by
      rw [hB, he1d, he2d, hxdef]; field_simp; ring
    have hc1 : 0 < 32 * M ^ 2 - 34 * M + 7 := by
      have h6 : 65918161 * M ≤ M * M := mul_le_mul_of_nonneg_right hM0 (by linarith only [hM0])
      linarith only [h6, hM0]
    have hneg : (-64 * M ^ 2 - 40) * q + (32 * M ^ 2 - 34 * M + 7) * p₁ +
        (32 * M ^ 2 + 34 * M + 7) * p₂ < 0 := by
      rw [hI]
      have : 0 ≤ q * M ^ 2 * (-B) := by positivity
      have : 0 < (32 * M ^ 2 - 34 * M + 7) * e1 := mul_pos hc1 (by linarith)
      have : 0 ≤ (32 * M ^ 2 + 34 * M + 7) * e2 := by positivity
      linarith only [this, ‹0 < (32 * M ^ 2 - 34 * M + 7) * e1›, ‹0 ≤ q * M ^ 2 * (-B)›]
    have hle := hI2 hneg
    rw [hI] at hle
    exact step4_core p q x M (-B) e1 e2 hq0 hM0 hMx hPM hB0 hBn Es he1 he2 hqa hqb (by linarith)
  -- Step 5
  have step5 : ¬ (33 * M ^ 6 ≤ q ∧ q ≤ 157 * M ^ 8) := by
    rintro ⟨hqa, hqb⟩
    set B := (-512 * x - 80 * x ^ 3) + (-120 + 196 * x - 92 * x ^ 2 + 11 * x ^ 3) * θ₁ +
      (120 + 196 * x + 92 * x ^ 2 + 11 * x ^ 3) * θ₂ with hB
    have hB4 : 4 * t * B = x * u ^ 5 * (11 * t + 30) := id3 h1 h2
    have hB0 : 0 < B := by
      have : 0 < x * u ^ 5 * (11 * t + 30) := by positivity
      rw [← hB4] at this
      exact pos_of_mul_pos_right this (by positivity)
    have hBx : B ≤ 0.006348 * x ^ 11 := by
      have hu5 : u ^ 5 ≤ (0.2500001 * x ^ 2) ^ 5 := by gcongr
      have h4 : 4 * t * B ≤ x * (0.2500001 * x ^ 2) ^ 5 * 52 := by
        rw [hB4]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hu5 hx0.le) (by linarith only [ht2])
          (by positivity) (by positivity)
      have h5 : 4 * 1.9999999 * B ≤ 4 * t * B := by gcongr
      have e : x * (0.2500001 * x ^ 2) ^ 5 * 52 = (0.2500001 : ℝ) ^ 5 * 52 * x ^ 11 := by ring
      have c : (0.2500001 : ℝ) ^ 5 * 52 ≤ 4 * 1.9999999 * 0.006348 := by norm_num
      have hx11 : 0 ≤ x ^ 11 := by positivity
      have h6 := mul_le_mul_of_nonneg_right c hx11
      have hB0' := hB0.le
      nlinarith only [h4, h5, e, hx11, h6, hB0']
    have hI : (-512 * M ^ 2 - 80) * q + (-120 * M ^ 3 + 196 * M ^ 2 - 92 * M + 11) * p₁ +
        (120 * M ^ 3 + 196 * M ^ 2 + 92 * M + 11) * p₂ =
        q * M ^ 3 * B + ((120 * M ^ 3 + 92 * M) * (e1 - e2) - (196 * M ^ 2 + 11) * (e1 + e2)) := by
      rw [hB, he1d, he2d, hxdef]; field_simp; ring
    have herr0 : (196 * M ^ 2 + 11) * (e1 + e2) < (120 * M ^ 3 + 92 * M) * (e1 - e2) := by
      have h3 : (196 * M ^ 2 + 11) * (e1 + e2) ≤ (196 * M ^ 2 + 11) * (4 * (e1 - e2)) := by gcongr
      have h4 : (196 * M ^ 2 + 11) * 4 < 120 * M ^ 3 + 92 * M := by
        have h5 : 65918161 * M ^ 2 ≤ M * M ^ 2 := mul_le_mul_of_nonneg_right hM0 (sq_nonneg M)
        have h6 : 65918161 * M ≤ M * M := mul_le_mul_of_nonneg_right hM0 (by linarith only [hM0])
        linarith only [h5, h6, hM0]
      have := mul_lt_mul_of_pos_right h4 Edpos
      linarith only [h3, this]
    have hpos : 0 < (-512 * M ^ 2 - 80) * q + (-120 * M ^ 3 + 196 * M ^ 2 - 92 * M + 11) * p₁ +
        (120 * M ^ 3 + 196 * M ^ 2 + 92 * M + 11) * p₂ := by
      rw [hI]; have : 0 < q * M ^ 3 * B := by positivity
      linarith only [this, herr0]
    have hge := hI3 hpos
    rw [hI] at hge
    exact step5_core p q x M B (e1 - e2) (e1 + e2) hq0 hM0 hMx hPM hB0 hBx Ed Edpos hs0 hqa hqb hge
  -- assembly
  by_contra hcon
  rcases not_and_or.mp hcon with h | h
  · push Not at h
    by_cases hq6 : q ≤ 0.6 * p * M ^ 2
    · exact step1 hq6
    · exact step2 ⟨lt_of_not_ge hq6, h⟩
  · push Not at h
    by_cases h4 : q ≤ 31.9 * M ^ 4
    · exact step3 ⟨h, h4⟩
    · by_cases h6 : q ≤ 33 * M ^ 6
      · exact step4 ⟨(lt_of_not_ge h4).le, h6⟩
      · exact step5 ⟨(lt_of_not_ge h6).le, hqhigh⟩

end

end TriangularDnQuadruples
