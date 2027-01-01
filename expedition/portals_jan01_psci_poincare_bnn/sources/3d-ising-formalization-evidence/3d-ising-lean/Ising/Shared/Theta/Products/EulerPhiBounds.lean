import Ising.Shared.Foundations.Prelude

/-!
# Euler's function: Wallis-type bounds for `φ(q²)² / φ(q)`

`φ(q²)² / φ(q) = ∏_{m ≥ 0} (1 - q^{2m+2}) / (1 - q^{2m+1})`, and since `j ↦ 1 - q^j` is
log-concave the square of the tail of this product is squeezed between two telescoping products.
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-- Euler's function `φ(t) = ∏_{n ≥ 1} (1 - tⁿ)`. -/
def eulerPhi (t : ℝ) : ℝ := ∏' n : ℕ, (1 - t ^ (n + 1))

/-- The first `M` factors of `∏_m (1 - q^{2m+2}) / (1 - q^{2m+1})`. -/
def oddEvenHead (q : ℝ) (M : ℕ) : ℝ :=
  ∏ m ∈ Finset.range M, (1 - q ^ (2 * m + 2)) / (1 - q ^ (2 * m + 1))

/-- For `0 ≤ q < 1` the factors `1 - q^{n+1}` of Euler's function are positive. -/
theorem eulerPhi_factor_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    0 < 1 - q ^ (n + 1) := by
  have : q ^ (n + 1) < 1 := pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero n)
  linarith

/-- For `0 ≤ q < 1` the logarithms of the factors of Euler's function are summable. -/
theorem eulerPhi_summable_log {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ Real.log (1 - q ^ (n + 1)) := by
  have hs : Summable fun n : ℕ ↦ -q ^ (n + 1) := by
    have := ((summable_geometric_of_lt_one hq0 hq1).mul_left q).neg
    simpa [pow_succ'] using this
  simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs

/-- For `0 ≤ q < 1`, `eulerPhi q` is the (convergent) infinite product of its factors. -/
theorem eulerPhi_hasProd {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasProd (fun n : ℕ ↦ 1 - q ^ (n + 1)) (eulerPhi q) :=
  (Real.multipliable_of_summable_log (eulerPhi_factor_pos hq0 hq1)
    (eulerPhi_summable_log hq0 hq1)).hasProd

/-- Euler's function is positive on `[0, 1)`. -/
theorem eulerPhi_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < eulerPhi q := by
  have h := Real.rexp_tsum_eq_tprod (eulerPhi_factor_pos hq0 hq1) (eulerPhi_summable_log hq0 hq1)
  rw [eulerPhi, ← h]
  exact Real.exp_pos _

/-- The first `2N` factors of Euler's function, split into even and odd exponents. -/
theorem prod_range_two_mul_one_sub_pow (q : ℝ) (N : ℕ) :
    ∏ n ∈ Finset.range (2 * N), (1 - q ^ (n + 1)) =
      (∏ n ∈ Finset.range N, (1 - (q ^ 2) ^ (n + 1))) *
        ∏ m ∈ Finset.range N, (1 - q ^ (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, Finset.prod_range_succ]
    ring

/-- `oddEvenHead q N` is the ratio of partial products `Φ_N(q²)² / Φ_{2N}(q)`. -/
theorem oddEvenHead_eq_partial {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    oddEvenHead q N = (∏ n ∈ Finset.range N, (1 - (q ^ 2) ^ (n + 1))) ^ 2 /
      ∏ n ∈ Finset.range (2 * N), (1 - q ^ (n + 1)) := by
  have hA : ∏ n ∈ Finset.range N, (1 - (q ^ 2) ^ (n + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun n _ ↦
      (eulerPhi_factor_pos (sq_nonneg q) (pow_lt_one₀ hq0 hq1 two_ne_zero) n).ne'
  rw [prod_range_two_mul_one_sub_pow, oddEvenHead, Finset.prod_div_distrib, sq,
    mul_div_mul_left _ _ hA]
  congr 1
  exact Finset.prod_congr rfl fun m _ ↦ by ring

/-- `oddEvenHead q N` converges to `φ(q²)² / φ(q)`. -/
theorem tendsto_oddEvenHead {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (oddEvenHead q) atTop (𝓝 (eulerPhi (q ^ 2) ^ 2 / eulerPhi q)) := by
  have h1 := ((eulerPhi_hasProd (sq_nonneg q)
    (pow_lt_one₀ hq0 hq1 two_ne_zero)).tendsto_prod_nat).pow 2
  have h2 := (eulerPhi_hasProd hq0 hq1).tendsto_prod_nat.comp
    (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun N hN ↦ by omega⟩ :
      Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop)
  exact (h1.div h2 (eulerPhi_pos hq0 hq1).ne').congr fun N ↦
    (oddEvenHead_eq_partial hq0 hq1 N).symm

/-- For `0 ≤ q < 1` and `k → ∞`, `1 - q^k → 1`. -/
theorem tendsto_one_sub_pow_comp {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) : Tendsto (fun N ↦ 1 - q ^ k N) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hk)

/-- Log-concavity of `j ↦ 1 - q^j`. -/
theorem one_sub_pow_sq_ge {q : ℝ} (hq0 : 0 ≤ q) (j : ℕ) :
    (1 - q ^ j) * (1 - q ^ (j + 2)) ≤ (1 - q ^ (j + 1)) ^ 2 := by
  have h : (1 - q ^ (j + 1)) ^ 2 - (1 - q ^ j) * (1 - q ^ (j + 2)) = q ^ j * (1 - q) ^ 2 := by
    ring
  have := mul_nonneg (pow_nonneg hq0 j) (sq_nonneg (1 - q))
  linarith

/-- One more factor of `oddEvenHead`. -/
theorem oddEvenHead_succ (q : ℝ) (N : ℕ) :
    oddEvenHead q (N + 1) =
      oddEvenHead q N * ((1 - q ^ (2 * N + 2)) / (1 - q ^ (2 * N + 1))) := by
  unfold oddEvenHead
  rw [Finset.prod_range_succ]

/-- Algebraic rearrangement used in the Wallis inductions. -/
theorem sq_mul_div_mul (x y z w : ℝ) : (x * (y / z)) ^ 2 * w = x ^ 2 * w * y ^ 2 / z ^ 2 := by
  ring

/-- Finite lower Wallis bound: `H_M² a_{2N+1} ≤ H_N² a_{2M+1}` for `M ≤ N`. -/
theorem oddEvenHead_sq_lower {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {M N : ℕ} (hMN : M ≤ N) :
    oddEvenHead q M ^ 2 * (1 - q ^ (2 * N + 1)) ≤
      oddEvenHead q N ^ 2 * (1 - q ^ (2 * M + 1)) := by
  induction N, hMN using Nat.le_induction with
  | base => exact le_refl _
  | succ N hMN ih =>
    have ha : 0 < 1 - q ^ (2 * N + 1) := eulerPhi_factor_pos hq0.le hq1 (2 * N)
    have hlc := one_sub_pow_sq_ge hq0.le (2 * N + 1)
    rw [show 2 * N + 1 + 2 = 2 * (N + 1) + 1 by ring, show 2 * N + 1 + 1 = 2 * N + 2 by ring]
      at hlc
    rw [oddEvenHead_succ, sq_mul_div_mul, le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlc
      (sq_nonneg (oddEvenHead q M))) ha.le
    have h2 := mul_le_mul_of_nonneg_right ih (sq_nonneg (1 - q ^ (2 * N + 2)))
    linear_combination h1 + h2

/-- Finite upper Wallis bound: `H_N² a_{2M+1}² ≤ H_M² a_{2M+2} a_{2N}` for `M < N`. -/
theorem oddEvenHead_sq_upper {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {M N : ℕ} (hMN : M + 1 ≤ N) :
    oddEvenHead q N ^ 2 * (1 - q ^ (2 * M + 1)) ^ 2 ≤
      oddEvenHead q M ^ 2 * (1 - q ^ (2 * M + 2)) * (1 - q ^ (2 * N)) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    have ha : 0 < 1 - q ^ (2 * M + 1) := eulerPhi_factor_pos hq0.le hq1 (2 * M)
    rw [oddEvenHead_succ, show 2 * (M + 1) = 2 * M + 2 by ring]
    field_simp
    exact le_refl _
  | succ N hMN ih =>
    have ha : 0 < 1 - q ^ (2 * N + 1) := eulerPhi_factor_pos hq0.le hq1 (2 * N)
    have hb : 0 < 1 - q ^ (2 * N + 2) := eulerPhi_factor_pos hq0.le hq1 (2 * N + 1)
    have hB : 0 < 1 - q ^ (2 * M + 2) := eulerPhi_factor_pos hq0.le hq1 (2 * M + 1)
    have hlc := one_sub_pow_sq_ge hq0.le (2 * N)
    rw [oddEvenHead_succ, show 2 * (N + 1) = 2 * N + 2 by ring, sq_mul_div_mul,
      div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right ih (sq_nonneg (1 - q ^ (2 * N + 2)))
    have h2 := mul_le_mul_of_nonneg_left hlc (by positivity :
      0 ≤ oddEvenHead q M ^ 2 * (1 - q ^ (2 * M + 2)) * (1 - q ^ (2 * N + 2)))
    linear_combination h1 + h2

/-- Lower Wallis-type bound for `(φ(q²)² / φ(q))²`. -/
theorem eulerPhi_ratio_sq_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (M : ℕ) :
    oddEvenHead q M ^ 2 / (1 - q ^ (2 * M + 1)) ≤ (eulerPhi (q ^ 2) ^ 2 / eulerPhi q) ^ 2 := by
  have hA : 0 < 1 - q ^ (2 * M + 1) := eulerPhi_factor_pos hq0.le hq1 (2 * M)
  have hT := (tendsto_oddEvenHead hq0.le hq1).pow 2
  have hL := ((tendsto_one_sub_pow_comp hq0.le hq1
    (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun N hN ↦ by omega⟩ :
      Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop)).const_mul
    (oddEvenHead q M ^ 2)).div_const (1 - q ^ (2 * M + 1))
  rw [mul_one] at hL
  refine le_of_tendsto_of_tendsto hL hT (eventually_atTop.2 ⟨M, fun N hN ↦ ?_⟩)
  rw [div_le_iff₀ hA]
  exact oddEvenHead_sq_lower hq0 hq1 hN

/-- Upper Wallis-type bound for `(φ(q²)² / φ(q))²`. -/
theorem eulerPhi_ratio_sq_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (M : ℕ) :
    (eulerPhi (q ^ 2) ^ 2 / eulerPhi q) ^ 2 ≤
      oddEvenHead q M ^ 2 * (1 - q ^ (2 * M + 2)) / (1 - q ^ (2 * M + 1)) ^ 2 := by
  have hA : 0 < 1 - q ^ (2 * M + 1) := eulerPhi_factor_pos hq0.le hq1 (2 * M)
  have hT := (tendsto_oddEvenHead hq0.le hq1).pow 2
  have hU := ((tendsto_one_sub_pow_comp hq0.le hq1
    (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun N hN ↦ by omega⟩ :
      Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop)).const_mul
    (oddEvenHead q M ^ 2 * (1 - q ^ (2 * M + 2)))).div_const ((1 - q ^ (2 * M + 1)) ^ 2)
  rw [mul_one] at hU
  refine le_of_tendsto_of_tendsto hT hU (eventually_atTop.2 ⟨M + 1, fun N hN ↦ ?_⟩)
  rw [le_div_iff₀ (by positivity)]
  exact oddEvenHead_sq_upper hq0 hq1 hN

end

end Ising3D
