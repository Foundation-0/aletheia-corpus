import Ising.PaperII.Moments.Recovery.Height
import Ising.PaperII.Moments.Heights.Moment

/-!
# Stage ExAF: exact recovery of `B_n` from its residues modulo `2^{9n}`; the arithmetic kernel

Source: Theorem ons:height, clause "`B_n` is recovered exactly by (ons:residues)-(ons:recovery)"
(tex 572, inventory entry J36 (d)), the equations (ons:residues), (ons:recovery) (tex 577-585,
J37) and the kernel (ons:arithmetic-kernel) (tex 586-589, J38) of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`.

* `exAF_recovery`: for `n ≥ 1`, every `k` and EVERY integer representative `r` of the residue
  `b_{n,k} = [y^k] B_n mod 2^{9n}`, the balanced residue `bal_{2^{9n}}(r)` is the integer
  coefficient `[y^k] B_n` (the height bound `2 |[y^k] B_n| < 2^{9n}` and `exAA_bal_two_pow_eq`);
* `exAF_bal_val`: the same for the canonical representative, the form occurring in the kernel;
* `exAF_B_eq_sum`: (ons:recovery), `B_n(y) = Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})` in `ℤ[y]`;
* `exAF_inner_sum`: its value at a real `y`;
* `exAF_Aiso_eq`, `exAF_Aiso_hasSum`: the arithmetic kernel is `Σ_{n ≥ 1} B_n(y) ξ^n`, as an
  identity of `tsum`s and as a `HasSum` whenever the series is summable;
* `exAF_M_mem_Icc`, `exAF_Aiso_summable_phys`, `exAF_Aiso_hasSum_phys`: for `K ≥ 0` the moments
  `M_n(K) = 2 d^n B_n(y)` lie in `[0, 1]`, so the series is summable at `ξ = d(K) x`,
  `0 ≤ x < 1`, the points at which the paper uses the kernel.

Nothing is evaluated at numerals.
-/

set_option autoImplicit false

open MeasureTheory

namespace Ising3D

open Polynomial

/-- The recovery condition: `2 |[y^k] B_n| < 2^{9n}` for `n ≥ 1`, from
`|[y^k] B_n| < 2^{8n} ≤ 2^{9n-1}` (ons:height-bound). -/
theorem exAF_two_mul_coeff_lt (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    2 * |(exAE_B n).coeff k| < 2 ^ (9 * n) := by
  obtain ⟨h1, h2, -⟩ := exAF_height n hn k
  have h3 : (2 : ℤ) ^ (9 * n) = 2 * 2 ^ (9 * n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h3]
  linarith

/-- **Exact recovery** (Theorem ons:height, tex 572, J36 (d); (ons:residues), tex 577-583, J37).
For `n ≥ 1`, every `k` and every integer representative `r` of the residue
`b_{n,k} = [y^k] B_n mod 2^{9n}`: `bal_{2^{9n}}(r) = [y^k] B_n`. -/
theorem exAF_recovery (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (r : ℤ)
    (hr : (r : ZMod (2 ^ (9 * n))) = exAF_b n k) :
    exAA_bal (2 ^ (9 * n)) r = (exAE_B n).coeff k :=
  exAA_bal_two_pow_eq (9 * n) r ((exAE_B n).coeff k) hr (exAF_two_mul_coeff_lt n hn k)

/-- Exact recovery from the canonical representative of the residue: for `n ≥ 1`,
`bal_{2^{9n}}(b_{n,k}) = [y^k] B_n` (the expression occurring in (ons:recovery) and in the
arithmetic kernel `exAF_Aiso`). -/
theorem exAF_bal_val (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ) = (exAE_B n).coeff k :=
  exAA_bal_zmod_val (9 * n) (exAF_b n k) ((exAE_B n).coeff k) rfl (exAF_two_mul_coeff_lt n hn k)

/-- **(ons:recovery), tex 583-585 (J37).** For `n ≥ 1`,
`B_n(y) = Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})` in `ℤ[y]`. -/
theorem exAF_B_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    exAE_B n = ∑ k ∈ Finset.range (2 * n + 1),
      C (exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ)) * X ^ k := by
  have hdeg : (exAE_B n).natDegree < 2 * n + 1 :=
    Nat.lt_succ_of_le (exAE_height_divisibility n hn).2
  conv_lhs => rw [as_sum_range' (exAE_B n) (2 * n + 1) hdeg]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [exAF_bal_val n hn k, C_mul_X_pow_eq_monomial]

/-- The value of (ons:recovery) at a real `y`: for `n ≥ 1`,
`Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k}) = B_n(y)`. This rewrites the inner sums of the arithmetic
kernel and of the series (ons:series). -/
theorem exAF_inner_sum (n : ℕ) (hn : 1 ≤ n) (y : ℝ) :
    ∑ k ∈ Finset.range (2 * n + 1),
      y ^ k * (exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ) : ℝ) = aeval y (exAE_B n) := by
  conv_rhs => rw [exAF_B_eq_sum n hn]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, algebraMap_int_eq, eq_intCast, mul_comm]

/-- **The arithmetic kernel in terms of the moment polynomials** ((ons:arithmetic-kernel),
tex 586-589, J38): `A_iso(y, ξ) = Σ_{n ≥ 1} ξ^n B_n(y)`, as an identity of `tsum`s (no
summability is needed for this form). -/
theorem exAF_Aiso_eq (y ξ : ℝ) :
    exAF_Aiso y ξ = ∑' n : ℕ, ξ ^ (n + 1) * aeval y (exAE_B (n + 1)) := by
  rw [exAF_Aiso]
  exact tsum_congr fun n ↦ by rw [exAF_inner_sum (n + 1) (Nat.succ_pos n) y]

/-- Whenever the series `Σ_{n ≥ 1} ξ^n B_n(y)` is summable, its sum is the arithmetic kernel
`A_iso(y, ξ)`. -/
theorem exAF_Aiso_hasSum (y ξ : ℝ)
    (h : Summable fun n : ℕ ↦ ξ ^ (n + 1) * aeval y (exAE_B (n + 1))) :
    HasSum (fun n : ℕ ↦ ξ ^ (n + 1) * aeval y (exAE_B (n + 1))) (exAF_Aiso y ξ) := by
  rw [exAF_Aiso_eq]
  exact h.hasSum

/-- For `K ≥ 0` the moments `M_n(K)` lie in `[0, 1]`: they are the moments of a probability
measure carried by `[0, 1]` (the folded Lee–Yang measure). -/
theorem exAF_M_mem_Icc (K : ℝ) (hK : 0 ≤ K) (n : ℕ) : 0 ≤ exAE_M n K ∧ exAE_M n K ≤ 1 := by
  obtain ⟨μ, hμ, -, -, hM⟩ := exAE_moment_exists K hK
  have hre : ∀ z : Circle, 0 ≤ (1 + (z : ℂ).re) / 2 ∧ (1 + (z : ℂ).re) / 2 ≤ 1 := by
    intro z
    have h1 : |(z : ℂ).re| ≤ 1 := by
      have h2 := Complex.abs_re_le_norm (z : ℂ)
      rwa [Circle.norm_coe] at h2
    have h3 := abs_le.1 h1
    constructor <;> linarith [h3.1, h3.2]
  rw [← hM n]
  refine ⟨integral_nonneg fun z ↦ pow_nonneg (hre z).1 n, ?_⟩
  have h4 : ∫ z : Circle, ((1 + (z : ℂ).re) / 2) ^ n ∂μ ≤ ∫ _z : Circle, (1 : ℝ) ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦ pow_nonneg (hre z).1 n)
      (integrable_const 1) (Filter.Eventually.of_forall fun z ↦ pow_le_one₀ (hre z).1 (hre z).2)
  simpa using h4

/-- For `K ≥ 0` and `0 ≤ x < 1` the series `Σ_{n ≥ 1} (d x)^n B_n(y)`, `y = e^{-4K}`,
`d = (1-y)/4`, is summable: its terms are `x^n M_n(K)/2 ∈ [0, x^n/2]`. -/
theorem exAF_Aiso_summable_phys (K : ℝ) (hK : 0 ≤ K) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun n : ℕ ↦ (exAE_d K * x) ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)) := by
  have hterm : ∀ n : ℕ, (exAE_d K * x) ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)) =
      x ^ (n + 1) * (exAE_M (n + 1) K / 2) := by
    intro n
    rw [exAE_M]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_pow]
    ring
  have hgeo : Summable fun n : ℕ ↦ x ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hx0 hx1)
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeo
  · rw [hterm]
    exact mul_nonneg (pow_nonneg hx0 _) (by linarith [(exAF_M_mem_Icc K hK (n + 1)).1])
  · rw [hterm]
    have h1 := (exAF_M_mem_Icc K hK (n + 1)).2
    have h2 : (0 : ℝ) ≤ x ^ (n + 1) := pow_nonneg hx0 _
    nlinarith

/-- **The arithmetic kernel on the physical domain.** For `K ≥ 0` and `0 ≤ x < 1`, with
`y = e^{-4K}` and `d = (1-y)/4`: `A_iso(y, d x) = Σ_{n ≥ 1} (d x)^n B_n(y)`, the series being
summable. -/
theorem exAF_Aiso_hasSum_phys (K : ℝ) (hK : 0 ≤ K) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (exAE_d K * x) ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)))
      (exAF_Aiso (exAE_y K) (exAE_d K * x)) :=
  exAF_Aiso_hasSum _ _ (exAF_Aiso_summable_phys K hK x hx0 hx1)

end Ising3D
