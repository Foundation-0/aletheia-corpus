import Ising.PaperII.Moments.Recovery.Height
import Ising.PaperII.Moments.Recovery.ProdBound
import Ising.PaperII.Moments.Heights.Product

/-!
# Stage ExAF: coefficient heights of the product polynomials `A_n`

Source: Theorem field:global, clause (field:height) for `A_n` (tex 728-731, entry J53 (h)),
and its proof in the appendix "Integer product factors and convergence" of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (tex 3955, J109):
"On `|y| = 2/3`, the preceding subsection gives `|B_n(y)| ≤ (2/11) 111^n`. We claim
`|A_n(y)| ≤ 111^n/(3n)` on this circle. […] Cauchy's estimate gives
`|[y^k] A_n(y)| ≤ (999/4)^n/(3n) < 2^{8n-1}`, completing (field:height)."

* `exAF_A_norm_le`: `|A_n(y)| ≤ 111^n/(3n)` on `|y| = 2/3`, by the induction along the divisor
  recursion (`exAF_pb_bound`, with the constants of the paper in `ExAFProdBound.lean`) applied
  to the values `A_n(y)`, `B_n(y)`, which satisfy the triangular relation
  (field:product-recursion) by `exAE_A_recursion`;
* `exAF_A_coeff_le`: `|[y^k] A_n| ≤ (999/4)^n/(3n)` (Cauchy on `|y| = 2/3`, degree at most `2n`);
* `exAF_A_height` (J109): both bounds, and `(999/4)^n/(3n) < 2^{8n-1}`;
* `exAF_field_height` (J53 (h), (field:height)): `|[y^k] B_n| < 2^{8n-1}` and
  `|[y^k] A_n| < 2^{8n-1}`.

Nothing is evaluated at numerals: all statements are for every `n ≥ 1`.
-/

set_option autoImplicit false

namespace Ising3D

open Polynomial

/-- **`|A_n(y)| ≤ 111^n/(3n)` on the circle `|y| = 2/3`** (tex 3955), for `n ≥ 1`. -/
theorem exAF_A_norm_le (n : ℕ) (hn : 1 ≤ n) (y : ℂ) (hy : ‖y‖ = 2 / 3) :
    ‖aeval y (exAE_A n)‖ ≤ 111 ^ n / (3 * n) := by
  refine exAF_pb_bound 111 (by norm_num) (fun k ↦ aeval y (exAE_A k))
    (fun k ↦ aeval y (exAE_B k)) (fun k hk ↦ ?_) (fun k hk ↦ exAF_B_norm_le k hk y hy) n hn
  have h := congrArg (aeval y) (exAE_A_recursion k hk)
  simpa only [map_mul, map_natCast, map_sub, map_sum, map_pow] using h

/-- **`|[y^k] A_n| ≤ (999/4)^n/(3n)`** (tex 3955: "Cauchy's estimate gives …"), for `n ≥ 1` and
every `k`. -/
theorem exAF_A_coeff_le (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    |(((exAE_A n).coeff k : ℤ) : ℝ)| ≤ (999 / 4) ^ n / (3 * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := exAF_ht_cauchy_two_thirds (exAE_A n) n (exAE_A_natDegree_le n) (1 / (3 * n))
    (by positivity) (fun y hy ↦ by
      have h1 := exAF_A_norm_le n hn y hy
      calc ‖aeval y (exAE_A n)‖ ≤ 111 ^ n / (3 * n) := h1
        _ = 1 / (3 * n) * 111 ^ n := by ring) k
  calc |(((exAE_A n).coeff k : ℤ) : ℝ)| ≤ 1 / (3 * n) * (999 / 4) ^ n := h
    _ = (999 / 4) ^ n / (3 * n) := by ring

/-- `(999/4)^n/(3n) < 2^{8n-1}` for `n ≥ 1` (tex 3955). -/
theorem exAF_A_const (n : ℕ) (hn : 1 ≤ n) :
    ((999 : ℝ) / 4) ^ n / (3 * n) < 2 ^ (8 * n - 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := exAF_ht_const n hn (1 / (3 * n)) (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith)
  calc ((999 : ℝ) / 4) ^ n / (3 * n) = 1 / (3 * n) * (999 / 4) ^ n := by ring
    _ < 2 ^ (8 * n - 1) := h

/-- `|[y^k] A_n| < 2^{8n-1}` in `ℤ`, for `n ≥ 1` and every `k`. -/
theorem exAF_A_coeff_lt (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    |(exAE_A n).coeff k| < 2 ^ (8 * n - 1) := by
  have h1 : |(((exAE_A n).coeff k : ℤ) : ℝ)| < 2 ^ (8 * n - 1) :=
    (exAF_A_coeff_le n hn k).trans_lt (exAF_A_const n hn)
  have h3 : ((|(exAE_A n).coeff k| : ℤ) : ℝ) < ((2 ^ (8 * n - 1) : ℤ) : ℝ) := by
    push_cast
    exact h1
  exact_mod_cast h3

/-- **Heights of the product polynomials** (tex 3955, J109). For `n ≥ 1`:
`|A_n(y)| ≤ 111^n/(3n)` on the circle `|y| = 2/3`, and for every `k`,
`|[y^k] A_n| ≤ (999/4)^n/(3n) < 2^{8n-1}`. -/
theorem exAF_A_height (n : ℕ) (hn : 1 ≤ n) :
    (∀ y : ℂ, ‖y‖ = 2 / 3 → ‖aeval y (exAE_A n)‖ ≤ 111 ^ n / (3 * n)) ∧
    (∀ k : ℕ, |(((exAE_A n).coeff k : ℤ) : ℝ)| ≤ (999 / 4) ^ n / (3 * n)) ∧
    ((999 : ℝ) / 4) ^ n / (3 * n) < 2 ^ (8 * n - 1) ∧
    ∀ k : ℕ, |(exAE_A n).coeff k| < 2 ^ (8 * n - 1) :=
  ⟨fun y hy ↦ exAF_A_norm_le n hn y hy, fun k ↦ exAF_A_coeff_le n hn k, exAF_A_const n hn,
    fun k ↦ exAF_A_coeff_lt n hn k⟩

/-- **(field:height), tex 728-731 (Theorem field:global, J53 (h)).** "Both polynomial families
satisfy the strict coefficient bounds `|[y^k] B_n(y)| < 2^{8n-1}`, `|[y^k] A_n(y)| < 2^{8n-1}`":
for every `n ≥ 1` and every `k`. -/
theorem exAF_field_height (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    |(exAE_B n).coeff k| < 2 ^ (8 * n - 1) ∧ |(exAE_A n).coeff k| < 2 ^ (8 * n - 1) :=
  ⟨(exAF_height n hn k).2.2, exAF_A_coeff_lt n hn k⟩

end Ising3D
