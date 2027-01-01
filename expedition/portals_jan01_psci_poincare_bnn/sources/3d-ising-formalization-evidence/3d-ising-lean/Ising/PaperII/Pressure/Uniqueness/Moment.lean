import Ising.PaperII.Moments.Heights.Main
import Ising.PaperII.Pressure.Uniqueness.Binom

/-!
# Paper II, stage P2D: the inverse moment transform (eq:inverse-moment) for `G_m`, `C_j`, `B_j`

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), section 6.3
(`sections/06-magnetic-field.tex`, l.170-192). The paper's normalized Newton sums `G_m(y)` are
the library's `exAE_q m ∈ ℤ[y]`, the polynomials `C_n` of (eq:divisibility) are `exAE_C n`
(defined by the right side of (eq:moment)) and `B_n = C_n/(1-y)^n` is `exAE_B n`.

* `p2D_C_eq_fwd`: `C_n` is the moment transform `p2D_fwd` of the sequence `G_m` (eq:moment);
* `p2D_inverse_moment`, `p2D_inverse_moment_B`: (eq:inverse-moment) in `ℤ[y]`, with the integer
  kernel, in terms of `C_j` and of `(1-y)^j B_j`;
* `p2D_inverse_moment_eval`: (eq:inverse-moment) as printed, at every real `y`;
* `p2D_C_eval`: `C_j(y) = (1-y)^j B_j(y)` at every real `y`;
* `p2D_q_eval_one`: `G_m(1) = (-1)^m` (independent spins).
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

/-- **(eq:moment)** for the library polynomials: `C_n = ½ binom(2n, n) + Σ_{m=1}^{n}
binom(2n, n+m) G_m` in `ℤ[y]`, that is `C_n = (p2D_fwd G) n`. (This is the definition of
`exAE_C`; that `C_n = (1-y)^n B_n` is `ExAEMain.exAE_main_J36`.) -/
theorem p2D_C_eq_fwd (n : ℕ) : exAE_C n = p2D_fwd exAE_q n := by
  simp only [exAE_C, p2D_fwd, map_natCast]

/-- **(eq:inverse-moment)** in `ℤ[y]`: for `m ≥ 1`,
`G_m = (-1)^m + Σ_{j=1}^{m} (-1)^{m-j} K(m,j) C_j`, where `K(m,j) = (m/j) binom(m+j-1, m-j)` is
the integer `p2D_invKer m j`. -/
theorem p2D_inverse_moment (m : ℕ) (hm : 1 ≤ m) : exAE_q m = p2D_inv exAE_C m := by
  have h : exAE_C = p2D_fwd exAE_q := funext p2D_C_eq_fwd
  rw [h]
  exact (p2D_inv_fwd exAE_q m hm).symm

/-- **(eq:inverse-moment)** in `ℤ[y]` with `C_j = (1-y)^j B_j` written out: for `m ≥ 1`,
`G_m = (-1)^m + Σ_{j=1}^{m} (-1)^{m-j} K(m,j) (1-y)^j B_j`. -/
theorem p2D_inverse_moment_B (m : ℕ) (hm : 1 ≤ m) :
    exAE_q m = (-1) ^ m + ∑ j ∈ Finset.Icc 1 m,
      C ((-1) ^ (m - j) * p2D_invKer m j) * ((1 - X) ^ j * exAE_B j) := by
  have h := p2D_inverse_moment m hm
  unfold p2D_inv at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  rw [(exAE_height_divisibility j hj.1).1, map_mul, map_pow, map_neg, map_one,
    eq_intCast (C : ℤ →+* ℤ[X])]

/-- `C_j(y) = (1-y)^j B_j(y)` at every real `y`, for `j ≥ 1` (section 6.3, l.171). -/
theorem p2D_C_eval (y : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    aeval y (exAE_C j) = (1 - y) ^ j * aeval y (exAE_B j) := by
  rw [(exAE_height_divisibility j hj).1, map_mul, map_pow, map_sub, map_one, aeval_X]

/-- **(eq:inverse-moment) as printed**: for every real `y` and `m ≥ 1`,
`G_m(y) = (-1)^m + Σ_{j=1}^{m} (-1)^{m-j} (m/j) binom(m+j-1, m-j) C_j(y)`. -/
theorem p2D_inverse_moment_eval (y : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    aeval y (exAE_q m) = (-1) ^ m + ∑ j ∈ Finset.Icc 1 m,
      (-1) ^ (m - j) * ((m : ℝ) / j) * (Nat.choose (m + j - 1) (m - j) : ℝ) *
        aeval y (exAE_C j) := by
  rw [p2D_inverse_moment m hm]
  unfold p2D_inv
  rw [map_add, map_pow, map_neg, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_intCast]
  have hk : ((p2D_invKer m j : ℤ) : ℝ) =
      (m : ℝ) / j * (Nat.choose (m + j - 1) (m - j) : ℝ) := by
    have := congrArg (Rat.cast : ℚ → ℝ) (p2D_invKer_cast m j hj.1 hj.2)
    push_cast at this
    exact this
  rw [hk]
  ring

/-- At `y = 1` (independent spins) the normalized Newton sums are `G_m(1) = (-1)^m`, `m ≥ 1`:
every `C_j(1)` vanishes and only the logarithmic term of (eq:inverse-moment) remains. -/
theorem p2D_q_eval_one (m : ℕ) (hm : 1 ≤ m) : aeval (1 : ℝ) (exAE_q m) = (-1) ^ m := by
  rw [p2D_inverse_moment_eval 1 m hm, Finset.sum_eq_zero, add_zero]
  intro j hj
  simp only [Finset.mem_Icc] at hj
  rw [p2D_C_eval 1 j hj.1, sub_self, zero_pow (by omega), zero_mul, mul_zero]

end Ising3D
