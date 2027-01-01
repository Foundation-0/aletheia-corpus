import Ising.PaperII.Numerics.WalkRecursion.Cache
import Ising.PaperII.Numerics.WalkRecursion.Calls
import Ising.PaperII.Numerics.WalkRecursion.Symm
import Ising.PaperII.Moments.Recovery.Definitions

/-!
# Stage SawT: the self-avoiding-walk tree recursion for the moment polynomials (summary)

Task of 3 December 2026 (`evidence/compnote_2026_12_03/ANCHOR.md`): an optimized algorithm,
with proof, for the moment polynomials `q_m = exAE_q m` of the exact-solution paper, from which
the polynomials `C_n = exAE_C n`, `B_n = exAE_B n` and the residues `b_{n,k} = exAF_b n k` are
computed. The recursion is `sawT_R` (exact series) and `sawT_Rt` (as run, truncated) of
`SawTDefs.lean`; its calls are indexed by self-avoiding walks.

| Step of the proof | File | Statements |
|---|---|---|
| congruences modulo `z^{r+1}` | `SawTSeries.lean` | `sawT_mul_congr`, `sawT_invOfUnit_congr` |
| lattice facts | `SawTLattice.lean` | `sawT_bonds_insert`, `sawT_ball_step` |
| 1, 2, 3 | `SawTXi.lean` | `sawT_Xi_split_act`, `sawT_root_quot`, `sawT_Xi_boost` |
| 4 telescoping, 8 congruence | `SawTStep.lean` | `sawT_step_ratio`, `sawT_step_congr` |
| 5 exactness, 6 density | `SawTExact.lean` | `sawT_exact`, `sawT_rho_coeff` |
| 7 variables | `SawTReflect.lean` | `sawT_rooted_reflect` |
| main theorem | `SawTMoment.lean` | `sawT_main`, `sawT_main_coeff` |
| 8 as run | `SawTTrunc.lean` | `sawT_Rt_coeff`, `sawT_Rt_poly`, `sawT_main_trunc` |
| 9 cache | `SawTCache.lean` | `sawT_R_local`, `sawT_R_translate`, `sawT_R_boost` |
| 9 signed permutations | `SawTSymm.lean` | `sawT_Rt_symm`, `sawT_Rt_signedPerm` |
| number of calls | `SawTCalls.lean` | `sawT_calls_le_div` |

This file: `sawT_Cout N n`, the polynomial `C_n` assembled from the output of the recursion
with budget `N`, the identities `sawT_C_eq`, `sawT_B_eq`, `sawT_b_eq`, and the summary
`sawT_pipeline`. Nothing is evaluated: every statement is universally quantified.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-- The moment polynomial `C_n` assembled from the output of the recursion as run with budget
`N`: `½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) · (-reflect_{3m} [z^m] sawT_rhot N)`. It is
`exAE_C n` for `n ≤ N` (`sawT_C_eq`). -/
def sawT_Cout (N n : ℕ) : ℤ[X] :=
  Polynomial.C ((Nat.centralBinom n / 2 : ℕ) : ℤ) +
    ∑ m ∈ Finset.Icc 1 n, Polynomial.C ((Nat.choose (2 * n) (n + m) : ℕ) : ℤ) *
      (-Polynomial.reflect (3 * m) (PowerSeries.coeff m (sawT_rhot N)))

/-- **`C_n` from the recursion.** For `n ≤ N`, the moment polynomial `C_n = exAE_C n` of
(ons:moment-poly) is assembled from the coefficients of `z^1, …, z^n` of the density computed
by the recursion as run with budget `N`. -/
theorem sawT_C_eq (N n : ℕ) (hn : n ≤ N) : exAE_C n = sawT_Cout N n := by
  rw [exAE_C, sawT_Cout]
  refine congrArg (Polynomial.C ((Nat.centralBinom n / 2 : ℕ) : ℤ) + ·) ?_
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_Icc.1 hm
  rw [(sawT_main_trunc N m hm'.1 (hm'.2.trans hn)).2]

/-- **`B_n` from the recursion.** For `n ≤ N`, `B_n = exAE_B n` of (ons:Bn-def) is `(-1)^n`
times the quotient of the assembled polynomial by `(X - 1)^n`. -/
theorem sawT_B_eq (N n : ℕ) (hn : n ≤ N) :
    exAE_B n = (-1) ^ n * (sawT_Cout N n /ₘ (X - 1) ^ n) := by
  rw [exAE_B, sawT_C_eq N n hn]

/-- **`b_{n,k}` from the recursion.** For `n ≤ N`, the residue `b_{n,k} = exAF_b n k` of
(ons:residues) is the class modulo `2^{9n}` of the coefficient of `y^k` of the polynomial
`B_n` computed from the output of the recursion. -/
theorem sawT_b_eq (N n k : ℕ) (hn : n ≤ N) :
    exAF_b n k =
      ((((-1) ^ n * (sawT_Cout N n /ₘ (X - 1) ^ n)).coeff k : ℤ) : ZMod (2 ^ (9 * n))) := by
  rw [exAF_b, sawT_B_eq N n hn]

/-- **The pipeline.** (i) For `1 ≤ m ≤ n`, the recursion as run with budget `n` gives the
moment polynomial `q_m = -reflect_{3m} [z^m] sawT_rhot n`, the coefficient having degree at most
`3m`. (ii) For `1 ≤ n ≤ N`,
`C_n = ½ binom(2n, n) + Σ_{m=1}^n binom(2n, n+m) · (-reflect_{3m} [z^m] sawT_rhot N)`;
(iii) `B_n = (-1)^n · (C_n /ₘ (X - 1)^n)` and (iv) `b_{n,k} = [y^k] B_n mod 2^{9n}` with this
expression `sawT_Cout N n` of `C_n`: the polynomials `C_n`, `B_n` and the residues `b_{n,k}`,
`n ≤ N`, are determined by the output of one run of the recursion with budget `N`. -/
theorem sawT_pipeline :
    (∀ n m : ℕ, 1 ≤ m → m ≤ n →
      (PowerSeries.coeff m (sawT_rhot n)).natDegree ≤ 3 * m ∧
        exAE_q m = -Polynomial.reflect (3 * m) (PowerSeries.coeff m (sawT_rhot n))) ∧
    (∀ N n : ℕ, 1 ≤ n → n ≤ N →
      exAE_C n = Polynomial.C ((Nat.centralBinom n / 2 : ℕ) : ℤ) +
        ∑ m ∈ Finset.Icc 1 n, Polynomial.C ((Nat.choose (2 * n) (n + m) : ℕ) : ℤ) *
          (-Polynomial.reflect (3 * m) (PowerSeries.coeff m (sawT_rhot N)))) ∧
    (∀ N n : ℕ, 1 ≤ n → n ≤ N →
      exAE_B n = (-1) ^ n * (sawT_Cout N n /ₘ (X - 1) ^ n)) ∧
    (∀ N n k : ℕ, 1 ≤ n → n ≤ N →
      exAF_b n k =
        ((((-1) ^ n * (sawT_Cout N n /ₘ (X - 1) ^ n)).coeff k : ℤ) : ZMod (2 ^ (9 * n)))) :=
  ⟨sawT_main_trunc, fun N n _ hn ↦ sawT_C_eq N n hn, fun N n _ hn ↦ sawT_B_eq N n hn,
    fun N n k _ hn ↦ sawT_b_eq N n k hn⟩

end

end Ising3D
