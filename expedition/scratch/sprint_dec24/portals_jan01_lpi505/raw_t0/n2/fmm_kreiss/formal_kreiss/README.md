# Lean 4 Formalization: Exact Dimension Exponent in the Hilbert-Space Kreiss Matrix Theorem

Machine-checked Lean 4 (`leanprover/lean4:v4.38.0-rc2`) + Mathlib formalization of [`results/exact-hilbert-kreiss-exponent/PROOF.md`](../../results/exact-hilbert-kreiss-exponent/PROOF.md), proving that for every $K > 1$ the exact Hilbert-space Kreiss growth exponent in both matrix dimension $N$ and power index $n + 1$ is

```math
\beta(K) = 1 - \frac{1}{(K + \sqrt{K^2 - 1})^2} = \frac{2\sqrt{1 - K^{-2}}}{1 + \sqrt{1 - K^{-2}}}.
```

## Verification Summary

- **Toolchain:** `leanprover/lean4:v4.38.0-rc2` + Mathlib (pinned in `lake-manifest.json`).
- **Build:** `lake build` succeeds with `6,337` jobs, 0 errors, and 0 `sorry` warnings.
- **Scale:** 13 Lean files (`ExactKreiss.lean`, `AxiomsCheck.lean`, and 11 submodules in `ExactKreiss/`), 9,356 lines.
- **Axioms:** `lake env lean AxiomsCheck.lean` exits 0; all 22 exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Source audit:** Comment-stripped scan across all 13 `.lean` files finds 0 occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `partial`, `extern`, or `CSimp`.

## Exported Theorems (`AxiomsCheck.lean`)

1. **Balanced Perturbation & Möbius Circle Balancing (Section 2):**
   - `ExactKreiss.balanced_perturbation_ineq` (Lemma 1)
   - `ExactKreiss.mobius_circle_balancing` (Lemma 2)
2. **Resolvent $\ell^q$ Sampling (Section 3):**
   - `ExactKreiss.resolvent_sampling_bound` (Proposition 3)
3. **Main Upper Bound Theorem (Section 4):**
   - `ExactKreiss.upper_bound_power_index` (general Hilbert space, power index $n + 1$)
   - `ExactKreiss.upper_bound_minimal_poly` (equation (2), $L = \min(m, n + 1)$)
   - `ExactKreiss.upper_bound_fin_dim` (equation (1) upper half on `EuclideanSpace ℂ (Fin N)`)
4. **Main Lower Bound Theorem (Sections 5 and 6):**
   - `ExactKreiss.weightedShift_hasKreissBound` (one-sided shift on `lp (fun _ : ℕ => ℂ) 2`)
   - `ExactKreiss.finiteShift_hasKreissBound` (finite forward shift comparison)
   - `ExactKreiss.exists_nilpotent_lower_bound` (explicit nilpotent $T^N = 0$ attaining $e^{-5K}(N/4)^{\beta(K)}$)
5. **Exact Limit Theorem (Section 1):**
   - `ExactKreiss.M2_bddAbove`, `ExactKreiss.M_pow_bddAbove` (anti-vacuity boundedness proofs)
   - `ExactKreiss.tendsto_log_M2_div_log` ($\lim_{N \to \infty} \log M_2(N, K) / \log N = \beta(K)$)
   - `ExactKreiss.tendsto_log_M_pow_div_log` ($\lim_{n \to \infty} \log M_{\mathrm{pow}}(n, K) / \log(n + 1) = \beta(K)$)
6. **Corollary 4 (Section 6):**
   - `ExactKreiss.weightedShift_exact_kreissConst` ($K(S) = (2 - b)/(2\sqrt{1 - b})$, exact both from above and strictly from below)
   - `ExactKreiss.sharp_critical_sampling_exponent` (no uniform $\ell^q$ sampling bound for $2 \le q < 2 D(K)^2$)
7. **Endpoint $K = 1$ & Asymptotics (Section 7):**
   - `ExactKreiss.k_eq_one_power_bound`, `ExactKreiss.k_eq_one_attained_dim2`, `ExactKreiss.M2_k_eq_one_eq_two`, `ExactKreiss.tendsto_log_M2_k_eq_one` ($M_2(N, 1) = 2$ for $N \ge 2$ and $\beta(1) = 0$)
   - `ExactKreiss.bVal_tendsto_near_one` ($\beta(1 + h) / (2\sqrt{2h}) \to 1$ as $h \downarrow 0$)
   - `ExactKreiss.one_sub_bVal_tendsto_atTop` ($4K^2(1 - \beta(K)) \to 1$ as $K \to \infty$)
   - `ExactKreiss.no_inv_K_gap_large_K` (rules out any $O_K(N^{1 - c/K})$ bound for all large $K$)

## Reproduction

```bash
lake exe cache get
lake build
lake env lean AxiomsCheck.lean
shasum -a 256 -c SHA256SUMS
```
