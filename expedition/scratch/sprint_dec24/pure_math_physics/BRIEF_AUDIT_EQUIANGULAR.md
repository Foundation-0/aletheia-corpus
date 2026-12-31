# Blinded Adversarial Audit: Equiangular Lines at Prescribed Angles & Exact Parity Obstructions

You are an independent, blinded adversarial referee auditing a pure mathematics package on real equiangular lines at prescribed angles (`1/7`, `1/9`, `1/11`, and an infinite family at $a \equiv 7 \pmod{18}$) and a fixed-parameter corollary for spherical two-distance sets.

## Audit Scope & Rules
- **Read-only audit directory:** your working directory (contains `MANUSCRIPT.md`, `REPORT.md`, `verify_equiangular.py`, `mutate_equiangular.py`, `run_r4.py`, `R4_RECEIPT.json`, `SHA256SUMS.txt`).
- **Strict read-only mode:** do NOT attempt to write files inside the audit directory. Emit your complete structured audit report directly in your final response.
- **Environment:** Pure Python (`int`, `fractions.Fraction`, standard library only; `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`). Do NOT leave `__pycache__` or temporary artifacts behind.

## Adversarial Verification Checklist (Every Item Mandatory)
1. **Integrity & Reproducibility:**
   - Verify `sha256sum -c SHA256SUMS.txt`, `python3 -I -B run_r4.py --check`, `python3 -I -B verify_equiangular.py`, `python3 -I -B verify_equiangular.py --json`, and `python3 -I -B mutate_equiangular.py`.
   - Confirm zero bare `assert`s, zero float/complex arithmetic or `/` true-division leaks, exact integer/`Fraction` arithmetic throughout, and zero `__pycache__` created.
2. **Independent Zero-Shared-Code Mathematical Check:**
   - Run fresh zero-shared-code pure-Python checks (`python3 -I -B - << 'PY' ...`) or direct derivations to independently verify:
     - **Theorem 1.1 (Infinite family $a \equiv 7 \pmod{18}$, $d = (6a^2 - a + 1)/9$):** check every algebraic identity, parity/integrality condition, Frobenius norm / rank inequality, and edge case ($a = 7, 25, 43, \dots$) for hidden hypotheses, sign errors, parity edge cases, or division-by-zero gaps.
     - **Lemma 2.3 (defect $\delta$ eigenvalue bound):** check both $n$ even and $n$ odd cases, spectral bounds, and complete lists for small $\delta$.
     - **Theorems 4.1, 4.2, 4.3, 4.4, 5.2, 5.3:** check every proof step in `MANUSCRIPT.md` for hidden assumptions (connectivity, switching class representatives, $n$ even vs odd, sign of $c$, zero rows, degenerate spectra).
     - **Headline angle `1/7` bounds** ($N_{1/7}(29) \le 68$, $N_{1/7}(31) \le 81$, $N_{1/7}(36) \le 131$, $N_{1/7}(38) \le 164$, plus the remaining dimensions in $14 \le d \le 40$) and **explicit construction $N_{1/7}(14) = 18$**: independently verify the Gram/Seidel matrix of the 18 lines in $\mathbb{R}^{14}$ has exact rank $\le 14$, unit diagonal, off-diagonal $\pm 1/7$, and PSD Gram matrix.
     - **Angles `1/9` and `1/11`** improved rows and **Corollary 7.1** (two-distance sets with $s + t < 0$, ratio $7$): verify exact translation from equiangular lines to spherical two-distance sets without smuggling extra hypotheses.
3. **Prior-Art & Novelty Check:**
   - Audit every `N0` / `N1` / `N2_provisional` tag in `REPORT.md` and `MANUSCRIPT.md`. Flag any overclaim, missing attribution (e.g., Greaves 2018, Greaves-Koolen-Munemasa-Szollosi 2016, Lin-Yu 2018, Greaves-Syatriadi-Yatsyna 2021/2023, Jiang-Tidor-Yao-Zhang-Zhao 2021, Balla-Draxler-Keevash-Sudakov, Djaljapayan-Liao-Yu 2026), or result already implied by an earlier theorem.
4. **Verifier & Mutation-Suite Hardening Check:**
   - Inspect `verify_equiangular.py`, `mutate_equiangular.py`, and `run_r4.py` for any tautology, skipped check, silent CLI flag handling, missing input validation, or weak mutant.
   - Check whether any check in `verify_equiangular.py` relies on unverified hardcoded tables versus recomputed proofs from first principles.
5. **Structured Verdict Output (in your final response):**
   - Open with an explicit one-line verdict: `VERDICT: PASS` | `PASS_WITH_FIXES` | `FAIL`.
   - Separate **Blockers (`B1`, `B2`, ...)** (any mathematical gap, wrong bound, verifier hole, or release-blocking defect) from **Warnings (`W1`, `W2`, ...)** (non-blocking polish/hardening items).
   - Provide exact `file:line` references, concrete reproduction commands, and exact fixes needed for any Blocker or Warning.
