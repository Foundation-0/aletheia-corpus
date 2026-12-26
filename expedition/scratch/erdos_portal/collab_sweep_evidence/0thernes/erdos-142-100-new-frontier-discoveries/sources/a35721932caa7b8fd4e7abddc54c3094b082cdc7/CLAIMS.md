# Claims & Falsifiability Matrix

> **Preprint (not peer reviewed).** **Erdős Problem #142 remains OPEN for all $k \ge 3$.**

Every claim in this repository is strictly classified into one of three verification tiers:
1. **Kernel-Checked Formal Theorem (Lean 4.35.0, zero-Mathlib, zero `Classical.choice`, 5/5 ABI-compatible kernels):** `Solution.N001`–`Solution.N100`, `NonVacuity.nv01`–`nv20`, `AdversarialTests.at01`–`at15`.
2. **Exact-Arithmetic Computational Verification (Python 3.12):** `scripts/verify_all_100.py` (`data/frontier100_oracle_results.json`, 100/100 PASS) and `tests/test_100_discoveries.py` (13/13 PASS).
3. **Explicitly Open Conjectures / Literature Context (NOT claimed proved here):** Asymptotic resolution of Erdős Problem #142 ($r_k(N)$ for $k \ge 3$), Erdős's reciprocal conjecture for $k \ge 4$, and external published theorems cited from Raghavan (March 2026, `arXiv:2603.27045`), Green–Tao (2017), and Leng–Sah–Sawhney (2024).

## Falsifiability Protocol

Any single counterexample or audit failure below immediately falsifies the corresponding claim:
- **Lean Soundness:** Any appearance of `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, or any custom axiom in `lake env lean VerifyAxioms.lean` or in `nanoda_bin` (`permitted_axioms = ["propext", "Quot.sound"]`).
- **Statement Fidelity:** Any mismatch between the informal mathematical statement in `paper/main.tex` / `paper_a01_a05/main.tex` and the formal proposition in `lean/Challenge.lean` (222 lines, 24.6 KiB).
- **Non-Vacuity:** Any hypothesis set of `N001`–`N100` that is unsatisfiable (refuted constructively by `nv01`–`nv20`).
- **Boundary Sharpness:** Any claimed threshold (`T ≥ 1`, `m ≥ 6`, `T ≥ 52`, width 4 for `k=4`, width 8 for `k=5`, `n = 4` for Ellenberg–Gijswijt, `N = 25` for Sárközy mod 5, `r_3(19) = 8`, coprimality for CRT) holding past its stated cutoff (refuted constructively by `at01`–`at15`).
- **Tamper Resistance:** Any failure of `scripts/test_tamper.py` to reject `sorry`, custom `axiom`, `native_decide`, or statement drift (currently 4/4 rejected).
