# Claims & Falsifiability Matrix

> **Preprint (not peer reviewed).** **Erdős Problem #142 remains OPEN for all $k \ge 3$.**

Every claim in this repository is strictly classified into one of three verification tiers:
1. **Kernel-Checked Formal Theorems (Lean 4.35.0, zero-Mathlib, zero `Classical.choice`, 5/5 ABI-compatible kernels):** `Solution.M001`–`Solution.M100` (100 main theorems), `NonVacuity.nv01`–`nv20` (20 constructive witnesses), and `AdversarialTests.at01`–`at15` (15 exact sharpness/boundary proofs) = **135 audited declarations**.
2. **Exact-Arithmetic Computational Verification (Python 3.12):** `scripts/verify_all_100_c17.py` (`data/frontier100_c17_oracle_results.json`, 100/100 PASS) and `tests/test_100_c17.py` (11/11 PASS).
3. **Explicitly Open Conjectures / External Literature Context (NOT claimed proved here):** Asymptotic resolution of Erdős Problem #142 ($r_k(N)$ for $k \ge 3$), and published external theorems cited from Raghavan (March 2026, `arXiv:2603.27045`), Green–Tao (2008, 2017), Gowers–Green–Manners–Tao (2025), and Leng–Sah–Sawhney (2024).

## Falsifiability Protocol

Any single counterexample or audit failure below immediately falsifies the corresponding claim:
- **Lean Soundness & Zero-Choice Purity:** Any appearance of `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, or any custom axiom in `lake env lean VerifyAxioms.lean` or in Rust `nanoda_bin` (`permitted_axioms = ["propext", "Quot.sound"]`, `unpermitted_axiom_hard_error = true`).
- **Statement Fidelity:** Any mismatch between the mathematical statements in `paper_bounds/main.tex` / `paper/main.tex` and the formal specifications in `lean/Challenge.lean` (322 lines, 45.5 KiB, within the Palomar auditability ceiling of 1,000 lines / 100 KiB).
- **Non-Vacuity:** Any hypothesis set of `M001`–`M100` that is vacuously unsatisfiable (refuted constructively across all 10 pillars by `NonVacuity.nv01`–`nv20`).
- **Exact Sharpness & Boundary Tightness:** Any claimed record ceiling ($r_3(29)=11$, $r_4(26)=15$, $r_5(26)=18$, $r_6(30)=23$, $r_7(44)=36$), Ramsey threshold ($S(2)=5$, $R(3,3)=6$, $W(3,2)=9$, $F(2;2)=9$, $B(3,2)=17$, $CR(3)=9$), prime AP boundary ($p_0 = k = 3$ on $\{3,5,7\}$), or tightness equality (Donoho–Stark, Mantel, Sidon, Nullstellensatz) failing sharpness (refuted constructively by `AdversarialTests.at01`–`at15`).
- **Tamper Resistance:** Any failure of `scripts/test_tamper.py` to reject `sorry`, custom `axiom`, `native_decide`, or statement drift (`r_3(29) ≤ 10`) (currently **4/4 rejected**).
