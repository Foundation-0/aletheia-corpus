# Wave 3J · `Foundation-0/gravity#33` Exact Rational Shell-Envelope & Conservative Threshold Certifier Fix

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3j-gravity-pr33-fix` (local git clone of `https://github.com/Foundation-0/gravity.git`; checkout PR `#33` head `0e4a574fad216780d594db81d335c71e6a6ecffc` onto clean local branch `fix/pr33-exact-rational-envelope`; NO pushes, NO PRs, NO Lean/Lake builds, NO GPU, NO paid APIs). Keep RAM < 250 MiB and run strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Context (Exact `NEEDS_FIX` Finding from Wave 3E Forensic Audit)
Read the `gravity#33` section of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/REPORT_PEER_PRS_BRAID_DEC11.md` (READ-ONLY) to see the EXACT numerical witness where PR `#33` (`0e4a574f`)'s rounded published decision thresholds can reject a true hypothesis!
Also note the verified Law-5 `TRANSFER_PASS` braid uncovered in Wave 3E:
- For $a = X_2 - X_1$, $b = X_3 - X_2$, $L = b Y_1 - (a+b) Y_2 + a Y_3$:
  - `incentre-lattices#117` exact weighted variance is $L^2 / [a b (a+b)]$,
  - `gravity#33` balanced interval probe gives $\Delta_{13} = 4(a+b)L$.

## Scientific & Engineering Mission
1. **Clone & Reproduce Exact Defect:**
   - Clone `Foundation-0/gravity`, fetch PR `#33` (`git fetch origin pull/33/head:pr33`), branch `fix/pr33-exact-rational-envelope` from `0e4a574fad216780d594db81d335c71e6a6ecffc`.
   - Reproduce the exact Wave 3E counterexample witness where PR `#33`'s rounded published decision threshold rejects a valid monotone concave shell!
2. **Constructive Exact-Rational Interval & Conservative-Threshold Certifier (`fractions.Fraction` / `int`):**
   - Replace floating-point / ambiguously rounded published decision thresholds with **exact rational expressions** AND **directed-rounded outward conservative decimal thresholds** (guaranteed: a true hypothesis can NEVER be rejected due to rounding; any published decimal bound is strictly directed-rounded in the safe direction with an exact machine-checked proof of conservativeness!).
   - Certify the exact discrete concavity / balanced interval probe identity $\Delta_{13} = 4(a+b)L$ and monotone concave shell feasibility in $(r^3, r^2 H)$ purely in `fractions.Fraction` / `int` across all `gravity#33` search sweeps, overlap witnesses, and `24/24` gas-map variants!
   - Preserve 100% backward compatibility with PR `#33`'s existing valid tests and verified hashes (updating only the defective threshold/certificate docs & scripts cleanly with honest Law-4 documentation).
3. **Zero-Shared-Code Independent C11 Exact-Integer Verifier (`c/shell_envelope_verify.c`):**
   - Write a standalone GCC C11 (`-O3 -Wall -Wextra -Werror` + ASan/UBSan clean) verifier using `__int128` / exact integer cross-multiplication (zero shared Python code!) that replays exported exact-rational shell feasibility certificates, verifies $\Delta_{13} = 4(a+b)L$ and all outward-rounded published bounds, and proves that the Wave 3E counterexample witness now PASSES while perturbed infeasible shells are REJECTED!
4. **Minimal Non-Intrusive Diff:**
   - Keep zero internal IDs (`Wave 3E/3J`, `Astra`, `SOP-*`, `CS-*`, `[REDACTED_SECRET:unix_home_path]`) anywhere in tracked repo files so the branch is immediately ready for a clean public follow-up commit/PR on `Foundation-0/gravity` once PI approves!

## Verification Rigor (Mandatory)
- Zero bare `assert`s in all added/modified Python files (`if not ...: raise ...`).
- `3x` Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout!
- R5 mutation testing: `>= 20` mutants (inward rounding flip, concavity sign flip, monotonicity drop, calibration shift, speed-separation bypass) — `100%` killed by both Python and independent C11 verifier!
- Commit cleanly on `fix/pr33-exact-rational-envelope` in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3j-gravity-pr33-fix`, verify all repo tests + `SHA256SUMS`, and write a crisp `<=35`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3J_GRAVITY_PR33_FIX_DEC11.md`.
