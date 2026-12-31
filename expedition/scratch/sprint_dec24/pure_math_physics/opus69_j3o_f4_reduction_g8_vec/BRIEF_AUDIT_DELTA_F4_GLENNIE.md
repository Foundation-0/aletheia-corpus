# Blinded Independent Delta Audit Brief — F_4 81D->29D Reduction & Glennie G_8 Vector Supremum

## Scope & Protocol (Read-Only Snapshot)
- Working directory (read-only snapshot, DO NOT modify any snapshot file; use `/tmp` for any scratch verification scripts and delete all `/tmp` scratch files before exiting):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/f4_glennie_reduction_delta_audit`
- Files in snapshot:
  - `MANUSCRIPT.md`
  - `REPORT.md`
  - `verify_f4_glennie_reduction.py`
  - `mutate_f4_glennie_reduction.py`
  - `run_r4.py`
  - `R4_RECEIPT.json`
  - `SHA256SUMS.txt`
- Output verdict file (ONLY file you should write outside `/tmp`):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/f4_glennie_reduction_delta_audit_verdict.md`

## Context (Prior Audit -> Repaired Revision)
A prior independent review returned `FAIL | P0: 6 | P1: 3 | P2: 10` while confirming the sharp constants (`8/81`, `4/27`, `2/27`, `8/9`, `8/27`, `2`), orbit classifications, universal Gram inequalities, all-rank `SU(3)` quotient, and completeness of the 29D reduction. This revision claims to have resolved every defect (`P0.1..P0.6`, `P1.1..P1.3`, `P2.1..P2.10`), including:
1. **`P0.1`:** New exact Spin(7) vs G_2 algebraic criterion `kappa = v^2(s^2+t^2)^2 + (st(d_1-d_2) - u(t^2-s^2))^2 = 0` for `V != 0, S != 0`, disjoint `v = 0` row, and exact rational stabilizer rank verification across all table branches (including both `(21, 3)` and `(14, 0)` witnesses).
2. **`P0.2..P0.6`:** Exact norm scaling `(2/27) n_A^3 n_B^3 n_C^2` (rank-2 unscaled `8`), scalar locus `c = c_3` (`dim Stab = 52`, `F_4`) vs `c != c_3` (`dim Stab = 36`, `Spin(9)`) + polynomial extension, homogeneous `C`-degree `>= 1` / `Phi(A,B,0)=0` condition for wedge factoring, exact residual kernel dimension `max(0, r-2)` for `r = n - 3m` on spin-1 labels, and accurate common-zero vs separating-point statements (`Q_8 = 0` with `G_9 != 0`).
3. **`P1.1..P1.3`:** Two-sign `Re(delta)` division uniqueness proof + proper continuous bijection descent on the closed `SU(3)` quotient; nonzero polynomial hypothesis `F != 0` in Theorems 7 & 9 and explicit parity proof; `n = m = 0` zero-gradient case separated from `m >= 1` polynomial continuation.
4. **`P2.1..P2.10`:** Explicit `U_{X,Y}` & three `Q_8` expressions, allowed shears & singular Gram handling, `SU(3)` bijection scope & `V = ((d_1-d_2)/2, a_3)`, radial coefficients + `273 = dim V(omega_3)`, product-obstruction gauge scope & Peirce norm, Hermitian plane perpendicular to `iK` & affine Gram dependence & universal equality cases, **158/158 mutation kills closing all 6 previously surviving mutation classes**, `--jobs ²` clean exit code `2` across all three scripts, clean manifest digest discipline (`SHA256SUMS.txt` verified `6/6` OK), and Fox's sharp sectional bound citation with conservative `N1` novelty tagging.

## Required Independent Adversarial Checks
1. **Zero-Shared-Code Mathematical Verification:** Independently test EVERY repaired theorem and formula in temporary `/tmp` scripts (zero imports from snapshot files; delete `/tmp` scripts before finishing!):
   - Independently test the new `P0.1` criterion `kappa = v^2(s^2+t^2)^2 + (st(d_1-d_2) - u(t^2-s^2))^2 = 0 <=> Stab = Spin(7)` (dim 21) vs `G_2` (dim 14) on adversarial exact rational triples (including edge cases where `s = t`, `s = 0`, `t = 0`, `u = 0`, `d_1 = d_2`, `v = 0`, and non-aligned real blocks!). Try to break it!
   - Independently test `P0.2..P0.6` and `P1.1..P1.3` statements for any remaining hidden counterexample, edge-case singularity, or overstatement.
   - Independently verify `P2.1..P2.10` (including the Weyl dimension `273`, Fox's bound implication, and the `--jobs ²` / huge-integer CLI exit-2 checks).
2. **Full Independent Replay & Fresh Adversarial Mutation Probe:**
   - Run `sha256sum -c SHA256SUMS.txt` before AND after replay.
   - Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check` (confirm `R4 PASS`, exact verifier check/item counts, exact `158/158` mutation kills, `0` survivors, `0` misattributed, `0` `__pycache__`).
   - Run **at least 6 fresh adversarial mutations** (on temporary `/tmp` copies of `verify_f4_glennie_reduction.py` — NEVER modify snapshot!) specifically attacking the newly added `P0.1` `kappa` check, `P0.5` kernel check, `P1.1` differential rank check, and previously weak spots (`phase`, `octonion axes`, `pair labels`, `powers`, `argument swaps`) to confirm ZERO fresh survivors!
3. **Host Hygiene & Limits:** Use at most `--jobs 4` for parallel commands, keep `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, verify snapshot remains 100% untouched, and delete all `/tmp` scratch files before writing the verdict.

## Required Verdict Format
Start `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/f4_glennie_reduction_delta_audit_verdict.md` with EXACT header lines:
```
VERDICT: PASS | PASS_WITH_FIXES | FAIL
P0: <int> | P1: <int> | P2: <int>
```
Followed by:
1. Verification table covering every prior item (`P0.1..P0.6`, `P1.1..P1.3`, `P2.1..P2.10`), stating `CLOSED` or `REOPENED` with independent evidence.
2. Independent test of the `P0.1` `kappa = 0` Spin(7)/G_2 criterion and fresh adversarial mutation table (`killed/total`).
3. Replay summary (`sha256sum -c`, `run_r4.py --check`, exact counts, `0` `__pycache__`, snapshot untouched, `/tmp` clean).
4. Explicit list of any remaining `P0`/`P1`/`P2` items (or `None` if zero!).
