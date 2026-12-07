# Fix Receipt — `EXP-P388-JACOBI-DFT-LEAN` (`R1`)

- **Target:** `$HOME/Projects/expedition/studies/p388_jacobi_dft_lean/` (`8` files, `4,135` lines, `188,529` B, `0` `.lake`, `0` `__pycache__`, `0` symlinks)
- **Execution Regime:** `CPU_ONLY` (`CUDA_VISIBLE_DEVICES=""`, `0` GPU launches, pure Python stdlib + Pure-`Init` Lean `4.36.0`)
- **Audit Source:** `$HOME/Projects/expedition/verification/reports/AUDIT_P388_JACOBI_LEAN_R1.md` (`P0: 0 | P1: 1 | P2: 8`)

---

## 1. Remediations Applied (`P1-1`, `P2-1..8`)

| ID | Files Edited | Change Summary |
|---|---|---|
| **P1-1** | `REPORT.md`, `JacobiDoubling.lean` | Reworded module header, Section 4/5 docstrings (`shifted_sum_p1`, `shifted_sum_p2`, `cot_sq_full_sum_identity`, `csc_sq_vieta_exact`, `cot_pow4_newton_exact`, `csc_pow4_newton_exact`), and `REPORT.md` §1.3 & §2.4 to scope Lean `4.36.0` strictly to the **cleared-denominator combinatorial binomial Vieta/Newton identities**, while explicitly assigning the analytic `cot^2/csc^2/csc^4` polynomial root-placement and trig sum verification to `verify_jacobi_dft.py` §2.4 (`< 1e-42` poly residual, `< 1e-50` sum err). |
| **P2-1** | `verify_jacobi_dft.py`, `REPORT.md` | Added `_parse_markdown_tables` and tightened `verify_report_parity` to enforce row-by-row, cell-by-cell positional parity across all `5` numeric Markdown tables (`op-count`, `per-prime Jacobi`, `R5 negative controls`, `Vieta`, `Dirichlet`), exact-`Q` cases, and all `11` canonical payload keys + `runtime_telemetry` schema in `results.json` (`tokens=172`, `sha_hits=2`); verified swapped Vieta rows fail with `REPORT_VIETA_ROW`. |
| **P2-2** | `JacobiDoubling.lean`, `REPORT.md` | Clarified `jacobi_to_weierstrass_cubic` and `weierstrass_cubic_to_jacobi` as cleared-denominator forward and inverse maps with Weierstrass cubic $W^2 = 2(S+a)(S^2-1)$ (`F_p` round-trip verified in Python §2.2). |
| **P2-3** | `JacobiDoubling.lean`, `REPORT.md` | Clarified `multiBase_hazard_{monotone,lt_half}` and `multiBase_speedup_strict` as cleared-denominator integer inequalities encoding `(K-1)/(2K)` bounds (noting `_h1` unused in the cleared proof). |
| **P2-4** | `verify_jacobi_dft.py`, `REPORT.md` | Added programmatic first-omitted-term Euler–Maclaurin remainder check (`k=27` full / `k=21` selftest, `< 1e-60`, `EM_REMAINDER_BOUND`) inside `dec_hurwitz_zeta3` and clarified `REPORT.md` §2.4 as `"empirically certified via 3-way agreement (< 10^-45)"` with the `k=27` remainder bound (`< 2e-88` worst case). |
| **P2-5** | `JacobiDoubling.lean`, `REPORT.md` | Noted `cot_sq_full_sum_identity` is a direct algebraic rewrite of `cot_vieta_e1_exact` and `oddChar_B3_div6` holds for arbitrary `χ` without requiring oddness. |
| **P2-6** | `REPORT.md` | Reworded §1.1 `"zero divisions, zero finite-field sampling"` to `"zero division operators or degenerate Z-denominators, and zero finite-field sampling"`. |
| **P2-7** | `verify_jacobi_dft.py` | Fixed stale comments (`8` prime fields `F_p`, `x != 0, z = 1` on `F_101`, `80-digit` trig sums, `y^2 = x^3 + b` with `b=3` for `p=7`) and removed the overwritten dead `q_seeds` literal/scratch note. |
| **P2-8** | `verify_jacobi_dft.py`, `REPORT.md` | Checked `is_const` before `is_small` and added bitwise/matmul/invert ops (`LShift`, `RShift`, `BitOr`, `BitXor`, `BitAnd`, `MatMult`, `Invert`) to `forbidden_ops` in `audit_kernel_ast`; added `parse_float` overflow/underflow checks to `strict_json_loads` (unit-tested `2*a`, `<<`, `1e999`, `1e-999`); noted host-dependent RSS `~21.7–24.4 MiB <= 100.0 MiB` in `REPORT.md`. |

---

## 2. Post-Edit Verification Results

- **Lean `4.36.0` Kernel & Checker:**
  - `lake build`: **PASS** (`7` jobs, `0` errors, `0` warnings).
  - `lake env lean VerifyAxioms.lean`: **PASS** (`RC=0`, `90/90` public theorems, `0` stderr: `6` `[]`, `27` `[propext]`, `57` `[propext, Quot.sound]`, `0` forbidden axioms).
  - `lake env leanchecker --fresh JacobiDoubling`: **PASS (`RC=0`)**.
  - `lake env leanchecker --fresh VerifyAxioms`: **PASS (`RC=0`)** (`.lake` cleaned afterward).
- **Zero-Env `3x -I` Python Parity (`env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS -u MKL_NUM_THREADS -u NUMEXPR_NUM_THREADS CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`):**
  - `--check-report REPORT.md` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0/0/0`), bit-identical `stdout`**, `canonical_sha256=e2317860fb2e00b687853fe52e14bab7456f99ec8e8c040969276f9c00fd30ca`, `REPORT_PARITY_OK tokens=172 sha_hits=2`, `rss_mib=22.164 <= 100.0`, `wall_s=0.1169`.
  - `--selftest` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0/0/0`), bit-identical `stdout`**, `canonical_sha256=fbe9d2b663ae9ea1b1b7dfa190bcb7f34bd4367937dc9bdfa51ee9c78a12683c`.
  - Targeted unit negative checks (`2*a`, `<<`, `1e999`, `1e-999`, swapped Vieta row rejection): **`UNIT_NEGATIVE_CHECKS_PASS` (`RC=0`)**.
- **Aletheia Static & Host-Hygiene Gate (`audit-check --scripts --lean-audit --allow-project-import JacobiDoubling --safety-scan --include-host-hygiene --strict-ancestors`):**
  - **PASS (`status=PASS`, `0` findings)**: `files_scanned=8`, `r4_scripts_checked=1`, `r4_scripts_passed=1`, `lean_files_checked=2`, `lean_findings_count=0`, `lean_notices_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `bare_assert_count=0`, `symlink_count=0`.

---

## 3. Updated Target Manifest (`8` Files, `4,135` Lines, `188,529` Bytes)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `JacobiDoubling.lean` | 1,859 | 92,784 | `8660f908c030d04e15665cf22a94401d732334b2db726497e14000051e1bce46` |
| `VerifyAxioms.lean` | 92 | 4,228 | `7a737629db71856bd313511428b72d84c811dfc29c4adc662837f2f24f1d132f` |
| `lakefile.toml` | 8 | 156 | `ddda055aa46a920c0b3bd0425cfd96fba246880e4a4959b261dc65909d9240ee` |
| `lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `REPORT.md` | 149 | 13,856 | `a7973c152531c78d0a65660c67b2cec1698391d7dbb5811d8be3f2f2d8018f6f` |
| `results.json` | 500 | 11,408 | `0a529ebece49845c387cf48b9f65269f8e14c52fede01f4436dc24505455ffa2` |
| `verify_jacobi_dft.py` | 1,522 | 65,979 | `13ad237ed4db6509d9e6adfbad5dbca069376f13f8fdc2ece6d6d6d3d1411952` |
