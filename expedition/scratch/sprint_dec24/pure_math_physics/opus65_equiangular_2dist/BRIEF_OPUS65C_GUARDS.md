# Surgical Final Hardening & Prose Narrowing (`OPUS-65C`): Equiangular Lines at Angle `1/7` & Infinite Non-Attainment

Every single mathematical theorem, bound, Lemma 7.3, Proposition 7.4 (`PG(5,3)` 11,011 lines), Remark 7.2, algebraic integrality, Sturm endpoints, full coefficient boxes, hygiene, and RO mutation runner PASSED independent adversarial re-audit in `REAUDIT_OPUS65B_VERDICT.md`.

Only **five targeted fixes** remain before sealing and publishing to `Foundation-0/math0`. Do NOT touch any verified mathematical theorem, constant, or bound!

## Read First
Read `REAUDIT_OPUS65B_VERDICT.md` sections `## 3` (lines 46–184), `## 6` (lines 702–765), and `## 7` (lines 838–860) in this directory (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus65_equiangular_2dist/`).

## Exact Required Repairs (All 5 Mandatory)

1. **`B1.1` — Post-Loop Spectral Consumption Ledger in Generic Proof Loops (`verify_equiangular.py`):**
   - In every generic proof loop over even-order and odd-order spectra (including `n=228`, `exact_cover`, and all table loops), DO NOT rely solely on checking the certified list *before* the loop.
   - Maintain a per-loop consumption ledger (`consumed_spectra` / `consumed_records`) appended *inside* the loop body only after each spectrum is actually tested and its exclusion/survival decision is computed.
   - Immediately *after* the loop finishes (before returning a table proof / exclusion status), assert via explicit `if ...: raise ...` (ZERO bare `assert`!) that:
     - `len(consumed_spectra) == len(expected_certified_spectra)` (no truncation, no skipping every 2nd spectrum, no duplicate processing!)
     - `consumed_spectra == expected_certified_spectra` as an exact ordered sequence of distinct spectra (no substitution of all entries by the first spectrum, no omitting index 0!)
     - If claiming exclusion (every spectrum ruled out), verify EVERY spectrum in `consumed_spectra` produced a verified exclusion certificate (no premature `"U"` or early return after first check!).
     - Ensure `exact_cover` / table builders verify exact bijection against the certified complete spectrum list so returning only a prefix of `exact_cover` fails loudly.
   - **Add ALL 8 `B1.1` regression mutants** from `REAUDIT_OPUS65B_VERDICT.md` lines 82–89 into `mutate_equiangular.py` (first two even spectra, every second even spectrum, first two odd spectra, omit first spectrum at `n=228`, duplicate certified list at `n=228`, substitute every spectrum with first at `n=228`, early return `"U"` after first test at `n=228`, return only first spectrum from `exact_cover` at `n=228`), and verify EVERY single one is killed (`0` survivors, `0` misattributed)!

2. **`B1.2` — Separate Execution Ledger in `CHECKS` Dispatch (`verify_equiangular.py`):**
   - Maintain an explicit `executed_names = []` list populated inside the dispatch loop only when each check actually executes and completes.
   - Before emitting `PASS` / exit 0, verify:
     - `len(executed_names) == len(EXPECTED_CHECK_NAMES)`
     - `len(set(executed_names)) == len(executed_names)` (distinctness)
     - `tuple(executed_names) == tuple(EXPECTED_CHECK_NAMES)` (exact names & order)
   - Report `len(executed_names)` (NOT `len(CHECKS)`) in both JSON and text summaries.
   - **Add `B1.2` regression mutant** (`for name, fn in list(CHECKS.items())[:-1]:`) to `mutate_equiangular.py` and confirm it is killed!

3. **`B1.3` / `W8` — Generic `kappa_1` Wrapper Verification in Dimension 30 (`verify_equiangular.py`):**
   - In `kappa_one_dimension_30`, verify the generic wrapper's Boolean decision (not just `kappa_branches(...)` directly!) against the independently established exclusion decision for EVERY spectrum at dimension 30, so replacing `kappa_branches(...) != ()` with `kappa_branches(...) == (0,)` causes `kappa_one_dimension_30` to FAIL loudly!
   - **Add `B1.3` regression mutant** (`return kappa_branches(n, m, k0, k1, spectrum) == (0,)`) to `mutate_equiangular.py` and confirm it is killed!

4. **`W3` — Strict CLI Rejection of Mixed Help + Unknown Flags (`verify_equiangular.py`, `mutate_equiangular.py`, `run_r4.py`):**
   - Update CLI argument parsing in ALL THREE scripts (`verify_equiangular.py`, `mutate_equiangular.py`, `run_r4.py`) using `add_help=False` plus explicit `--help`/`-h` flag support AFTER checking for unknown/surplus/abbreviated arguments (i.e. `parse_known_args` or manual validation so if ANY unknown/invalid token appears anywhere alongside `-h` or `--help`, e.g. `--bogus --help` or `-h --bad`, the script exits with code `2` and prints usage to stderr; ONLY clean `-h` / `--help` with no invalid tokens exits `0`).
   - Add CLI regression test cases for `--bogus --help` and `-h --bad` (across `verify_equiangular.py` and checked in `run_r4.py`) verifying exit code `2`!

5. **`B4` / `W1` / `W9` — Narrow Greaves Corollary 4.6 Comparison (`MANUSCRIPT.md`, `OPUS65_EQUIANGULAR_2DIST_REPORT.md`):**
   - At `MANUSCRIPT.md` lines ~55 and ~219 (and the corresponding statement in `OPUS65_EQUIANGULAR_2DIST_REPORT.md` / `REPORT.md`), narrow the claim comparing Theorem 5.2 with Greaves's Corollary 4.6:
     - State precisely that Theorem 5.2 and Greaves's Corollary 4.6 agree for the **type C spectra considered here** (where the three odd eigenvalues are precisely $-a, c, c+2$ and the cubic has positive sign at the simple even eigenvalue), and do NOT claim general equivalence for arbitrary four-integral-eigenvalue spectra having a simple even eigenvalue.
   - Keep `MANUSCRIPT.md`, `verify_equiangular.py`, `mutate_equiangular.py`, and `run_r4.py` completely free of internal tracking IDs (`OPUS`, `REAUDIT`, `AUDIT`, `LPI-`, `EXP-`, `SOP-`, `KG-`, `CS-`) and host paths (`[REDACTED_SECRET:unix_home_path]`), using neutral technical comments only!

## Mandatory Final Sealing & Verification Gate
1. Run `python3 -I -B run_r4.py --write` (or the script's write flag) and confirm:
   - `29/29` (or exact pinned count) verifier checks PASS, `0` fail, `0` stderr.
   - ALL mutants killed (`153+/153+`, `0` survivors, `0` misattributed, `100%` read-only in-memory — zero temp files written to CWD or `/tmp`!).
   - Uniform AST hygiene: `0` bare asserts, `0` inexact float/complex literals, `0` true divisions across ALL 3 Python scripts.
   - `3x R4` byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`.
   - CLI checks: `--bogus`, `--bogus --help`, `-h --bad` ALL exit `2` on all 3 scripts!
2. Run `python3 -I -B run_r4.py --check` AND `sha256sum -c SHA256SUMS.txt` (ALL OK!).
3. Test read-only execution cleanly (verify `mutate_equiangular.py` writes ZERO files).
4. Write concise summary `OPUS65C_SEAL_REPORT.md` (`<= 50` lines) recording exact check counts, mutant counts (including all 10+ newly added adversarial mutants), CLI exit codes, `3x R4` verdict, and `SHA256SUMS` status.
