# Clean-Room Executable Review — `Foundation-0/cave-expedition#8` (`71142c18`)

> **Target PR:** `Foundation-0/cave-expedition#8` (`outside/continuum-four-transformations-code` @ `71142c18383467f14c6da4dd17528afb3a9e7f2c`, base `outside/continuum-four-transformations-prereg` @ `24d7757`, *"Add detectors and known-answer results for the four-transformations test"*).
> **Review Scope & Execution Environment:** Read-only local checkout audit (`0` GitHub writes executed; staged for `@verifier` clearance). Executed on Linux with Python `3.14.8` and `numpy 2.5.4` (PR recorded on macOS Python `3.14.6` / `numpy 2.5.4`).
> **Context vs. PR `#6` (`f584897b`, `AMENDMENT_1.md`):** PR `#8` implements the **original frozen plan at `24d7757`** and transparently documents that **`4/6` known-answer tests (`K2`, `K3`, `K4`, `K5`) + `X1` (`29/30`) FAIL** on synthetic data before any real data file was opened — which directly motivated PR `#6`'s `AMENDMENT_1.md` (`5cc2b2d` / `f584897b`). This review verifies PR `#8`'s reproducibility as-is and catalogs **`8` concrete, executable code-level edge cases (`CAVE8-01..08`)** to fix as the codebase is updated to `AMENDMENT_1.md`.

---

## 1. Executive Verdict & Observed Clean-Room Execution Receipts

**Overall Assessment:** Exemplary scientific discipline and clean software hygiene. Building against the frozen plan without post-hoc tuning, publishing `AMENDMENTS_NEEDED.md` (13 open choices + 1 uncomputable transfer step + 8 findings) and honest `FAIL` receipts before touching real data is a textbook demonstration of `EMPIRICAL_CLAIMS.md` Gate 2 working as intended.

### Observed Clean-Room Verification Summary
- **Manifest Integrity:** `sha256sum -c MANIFEST.sha256` -> **`57 / 57` OK** (`0` mismatches).
- **Hygiene & Safety (`aletheia v2.0.0 audit-check --safety-scan`):** **`PASS`** (`62` files scanned, `30` `.py`, `0` CRLF, `0` `__pycache__`, `0` local path leaks, `0` syntax errors, `0` bare `assert`s, `0` unseeded RNG warnings, `0` safety findings).
- **3-Mode Isolated `-I` R4 Parity (`-I -B`, `-I -O -B`, `-I -B -W error`) & Diff vs. Committed `known_answer/out/`:**
  - `k1_exact_checks.py` (`228` exact checks + `3` must-fail controls): **3-mode bit-identical** (`sha256: feb2c8e316b59d95...`, exit `0 0 0`); `diff -u` against committed `out/k1_exact_checks.txt` differs **solely on line 2** (`python 3.14.6` vs. `python 3.14.8`), confirming 100% bit-exact reproduction of all 228 checks and all 3 must-fail counts (`136`, `20`, `10`).
  - `k6_gate_checks.py` (`6` input-refusal branches): **3-mode bit-identical**; `diff -u` against `out/k6_gate_checks.txt` differs **solely on line 2** (`python 3.14.6` vs. `3.14.8`).
  - `x1_plan_arithmetic.py` (`29/30` pass; catches K2 `0.086` vs. exact binomial `0.090`): **3-mode bit-identical**; `diff -u` against `out/x1_plan_arithmetic.txt` differs **solely on line 2** (`python 3.14.6` vs. `3.14.8`).
  - `k2_combine.py` & `k3_combine.py` over committed part files: exact reproduction of `out/k2_nothing_in_noise.txt` (`11/21` noise classes flagged after `exp`/`cube`, max `0.295`) and `out/k3_planted_structure.txt` (`4/9` cells failing), differing **solely on line 2** (`python 3.14.6` vs. `3.14.8`).
- **Known-Answer Scope Note:** Heavy multi-core suites (`k2_part0..6`, `k3_part0..2`, `k4`, `k5`, `x2`, `x3`, `x4`, totaling ~2.7+ CPU-hours) were inspected at source level and via combine/unit probes rather than re-burning 3 hours on the superseded `24d7757` plan; `k1`, `k6`, `x1`, `k2_combine`, `k3_combine`, and all `8` targeted adversarial probes below were executed live.

---

## 2. Eight Concrete Executable Code-Level Findings (`CAVE8-01..08`) to Fix During `AMENDMENT_1.md` Port

Every finding below was reproduced directly against `71142c18` under `python3 -I -B`:

### `CAVE8-01` [HIGH] — `known_answer/*.py` Exits `0` on `FAIL` + Production `disabled=` Flag (`0/7` R5 Mutation Kill!)
- **Where:** `src/gates.py:13-33`, `known_answer/k6_gate_checks.py:46-64`, `known_answer/x1_plan_arithmetic.py:95-96`, `known_answer/kcommon.py:12-13`.
- **Observed Live:**
  1. `python3 -I -B known_answer/x1_plan_arithmetic.py` prints `SUMMARY X1 FAIL | 29 of 30 checks pass` **and exits with status `0`**. None of `k1`, `k4`, `k5`, `k6`, `x1`, `x2` raise `SystemExit(1)` on `FAIL`.
  2. Running `aletheia v2.0.0 mutate src/gates.py --work-root . --max-mutants 0 --test-cmd "python3 -I -B known_answer/k6_gate_checks.py"` produces **`0 / 7` (`0.0%`) KILLED (`7 / 7` SURVIVED)** because deleting any guard in `src/gates.py` still returns exit code `0`!
  3. `validate_series(x, N, disabled=frozenset())` exposes a runtime kill-switch in production code: `gates.validate_series(["a", "b"], 4096, disabled=frozenset(["GATE_NUMERIC"]))` silently returns `None`.
- **Fix for `AMENDMENT_1.md` Update:** Make `k1`–`k6` / `x1` / `x2` return non-zero exit status on `FAIL` (or add a dedicated `unittest` suite exiting non-zero), remove the `disabled=` parameter from production `src/gates.py`, and run external AST guard-removal (`aletheia mutate` + `BoolOp` sub-condition sweep) across ALL `src/*.py` trust-path guards (`gates.py`, `presence.py`, `patterns.py`, `segments.py`, `stats43.py`, `transfer.py`, `flow.py`).

### `CAVE8-02` [HIGH] — Double `argsort(..., kind="stable")` Tie-Breaking Manufactures Fake Time-Arrow (`sigma_hat: 0.0 -> 2.5356`) & `tau0 = 512` on Constant Series
- **Where:** `src/nets.py:47` (`increasing_maps()["rank"]`) and `src/transfer.py:13` (`tau0_segment`).
- **Observed Live:**
  - On a 100% time-symmetric tied periodic waveform `q_tied = [0, 0, 1, 2, 2, 1, 0, 0] * 512`:
    - Raw series: `3070` tied windows, **`sigma_hat = 0.0`** (exact time symmetry).
    - After `nets.increasing_maps()["rank"](q_tied)`: ties drop `3070 -> 0` and **`sigma_hat` jumps from `0.0` to `2.535645681822825`** — purely from stable-sort tie-breaking assigning monotonically increasing ranks `k, k+1, ...` in time order! (`K1` missed this because `K1`'s monotone-map check only ran on tie-free Gaussian noise `x`.)
  - On a constant 4,096-sample series `np.full(4096, 5.0)`: `transfer.tau0_segment(flat)` converts the constant array into the linear ramp `0..4095` and returns **`tau0 = 512`** (and on `len(x) == 1`, raises `ZeroDivisionError`). On real integer/quantized streams (e.g. seismometer counts or `q8`), time-ordered tie-breaking biases `tau0` upward and shifts aligned lag levels!
- **Fix:** When porting `AMENDMENT_1.md` A10 (exact mid-ranks), replace double `argsort(kind="stable")` in **both** `src/nets.py:47` and `src/transfer.py:13` with exact mid-ranks (`(first_idx + last_idx) / 2` over equal values), explicitly refuse `den == 0` (constant segments) and `len(x) <= 1` in `tau0_segment`, and add a tied symmetric waveform to `K1`'s monotone-map test!

### `CAVE8-03` [HIGH] — `src/presence.py` Float Precision Trap (`holm(0.05, m=1) == False`!) & `bool` Acceptance
- **Where:** `src/presence.py:17-57` (`presence_p`, `combine_runs`, `holm`).
- **Observed Live:**
  - `presence.holm({"t1": 0.05}, m=1, alpha=Fraction(1, 20))` returns **`{'t1': (False, Fraction(1, 20))}`** while `presence.holm({"t1": Fraction(1, 20)}, m=1, alpha=Fraction(1, 20))` returns **`True`**! Because IEEE-754 `0.05` is `3602879701896397 / 72057594037927936 > 1/20`, `Fraction(p)` silently misclassifies exact boundary floats.
  - `presence.presence_p(True, True)` silently succeeds and returns `Fraction(1, 20)` because `isinstance(True, int)` is `True`.
- **Fix:** Enforce strict `isinstance(p, (int, Fraction)) and not isinstance(p, bool)` in `presence_p`, `combine_runs`, and `holm` (rejecting `float` and `bool` fail-closed).

### `CAVE8-04` [MED] — `src/gates.py` Accepts `bool` Arrays and Silently Truncates `complex` Arrays
- **Where:** `src/gates.py:16-20`.
- **Observed Live:**
  - `gates.validate_series([True, False] * 2500, 4096)` silently coerces booleans to `float64` (`0.0`/`1.0`) without raising `GATE_NUMERIC`.
  - `gates.validate_series(np.array([1+2j, 2+3j] * 2500), 4096)` silently drops the imaginary part with `ComplexWarning` under `-I -B` (and crashes with `ComplexWarning` instead of `GateError("GATE_NUMERIC")` under `-I -B -W error`!).
- **Fix:** Inspect `raw = np.asarray(x)` *before* `dtype=np.float64` coercion and raise `GateError("GATE_NUMERIC: ...")` if `raw.dtype.kind not in ("i", "u", "f")` (rejecting `bool` `'b'`, `complex` `'c'`, strings, objects), and validate `type(N) is int and N >= 1`.

### `CAVE8-05` [MED] — `src/segments.py` Never Validates `valid` Length or Per-Segment Constant Flatlines (Plus Raw-Amplitude `best_offset` Drift)
- **Where:** `src/segments.py:14-39`.
- **Observed Live:**
  - Confirmed live: on `[10, 10, 0, 1, 11, 11, 2, 2]` (`N=6, pad=2`), `best_offset` picks `0` raw vs. `2` after `exp` or `x^3 + x` (matching PR `#6` `AMENDMENT_1.md` A4 — must be replaced by exact mid-rank end-matching).
  - `cut_segments` validates only the global stream `x`, not individual segments: a stream whose first block is a ramp and second block is all-`7.0` passes `cut_segments`, then crashes downstream in `nets.quantize` (`ValueError: quantization range is empty`) and `nets.whiten` (`ValueError: whitening needs a positive running median at every bin`).
  - Passing `valid=[True]` when `len(starts) == 2` crashes with `IndexError` instead of an explicit `GateError`/`ValueError` (and a longer `valid` list silently drops trailing flags).
- **Fix:** Enforce `len(valid) == len(starts)` when `valid is not None`, and run per-segment constant/finite checks (or mark constant segments invalid) before dispatching to `nets`/`stats43`.

### `CAVE8-06` [MED] — `src/pipeline.py` & `src/stats43.py`: `t3_features_of` Includes `tie_excluded` Segments; `reject` Ignores `degenerate`; Float Tie Cutoff
- **Where:** `src/stats43.py:57-66` and `src/pipeline.py:34-37`.
- **Observed Live:**
  - `pipeline.t3_features_of` builds `(S_valid, P, 30)` for all `r is not None`, **including segments with `r["tie_excluded"] == True`** (injecting all-zero feature rows into transfer templates when `C3` is all ties).
  - `stats43.analyse` sets `"degenerate": bool(deg.any())` (L66), but `"reject"` (L64) never checks `degenerate`, and `pipeline.presence_of` (L30) only checks `r["reject"]`.
  - Line 57 uses a `1e-12` relative tolerance on `T` (`Ts >= Tr | abs(Ts - Tr) <= 1e-12 * ...`) while line 63 (`lag_ge`) uses strict `>=`, and lines 59–60 check float `ties[0] / nwin > 0.20` rather than exact integer `5 * ties[0] > nwin` (note `AMENDMENT_1.md` A5 removes the 20% rule by keeping all 13 order-3 tied patterns).

### `CAVE8-07` [MED] — Unhandled Division-by-Zero / `log10(0)` Crashes in `src/flow.py` and `src/calibration.py`
- **Where:** `src/flow.py:44-45` and `src/calibration.py:14`.
- **Observed Live:**
  - `flow.flow_pool_features(np.zeros((5, 24), dtype=np.int64))` divides `0 / 0` (`RuntimeWarning: invalid value encountered in divide`, fatal under `-I -B -W error`!). Note: porting `AMENDMENT_1.md` A10's 9th tied-window class over `nwin` eliminates `tot == 0`.
  - `calibration.loglog_slope(pg, 4096)` with a single zero bin (`pg[100] = 0.0`, e.g. a notched instrument channel) raises `RuntimeWarning: divide by zero encountered in log10` (fatal under `-I -B -W error`, returns `nan` under `-I -B`). Note: `AMENDMENT_1.md` A13 removes K2 class matching altogether, but if `loglog_slope` stays in the repo it should guard `pg[sel] > 0`.

### `CAVE8-08` [LOW] — `src/transfer.py:66-68` Exact Float Equality `real == sur` on BLAS `F @ W` & Guardless `den = 2 * M * S`
- **Where:** `src/transfer.py:66-76`.
- **Observation:** Computing `2 * (real > sur) + (real == sur)` directly on IEEE-754 BLAS matrix-multiply products `F @ W` can flip `==` to `>`/`<` across CPU/BLAS implementations (Accelerate vs. OpenBLAS AVX2) on near-tied scores; and `S == 0` or `P <= 1` raises `ZeroDivisionError` on `tot / den`. When porting `AMENDMENT_1.md` A3/A7 (`R = 99,999`, sign-aware arrow null, populated-support permutations), add explicit `S >= 1, P >= 2` validation and consider deterministic tie-tolerance / cross-platform check on `_auc2`.

---

## 3. Alignment Matrix: PR `#8` (`71142c18`) vs. PR `#6` (`AMENDMENT_1.md` `f584897b`)

| PR `#6` `AMENDMENT_1.md` Item | Status in PR `#8` (`71142c18`) | Action Required Before Real Data Open |
|---|---|---|
| **A1 (`PREREG-01a`):** Drop redundant `K/S <= 0.10` from control rule | Still enforces `Fraction(K, S) <= Fraction(1, 10)` (`src/presence.py:33`) | Update `control_absent` to binomial 1% excess point + A11/A13 `1/4` margin & ceiling |
| **A2 (`PREREG-01b`) + A12/A13:** Exact K2 cutoffs (`1,000` seeds, `74`/`129`), normal-score surrogates | Still uses 200 seeds, `0.086` normal approx, raw-amplitude IAAFT (`11/21` fail) | Switch surrogates to mid-rank normal scores $\Phi^{-1}((r-1/2)/n)$; rerun K2 at `N=4096, 2048` |
| **A3 (`PREREG-02`) + A7 (`PREREG-04`):** Split arrow (`10` $u$, sign-aware null) vs. profile (`20` $m$), populated-support perms, `R=99,999` | Still pools all 30 features (`A->C` AUC `1.000`), permutes zero slots, `R=9,999` (`src/transfer.py:71-89`) | Split `arrow_transfer` & `profile_transfer`; restrict permutations to jointly populated support; enforce floors `6`/`8` |
| **A4 (`PREREG-03`):** Mid-rank `best_offset` + amplitude-map nets | Still uses raw-amplitude `best_offset` (`src/segments.py:19`) and double-`argsort` rank (`CAVE8-02`) | Replace with exact mid-ranks in both `segments.py` and `transfer.py` |
| **A5 + A10:** Keep all 13 order-3 tied patterns (`+13/2`), equal-count rank bins, 9-class order-4 flow | Still drops ties (`+3`, 20% rule), uniform quantile bins, 8-class flow (`CAVE8-07`) | Implement 13-pattern order-3 + 9-class order-4 + equal-count mid-rank bins |
| **A6 (`PREREG-04`):** Time-disjoint Wind/WAVES (`i mod 4`), drop `bm4`/`N/4` | Still includes `bm4` (`src/nets.py:4`) and no reader yet | Drop `bm4`/`N/4`; add time-disjoint Wind/WAVES + FITS/CDF readers |
| **A8 / A11 / A13:** Law 2b `T1`–`T7` (`102` tests), `40`-test Holm, Bonferroni split across nets, R5 AST mutation | Still `FAMILY = 28`, no Bonferroni split, no Law 2b instances, `0/7` R5 mutate kill (`CAVE8-01`) | Update to `40`/`102` families, net Bonferroni splits, non-zero exit codes, and `100%` AST mutation kill |

---

*Prepared as a clean-room executable review for independent `@verifier` clearance before any GitHub post.*
