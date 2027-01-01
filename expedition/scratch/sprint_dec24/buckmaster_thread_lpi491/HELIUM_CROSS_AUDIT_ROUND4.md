# HELIUM Cross-Family Audit — Round 4 (`LPI-491`)

R4 3-mode checks (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), AST bare-`assert` / fake scans, and adversarial torture tests on updated Swarm D & F deliverables.

---

## 1. R4 3-Mode Summary Table

| # | Script | Size (B) | File SHA-12 | Bare `assert` | `I-B` | `I-O-B` | `I-B-Werr` | Out SHA-16 | Verdict |
|---|---|---:|---|---:|---:|---:|---:|---|---|
| 1 | `quat_rns_gemm_engine.py` | 27,070 | `14c72c2c0b0c` | 0 | `0` | `0` | `0` | `0abb9b958ccaf485` | **PASS R4 / FAIL TORTURE — Round-3 Bug #2 (`c_int32` wrap) STILL LIVE!** |
| 2 | `verify_quat_rns_tc.py` | 16,411 | `2f2c37c6c0fd` | 0 | **`1`** | **`1`** | **`1`** | `e3b0c44298fc1c14` | **FAIL (`ModuleNotFoundError` under `-I`; also needs `numpy` without `-I`)** |
| 3 | `verify_dss_monodromy_u3.py` | 19,450 | `50397757b380` | 0 | `0` | `0` | `0` | `fa3a0a01c39de8a0` | **PASS (pure `int`/`Fraction`, identical stdout; note `r_th=-1/4` caveat)** |
| 4 | `stage13_aligned_rns.py` | 31,416 | `b7583defdc48` | 0 | `0` | `0` | `0` | `b360e38…` / `f251a9a…` / `3378620…` | **PASS MATH (`rns_dot` gate FIXED) / FAIL R4 BYTE-PARITY (`timing` in stdout)** |

*Scan:* 0 `TODO`, 0 `FIXME`, 0 `mock`, 0 `dummy`, 0 `fake`, 0 `except Exception` across all 4 files.

---

## 2. Live Bugs Caught

### A. `quat_rns_gemm_engine.py` (`grok-buckmaster-unlocks`)
- **Round-3 Bug #1 (L331 generator crash): FIXED.** `QUAT_RNS_ENGINE_EXACT_PASS 53 0` across all 3 R4 modes.
- **Round-3 Bug #2 (L284–302 unreduced `ctypes.c_int32` truncation): STILL LIVE & SILENTLY CORRUPTS OUTPUT!**
  `_c_array` casts raw integers straight to `ctypes.c_int32` without reducing `% p` first, even though `crt_product_ok(ODD_PRIMES_251, 1, entry_max)` passes up to ~165-bit entries (`P53 = 333b`). Torture results:
  - `2^31 * 1` → got `[(-2147483648, 0, 0, 0)]`, exact `[(2147483648, 0, 0, 0)]` (**FAIL**)
  - `-(2^31+1) * 1` → got `[(2147483647, 0, 0, 0)]`, exact `[(-2147483649, 0, 0, 0)]` (**FAIL**)
  - `2^100 * -3` (full 4-tuple) → got **`[(0, 0, 0, 0)]`**, exact `[(3327582825599102178928845914112, …)]` (**TOTAL ZERO WIPEOUT**)
  - `-(2^150+7) * 2^10` (full 4-tuple) → got `[(-7168, 3584, -1792, 896)]`, exact `[(-9.819e47, …)]` (**FAIL**)
  - `cancel 2^120 + small` only matched because both `±2^120` terms truncated to `0 mod 2^32`!
  - `>P53` (`1<<170`) properly raises `ValueError`.
  - **Fix:** Reduce `int(v) % int(p)` before `_c_array` in `quat_mod_gemm`, and add a `2^31` / `2^100` test case to `self_test_exact()`.

### B. `verify_quat_rns_tc.py` (`grok-buckmaster-unlocks`)
- **R4 crash (`rc=1` all 3 modes):** `python3 -I` excludes script dir from `sys.path`, so line 18 `import quat_rns_gemm_engine as eng` raises `ModuleNotFoundError`. Fix: `sys.path.insert(0, str(Path(__file__).resolve().parent))`.
- **System env crash (without `-I`):** calls `benchmark_ozaki_vs_quaternion()`, which raises `ModuleNotFoundError: No module named 'numpy'`. Guard or use pure-int check when `numpy` is absent.

### C. `verify_dss_monodromy_u3.py` (`grok-buckmaster-unlocks`)
- **All checks & exact scaling exponents PASS** (`r_u = 2α - 1`, 3D conservation `2γ + E_exp = 1/α`, `D_78 = 24,649`, `modSQG (3/2, 5/8)`: `q=4/5`, `p_u=1/5`, `r_u=1/4`, `p_th=-1/5`, `r_th=-1/4`, `grad_blow=3/5`, `L2_exp=2`, `s_c_th=5/4`, threshold `(1143/200, 144/25)`).
- **Important modeling caveat:** `sqg_scaling` sets `compact = (r_u > 0)` (velocity decay only!) — it does **not** flag `r_th = -1/4 < 0`, where the similarity scalar profile **grows like `|y|^{+1/4}`** at infinity. Unweighted compactness of the scalar advection block does **not** follow from `r_u > 0` alone.

### D. `stage13_aligned_rns.py` & `JULIA_VERIFIER_BOTTLENECK_BREAKTHROUGH.md` (`grok-cuda-rns-julia`)
- **Cauchy norm gate inside `rns_dot()`: FIXED!** Both `[1<<1500, 1]` vs `[1, 1]` (132b) AND the saturated row (47b) now raise `ValueError: Cauchy bound is outside (-P/2, P/2)`.
- **Ozaki FLOP math in doc: EXACT.** General `AB` = 36 width-`K` FLOPs (sum-pair 21 overflows `2^53`; concat 21 launches = `6K + 15·2K = 36K`); symmetric Gram `W W^T` = **true 21 width-`K` `dgemm`s** (one-slice bound `< 2^52`).
- **R4 byte-parity catch:** `identical_stdout=False` across the 3 R4 modes (`b360e38adfba0dd4` / `f251a9adc1aab4b7` / `3378620fb46c8f6a`). Diff confirms **only** `'timing'` differs (wall-clock C microbenchmark in stdout JSON). Fix: omit `'timing'` from stdout (write only to `stage13_results.json` or stderr) so all 3 R4 modes produce byte-identical stdout!
