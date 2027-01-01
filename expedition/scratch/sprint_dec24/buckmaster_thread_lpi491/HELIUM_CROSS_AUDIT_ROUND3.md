# HELIUM Cross-Family Audit — Round 3 (`LPI-491`)

R4 3-mode verification (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), AST bare-`assert` scan, synthetic-fake scan, and adversarial stress tests on all 7 newly landed Grok-4.7 scripts.

---

## 1. R4 3-Mode Summary Table

| # | Script | Size (B) | File SHA-12 | Bare `assert` | `I-B` | `I-O-B` | `I-B-Werr` | Out SHA-16 | Verdict |
|---|---|---:|---|---:|---:|---:|---:|---|---|
| 1 | `verify_buckmaster_peel.py` | 17,732 | `420be8702c2f` | 0 | `0` | `0` | `0` | `d0c1ab5347b6a86c` | **PASS** (identical stdout; catches Neon's `2×` quat claim = `1×` vs 8-mult!) |
| 2 | `verify_convergence_weave_lpi491.py` | 9,251 | `c6a02ecc1706` | 0 | `0` | `0` | `0` | `6c07c3a261fc3cd0` | **PASS** (identical stdout) |
| 3 | `verify_rns_cert_prototype.py` | 27,132 | `c8ed1da4c4b2` | 0 | `0` | `0` | `0` | `7b69f098c5213088` | **PASS** (identical stdout; **properly fixes Round-2 exponent bug!**) |
| 4 | `stage13_aligned_rns.py` | 27,112 | `cabda76d3daa` | 0 | `0` | `0` | `0` | `7ad4a461215a1152` | **PASS** (identical stdout; notes below) |
| 5 | `verify_port_compression_u1.py` | 14,616 | `d67019628e7a` | 0 | `0` | `0` | `0` | `5d33c1079c4f23e8` | **PASS** (identical stdout) |
| 6 | `quat_rns_gemm_engine.py` | 27,012 | `d75fad41488f` | 0 | **`1`** | **`1`** | **`1`** | `e3b0c44298fc1c14` | **FAIL — 2 REAL BUGS (1 crash + 1 silent wrong answer!)** |
| 7 | `verify_gclm_sqg_hopf.py` | 24,438 | `b2ddac1d24a5` | 0 | `0` | `0` | `0` | `fea8e64d6c565f59` | **PASS** (identical stdout) |

*Synthetic-fake / broad-`except` scan:* 0 `TODO`, 0 `FIXME`, 0 `mock`, 0 `dummy`, 0 `except Exception` across all 7 files. (`fake` in #1 is a variable/key name; `pass\n` in #2 is not a skipped test.)

---

## 2. CRITICAL BUGS CAUGHT — `quat_rns_gemm_engine.py` (`grok-buckmaster-unlocks`)

### Bug 1 — Unconditional Crash (`rc=1` across ALL 3 modes)
- **Location:** `quat_rns_gemm_engine.py:331` inside `quat_gemm_rns()`
- **Buggy line:**
  ```python
  residues = [[(list() for _ in range(4)) for _ in range(n)] for _ in range(m)]
  ```
- **Failure:** Parentheses `(...)` build a **generator** instead of a 4-element `list`. Line 337 (`residues[i][j][c].append(got[i][j][c])`) crashes immediately with `TypeError: 'generator' object is not subscriptable`.
- **Fix:** Replace `(list() for _ in range(4))` with `[list() for _ in range(4)]`.

### Bug 2 — Silent Wrong-Answer `ctypes.c_int32` Truncation (`_c_array` / `quat_mod_gemm`)
- **Location:** `quat_rns_gemm_engine.py:284–302`
- **Root cause:** `_c_array` casts raw Python integers straight to `ctypes.c_int32` **without reducing `v % p` first**. Meanwhile, `crt_product_ok(ODD_PRIMES_251, 1, entry_max)` accepts `entry_max` up to ~`165` bits (`P53` = `333` bits)!
- **Reproduced counterexamples** (with only line 331 patched in-memory; `crt_product_ok` PASSES both!):
  - `quat_gemm_rns([[(2**31, 0, 0, 0)]], [[(1, 0, 0, 0)]], ODD_PRIMES_251)` → returns **`[(-2147483648, 0, 0, 0)]`** instead of **`[(2147483648, 0, 0, 0)]`**!
  - `quat_gemm_rns([[(-(2**31+1), 0, 0, 0)]], [[(1, 0, 0, 0)]], ODD_PRIMES_251)` → returns **`[(2147483647, 0, 0, 0)]`** instead of **`[(-2147483649, 0, 0, 0)]`**!
- **Fix:** Reduce `int(v) % int(p)` (yielding `[0, p-1]`) before packing into `ctypes.c_int32` inside `quat_mod_gemm`.
- *(Note on in-memory patched `self_test_exact()`: once line 331 is fixed, `53` odd primes, `homo_fail=0`, `round_fail=0`, `c_kernel_fail=0`, `crt_fail=0`, `complex_fail=0`, `block_fail=0`, `bit_errors=0`, `octonion_associative=0`! Also minor env note: `benchmark_ozaki_vs_quaternion()` imports `numpy`, which is absent from system `python3 -I`.)*

---

## 3. Adversarial Exponent-Spread & Ozaki Reconciliation (`Swarm D` vs `Swarm F` vs `Neon`)

1. **Swarm D FIXED our Round-2 binary64 exponent-alignment bug:**
   - `verify_rns_cert_prototype.py:423–459` now explicitly verifies:
     - `p_2_131_holds_aligned_dot = 1` (aligned significands only)
     - `kulisch_power_gap_holds = 1` (`place_span = 4090`, full Kulisch window needs `P >= 2^4221`)
     - `p_2_131_holds_unaligned_dot = 0`
     - `dropped_enclosure_holds = 1` (`:582`)
   - `stage13_aligned_rns.py` `norm_gate()` explicitly proves `unaligned_exact_bits=801`, `narrow_plan_bits=132`, `unaligned_crt_differs=True`, `saturated_crt_differs=True`, and extreme `2^500` vs `2^-1000` (`1501b` vs `132b`) wraps silently (`rns_dot` helper itself does not raise on overflow — callers MUST enforce the Cauchy norm gate `||x||_2 <= 2^bits` before calling `rns_dot`).
2. **Ozaki-I `b=17`, `21 dgemms` at `n = 152,642` — RECONCILED!**
   - `stage13_aligned_rns.py` checked **Karatsuba sum-pairing** `(L_i+L_j)(R_i+R_j)`: max dot = `n * (2*(2^17-1))^2 = 10,489,318,311,809,288 > 2^53 = 9,007,199,254,740,992` (`1.1645×`, **OVERFLOWS**!).
   - `quat_rns_gemm_engine.py` uses **concat-fused pairing** `concat(L_i, L_j) @ concat(R_j, R_i)` (inner dim `2n`): max dot = `2n * (2^17-1)^2 = 5,244,659,155,904,644 <= 2^53` (`0.5823×`, **FITS** with 0 overflow!).
   - So **both scripts are arithmetically right** about different pairings: concat-fused gives exact `21` `dgemm`s at `b=17, n=152,642` with `42%` headroom under `2^53`!
3. **Quaternion Speedup Note (`verify_buckmaster_peel.py`):**
   - `H(Z)/(p) ~= M_2(F_p)` (`8 N^3` via one `2N×2N` real GEMM) is **`2×`** vs naive 16-multiply Hamilton, and **`1×`** vs the standard 8-multiply quaternion product (still advantageous for Tensor-Core tile shape / single GEMM launch!).
