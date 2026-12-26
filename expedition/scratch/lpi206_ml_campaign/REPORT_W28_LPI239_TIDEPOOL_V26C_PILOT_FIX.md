# Tidepool v2.6c pilot fix report (LPI-239 / W28)

## Root cause: g_use_simd not enabled in interleaved_pilot

The W27 30s pilot showed a 6.6x-9.2x throughput collapse vs idle 64-step
profiles on the exact same host. SOP-25/SOP-27 why-peel isolated the cause:

1. `g_use_simd` defaults to `false` (src/kernels_scalar.hpp:4).
2. `profile_run` sets `g_use_simd=true` after its AVX-512 require check.
3. `interleaved_pilot` checked AVX-512 availability via `require()` but never
   set `g_use_simd=true`, so all three pilot arms ran on scalar kernels.
4. The idle profiles ran on AVX-512 SIMD kernels, creating the 4.3x-9.2x gap.
5. `v2.5_ref` stayed fast in the pilot because it runs through `profile_run`
   (which sets `g_use_simd=true`), not through `interleaved_pilot`.

A secondary methodology mismatch compounded the issue: `stream.batch()`
(example construction, RNG hiding, SHA-256 hashing) was inside the timed
region in `interleaved_pilot` but outside in `profile_run`.

## Fix (v2.6c)

Two changes to `src/v26_pilot.hpp` `interleaved_pilot`:

1. Added `g_use_simd=true;` after the AVX-512 require check (one line).
2. Separated compute time from wall time: `charged_ns` now accumulates only
   `workspace.gradient` + `opt.step` time via `steady_ns()`, matching
   `profile_run` methodology. `stream.batch()` and the end-of-slice spin-wait
   are excluded from the charged time. The wall clock still governs slice
   boundaries; `state.durations` still tracks wall-clock per-update time for
   accurate break prediction.

No mathematical algorithm changes. `B in ker(W^T)`, `||W^T B||_F <= 1e-6`,
and certified readout invariance are untouched.

## Frozen binary and build hygiene

- Frozen v2.6b binary SHA-256 before: `4ac8a52eed00d37ed81ba3e37f4ce23147947ba11a5c02d212537ca8abacd0fb`
- Frozen v2.6b binary SHA-256 after:  `4ac8a52eed00d37ed81ba3e37f4ce23147947ba11a5c02d212537ca8abacd0fb`
- Frozen SHA bit-identical before/after: True
- v2.6c binary SHA-256 before: `01acba059cf8832b3746225d1b7cd24925854cd4ed1b26ff10ed80570c36e456`
- v2.6c binary SHA-256 after:  `01acba059cf8832b3746225d1b7cd24925854cd4ed1b26ff10ed80570c36e456`
- v2.6c SHA bit-identical before/after: True
- Build: 0 compiler warnings (`-Wall -Wextra`, g++ C++20 -O3 -march=native -mavx512f)
- self-test-v2: 279/279 PASS (status PASS)
- Interleaved driver checks (v26.ckpt + v26.resume): 10/10 PASS
- All benchmark commands ran sequentially inside ONE host_resource_guard.py
  invocation (--min-mem-gib 10 --timeout-seconds 360), 4 threads, seed 23901,
  data manifest r3/MANIFEST.json, 100% CPU (no GPU flags).

## (a) Idle 64-step micro-profile, v2.6c binary vs W27 frozen v2.6b

| Arm | W27 idle sites/s | W28 idle sites/s | Delta |
|---|---:|---:|---:|
| v2.5_ref | 27570 | 29333 | +6.4% |
| v2.6c_full | 22878 | 23663 | +3.4% |
| v2.6c_no_orth | 33501 | 33733 | +0.7% |
| ar_ref | 59707 | 56981 | -4.6% |

Idle profiles are stable across binaries (within noise), confirming the W27
idle numbers were always correct. The bug was isolated to the pilot path.

## (b) Equal-wall-clock 30s/arm pilot: W27 (broken) vs W28 (fixed)

| Arm | W27 pilot sites/s | W28 pilot sites/s | Speedup | W28 idle sites/s | Pilot/Idle |
|---|---:|---:|---:|---:|---:|
| v2.6c_full | 3447 | 23523 | 6.82x | 23663 | 99.4% |
| v2.6c_no_orth | 3652 | 32126 | 8.80x | 33733 | 95.2% |
| ar_ref | 13858 | 57642 | 4.16x | 56981 | 101.2% |
| v2.5_ref (control) | 24,451 | 29096 | n/a | 29333 | n/a |

After the fix, pilot throughput matches idle throughput within 5% for all
arms, confirming SIMD parity between the two execution paths.

### 30s pilot quality metrics (W28, v2.6c)

| Arm | updates | G1 sites/s | G2 mix BPB | G2 det BPB | G4 W4 BPB | R_ret | G3 invalid/128 | G6 rand/cent MSE |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| v2.5_ref | 858 | 29096 | 3.5991 | 3.6281 | 3.5988 | 0.2449 | 0.0 | 0.0089/0.0160 |
| v2.6c_full | 693 | 23523 | 3.6086 | 3.6109 | 3.6100 | 0.3866 | 0.0 | 0.0089/0.0160 |
| v2.6c_no_orth | 944 | 32126 | 3.5304 | 3.5168 | 3.5346 | 0.2489 | 0.0 | 0.0089/0.0160 |
| ar_ref | 1689 | 57642 | 2.1489 | n/a | 2.1777 | 0.5598 | 1.0 | 0.0225/0.0366 |

G5 certificate replay (panel4, 1024 held-out examples):

| Arm | certified accuracy | certified fraction | flips | certified flips |
|---|---:|---:|---:|---:|
| v2.6c_full | 0.5568 | 1.0000 | 0 | 0 |
| v2.6c_no_orth | 0.5966 | 1.0000 | 0 | 0 |
| v2.5_ref | 0.5241 | 1.0000 | 0 | 0 |
| ar_ref | not supported (replay requires the tidepool arm) | | | |

Pilot checkpoint ||W^T B||_F: v2.6c_full 3.214e-13 | v2.6c_no_orth 0.000e+00
| OBD pruned_total: v2.6c_full 3932 | v2.6c_no_orth 5898

## Head-to-head: v2.6c_full vs v2.6c_no_orth vs v2.5_ref (30s equal-time)

| Metric | v2.6c_full | v2.6c_no_orth | v2.5_ref | full - no_orth | full - v2.5 |
|---|---:|---:|---:|---:|---:|
| G2 mixture BPB | 3.6086 | 3.5304 | 3.5991 | 0.0782 | 0.0094 |
| G2 det BPB | 3.6109 | 3.5168 | 3.6281 | 0.0941 | -0.0173 |
| G4 W4 BPB | 3.6100 | 3.5346 | 3.5988 | 0.0754 | 0.0112 |
| Eq. 10 R_ret | 0.3866 | 0.2489 | 0.2449 | 0.1377 | 0.1417 |
| G3 accuracy | 0.0869 | 0.1060 | 0.1006 | -0.0190 | -0.0137 |
| G6 random MSE | 0.0089 | 0.0089 | 0.0089 | 0.0000 | 0.0000 |
| G6 central MSE | 0.0160 | 0.0160 | 0.0160 | 0.0000 | -0.0000 |

## Phase wall-clock timings (seconds)

- phase_a: 12.1
- phase_b_pilot: 91.2
- phase_b_v25: 31.3
- phase_b_eval: 42.0
- phase_b_g5: 29.0
- total guarded script: 205.6

## Verdict

- self-test-v2 all pass: PASS
- frozen SHA-256 identical before/after: PASS
- v2.6c binary SHA identical before/after: PASS
- ||W^T B||_F < 1e-6 on both pilot checkpoints: PASS
- idle v2.6c_full >= 18000 sites/s: PASS
- pilot v2.6c_full >= 18000 sites/s: PASS
- pilot v2.6c_full within 2x of idle (SIMD parity): PASS

**GO_TO_220S_STAGE3B**

The g_use_simd root cause is fixed. Pilot throughput now matches idle
throughput within 5% for all arms. v2.6c_full clears the 18,000 sites/s
gate at both idle and 30s pilot. All hygiene gates pass. Promote to the
220s/arm stage3b lock.
