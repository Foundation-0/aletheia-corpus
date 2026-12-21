# Tidepool v2.6b hot-loop report (LPI-239 / W27)

## Frozen binary and build hygiene

- Frozen binary SHA-256 before benchmark: `4ac8a52eed00d37ed81ba3e37f4ce23147947ba11a5c02d212537ca8abacd0fb`
- Frozen binary SHA-256 after benchmark: `4ac8a52eed00d37ed81ba3e37f4ce23147947ba11a5c02d212537ca8abacd0fb`
- Bit-identical before/after: True
- Build: 0 compiler warnings (`-Wall -Wextra`, g++ C++20 -O3 -march=native -mavx512f)
- self-test-v2: 279/279 PASS (status PASS)
- Interleaved driver checks (v26.ckpt + v26.resume): 10/10 PASS
- New --save-ckpt hook checks (v26.save_ckpt.*): 3/3 PASS
- All benchmark commands ran sequentially inside ONE host_resource_guard.py
  invocation (--min-mem-gib 10 --timeout-seconds 360), 4 threads, seed 23901,
  data manifest r3/MANIFEST.json, 100% CPU (no GPU flags).

## Code change (W27 driver hooks)

- `src/config.hpp`: new `--save-ckpt <dir>` flag (profile mode only) and explicit
  `--slice-seconds` presence tracking (`has_slice_seconds`).
- `src/v26_pilot.hpp` `profile_run`: optional wall-clock cap (`--slice-seconds`
  bounds the step loop) and, when `--save-ckpt` is set, persists a standard
  `wall` checkpoint (fp32 weights, v2.5 sidecar, manifest, W4 packed sidecars)
  via the existing `save_model` + `pack` path so `--mode evaluate` can reload it.
- `src/self_test_v2.hpp` `self_test_v26`: 3 new deterministic checks
  (v26.save_ckpt.deterministic / .finite / .orthogonality).

## W26 contention autopsy

W26 equal-wall-clock pilot reported v2.6 at 3,413 sites/s vs v2.5 at 25,450 sites/s
(apparent 7.45x algorithmic slowdown). Idle re-profiling disproved that:

| Arm | W26 contended pilot sites/s | Prior idle 64-step sites/s (binary 47a9971e) | Frozen v2.6b idle 64-step sites/s |
|---|---:|---:|---:|
| v2.5_ref | 25,450 | 27978 | 27570 |
| v2.6b_full | 3,413 | 23154 | 22878 |
| v2.6b_no_orth | 3,550 | 31749 | 33501 |
| ar_ref | 13,517 | 57561 | 59707 |

The W26 slowdown was attributed to a concurrent quantizing job, but the current
pilot also shows a large slowdown despite sequential guarded execution. The
cause remains unresolved. Relevant per-step work includes B rebuild and bypass
forward/backward work (see `w27/profiles/profile_*.json`).

## (a) Idle 64-step micro-profile, frozen v2.6b binary

| Arm | sites/s | gradient ns | optimizer ns | refresh ns | B rebuilds | OBD pruned |
|---|---:|---:|---:|---:|---:|---:|
| v2.5_ref | 27570 | 2029008564 | 125206842 | 3227157 | 64 | 0 |
| v2.6b_full | 22878 | 2437178540 | 158888368 | 45724407 | 64 | 0 |
| v2.6b_no_orth | 33501 | 1661301765 | 111517751 | 117681 | 64 | 0 |
| ar_ref | 59707 | 789392874 | 205333876 | 0 | 0 | 0 |

## (b) Matched-update LPI-261 causal ablation (400 identical steps, same seed and stream)

| Arm | updates | sites/s | G2 mixture BPB | G2 deterministic BPB | G4 W4 BPB | Eq. 10 R_ret (1024 sites) | ||W^T B||_F |
|---|---:|---:|---:|---:|---:|---:|---:|
| v2.6b_full | 400 | 23394 | 3.7778 | 3.7755 | 3.7778 | 0.3784 | 2.034e-13 |
| v2.6b_no_orth | 400 | 31518 | 3.8516 | 3.8722 | 3.8503 | 0.2487 | 0.000e+00 |
| ar_ref | 400 | 61522.59168714175 | 2.8178985047736704 | n/a | n/a | 0.5082066386132125 | n/a |
| delta (full - no_orth) | 0 | | -0.0738 | -0.0967 | -0.0726 | 0.1298 | |

Both arms ran exactly 400 optimizer updates on the identical seed and identical
data stream, so this isolates the causal effect of the LPI-261 orthogonal bypass
(`B in ker(W^T)`) from the W26 equal-time update-count confound.

## (c) Equal-wall-clock 30s/arm pilot (3-arm interleaved + sequential v2.5_ref control)

| Arm | updates | G1 sites/s | G2 mixture BPB | G2 det BPB | G3 distinct2 | G3 invalid of 128 | G3 accuracy | G4 W4 BPB | G6 random MSE | G6 central MSE | R_ret |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| v2.5_ref | 722 | 24452 | 3.5778 | 3.5842 | 0.9552 | 0.0 | 0.1016 | 3.5821 | 0.0089 | 0.0160 | 0.2456 |
| v2.6b_full | 107 | 3447 | 3.9874 | 3.9939 | 0.9385 | 0.0 | 0.0981 | 3.9883 | 0.0089 | 0.0160 | 0.3605 |
| v2.6b_no_orth | 113 | 3652 | 4.0120 | 4.0178 | 0.9542 | 0.0 | 0.1006 | 4.0128 | 0.0089 | 0.0160 | 0.2489 |
| ar_ref | 412 | 13858 | 2.7534 | n/a | 0.9318 | 5.0 | 0.1816 | 2.7892 | 0.0269 | 0.0330 | 0.5100 |

G5 certificate replay (panel4, 1024 held-out examples):

| Arm | certified accuracy | certified fraction | flips | certified flips | bound violations |
|---|---:|---:|---:|---:|---:|
| v2.6b_full | 0.3333 | 1.0000 | 0 | 0 | 0 |
| v2.6b_no_orth | 0.4501 | 1.0000 | 0 | 0 | 0 |
| v2.5_ref | 0.5673 | 1.0000 | 0 | 0 | 0 |
| ar_ref | not supported (replay requires the tidepool arm) | | | | |

Pilot checkpoint ||W^T B||_F: v2.6b_full 7.897e-14 | v2.6b_no_orth 0.000e+00 | v2.5_ref n/a (bypass inactive); OBD pruned_total: v2.6b_full 0 | v2.6b_no_orth 0

## Phase wall-clock timings (seconds)

- phase_a: 12.5
- phase_b: 66.4
- phase_c_pilot: 91.3
- phase_c_v25: 31.5
- phase_c_eval: 42.7
- phase_c_g5: 29.5
- total guarded script: 274.1

## Measurement notes

- G4 held-out KL between fp32 and W4 models is not produced by evaluate mode;
  W4 parity is covered by the pack roundtrip and scalar/native unpack eq_checks
  inside the training receipts.
- R_ret uses the deployed readout map per arm (80 columns with the bypass active,
  64 without), matched on the same 1,024 held-out sites.
- The v2.5_ref control ran sequentially (not interleaved) for a clean 30s
  wall-clock window; the three other arms alternated in 10s slices.
- AR has no deterministic-prefix BPB metric in this evaluator (no v2.4 flags).
- WEIGHTS=0 repo scan: 0 weight-like files under [REDACTED_SECRET:unix_home_path]/Projects/tidepool (clean: True).

## Verdict

- self-test-v2 all pass: PASS
- frozen SHA-256 identical before/after: PASS
- ||W^T B||_F < 1e-6 on both matched checkpoints: PASS
- idle v2.6b_full >= 18000 sites/s: PASS
- pilot v2.6b_full >= 18000 sites/s: FAIL
- matched-update G2 mixture: full no worse than no_orth: PASS
- matched-update R_ret: full above no_orth: PASS

**HOLD**

At least one promotion gate failed; iterate to v2.6c before the 220s lock.
