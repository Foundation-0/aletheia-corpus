Independent audit receipt for the three CPU/GPU artifacts checked after the erratum above. Verdicts: CPU exact baselines PASS; laptop GPU sweep HOLD; cost selector HOLD.

## 1. CPU exact baselines (`exact_baselines.py`): PASS

- R4 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`): exit 0, empty stderr, matching stdout SHA-256 `e6158c39c7a2639228122fd418d01460166cfce266e0fed1fb7554c3816c3bc4` (0 bare `assert` AST nodes).

- Result: `cases=132`, `refusals_checked=12`, `discrepancies=0`, `gpu_called=false`.

- Confirmed constants: prime-only byte pool 333.88 / 341.88 bits, Cartan determinants D4 = 4 and E8 = 1, signed int32 4-lane ceiling `K=8256`, SRAM tuples separated from MAC ratios.

## 2. Laptop GPU sweep (`e2e_multiplier_bench.py`, `RECEIPT_K128_E2E.json`): HOLD

- Hardware class: NVIDIA GeForce RTX 3080 Laptop GPU (SM 8.6, 8 GiB, FP64 ratio 1/64), marked `UNCONTROLLED_LAPTOP_NOT_CLAIMED`. File size 182,918 bytes; internal canonical SHA-256 `653f249c9cada1c651989539d21a0e6a91efb52622b3b2ec90ff2d058e12713f` matches; VRAM teardown 0 bytes, 201 cells (178 with median, 23 skipped).

- Key measured negative results retained: on low-exact R, INT8 beats FP32 and FP64 at every N through 1024; on Hurwitz through N=256, 16-GEMM school FP32 beats Howell-Lafon-8 and Gauss-12; on Cl(0,6) N=64, school FP32 beats M8 FP32.

Gaps blocking promotion:

1. `exact: true` defaults once `N > 64` (spot oracle only runs for batch 1, `N <= 64`, entry `(0,0)`).

2. Wide RNS rows check Garner reconstruction from the same digits, not an independent wide Python `int` matmul.

3. Four Ozaki FP64 rows fail `exact: false`; `speedups()` does not filter on `exact`, so replaying it promotes Ozaki FP64 ahead of exact 9-channel RNS in `(R, 64, batch 1, wide_64)`.

4. Cold low-exact rows time H2D, cast, GEMM, and D2H together without a per-stage split.

5. Two retained guarded logs record different JSON hashes than the 182,918-byte file on disk.

## 3. Cost selector (`arithmetic_cost_selector.py`, `KERNELS_128_DECISION_REPORT.md`): HOLD

- R4 3-mode parity: exit 0, empty stderr, matching stdout SHA-256 `f41b73ef8ee02187d93814922555281b13c04dc13552e11466381717cc3916eb`; report SHA-256 `b9b3802fabe4e42c06a78d5d7618610b661a7f4f256ffabcf04313d56ebdba6f` reproduces cleanly.

- Verified fixes: quadratic panel encode billing, zero CRT bandwidth when `crt_ops=0`, `packed_algebra_fp32` and `packed_algebra_int8` included, `wide_rns_int16` refused at or below the byte floor, prime-power single-byte pool 362.83 bits, 0/22 negative-control violations.

- Gaps blocking promotion: the taxonomy row still prints `K unsigned 8256, K signed 32767` while stdout prints `baseline_k_int32 8256`; transfer regret remains non-zero on `zorn 512x512x512` (24 bits, reuse 16) at 1,027,680 ppm (brochure card) and 2,605,857 ppm (1:2 FP64 card).

Note: the GPU sweep was audited from the script and published JSON; `--run-gpu` was not replayed here.
