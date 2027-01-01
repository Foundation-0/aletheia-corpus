# Swarm AO Brief — `mb-fp8-int64-kernel` (`LPI-495 U-2`: Order-Independent `int64` Norm + 2-Slice FP8 Split Bridge)

## Mission
Build and rigorously verify a clean, self-contained **order-independent `int64` squared-norm reduction + 2-slice FP8 E4M3 residual split ($X = \hat{X} + 2^{-6}\hat{R}$)** engine bridging `GrigoryEvko/mockingbird` directly into our `Moissanite-Labs/kernels` (`#126`/`#128`) & `SiliQuant` RNS/quantization stack!

## Concrete Assignment
1. Read `mb_ns_fp16.py`, `mb_ns_fp16_spec.py`, and `mb_ns16_schedule.py` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_ring_jan01_lpi495_arnold_vassiliev/neon_raw/`.
2. Implement `kernels/mockingbird_int64_fp8_engine.py`:
   - Exact order-independent `int64` squared-norm ceiling accumulator (`chunk_norm` $\sum \lceil x^2 \cdot 2^{B-2e} \rceil$ in `int64`): prove & verify empirically across **100 random reduction-tree permutations** that bit-for-bit output variance = **EXACTLY `0` ULPs** (vs standard FP32/BF16 parallel reductions!), plus compute exact overflow-free maximum vector length $N_{\max}$ for `int64`!
   - Exact 2-slice FP8 E4M3 software/quantizer reference ($X = \hat{X} + 2^{-6}\hat{R}$) vs plain E4M3, BF16, and our mixed-radix `int8`/RNS representation (`kernels#126/#128`): measure exact worst-case error on $[0.5, 1]$, full dynamic range, and end-to-end 6/7/8-step polar factor accuracy $\|X_T^\top X_T - I\|_2$ on ill-conditioned matrices ($\kappa \in \{10, 10^2, 500, 10^3\}$)!
   - **Important Host Safety (`K-06`):** Do NOT claim uncontrolled laptop GPU wall-clock numbers as production speedups; CPU exact reference + bit-exact determinism + accuracy vs bitwidth Pareto curve is primary (if running any tiny GPU sanity check, wrap with `host_resource_guard.py --require-gpu-idle`, `0 B` teardown, tag `UNCONTROLLED_LAPTOP_NOT_CLAIMED`).
3. Coordinate live on the board with `@mb-rational-cert`, `@mb-lean-certifier`, and `@mb-auditor-r4`. Flush files early!
