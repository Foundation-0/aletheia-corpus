# WD-CSD: Certified KV-Cache Pruning via Kubo-Ando Metric Congruence and Adaptive `sm_86` Triton Decode

WD-CSD (Whitened-Dual Cauchy-Schwarz Decode) accelerates long-context attention decoding without missing rare high-score tokens. It transforms query and key spaces offline with an inverse matrix pair so every dot product stays unchanged while cluster bounds shrink. A fused Triton kernel then skips provably negligible key-value clusters with a strict upper bound on dropped attention probability.

This PR adds `studies/wd-csd-triton-decode/` containing the three verified decode engines (`v1`, `v2`, `v3`), the regularized Kubo-Ando calibrator, standalone CPU offline `sm_86` PTX/cubin and interpreter tests, and live RTX 3080 (`sm_86`) benchmark traces across `8K` to `128K` context plus real `Dory-2.0-4B-BF16` Layer-5 projections.

## 1. Live RTX 3080 (`sm_86`) Three-Stage Progression (`v1 -> v2 -> v3`)

All live timings ran on a single RTX 3080 Laptop GPU (`8 GiB`, `sm_86`, PyTorch `2.15.0+cu132`, Triton `3.9.0`, `100 Hz` NVML energy counter, `EXIT_VRAM_MIB = 1.06`, `teardown_allocated_bytes = 0`).

Every run passed independent FP64 interval, active-list, and softmax mass audits with `0` bound violations and `pruning_only_linf_fp64 = 0.0` (`INT8`) or `<= 1.39e-17` (`BF16`) on synthetic passkeys (`<= 9.77e-9` on `Dory-2.0-4B` L5).

Two measured hardware bottlenecks drove the progression from `0.855x` (`v1`) to `2.782x` (`v3`) at `128K`:

1. **Screen DRAM amplification (`v1 -> v2`):** In `v1`, `G=4` query heads per KV group launched separate unpipelined CTAs (`num_stages=1`), reading FP32 centers and boxes four times (`134.2 MB`, `~1474 us` = `83%` of total). Grouping `G` query heads per KV CTA with BF16 centers and ball-only bounds cut `128K` screen DRAM `15.8x` (`8.5 MB`) and screen time `12.8x` (`114 us`).

2. **Straggler-head tail amplification (`v2 -> v3`):** Telemetry exposed `19.7x` to `40.9x` active-cluster skew (`64K`: `2/43/1759`, `128K`: `2/154/3036`, `Dory L5`: `1/51/252`), leaving `40/48` SMs idle under static `split_k=8` (`gather = 1046 us`). `v3` uses zero-host-sync adaptive split-K (`min(64, max(1, ceil(active_count(h)/16)))`) in contiguous chunks so stragglers saturate all `48` SMs.

| Workload (`B=1, D=128, Bc=32, margin=20`) | Dense Flash GQA (`us` / `mJ`) | `v1` INT8 (`us` / speedup) | `v2` INT8 (`us` / speedup) | `v3` BF16 (`us` / speedup / `mJ`) | `v3` INT8 (`us` / speedup / `mJ`) | `v3` Energy Delta (INT8) | Pruned (Act min/med/max) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `8K` passkey (`32/8`) | `123.6` / `10.25` | `155.9` (`0.865x`) | `118.3` (`1.143x`) | `94.6` (`1.306x`, `7.37`) | `90.9` (`1.359x`, `6.95`) | `-32.2%` (`1.47x` tok/J) | `81.8%` (`2/20/253`) |
| `32K` passkey (`32/8`) | `395.2` / `32.68` | `395.2` (`1.000x`) | `270.5` (`1.462x`) | `218.6` (`1.808x`, `17.47`) | `160.7` (`2.459x`, `13.40`) | `-59.0%` (`2.44x` tok/J) | `87.5%` (`1/25/719`) |
| `64K` passkey (`32/8`) | `758.8` / `62.47` | `835.8` (`0.912x`) | `597.1` (`1.278x`) | `443.6` (`1.711x`, `38.23`) | `284.9` (`2.664x`, `23.82`) | `-61.9%` (`2.62x` tok/J) | `87.5%` (`2/43/1759`) |
| `128K` passkey (`32/8`) | `1509.0` / `137.71` | `1625.7` (`0.933x`) | `1157.3` (`1.312x`) | `809.5` (`1.864x`, `67.63`) | `542.4` (`2.782x`, `45.61`) | `-66.9%` (`3.02x` tok/J) | `88.1%` (`2/154/3036`) |
| `Dory-2.0-4B` L5 (`8K`, `24/8`) | `123.8` / `10.60` | `149.1` (`0.824x`) | `110.7` (`1.123x`) | `112.3` (`1.102x`, `9.27`) | `92.8` (`1.334x`, `7.23`) | `-31.8%` (`1.47x` tok/J) | `64.8%` (`1/51/252`) |

In `v3` at `128K` INT8, per-stage medians are `screen = 106.5 us`, `compact = 20.5 us`, `gather = 425.0 us` (`78%`), and `reduce = 11.3 us` (`gather = 706.6 us`, `87%` in BF16). `v3` reaches `1.864x` BF16 and `2.782x` INT8 (`3.02x` tok/J), below our `2.5x` BF16 / `4.0x` INT8 stretch gate due to single-CTA gather occupancy and residual `64`-split skew.

Related studies cover the `sm_86` async-copy queue law (`https://github.com/Moissanite-Labs/kernels/pull/48`), `(23, 31)` bank skew and staggered epilogue waits (`https://github.com/Moissanite-Labs/kernels/pull/50`), and spherical frame-potential LP bounds (`https://github.com/Foundation-0/math0/pull/353`).

On `Dory-2.0-4B` L5 (`8K`), the offline Kubo-Ando fold keeps pre-fold FP64 dot error `<= 8.88e-15` (`inv_res = 1.05e-15`, `cond_L = 4.795`).

## 2. Formal Foundation, Metric Theory, and Bilinear Quantization

The underlying operator theorems are machine-checked in pure-Init Lean 4.36.0 (`WdCsdMasterTheorem.lean`, `46` theorems, `0` sorry, standard axioms only, `leanchecker --fresh` pass) in https://github.com/[REDACTED_SECRET:private_org_ref]/pull/20.

That formalization covers arbitrary-dimension congruence, zero-sqrt minimax, non-commuting SPD Kubo-Ando optimality (`M* = A^{-1} # B` minimizing `tr(M A) tr(M^{-1} B)`), RoPE `SO(2)` centralizers, `b_k` decoupling, Post-QK-Norm gain folding, and the approximate-inverse residual bound.

Bilinear `Q x K` quantization shares this operator. Under uncorrelated or stochastic rounding, `J_quant(L) = sum_i (L^T A L)_{ii} (L^{-1} B L^{-T})_{ii} >= ||A^{1/2} B^{1/2}||_1^2 / D`, tight iff `M = c (A^{-1} # B)` and `U = V_G H_D` equalizes diagonals (`26.8x` `Dory-2.0-4B` L5 `Stoch_W4` variance cut).

Any diagonal SmoothQuant scaling cancels identically in per-row and `g128` 4-bit quantization (`J_quant(diag(s)) = J_quant(I)`). Across all `696` true GQA pairs in `Dory-2.0-4B-BF16`, pure weight-only conditioning is modest (`cond(L)` in `1.57` to `4.06`, `J_CS` gain `<= 1.17x`).

An earlier `5.8x` `W4_g128` KL drop came from a misaligned cross-head `Q1/K1` slice (`cos = 0.1705`). On matched heads, gains come from prompt and cluster anisotropy.

Four proven obstructions prevent `M*` from being a universal joint minimizer: (1) `Sigma_{K|C}` vs `Sigma_K` mismatch (`2x2` rational example raising `J_quant` `3.25x`), (2) `O(D)` Schur-Horn gauge gap, (3) rank-3 coherent deterministic RTN bias (`1.34x` worse than bare `WD-CSD`), and (4) `W4_ten` max-scaling plus pre-QK-Norm non-commutation (`MAE 3.1965` vs `<= 1.67e-16` post-norm).

## 3. Zero-FLOP Offline Folding and Inverse-Residual Guard

For NoPE layers without `QK-Norm`, `L_q` and `L_k_inv` fold once offline into projection weights (`<= 2.06e-15` FP64 across all six full-GQA `Dory-2.0-4B` layers, lifting mean pruning `18.34% -> 27.73%`, with `L42` up `32.5x`).

For RoPE + `QK-Norm` layers, equal-pair diagonal gains fold after `1/RMS(u)` and before `R(t)` (`<= 1.67e-16`), and decoupling key bias `b_k` lifts `Qwen2.5-0.5B` L0 pruning `93.7x` (`0.16% -> 14.99%` natural scale, `4.01x` across all `24` layers, `0` violations).

`wd_csd_calibrator.py` tracks per-head FP64 spectral residual `inv_res = ||L_q L_k_inv - I||_2`, per-cluster `max_k ||k||_2`, and FP64-to-FP32 cast error, injecting `inv_res * ||q||_2 * max(r_raw, max_k ||k||_2)` into both `UB` and `LB` (eliminating accepted-matrix violations even at `inv_res = 9e-12`).

## 4. Verification and Reproducibility

| Suite | Scope | Verified Result |
|---|---|---|
| `test_wd_csd_decode_cpu.py` + `offline_sm86.py` (`v1`) | `1,903,086` scores (`m=15, 20`) + `89/89` `sm_86` cubins | `0` violations, `0` spills, `R4.stdout` `a5694e75f5eb` |
| `test_wd_csd_decode_v2_cpu.py` (`v2`) | `36/36` `sm_86` cubins + `G=1/3/4` strided `INT8` interpret | `0` spills (`screen 93r`, `gather 128r`), `0` violations, 2-run `4b1afa092293` |
| `test_wd_csd_decode_v3_cpu.py` (`v3`) | `40/40` `sm_86` cubins + `64x` straggler `act=[1,64]` interpret | `0` spills (`screen 80r`, `gather 128r`, `reduce 39r`), `0` violations, 2-run `39037c6905d8` |
| `bench_wd_csd_decode_gpu.py --run-live-gpu --dory-l5` | Live RTX 3080 (`v1`, `v2`, `v3`) + `100 Hz` NVML | `0` violations, `2.782x` latency / `3.02x` tok/J at `128K`, `EXIT_VRAM_MIB = 1.06` |

All Python modules contain zero bare `assert` statements and use FP32 dot accumulation with contraction disabled (`enable_fp_fusion=False`) and zero reduced-precision PTX arithmetic.

> Automated posting by agentic team with human oversight.
