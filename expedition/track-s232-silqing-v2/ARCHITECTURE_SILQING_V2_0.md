# Track S232 (`Silqing-2.0`) Bare-Metal `sm_86` + `AVX-512` Upgrade Architecture

- **Target Model:** `thinkingmachines/Inkling-2-Mini` (`24` physical layers, `L6..17` recurrent loop `K=3` default, `4` full-attention layers `L5/L11/L17/L23` + `20` sliding-window layers `W=1024`, `24` Q heads / `8` KV heads / `head_dim=128`, `use_value_norm_no_gamma=true`, `0` text `k_bias` tensors, `128` routed experts top-`8`, `hidden=2304`, `moe_inter=1152`, `vocab=200058/201024`, `eos_token_id=200006`).
- **Hardware Envelope:** `NVIDIA GeForce RTX 3080 Laptop GPU (8 GiB, sm_86, 48 SMs)` + `Intel Core i9-11900H (8C/16T AVX-512 VNNI + VPOPCNTDQ)`.
- **Zero-Repack Pack Reuse (`0.0 s`):** Strictly mounts immutable verified `.slqi` archive `$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi` (`12,067,738,528 B`, SHA-256 `87457ec564907865a9a1ec49711c2e3a36d0451eaad814fd36768b44a3a0b1bf`). `WEIGHTS=0` inside `$HOME/Projects/expedition/`.

## 1. Full-128D `H_8 x Had.16.3` Quantized KV Ring (`crest=1.0`, `sink=0`)
- Replaces unsafe 1-pass KV collapse (`collapse_kv_1pass=false`, exact-pass `n_full=8, n_slid=40` at `K=3`) with exact orthogonal 128D `R = (1/sqrt(128)) (H_8 kron I_16) diag(s) (I_8 kron Had.16.3) diag(d)` bit-packed KV storage:
  - **`3bK/2bV` (`41/16 = 2.5625 bpw`, `656 B/tok/pass-layer`, `6.2439x` vs BF16, `12.4878x` vs FP32):** Each K head packs `128 x 3b = 48 B` + `1 B` FP8 `E4M3FN` scale (`49 B/head`, `392 B/tok`); each V head packs `128 x 2b = 32 B` + `1 B` FP8 `E5M2` scale (`33 B/head`, `264 B/tok`), leveraging `use_value_norm_no_gamma=true`.
  - **`3bK/3bV` (`49/16 = 3.0625 bpw`, `784 B/tok/pass-layer`, `5.2245x` vs BF16, `10.4490x` vs FP32):** Each K and V head packs `48 B` (`3-bit`) + `1 B` FP8 `E4M3FN` scale (`49 B/head`, `392 B/tok`).
- **Exact Rotated-Domain `sm_86` Attention:** Because `Inkling-2-Mini` uses NoPE + relative position bias with `0` text `k_bias`, orthogonality (`R^T R = I_128`) allows rotating `q_rot = R_K q` once prior to the token loop and applying `R_V^T` once in the merge kernel (`inkling2_attn_merge_gate_h8had163_sm86`), reading only `49 B` K + `33 B`/`49 B` V per token-head inside the inner loop (`0 B` spill, `<= 48` regs).
- **Heterogeneous Full/Sliding VRAM Arena (`<= 6.20 GiB`):** At `T=32,768` (`K=3`, `8` full x `32,768` + `40` sliding x `1,024` = `303,104` token-slots), `3bK/2bV` uses `198,836,224 B` (`189.625 MiB`, freeing `994.375 MiB` vs `1,241,513,984 B` / `1184.000 MiB` BF16 KV -> `+~315` hot MoE expert slots) and `3bK/3bV` uses `237,633,536 B` (`226.625 MiB`, freeing `957.375 MiB`). `T=131,072` (`128K`) fits in `681.625 MiB` (`3bK/2bV`, `714,735,616 B`) inside `6.20 GiB`.
- **Disjoint Calibration Only:** Symmetric 8-level (`3b`) and 4-level (`2b`) Lloyd-Max centroids are calibrated strictly on `wikitext-2-raw-v1/validation` (`WT2_val`, zero eval peeking).

## 2. `B=2 (pos=0..259)` FP32-Precision Split-KV & `W_o` Parity Cure
- Eliminates Silqing V2.1's `1.055e-3 > 1.0e-3` drift on `B=2 (pos=0..259, b_split_cnt=4)` by:
  1. Upgrading loop-core `BF16` `W_o` projection (`L6..17`, `168` unquantized BF16 tensors) from 2-term (`~15`-bit `a_hi + a_lo`) to **3-term BF16 split (`a_hi + a_mid + a_lo`, full 24-bit FP32 mantissa)** inside `quant_f32_to_bf16_triple_sm86` + `gemm_b16_bf16_triple_splitk_mma_sm86` (`0` extra weight loads, `<= 48` regs, `0` spill).
  2. Performing split-KV online-softmax merge across `split_cnt` partitions in **FP64 (`double`)** inside `inkling2_attn_merge_gate_sm86` and `inkling2_attn_merge_gate_h8had163_sm86` (only `split_cnt <= 4` iterations per head -> negligible latency, zero merge drift).

## 3. `S216` / `S202` C11 `AVX-512` / `AVX2` Cold-Expert Kernel Hardening
- Integrates into `silqing_avx512.c`:
  - `silqing_s216_transpose_16x16_i32`: `4 x (8x8)` `AVX2` `_mm256_unpacklo/hi_epi32/64` + `_mm256_permute2x128_si256` transpose with scalar parity fallback and runtime ISA probe (`-1` sentinel if unsupported).
  - `silqing_s216_guard_u8_maddubs_domain`: fail-closed `u <= 128` domain guard (`rc = -2` on any `u >= 129`) protecting `AVX2` and `AVX-512BW` non-VNNI `VPMADDUBSW` split-scale `u8 * s8` dot paths (preserving full `[0..255]` `VPDPBUSD` 32-bit exact path on `AVX-512 VNNI`).
  - `silqing_s216_run_freivalds_audit`: exact `GF(2^61 - 1)` Mersenne Freivalds algebraic parity checker (`64/64` injected single-entry faults detected, `0` false negatives).
  - `silqing_kv_h8_had163_selftest`: exact C11 CPU reference verifying `H_8 x Had.16.3` orthogonality, flat `+-1` entries (`crest=1.0`), FP8 `E4M3FN`/`E5M2` bit-exact conversions, and `3b`/`2b` pack/unpack bijection.

## 4. Explicitly Rejected / Excluded Ideas
- **Rejected:** `0-bpw k_bias` separation (`0` text `k_bias` tensors in `Inkling-2-Mini`), `V120` 600-cell KV (`5.77 bpw` Pareto-dominated, unsound `18 deg`), `Paley P_128` (`O(d^2)` dense, power-of-2 `d=128`), `Delta=6` softmax pruning (`KG-4 FALSIFIED`), label-free `ZO-BOLT` / QA self-distillation (`FALSIFIED`), `ANNA` / `EpiJEPA` training loss (`FALSIFIED`), and `P223c` 1-pass KV collapse default (`seq4 diff = 4.44`).
- **Energy Policy (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** Live `100 Hz` NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `gpu_temp_max_c`, `throttle_mask`, `unknown_bits`) is logged strictly in machine-readable receipts and HF model card telemetry subsections with the mandatory uncontrollable-laptop disclaimer, and omitted from public GitHub `README.md`/PR headline claims.
