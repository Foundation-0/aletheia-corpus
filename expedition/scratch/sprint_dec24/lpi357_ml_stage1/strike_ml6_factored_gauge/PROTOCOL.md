# Preregistered Protocol — Strike ML-6: Loop-Compatible Layer-Local Output-Side Factored Gauge (Dory 2.0 4B + Inkling-2-Mini + Gemma-4-E2B)

- **Date (UTC):** 2026-12-26
- **Scope:** CPU-only (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`), `$0` cloud spend, strict `H4` (`0` Claude), `PRIV=0`.
- **Motivation (SOP-25 / SOP-27 Inversion of ML-5b):**
  `ML-5b` proved that global `$0`-cost dense residual rotations (`x R^T`) are algebraically obstructed across all three frontier families (`Dory 2.0 4B` 38 conditioned layers w/ 3,072 distinct diagonal output-gate entries -> `0.3742` error; `Inkling-2-Mini` 2,304 distinct depthwise filters + loop gates; `Gemma-4-E2B` 3 post-RMSNorm gains -> `0.0244%` centralizer DOFs), AND that dense `KH + QC-5` gains are layer-local to fitted output projections (`L0.out -31.44%`, unfitted `L2.out -0.12%`, `L4.out +0.02%`).
  `ML-6` never crosses residual diagonal gates `D_l`: it fits a **layer-local factored fast-inverse orthogonal gauge** `R_l = B_l F_KH` (and 2-stage Monarch `R_l^(2) = B_{l,2} P B_{l,1} F_KH`) strictly on output projections `W_l` (`W_down`, `W_gdp_out`, `W_o`), inverting `F_KH^T B_l^T` on the output vector `y_l` **before** residual add / diagonal gate `D_l`, plus `$0`-cost GQA `V->O` where linear!

## Operator Definitions
1. **Shared Fast Roughing `F_KH`:**
   - Dory (`d=3072`): `H_1024 \otimes O_3` (random Haar `O_3` per seed)
   - Inkling (`d=2304`): `H_256 \otimes O_9`
   - Gemma-4 (`d=1536`): `H_512 \otimes O_3`
2. **Per-Layer 1-Stage Block-Diagonal `QC-5` (`B_l`, `b=64`):**
   - `B_l = block_diag(U_{l,1}, ..., U_{l,d/64}) \in O(64)^{d/64}`, fitted by quartic Cayley `QC-5` independently on each output matrix `F_KH W_l` (48 independent `64x64` blocks for Dory -> trivially fast & exact!).
3. **Per-Layer 2-Stage Monarch `QC-5` (`B_{l,2} P B_{l,1} F_KH`, `b=64`):**
   - Stage 1: fit `B_{l,1}` (`d/64` blocks of `64x64`) on `F_KH W_l`.
   - Fixed stride permutation `P` mixing all `d/64` blocks across rows (exact involutive/strided block-transpose permutation).
   - Stage 2: fit `B_{l,2}` (`d/64` blocks of `64x64`) on `P B_{l,1} F_KH W_l`.
4. **Controls & Matched Nulls (5 seeds: `101, 202, 303, 404, 505`):**
   - `Identity` (unrotated RTN-64 BF16/W4/W3)
   - `KH` (`F_KH` alone with `F_KH^T` inverse before residual add)
   - `Dense KH+QC-5` (upper-bound reference fitted per layer on output projections — NOT deployment-cheap, used as the 100% recovery benchmark!)
   - `Random-B_l Null`: random Haar `B_l \in O(64)^{d/64}` (same FLOP/RAM budget as `ML-6`, unfitted — proves gains come from `QC-5` optimization, NOT merely extra random mixing!)
   - `Column-Scrambled Null`: verify row-axis selectivity cleanly.

## Falsifiable Kill Gates (Pre-Committed, Fail-Closed)
- **`KG-ML6A` (Zero-Gate-Error Exactness + Per-Layer Recovery across ALL 3 Models):**
  1. Unquantized exactness: `F_KH^T B_l^T (R_l W_l) a_l` (and Monarch 2-stage) MUST pass **`<= 1e-12` FP64** and **`<= 3e-3` BF16** across:
     - **Dory 2.0 4B**: `L0–L5` sequential prefix **AND conditioned layer `L14`** (explicitly passing through the actual nonconstant diagonal output/loop gate `D` with **ZERO gate error**!),
     - **Inkling-2-Mini**: `L0` attention + depthwise conv + router/expert (explicitly passing through the 2,304 distinct depthwise filters with **ZERO filter obstruction**!),
     - **Gemma-4-E2B**: `L0` attention + MLP (explicitly passing through all 3 learned post-RMSNorm diagonal gains with **ZERO centralizer obstruction**!).
  2. Per-layer W4 MSE recovery (`1-stage b=64` OR `2-stage Monarch b=64`):
     - MUST recover **`>= 75%`** of per-layer dense `KH+QC-5` W4 MSE reduction (over `Identity`) on Dory fitted AND formerly-unfitted outputs (`L0.out`, `L1.down`, `L2.out`, `L3.down`, `L4.out`, `L5.o_proj`, `L14` output), lifting formerly-unfitted `L2.out` & `L4.out` from `-0.12% / +0.02%` to **`>= 20%`** W4 MSE cut vs `Identity` in **`5/5` seeds** (and strictly beating `Random-B_l Null` in `5/5` seeds!).
- **`KG-ML6B` (Sequential Forward Drift + Measured Overhead):**
  1. On Dory `L0–L5` sequential propagation (no resets, 5 seeds, real token windows + `t_4` probes) + conditioned `L14` forward:
     - Winner (`1-stage` or `2-stage Monarch`, + `$0` GQA `V`) MUST beat `KH` by **`>= 10%` pooled W4 MSE AND `>= 5%` on BOTH token L2 AND `t_4` L2** in **`>= 4/5` seeds** (AND beat `Identity` by `>= 20%` W4 MSE, `>= 10%` token L2, `>= 10%` `t_4` L2 in `>= 4/5` seeds!).
  2. Overhead ceiling (exact analytic FLOPs + storage AND measured C++/CPU microbenchmark overhead on `d=3072` output step):
     - Exact full-52-layer Dory FLOP overhead **`<= 1.5%`** (analytical + measured microbenchmark), extra BF16 parameter RAM **`<= 1.5%`** of W4 checkpoint size (`<= 1.0%` for 1-stage, `<= 1.5%` for 2-stage Monarch).
  - Fail either `KG-ML6A` or `KG-ML6B` -> **HOLD / FALSIFIED** (no hype, honest autopsy!).

## Engineering & R4 Discipline
- Use `sys.executable` and `Path.home()` (ZERO `/home/<user>` hardcoded paths anywhere!).
- Zero bare `assert`s (`raise RuntimeError(...)` / `ValueError(...)`).
- Separate heavy 5-seed fitting cleanly OR keep total single-run CPU wall time **`<= 90s`** and peak RSS **`<= 5 GiB`** via clean C++17/OpenMP kernel (`kernels_ml6.cpp`) so all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) complete fast with 100% byte-identical JSON & stdout and `stderr_bytes == 0`!
