# Master Inference-Ceiling Blueprint — `CrystalSpec` (4-Lineage Synthesis, 2026-12-24)

## Grounding Sources (All 5 Independent Reports Across 4 Distinct Model Lineages, `$0` GPU Spend)
- Lineage 1 (Neon XHigh): `BLUEPRINT_L1_NEON.md` (`sha256=b907ca700854`) + `LPI330_TRANSFER_NEON.md` (`sha256=3aff80fd1c7b`)
- Lineage 2 (Astra 6.3 High): `BLUEPRINT_L2_ASTRA.md` (`sha256=2e6d43e3eaf7`)
- Lineage 3 (Mistral 5 Flash High): `BLUEPRINT_L3_MISTRAL.md` (`sha256=70026b53f1b6`)
- Lineage 4 (Qwen4-Max): `LPI330_TRANSFER_QWEN4MAX.md` (`sha256=fd9b3adaba02`)

## 1. Unanimous Kills (Zero Dollars Wasted)
1. **Residual Bit-Plane Self-Speculation (`W2 -> W4`) — KILLED 3/3 (Neon, Astra, Mistral):** Inter-layer nonlinearities (RMSNorm, SwiGLU, Softmax) forbid delta-only verification; verifier must read full W4 (`0.50 B/p`), forcing break-even acceptance `> 72%` and capping realistic speedup `< 1.4x` (`< 1x` at `B >= 8`).
2. **Attention-to-DeltaNet Hybrid / MoE Upcycling under `$35` — KILLED 3/3:** Non-competitive vs `RADLADS` at `$35` budget.
3. **Online ACO Positive Pheromone Trails / Bees / Physarum in Decode Loop — KILLED 2/2 (Neon, Qwen4-Max):** `math0` blog #03 already proved unverified positive trails hurt on trap graphs (`p=1.5e-5`); `astra-w6u/yield_dp.py` ALREADY globally solves unit-cost tree selection by greedy reach mass (fractional upper bound == optimum at `M = 6/10/16`).

## 2. Surviving 4-Lineage Braided Architecture: `CrystalSpec`
Stacks 4 verified mechanisms multiplicatively on **`Qwen3-4B`** (flagship — fits `8 GB` consumer GPUs where BF16 OOMs) with `$0` local pre-verification on **`Qwen2.5-1.5B`**:

1. **Quantized Target Kernel (`W4A16_g128` vs 4-Level Symmetric `Q2 {-3,-1,+1,+3}` — Head-to-Head in Stage-1):**
   - Builds on verified V5 fused Triton `BK=128` kernel (`3.034x` E2E / `9.78x` EDP at `B=1`, `2.036x` at `B=32`).
   - Tests **4-level symmetric non-zero `Q2 {-3,-1,+1,+3}`** with branchless 2-op IEEE-754 FP16 unpack `((c << 1) | 0x6400) - 1027` (**`1.60x` lower MSE / `+2.04 dB` over 1.58-bit ternary at identical 2.0 physical bits/weight**, `1.33 GB` VRAM for `Qwen3-4B`) head-to-head against **`W4A16_g128`** (`2.2 GB` VRAM, `<= 1.5 pp` from FP16).
2. **`LPI-330` Offline Mixed-Precision & Epistasis Optimizer (`0` Decode Tax — Conditional on `$0` Gate 0A):**
   - **Counterfactual Pairwise Layer-Epistasis `I(l,m) = KL(do(l,m)) - delta_l - delta_m` + Verge Gate-3 Partial-Restart Bees** (exact blame, pinned islands, negative-only memory, NO positive pheromone) + `gptq-certs` Hessian-Jacobian seed to select exact-wall `Q2/W4` + Triton-tile assignments.
3. **Dual Speculative Engine (Head-to-Head + Braidable in Stage-1, Exact `KL = 0.0000` Lossless):**
   - **2A — Astra Shared-`E_0` Rank-4 Late-Conditioned Draft (`11 MB`, Full `151,936` Vocab, `0` Extra `lm_head` Read):** Projects `[h_i, b_{i0..3}]` through tied `lm_head` `E_0` in ONE HBM stream (`E_0 sum_r c_r(y) b_{ir} = sum_r c_r(y) (E_0 b_{ir})`), verifying token `t` AND drafting full-vocab `t+1` conditioned on whichever `y` is emitted (accept OR reject, zero guessed branch!).
   - **2B — Quantized-Manifold-Locked W4 1-Layer Tree Drafter (`83.8 MB`, `16K` Draft Vocab, Neon + Mistral):** Co-trained exclusively on the frozen quantized target's hidden-state manifold (certified by `$0` `2x2` counterfactual `Delta_lock >= +0.25` vs FP16-manifold null) -> `6x–12.5x` E2E vs FP16, `155x` EDP on L40S.
4. **`LPI-330` Online `< 5 us` Exact Stopping Certificate + Counterfactual Safety Backbone:**
   - `astra-w4y/w6u` exact depth-vs-sibling marginal-gain stopping rule `Delta_E_{k+1} <= E[L]_k * (T_draft + Delta_T_ver) / (T_ver + k * T_draft)` (`+9.94%` to `+11.77%` verified over static `K=4/5`, `< 5 us` GPU-resident, `KL = 0.0000`, `0` extra HBM reads).
   - Counterfactual-Harness hard-zeroing gates (decoy/equivariance/prereq-DAG) + `kaizen-delta-7` `$0` preflight gate (`step1_loss <= 3*ln(V)`, `future_diff == 0`, `query_diff > 1e-4`, `wall_ratio <= 2x`) enforced before EVERY paid run.

## 3. Exact `$129.19` Budget & Phased Kill Gates
- **Phase 0 (`$0.00` Local RTX 3080, ~15 min — NO cloud spend):**
  - `Gate 0A`: Epistasis decoy-collapse (`I(l,m)` real `>= 0.05 nats`, decoy `<= 0.5*real`) + Verge-Bees vs `{L0,L26,L27}`/greedy on real `Qwen2.5-1.5B`.
  - `Gate 0B`: Exact `Q2 {-3,-1,+1,+3}` branchless FP16 unpack Triton kernel (`0` R4 error, `>= 20%` PPL beat over `84.55` 0-shot ternary, `>= 1.6x` W4 GEMV BW).
- **Phase 1 — Modal Stage-1 Kill Gates (`<= $2.50` Modal + `<= $2.00` Nebius dev = `<= $4.50` MAX risked before unlocking `$124.70`):**
  - `Gate 1A` (`~$1.90` Modal H200, ~20 min): Head-to-head on `Qwen3-4B` — `W4A16` vs `Q2 + islands` (0-shot + 500-step KD-QAT), `Astra Shared-E0 Rank-4` vs `W4 1L Manifold-Locked Drafter` (`Delta_lock >= +0.25` or Rank-4 LCB `>= 45%`), and `astra-w6u` `< 5 us` stopping cert (`>= +8%` over best static `(K,M)`).
  - **Hard Promotion Bar:** `0` target mismatch (`KL=0.0000`), `>= 2.0x` E2E vs Marlin W4 (`>= 6.0x` vs BF16 at `B=1`), `>= 4x` NVML `tok/J` vs BF16, `<= 2 pp` GSM8K/HumanEval gap.
- **Phase 2 — Flagship Training (ONLY if Phase 1 PASSES: `<= $85.00` Nebius TF + `<= $28.00` Modal H200):**
  - Multi-domain teacher corpus (20% Verge-blame hard modes) + full H200 KD-QAT & quantized-manifold drafter co-training.
- **Phase 3 — Head-to-Head Eval & Public HF Release (`<= $4.50` Modal + `~$7.19` HF Jobs):**
  - Release `ahrazzle/crystalspec-qwen3-4b` (W4 and/or Q2) + `ahrazzle/crystalspec-triton` with real E2E tok/s (`B=1,4,8,32`), real NVML J/tok, and GSM8K/HumanEval/MMLU-Pro/WT2/32K-needle tables vs FP16 `torch.compile`, Marlin/AWQ W4, BitNet, and EAGLE-3.
