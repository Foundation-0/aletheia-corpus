# Codex Frontier Strike (`gpt-6.3-astra --service-tier fast`, CPU-Only): Build & Verify `Stage-3 v3.2` (`FC-Static-Deep v3.2`)

You are building **`Stage-3 v3.2`** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage3_v3_2/` to convert the near-miss live RTX 3080 run of `stage3_v3_1` into a decisive, airtight all-gates-PASS post-Transformer breakthrough!

## Strict Constraints (FAIL-CLOSED)
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`)!** **ZERO GPU usage** (RTX 3080 is reserved for `Dory 2.0 4B`!). **ZERO `lake build`**, **ZERO weight downloads**, **ZERO `H4` (Claude)**, **ZERO edits to `stage3_v3_1/`** (copy and upgrade into `stage3_v3_2/`).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `CUDA_VISIBLE_DEVICES=""`) for PyTorch/numpy checks (no `PYTHONPATH` with `-I`).
- **Zero bare `assert` statements** (use explicit `if not ...: raise RuntimeError(...)` so `-I -O -B` parity holds!).

## Required T0 Reading (Read These Primary Files First)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage3_v3_1/STAGE3_V3_1_AUTOPSY.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage3_v3_1/SOP27_WHY_PEEL_STAGE3_V3_1.md`
3. Source files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage3_v3_1/` (`train_and_falsify_stage3_v3_1.py`, kernels, `kg_validator.py`, runner scripts).

## Exact Engineering Objectives (Fixing All 4 Proven Root Causes of `v3.1`)
`v3.1` ALREADY crushed `llama` by **`2.95x` 4K graph decode (`1741` vs `591 B/s`)**, **`96.5%` certified `WD-CSD` pruning (`0` viol, `0.0` err)**, **`+1.41` nats `4x` OOD**, **`+0.16..+0.51` nats equal-work**, and **`+0.13..+0.18` nats over `qwen4_mini`**. It missed ONLY due to 4 proven defects — fix EVERY ONE cleanly and fairly across ALL arms where applicable (zero unfair arm-favoring!):
1. **Variance-Normalized Sqrt-Token CE Loss (applied symmetrically to ALL arms!):** Replace `per_example_balanced_ce_loss` ($w_i = 1/B$, `21.63x` variance bomb from 1-token `state_*` tasks) with exact $w_i \propto \sqrt{n_i}$ (`V_mult = 1.33x`), plus verify exact loss variance & gradient-energy share across tasks on CPU!
2. **Wall-Clock-Only Entropy Regularizer (`warmup_frac >= 0.70`, `max <= 0.005`, Exempt 1 NoPE Induction Head):** Replace the broken `prog = max(t/140, seen/6071)` trigger (which fired full blast at Step 380 = `5.6%` of run and froze `H3` at `98.44%` sink!). Tie `ent_reg` strictly to wall-clock `t / slot_seconds`, start warmup at `>= 0.70`, cap `max_ent <= 0.005`, and exempt `1` dedicated NoPE induction head so `copy_uniform` and `recall_exact` can grok cleanly while remaining heads still sparsify for `WD-CSD`!
3. **Training-Path Speed & Zero-Overhead Logging:**
   - Replace unfused FP32 `L=3` attention training path in `fc_static_deep` with fused Flash/SDPA (`F.scaled_dot_product_attention` with causal + ALiBi bias or Triton fused Flash-ALiBi training kernel, preserving exact causal masking, `0.0` FP64/BF16 leak, and backward pass parity!).
   - Eliminate per-step CPU optimizer-snapshot cloning overhead so equal-wall-clock steps rise substantially!
   - Keep `fused_bf16_alibi_decode`, `triton_fused_hd` (`C=32` FP32), and hybrid `WD-CSD` (`96%+` pruning, `0` viol) intact and bit-verified!
4. **Capacity Parity + Induction Grokking + Deterministic Baseline:**
   - Maintain strict **`<= 0.5%` parameter parity** across `fc_static_deep_v3_2`, `llama`, and `qwen4_mini` (widen `HD` state e.g. `hd_head_dim: 16->32` or parameter-balanced 2-layer GQA / hybrid capacity so `LM256` slope matches or beats `llama` without losing `>= 2.0x` 4K graph decode!).
   - Tune `lr` schedule (e.g. `2.5e-3` cosine with warmup) & symmetric task mix/curriculum (`>= 12K` effective induction examples within the GPU time slot, applied identically to ALL arms!) so `copy_uniform@256 >= 0.90` and `@1024 >= 0.50`!
   - Fix `StaticLlamaDecoder` baseline CUDA-graph nondeterminism (`126/128 = 0.9844` BF16 tie-flip on S370) using deterministic FP32-accum SDPA (`math` / deterministic kernel or verified argmax stability check) so baseline `llama` also passes `argmax_match >= 0.99` cleanly!
5. **Preserve Ironclad Scientific Integrity (`G1..G6` & `KG-V3.2-1..4`):**
   - Exact `0.0` FP64 & BF16 causal leak across ALL arms (dedicated unit test).
   - Independent `kg_validator_v3_2.py` (0 shared code with trainer!) enforcing strict fail-closed gates (`KG-V3.2-1..4`), plus planted-fault negative tests (proving validator catches injected leak, injected param imbalance, injected tie-flip, injected pruning violation!).
   - Preserve host guard (`host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle`), `50 Hz nvml_v2`, `0 B` teardown, `POST_EXIT_VRAM_MIB < 50`.

## Required CPU Verification & Seals
1. Run full CPU dry-run + unit test suite (`G1..G6`, exact parameter parity check, causal leak `0.0`, Sqrt-Token CE variance & gradient-share proof, wall-clock `ent_reg` schedule test proving Step-380 `ent_reg == 0.0`, planted-fault `kg_validator` tests, mini CPU training smoke test showing `copy_uniform` + `LM` gradient flow and loss drop!).
2. Run **`3x R4` parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) on the deterministic CPU test + validator scripts and record SHA-256 digests!
3. Generate `SHA256SUMS` (`sha256sum -c SHA256SUMS` all OK) and run `$HOME/.local/bin/aletheia audit-check` on `stage3_v3_2/FINDINGS_STAGE3_V3_2.md`!
4. Write `stage3_v3_2/FINDINGS_STAGE3_V3_2.md` (`<= 30` lines): exact architecture diff vs `v3.1`, parameter counts & parity %, CPU test results, `3x R4` hashes, `SHA256SUMS` digest, and exact one-line command to run the live RTX 3080 benchmark (after blinded audit).
5. End with a concise `<= 10` line summary.
