# Mission (Option 1): Apple Silicon M1 Max MLX Handoff Issue for Nemotron-Labs-Cascade-3-30B-A3B on Moissanite-Labs/quant

You are creating ONE clean, thorough, zero-duplication handoff issue on `Moissanite-Labs/quant` so the Apple Silicon (M1 Max) team can immediately build native, zero-fallback MLX quantizations of `nvidia/Nemotron-Labs-Cascade-3-30B-A3B` without redoing any of our architecture audit, tensor shape audit, or spine sensitivity work.

## Strict Rules
1. **Mandatory `apros` Skill & Gate (`0F/0W`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` BEFORE drafting.
   - ZERO em dashes (`U+2014`), ZERO en dashes (`U+2013`), ZERO internal IDs (`LPI-*`, `EXP-Q*`, `SOP-*`, `CS-*`, `AUDIT-*`, `W26`, `W27`, `task-*`, model/vendor/CLI names!), ZERO `sili-` prefixes, ZERO host paths (`[REDACTED_SECRET:unix_home_path]/...`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/DRAFT_QUANT_ISSUE_NEMOTRON_MLX.md` and confirm **`0 failure(s), 0 warning(s)`** BEFORE opening the GitHub issue!
2. **No Stranded Work / No Duplicate Issues:**
   - First run `gh issue list --repo Moissanite-Labs/quant --state all --limit 15 --json number,title,state` to check existing MacBook handoff issues (match their exact practical style and ensure no duplicate Nemotron-Cascade-3 MLX issue already exists!).
   - Read our already-completed Nemotron diagnostics (read-only):
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3_2612_27713/configuration_nemotron_h.py`
     - `[REDACTED_SECRET:unix_home_path]/hf-releases/builds/nemotron-cascade-3/gguf_tensor_audit.txt`
     - `[REDACTED_SECRET:unix_home_path]/hf-releases/builds/nemotron-cascade-3/convert_bf16.log` (head/tail/tensor shape summary only)
     - `[REDACTED_SECRET:unix_home_path]/hf-releases/builds/nemotron-cascade-3/quant_8gb.log` (grep/tail summary of the `[1856, 2688, 128]` fallback)
     - `[REDACTED_SECRET:unix_home_path]/hf-releases/builds/nemotron-cascade-3/imatrix.log` (summary of calibration coverage)

## Required Technical Content in the GitHub Issue (Concrete, Ready-to-Run)
1. **Title:** Clean, direct title (no `sili-`, no em dash), e.g.: `MacBook M1 Max MLX Handoff: nvidia/Nemotron-Labs-Cascade-3-30B-A3B (group_size=64 native 2/3/4-bit)`
2. **Exact Architecture & Geometry Discovery (Why MLX Wins Here):**
   - Model: `nvidia/Nemotron-Labs-Cascade-3-30B-A3B` (hybrid Mamba-2 + Attention + MoE, 30B total / ~3B active parameters).
   - Cite the exact verified tensor geometry from our audit: all `46` routed MoE expert tensors have shape `[1856, 2688, 128]`.
   - `1856 = 29 * 64` and `2688 = 42 * 64`: neither dimension is divisible by `256` (`QK_K`), which forces stock `llama.cpp` to fall back on all `46/46` expert tensors to `IQ4_NL` (block size 32, `~18.0 GiB` floor).
   - Apple Silicon **MLX `group_size=64`** divides both `1856` and `2688` cleanly with zero fallback, unlocking native plug-and-play `mlx-lm` 2-bit (`~8.5 GiB`), 3-bit (`~12.2 GiB`), and 4-bit (`~16.0 GiB`) builds!
3. **Exact Spine vs Routed-Expert Mixed-Precision Recipe (Zero Redundant Discovery):**
   - Specify exactly which layers stay high precision (`6-bit` or `8-bit` in MLX predicate): embeddings, `lm_head`, Mamba-2 SSM projections / `in_proj` / `out_proj` / `conv1d` / `A_log` / `D`, self-attention `q/k/v/o_proj`, router gates, and shared experts (small parameter share, huge perplexity leverage).
   - Specify routed MoE experts (`46` layers, `[1856, 2688, 128]`) quantized at `group_size=64` across three clean target tiers:
     - **2-bit MLX (`~8.5-9.5 GiB`):** fits 16 GB Macs cleanly.
     - **3-bit MLX (`~12.2-13.5 GiB`):** sweet spot for 16-24 GB Macs.
     - **4-bit MLX (`~16.0-17.5 GiB`):** flagship quality for 24-32 GB+ M1 Max / M2/M3/M4 Pro/Max Macs.
   - Include a concrete, ready-to-adapt `mlx_lm.convert` / custom `quant_predicate` Python snippet for `group_size=64` mixed precision so the MacBook team can run immediately!
4. **Naming, Compatibility & Acceptance Gates (Before Publishing to HF):**
   - Target HF naming convention: `ahrazzle/Nemotron-Labs-Cascade-3-30B-A3B-<tag>-mlabs` (for example `Nemotron-Labs-Cascade-3-30B-A3B-mlx-3bit-mlabs`, `...-mlx-4bit-mlabs`; ZERO `sili-` prefixes, original model name + tag + `-mlabs`).
   - 100% stock `mlx-lm` compatibility (no custom runtime patches required for end users).
   - Required checks before staging: WikiText-2 PPL vs uniform MLX baseline at the same bit tier (our mixed-spine recipe must beat uniform cleanly), coherent 256-token generation check (reasoning/code/math), peak unified memory + `tok/s` measurement on M1 Max, and `SHA256SUMS`.

## Execution & Receipt
1. Save draft to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/DRAFT_QUANT_ISSUE_NEMOTRON_MLX.md`.
2. Gate with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/DRAFT_QUANT_ISSUE_NEMOTRON_MLX.md` until **`0 failure(s), 0 warning(s)`** (and verify `em=0`, `en=0`, `0` host paths, `0` internal IDs).
3. Open the issue with `gh issue create --repo Moissanite-Labs/quant --title "..." --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/DRAFT_QUANT_ISSUE_NEMOTRON_MLX.md`.
4. Write a concise receipt (`<= 12` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/RECEIPT_OPT1_NEMOTRON_MLX_ISSUE.md` with the exact issue URL, `apros` gate result (`0F/0W`), exact tensor facts cited, and target tier sizes.
