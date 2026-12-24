# LPI-258 Priority-1 Model Handoff to `Moissanite-Labs/quant` (Apple Silicon M1 Max MLX + NVIDIA RTX 3080 GGUF Blueprint, `vibe/mistral-5-0-nano`)

## Mandatory External Writing Gate (`SOP-24` `apros` + `SOP-11b`)
1. **FIRST**, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`!
2. **ZERO em dashes (`—`)**, **ZERO `sili-`** prefixes, **ZERO internal IDs** (`LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `KG-*`, `CS-*`, `AUDIT-*`, `#45xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]/...`), **ZERO private repo references**!
3. **WEIGHTS=0**: NEVER download model weight files!

## Source Material to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3_2612_27713/EXCAVATION_LPI258_2612_27713_NEMOTRON_CASCADE3.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3_2612_27713/RECEIPT_LPI258.md`
3. Check the existing local checkout or clone of `Moissanite-Labs/quant` (check `ls ~/Projects/` first; if not present, clone into `/tmp/mlabs_quant_handoff` cleanly) AND inspect existing MacBook handoff issues/docs in `Moissanite-Labs/quant` (e.g., `gh issue list -R Moissanite-Labs/quant --limit 10` and `ls` of its repo layout) so we match its exact style and folder conventions!

## Exact Mission
The PI promoted **`nvidia/Nemotron-Labs-Cascade-3-30B-A3B`** to **#1 top priority** (ahead of Glimmer 1.5, Inkling 2 Mini, Qwen 4, and Gemma 4 E4B) and wants the MacBook team in `Moissanite-Labs/quant` to have **every verified detail ready to execute immediately** without redoing any architecture, tensor-budget, or HF market-gap analysis!
1. Draft a clean, thorough, Raz-voice (`apros`-compliant!) technical blueprint + ready-to-run build specification document (e.g., `docs/nemotron-cascade-3-30b-a3b-quant-spec.md` OR matching the exact existing MacBook handoff file path convention in `Moissanite-Labs/quant`!) containing:
   - Exact model metadata (`nvidia/Nemotron-Labs-Cascade-3-30B-A3B`, `OpenMDW-1.1`, `52` blocks = `23` Mamba-2 + `23` MoE + `6` GQA attention, `0` dense MLPs, `128` routed experts top-6 + `1` shared `relu2`, `1M` context, `31,577,940,288` exact params with `29,374,808,064` = `93.02%` routed experts vs `6.98%` sensitive spine, `3.23B` active).
   - Live Hugging Face market gap audit (`2026-12-21`): zero architecture-aware hybrid-precision GGUF or MLX mixed-bit quants currently exist (why uniform quants and inverted sensitivity mixes leave massive quality/VRAM value on the table, and why standard `llama.cpp b7418+` / `MLX` compatibility is mandatory).
   - **Apple Silicon M1 Max (32 GiB / 64 GiB) MLX Mixed-Bit Ready-to-Run Build Spec:**
     - Primary target: `Nemotron-Labs-Cascade-3-30B-A3B-MLX-mixed-4bit-mlabs` (`emb` 6-bit, `mamba`/`attn`/`router`/`shared` 8-bit, routed `experts` 4-bit `g64` = **`17.40 GiB`**, `14.59 GiB` headroom on 32 GiB M1 Max, `2.47 GiB` active decode = `~150 t/s` ceiling at 400 GB/s).
     - Compact target: `Nemotron-Labs-Cascade-3-30B-A3B-MLX-mixed-3bit-mlabs` (`experts` 3-bit = **`13.99 GiB`**).
     - Exact tensor-name patterns (from live `model.safetensors.index.json`!), `mlx-lm` custom quant predicate snippet, evaluation suite (perplexity + Mamba long-context recall + coding/reasoning checks vs uniform 4-bit baseline), and `-mlabs` HF release checklist.
   - **NVIDIA RTX 3080 (8 GiB & 10 GiB VRAM) Standard `llama.cpp b7418+` Hybrid-Precision GGUF Spec:**
     - `R3080-C` (`8 GiB` full GPU resident: spine `Q8_0` + experts `IQ1_M` = **`7.52 GiB`**),
     - `R3080-B` (`10 GiB` full GPU resident: spine `Q6_K` + experts `IQ2_XXS` = **`8.74 GiB`**),
     - `R3080-D` (`8 GiB` GPU + CPU offload: `BF16` spine `4.10 GiB` GPU + `IQ3_XS`/`IQ2_XXS` experts CPU via `-ot` regex),
     - Exact `llama-quantize --imatrix --tensor-type` patterns matching the exact tensor groups!
   - Updated model priority order (`1. Nemotron-Labs-Cascade-3-30B-A3B > 2. Glimmer 1.5 > 3. Inkling 2 Mini > 4. Qwen 4 > 5. Gemma 4 E4B` + MacBook-only `Mistral 5 Nano` side-track).
2. **Verify Strictly with `apros` Gate BEFORE Publishing:**
   - Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py" --dupes <doc>` (or check exact path of `verify_apros_gate.py` via `find` / `ls`) and confirm **`0` failures, `0` warnings, `0` em dashes, `0` `sili-`, `0` internal IDs, `0` host paths**!
3. **Stage Locally & Prepare PR/Issue Payload (DO NOT push/gh-create if sandbox blocks network; if `gh` works or if local branch only, stage the exact verified Markdown file in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3_2612_27713/QUANT_HANDOFF_NEMOTRON_CASCADE3.md` AND if `gh` push is permitted on our own `Moissanite-Labs/quant` repo, open a clean branch + PR AND a tracking issue for the MacBook team!).**
   - Use git identity `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` for any commit.

## Required Outputs (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3_2612_27713/`, ZERO em dashes!)
1. Verified handoff doc: `QUANT_HANDOFF_NEMOTRON_CASCADE3.md`
2. Compact receipt (`<=12L`, `0` em dashes, `apros` gate result, PR/issue URL if created or ready-to-push branch/file path, SHA-256): `RECEIPT_LPI258_QUANT_HANDOFF.md`
