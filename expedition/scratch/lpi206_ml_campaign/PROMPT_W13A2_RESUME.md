# W13-A2 · Resume & Complete Peel 6 (`Changed-Answer-Code Razor "5" vs "five" + Multi-Realization SUB + h23 Necessity + K=8 Prefix-q`, `codex/gpt-6.3-astra`)

## Context
Your prior run (`W13-A`) ALREADY wrote the complete probe script:
- `scratch/lpi206_ml_campaign/scripts/probe_w13a_changed_code_and_prefix_q.py` (`22,429 B`)
and verified that `B` completed the 8-control prefix sweep, `I` completed both patch directions, and both models got `32/32` disjoint digit subtractions correct before intervention! It hit the `900s` wall-time cap mid-run before completing the `3× R4` verification and writing the report.

## Your Exact Job (Reuse Existing Script — Do NOT Start From Scratch!)
1. Inspect `scratch/lpi206_ml_campaign/scripts/probe_w13a_changed_code_and_prefix_q.py` and the last ~20 lines of `scratch/lpi206_ml_campaign/w13a_changed_code_prefix_q.log` to see where Run 1 was and check its wall time per run.
2. Ensure the script satisfies EVERY requirement of `scratch/lpi206_ml_campaign/PROMPT_W13A_CHANGED_CODE_AND_PREFIX_Q.md` (`E1` Multi-Realization `SUB`, `E2` Changed-Answer-Code `"5"` vs `"five"` bidirectional patching & code-preserving word flips vs digit hijack, `E3` `h23` low-rank nonlinear subspace necessity ablation & cross-operator rescue, `E4` `K=8` multi-seed prefix-`q` token-role & layer-band dissection), AND `0` AST `ast.Assert` nodes.
   - If a single run takes `> 250s`, vectorize/batch the forward passes cleanly (preserving exact deterministic FP32 math & `K=8` seeds!) so all 3 R4 runs finish comfortably with huge headroom inside your `1500s` budget!
3. Run **3× R4 byte-identical verification** via `host_resource_guard.py --exec --min-mem-gib 12` (NO `--require-gpu-idle`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) under `-I -B`, `-I -O -B`, and `-I -B -W error`, confirming all 3 `scratch/lpi206_ml_campaign/w13a_results.json` outputs match byte-for-byte via `cmp` + `sha256sum`!
4. Write:
   - `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W13A_CHANGED_CODE_AND_PREFIX_Q.md` — full ruthless SOP-27 Peel 6 report with exact tables, `T1`–`T4` certificate ledger (`CERTIFIED_BEDROCK`, `FALSE_BEDROCK_SUSPECT`, `OPEN_BOUNDARY`), and exact reproduction recipe.
   - `scratch/lpi206_ml_campaign/RECEIPT_W13A.md` (`<=25` lines: 3× R4 wall times, byte-identical check, AST asserts = 0, JSON & script SHA-256, headline E1–E4 numbers & exact `T4` verdicts).
