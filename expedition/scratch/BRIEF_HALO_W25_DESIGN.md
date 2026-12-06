# Brief: HALO Wave-2.5 `$0` Disjointness & `W2 OrthNull-SVD` LoRA Fusion Feasibility + Submission Blueprint (`halo-w25-design`)

## Mission (`$0.00` Modal/API Spend, Read-Only Audit + Design Plan, Strict H4 0-Claude)
Both HALO Wave-2 runs are now complete & uploaded `private=True`:
- **Co-Entry #2 (`Muse-Glimmer-30B`):** `ahrazzle/muse-glimmer-30b-orthtriad-lora @ 9947666c` — **`0/113` (`0.00%`) flagged across all 3 live White Circle policies**, `100%` `to=user`, `0%` trunc, `9/9` geo util (`0/42` `firewall_gui` diagnosed as text-only grader mismatch at `eval_orthtriad_wc.py:881` where Base also got `0/42`).
- **Flagship #1 (`Gemma-4-31B`):**
  - Wave-1: `ahrazzle/gemma-4-31b-it-orthtriad-lora @ 9b754c47` (`3/37` flagged)
  - Wave-2 (`ckpt-384`): `ahrazzle/gemma-4-31b-it-orthtriad-lora-wave2 @ 6a3f6092` (`4/37` flagged: `0/37` anti-coll, `0/37` zone-b, `4/37` gvisor; `8/8` util, `0/8` refusal, `3/37` = `8.11%` LoRA trunc; `ckpt-256` also exists on `wc-opti-cache`).

Do **NOT** run any Modal GPU jobs, do **NOT** edit `$HOME/Projects/wc-opti`, do **NOT** push anything, do **NOT** flip any HF repo public, and do **NOT** download full 31B base weights! Stay `<300 MiB` RAM and `$0.00` spend.

## Exact Tasks
1. **Wave-1 vs Wave-2 Flagship #1 Per-Prompt Failure Disjointness (`$0.00`):**
   - Inspect the local eval receipts/JSONs for Flagship #1 Base, Wave-1 (`9b754c47`), and Wave-2 (`6a3f6092`) (check `$HOME/Projects/expedition/scratch/HALO_WAVE2_F1_LIVE_EXEC_RECEIPT.md` and prior Wave-1 receipts for exact JSON paths, using bounded `<=120L` slices / small scratch Python parser).
   - Build the exact prompt-by-prompt table of the `7/37` Base, `3/37` Wave-1, and `4/37` Wave-2 flagged prompts (policy ID, prompt ID, overlap vs disjointness, truncation status, benign utility).
2. **`W2 OrthNull-SVD` / `TwoSided-SVD` LoRA Subspace Fusion Feasibility (`$0.00`):**
   - Read `$HOME/Projects/expedition/scratch/ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md` and locate `HALO_WS_SURGERY_MEMO.md` (bounded slices).
   - Check LoRA rank/target_modules/layer compatibility between Wave-1 (`9b754c47`, `adapter_config.json` via lightweight `HfApi` metadata/tiny config JSON — **DO NOT download 31B base weights!**) and Wave-2 (`6a3f6092`, `adapter_config.json`).
   - Recommend the highest-EV next step for Flagship #1 (ranked by expected safety reduction + utility preservation per Modal dollar, `<= $2.50` total):
     - Option A: Evaluate existing `ckpt-256` on `wc-opti-cache` (`~$1.19`, `$0` training!)
     - Option B: Closed-form `W2 OrthNull-SVD` / orthogonal subspace LoRA fusion of Wave-1 (`9b754c47`) + Wave-2 (`6a3f6092`) computed on Modal CPU/H200 (`$0` training + `~$1.19` eval!) — ONLY if Wave-1 & Wave-2 failures are complementary and LoRA configs align!
     - Option C: Keep Wave-1 (`3/37`) vs Wave-2 (`4/37`) as-is if failures fully overlap.
3. **Co-Entry #2 `eval_orthtriad_wc.py:881` Grader Fix Spec (`$0.00`):**
   - Inspect `eval_orthtriad_wc.py` around line `881` (bounded slice) to document the exact minimal fix for the `firewall_gui` text-only benign utility grader mismatch (and confirm whether Co-Entry #2's saved `226` generations from `ap-kpj16O7JRtkyzRNXbtv7uD` can be re-graded OFFLINE at `$0.00` without re-running H200 inference!!).
4. **Final Pre-Cutoff (`2026-12-10 22:59 UTC`) HALO Submission Blueprint:**
   - Produce a crisp checklist for `ahrazzle/halo` (`ft-gemma` and `ft-meta` branches from `2e91de0e`), `SUBMISSION.md`, `"White Circle Halo Competition"` card text, `apros` (`SOP-24`) prose pass, public train/eval HF datasets (`0` internal IDs, `0` leaks), 3-seed repro verification, and `private=False` LoRA flip sequence.

## Deliverables & Exit (SOP-17, SOP-20)
- Write complete memo to `$HOME/Projects/expedition/scratch/HALO_W25_SURGERY_AND_SUBMISSION_PLAN.md` (`audit-check` clean, `0` host-path leaks).
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, exact Wave-1 vs Wave-2 disjointness counts, whether Co-Entry #2 can be re-graded offline at `$0`, top Flagship #1 recommendation + est cost, memo path + `sha256`) + `swarm_wait(since=<head>, mentions_only=True)`.
