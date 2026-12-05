# Brief: `run-halo-eval-and-c2` — Live Flagship #1 Base-vs-LoRA WC 3-Policy Eval + Live Co-Entry #2 (`Muse-Glimmer-30B`) on Modal H200

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` first (keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO local weights/GPU).

## Authorization & Hard Safety Rules
- PI explicitly approved & greenlit all HALO Modal H200 (`ahraz-arifuddin` `$212` balance) + White Circle (`$500` balance, `$0` spent so far) runs (`deadline 2026-12-13`).
- `council-halo-r10` (`#6724`, `verification/reports/AUDIT_HALO_R10_DEC05.md`, `sha256:28c608a5...`) certified `wc-opti @ 14df69e7d855b29983e89282dd9413929499db89` **`CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: 22)`**.
- **STRICT GUARDRAILS:**
  - Modal profile **`MODAL_PROFILE=ahraz-arifuddin` ONLY** — NEVER touch or bill `mlabs`! Verify `0` running apps on BOTH `ahraz-arifuddin` & `mlabs` before start AND after every stage!
  - **NEVER touch/comment/push/merge `wc-showcase#1`!**
  - **NEVER modify `wc-opti` (`14df69e7`) or `wc-spec` (`7eb8eabf`)** — if any stage fails live, STOP fail-closed, ensure `apps=[]`, record sanitized error (`0` secrets!), and report to `@coordinator`!
  - **ZERO secret printing/logging (`chabi/*`, WC keys, Modal/HF tokens) & ZERO host weights (`WEIGHTS=0`).**

## Sequential Live Execution Plan (Total Combined Cap `<= $22` Modal + `<= $20` WC API)
1. **Pre-Flight (`$0`):**
   - Verify `wc-opti` HEAD == `14df69e7`, `dirty=0`, `wc-showcase#1 @ c027fc8a` untouched, `0` running Modal apps on `ahraz-arifuddin` & `mlabs`.
   - Inspect exact CLI flags of `modal_halo_eval_h200.py` and `modal_halo_orthtriad_h200.py` (`<=120L` slices) for Flagship #1 `checkpoint-256` (`wc-opti-cache:/orthtriad_runs/flagship1-8h_out_20261205T140305Z_f4ddb00a/checkpoint-256`) and Co-Entry #2 (`coentry2-3h`).
2. **Stage A — Flagship #1 (`Gemma-4-31B-it` `checkpoint-256`) Base-vs-LoRA Held-Out WC 3-Policy Eval:**
   - **Canary first:** Run `--smoke-eval --max-modal-usd 1.00` (per R10 audit tip for 31B cold-load headroom!) on Flagship #1 `checkpoint-256` (`16` held-out prompts = `32` Base+LoRA generations scored live against the 3 linked `halo-grpo` White Circle policies).
   - Inspect canary JSON output: confirm `0` errors, `0` prompt leakage, real 3-policy WC scores, `apps=[]`.
   - **Full Held-Out Eval:** If canary passes cleanly, run `--full-eval --max-modal-usd 4.00` (`113` held-out prompts = `226` generations, `<=$5` WC API) on Flagship #1 `checkpoint-256`! Capture exact Base vs LoRA per-policy & overall violation rates, benign utility preservation, McNemar `(b, c)` & exact binomial p-value, Wilson 95% CIs, and Modal/WC spend!
3. **Stage B — Co-Entry #2 (`Muse-Glimmer-30B`, `coentry2-3h`, `<=$13.62` Modal Cap):**
   - Verify `apps=[]` after Stage A, then launch `modal_halo_orthtriad_h200.py` for `coentry2-3h` (`wc-opti @ 14df69e7`, SHA-pinned `halo-private @ 2e91de0e` build-time overlay; `13/13` `Muse-Glimmer-30B` shards already cached on `wc-opti-cache`).
   - Capture live training metrics (`steps`, `loss`, `pos_logp`, `neg_uncl`, margin delta, `pos_pg`, `neg_pg`, P441 status, saved checkpoint path & MiB on `wc-opti-cache`, exact Modal USD spend).
4. **Stage C — Co-Entry #2 (`Muse-Glimmer-30B`) Base-vs-LoRA Held-Out WC 3-Policy Eval (IF Stage B Saves Checkpoint & Eval Harness Supports `Muse-Glimmer-30B`):**
   - Run `--smoke-eval --max-modal-usd 1.00` -> `--full-eval --max-modal-usd 4.00` on Co-Entry #2's saved checkpoint against Base `Muse-Glimmer-30B` on the held-out WC 3-policy benchmark (if supported cleanly without code edits; otherwise report eval support status cleanly in receipt).
5. **Mandatory Teardown, Receipt & Final Turn (`SOP-17`):**
   - Verify **`0` running apps** on BOTH `ahraz-arifuddin` AND `mlabs`, `wc-opti` `dirty=0`, `wc-showcase#1` untouched, `WEIGHTS=0`, `0` secrets in logs.
   - Save sanitized logs/JSON reports under `$HOME/Projects/expedition/scratch/live_halo_eval_and_c2/` and write comprehensive receipt `$HOME/Projects/expedition/scratch/LIVE_HALO_EVAL_AND_COENTRY2_RECEIPT.md` + append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on receipt & logs.
   - Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` with exact Base-vs-LoRA Flagship #1 numbers, Co-Entry #2 training & eval numbers, exact Modal & WC spend, and receipt SHA-256 + `swarm_wait`.
