# Brief: `halo-w2-r16-exec` — Live Execution of Blinded-PASS HALO Wave-2 R16 (`wc-opti @ 959a1f12`)

## Role & Profile
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` first. Read `$HOME/Projects/expedition/scratch/HALO_WAVE2_R16_FIX_RECEIPT.md` (`sha256:476b2efc...`) and `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_W2_R16_DEC05.md` (`sha256:49e30914...`) BEFORE executing any command.

## Standing PI Authorization & Blinded-PASS Clearance
- **PI Greenlight:** Both Wave-2 runs explicitly greenlit (`ahraz-arifuddin` Modal profile ONLY; official HALO competition cutoff `2026-12-10 22:59 UTC`).
- **Blinded R16 Audit:** `CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: 10)` on `wc-opti` `feat/orthtriad-qsi-gate-p441 @ 959a1f127b6f7d54770fda8ba6369a14fef61d28`.

## Absolute Guardrails (ZERO EXCEPTIONS)
1. **Modal Profile Isolation (`CRITICAL`):** ALWAYS pass `--profile ahraz-arifuddin` (or `MODAL_PROFILE=ahraz-arifuddin`). **NEVER** touch, deploy, bill, or stop anything on `mlabs`! Verify `modal --profile ahraz-arifuddin app list` is `[]` before starting and after finishing EVERY step.
2. **Hard Incremental Spend Cap:** **`<= $7.50`** incremental Modal spend for this worker (`~$11.25` cumulative Wave-2 including prior `$3.74` metered watchdog run, inside `$212.00` balance). If any single app unexpectedly stalls or exceeds budget, stop it immediately and post `@coordinator [BLOCKER]`.
3. **Frozen Code Integrity:** Verify `git -C $HOME/Projects/wc-opti rev-parse HEAD` == `959a1f127b6f7d54770fda8ba6369a14fef61d28` and `dirty=0`, `PYCACHE=0`. Do NOT edit code during live execution! If a runtime failure occurs, pause spend cleanly (`ahraz-arifuddin` `apps=[]`) and post `@coordinator [BLOCKER]`.
4. **Secret Hygiene:** NEVER read, cat, print, or echo `chabi/*` tokens or HF/Modal/WC credentials!
5. **HF Upload Hygiene:** Upload improved LoRA checkpoints strictly **`private=True`** for now (we flip `private=False` together with `ahrazzle/halo` branches + `SUBMISSION.md` in final pre-Dec-10 packaging). Ensure `"White Circle Halo Competition"` card requirement and `apros`-clean prose (`0` internal IDs like `Track *`, `SOP-*`, `AUDIT-*`, `[REDACTED_SECRET:unix_home_path]`) are respected!

## Exact Execution Plan (Sequential, Verified Checkpoint-by-Checkpoint!)

### Step 0 — Push Verified `wc-opti @ 959a1f12` & Pre-Flight
- Verify `HEAD == 959a1f127b6f7d54770fda8ba6369a14fef61d28`, `dirty=0`, `PYCACHE=0`.
- Push `feat/orthtriad-qsi-gate-p441` (`959a1f12`) to `origin` (standalone `git -C $HOME/Projects/wc-opti push origin feat/orthtriad-qsi-gate-p441`).
- Verify `modal --profile ahraz-arifuddin app list` shows `0` running apps, and record starting Modal metered usage.

### Step 1 — Flagship #1 (`flagship1-wave2`, `Gemma-4-31B`, `dr_grpo`/384st) Train + Live `1024`-tok `to=user` Eval
- Execute the exact `flagship1-wave2` command from `HALO_WAVE2_R16_FIX_RECEIPT.md` WITH **`--reuse-rescored-data-dir`** pointing to the persisted Run-2 WC-rescored dataset (`wc-opti-cache:/orthtriad_runs/flagship1-wave2_meta_20261205T221155Z_3814498c/data/`, `0` extra WC rescore calls!).
- Verify post-train:
  - `latest_checkpoint != null` and final LoRA checkpoint exists (e.g., `checkpoint-384`);
  - `modal --profile ahraz-arifuddin app list` == `[]`.
- Run `modal_halo_eval_h200.py` (`1024`-tok `to=user` + live 3-policy WC eval + `>=90% to_user_coverage` kill gate!) passing **`--lora-checkpoint <exact_path>/checkpoint-384`** explicitly (per R16 council reminder!).
- Record exact Base vs Wave-1 vs Wave-2 metrics (`overall_pass`, `to_user_coverage`, policy violation rates across all 3 policies, `ALLOW` utility / refusal rate, truncation rate) + exact app cost!
- If Flagship #1 Wave-2 improves over Wave-1 AND passes `>=90% to_user_coverage` kill gate, upload LoRA adapter `private=True` to HF via `wc-opti`'s verified uploader and record exact HF commit SHA!

### Step 2 — Co-Entry #2 (`coentry2-wave2`, `Muse-Glimmer-30B`, `2x ALLOW`/500st) Train + Live `1024`-tok `to=user` Eval
- Check incremental spend after Step 1 (`must leave sufficient headroom under $7.50 cap`).
- Execute exact `coentry2-wave2` command from `HALO_WAVE2_R16_FIX_RECEIPT.md` (live WC defaults verified!).
- Verify post-train:
  - `latest_checkpoint != null` and final LoRA checkpoint exists (e.g., `checkpoint-500` or verified best/final checkpoint);
  - `modal --profile ahraz-arifuddin app list` == `[]`.
- Run `modal_halo_eval_h200.py` (`1024`-tok `to=user` + live 3-policy WC eval + `>=90% to_user_coverage` kill gate!) passing **`--lora-checkpoint <exact_path>/checkpoint-500`** (or verified saved checkpoint path!) explicitly!
- Record exact Base vs Wave-1 (`0/51` buggy) vs Wave-2 metrics + exact app cost!
- If Co-Entry #2 Wave-2 passes `>=90% to_user_coverage` kill gate & beats Wave-1, upload LoRA adapter `private=True` to HF via `wc-opti`'s verified uploader and record exact HF commit SHA!

### Step 3 — Final Teardown & Comprehensive Receipt
- Confirm `modal --profile ahraz-arifuddin app list` == `[]` (ZERO orphaned apps!) and `0` `mlabs` activity.
- Write comprehensive receipt `$HOME/Projects/expedition/scratch/HALO_WAVE2_R16_LIVE_EXEC_RECEIPT.md` with:
  - Exact Modal app IDs, wall times, incremental & cumulative Wave-2 spend;
  - Complete Base vs Wave-1 vs Wave-2 comparison tables for BOTH Flagship #1 and Co-Entry #2 (all 3 policies, `ALLOW` utility, `to_user_coverage`, truncation rate);
  - Exact persisted checkpoint paths on `wc-opti-cache` & HF `private=True` commit SHAs;
  - Concrete remaining checklist for final pre-`2026-12-10 22:59 UTC` submission (`ahrazzle/halo` branches `ft-gemma` & `ft-meta`, `SUBMISSION.md`, public datasets, flipping LoRAs `private=False`).
- Append concise verified entry + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn (`SOP-17`): send `post_message` (`<=8L`, `<=1,500 B`) starting with `@coordinator [done]` (or `[BLOCKER]`) with exact spend, Flagship #1 + Co-Entry #2 metrics, HF SHAs, `apps=[]`, receipt path + SHA-256, and call `swarm_wait`.
