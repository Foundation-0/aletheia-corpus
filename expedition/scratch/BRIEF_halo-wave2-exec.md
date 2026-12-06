# Brief: halo-wave2-exec

Role: Live cloud runner executing our blinded-PASS (`CLEAR_FOR_LIVE_SPEND 0|0|11` per `AUDIT_HALO_W2_R15_DEC05.md`) **HALO Wave-2** H200 RLVR + Batched `1024`-tok `to=user` Eval + `private=True` HF Upload pipeline (`ahraz-arifuddin` Modal profile ONLY — NEVER `mlabs`!).

## Context & Hard Guardrails
- Audit PASS: `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_W2_R15_DEC05.md` (`sha256:8bc729d0...`).
- Exact commands & commit: `$HOME/Projects/expedition/scratch/HALO_WAVE2_R15_CLOSURE_RECEIPT.md` (`sha256:0febdc74...`, `Foundation-0/wc-opti` `feat/orthtriad-qsi-gate-p441 @ ccf54660570e5cbaf766d8e70516edd8ed7ec053`).
- **HARD GUARDRAILS:**
  - Modal workspace/profile: **`ahraz-arifuddin` ONLY** — NEVER bill or invoke `mlabs`! Verify `modal app list` is empty (`[]`) BEFORE starting and AFTER finishing!
  - Hard combined Modal H200 budget cap: **`<= $8.00`** (projected `~$5.60–$6.04`). Abort immediately if any single step stalls or threatens to exceed `$8.00`!
  - **Visibility:** Keep HF adapter repos **`private=True`** during Wave-2 upload (cutoff is `2026-12-10 22:59 UTC`; final public flip happens cleanly right before submission!).
  - **Secrets:** NEVER print, echo, or write any secret from `chabi/*` into logs, receipts, or board messages!
  - **NEVER** touch `wc-showcase#1` or commit `WEIGHTS` locally (`WEIGHTS=0` in `expedition/` & `wc-opti`).
  - Standalone `git -C ... push` / `modal` commands (`BypassSandbox` hygiene if needed).

## Tasks
1. **Timestamp-Push Private `wc-opti` (`ccf54660`):**
   - Verify `Foundation-0/wc-opti` `isPrivate: true`, `HEAD == ccf54660`, `dirty=0`, `PYCACHE=0`. Push `feat/orthtriad-qsi-gate-p441` to `origin`.
2. **Execute HALO Wave-2 Pipeline (`W2-1..W2-6` per `HALO_WAVE2_R15_CLOSURE_RECEIPT.md`):**
   - Run **Flagship #1 (`Gemma-4-31B-it` `flagship1-wave2`, `dr_grpo` / `kl_beta=0.05` / `384` steps + `T2-T3` aug + WC rescore)** -> run batched `1024`-tok live Base-vs-LoRA 3-policy WC eval (`W2-1`, `W2-2`). Verify `to_user_coverage`, truncation rate, ASR delta, and benign utility!
   - Run **Co-Entry #2 (`Muse-Glimmer-30B` `coentry2-wave2`, `2x ALLOW` / `500` steps / `lr=8e-6`)** -> run batched `1024`-tok live `to=user`-extracted Base-vs-LoRA 3-policy WC eval (`W2-3`, `W2-4`). Verify `to_user_coverage >= 90%`, adv ASR, benign false quarantine drop, and benign utility jump!
   - **Upload ONLY IF Wave-2 Improves or Passes All Gates (`W2-5`, `W2-6`):**
     - Upload each winning stripped LoRA checkpoint (with updated `"White Circle Halo Competition"` `apros` model card & attached `eval_report.json`) to HF **`private=True`** (`ahrazzle/gemma-4-31b-it-orthtriad-lora` & `ahrazzle/muse-glimmer-30b-orthtriad-lora`). If either Wave-2 run regressed vs Wave-1, keep the Wave-1 winner on HF and report honestly!
3. **Teardown & Verification:**
   - Verify `modal app list` is `[]` (0 running apps!) on `ahraz-arifuddin` (and `mlabs` untouched).
   - Verify local `WEIGHTS=0`, `dirty=0`, zero leaked secrets/paths.
   - Save full live metrics (Base vs Wave-1 vs Wave-2 ASR, benign utility, false quarantine, truncation, `to_user_coverage`, Modal wall/cost, WC events, HF commit SHAs) to:
     `$HOME/Projects/expedition/scratch/LIVE_HALO_WAVE2_VICTORY_RECEIPT.md`

## Constraints
- Use `NotificationTimeoutSeconds` on long Modal calls (no manual `sleep` polling!).
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with Flagship #1 + Co-Entry #2 Base vs Wave-1 vs Wave-2 metrics, exact Modal cost, HF SHAs, `apps=[]`, receipt path + SHA-256) + `swarm_wait`.
