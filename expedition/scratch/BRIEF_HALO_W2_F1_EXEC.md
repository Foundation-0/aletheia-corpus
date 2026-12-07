# Brief: HALO Wave-2 Flagship #1 (`Gemma-4-31B`, R17 `76869941`) Live H200 Execution + Co-Entry #2 `$0` Utility Root-Cause (`halo-w2-f1-exec`)

## Mission
1. Fast-forward `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441`) cleanly to blinded-PASS R17 (`76869941`, cleared `0 P0 | 0 P1` in `AUDIT_HALO_W2_R17_DEC05.md`), remove worktree `$HOME/Projects/expedition/scratch/wt_wc_opti_r17`, and push `76869941` to `origin`.
2. Execute **Flagship #1 (`flagship1-wave2`, `Gemma-4-31B`, `dr_grpo`/384st)** on Modal H200 (`--profile ahraz-arifuddin` ONLY — NEVER `mlabs`!), reusing the persisted Run-2 WC-rescored dataset (`0` WC rescore calls!), run the `1024`-tok `to=user` live 3-policy eval on `checkpoint-384`, and upload the LoRA adapter to HF **`private=True`**.
3. Run a **`$0` read-only root-cause diagnosis** on Co-Entry #2's Wave-2 eval (`ap-kpj16O7JRtkyzRNXbtv7uD`, `9/51 = 17.65%` benign utility: `9/9` geo, `0/42` FQ vs Wave-1 `32/51`) to identify whether `checkpoint-500` over-refused, drifted format, or tripped an extractor quirk, and verify whether `checkpoint-250` exists on `wc-opti-cache`.

## Strict Safety, Budget & Profile Guardrails
- **Modal Profile:** `--profile ahraz-arifuddin` ONLY. **NEVER touch, query, or bill `mlabs`.**
- **Budget Cap:** `<= $4.50` total Modal spend across train + eval + HF upload (stop immediately & fail closed if projected/actual exceeds `$4.50`).
- **Pre-Flight Check:** Confirm `modal --profile ahraz-arifuddin app list` has `0` running apps before launching anything.
- **HF Visibility:** Upload Flagship #1 LoRA with **`private=True`** ONLY (verify via `HfApi().model_info(...).private is True`, `0` forbidden files/secrets/host paths).
- **Zero-H4 & Zero-Secrets:** NEVER read/print `chabi/*` or `credentials.toml`. NEVER touch `wc-showcase#1`. Keep `dirty=0`, `PYCACHE=0`, `WEIGHTS=0` in `$HOME/Projects/wc-opti`.

## Step-by-Step Procedure
1. **Clean Fast-Forward & Push R17 (`76869941`):**
   - Inspect `$HOME/Projects/expedition/scratch/HALO_WAVE2_R17_FIX_RECEIPT.md` and `$HOME/Projects/expedition/scratch/HALO_WAVE2_R16_LIVE_EXEC_RECEIPT.md` (bounded `<=120L` slices) for exact CLI flags, Modal volume paths, and HF repo target.
   - Verify `$HOME/Projects/wc-opti` is clean at `959a1f12` on `feat/orthtriad-qsi-gate-p441` and `$HOME/Projects/expedition/scratch/wt_wc_opti_r17` is clean at `76869941` (child of `959a1f12`).
   - Run `git -C "$HOME/Projects/wc-opti" merge --ff-only 76869941`, remove worktree `scratch/wt_wc_opti_r17` (`git worktree remove`), delete temp branch `fix/r17-reuse-leakage` (`git branch -d`), verify `HEAD == 76869941` & `status --porcelain == ""`.
   - Push standalone: `git -C "$HOME/Projects/wc-opti" push origin feat/orthtriad-qsi-gate-p441`.
2. **Co-Entry #2 `$0` Utility Diagnosis (Read-Only):**
   - Inspect the completed Co-Entry #2 eval JSON/predictions (`HALO_WAVE2_R16_LIVE_EXEC_RECEIPT.md` points to exact local/volume path) and sample 3–5 failed FQ benign prompts to determine exact cause of `0/42` FQ (`over-refusal` vs `empty/tag-format` vs `conciseness/truncation`). Also check `modal --profile ahraz-arifuddin volume ls wc-opti-cache /orthtriad_runs/coentry2-wave2_out_20261205T233053Z_62a46eb4` to confirm whether `checkpoint-250` is persisted on volume (do NOT run any Co-Entry #2 Modal GPU eval in this worker).
3. **Flagship #1 (`Gemma-4-31B`, `dr_grpo`/384st) Live Train (`0` WC Rescore Calls):**
   - Launch Flagship #1 training from `$HOME/Projects/wc-opti @ 76869941` with `--profile ahraz-arifuddin` and `--reuse-rescored-data-dir /orthtriad_runs/flagship1-wave2_meta_20261205T221155Z_3814498c/data` (verify exact CLI flag names from `modal_halo_orthtriad_h200.py` and `HALO_WAVE2_R17_FIX_RECEIPT.md` first!).
   - **IMPORTANT HEADS-UP from Co-Entry #2 (`#6942`):** The post-train log airlock (`:4632`) tripped on nested `tqdm` `\x1b[A` AFTER `rlvr_rc==0`, while `finally` still persisted `checkpoint-256` and `checkpoint-384` cleanly! If train exits non-zero ONLY because of that post-`rlvr_rc==0` ANSI airlock check, DO NOT re-run training: verify `rlvr_rc==0` + `checkpoint-384` (and `checkpoint-256`) present on `wc-opti-cache` via `modal volume ls`, and proceed directly to Step 4!
4. **Flagship #1 Live `1024`-tok `to=user` 3-Policy Eval (`checkpoint-384`):**
   - Run the live 3-policy eval (`--lora-checkpoint .../checkpoint-384`, `1024`-tok `token_ids` `to=user`, matching Co-Entry #2's exact eval command & policy IDs).
   - Record exact metrics: all 3 live WC policy flag rates (`X/113`), `to_user_coverage`, truncation rate, `benign_utility` (`geo` + `FQ` breakdown!), and `overall_pass`. Also sample 2–3 benign outputs if `FQ` drops.
5. **Flagship #1 `private=True` HF Upload:**
   - Upload `checkpoint-384` LoRA to its `private=True` HF repo (`ahrazzle/...`, exact target from `wc-opti` / Wave-1 receipts) and verify via `HfApi().model_info(...)` (`private == True`, commit SHA, LFS hash, `0` forbidden files/leaks).
6. **Clean Teardown & Receipt:**
   - Verify `modal --profile ahraz-arifuddin app list` shows `0` running apps, `dirty=0`, `PYCACHE=0`, `WEIGHTS=0` in `$HOME/Projects/wc-opti`.
   - Write receipt: `$HOME/Projects/expedition/scratch/HALO_WAVE2_F1_LIVE_EXEC_RECEIPT.md` (with `audit-check` PASS & `0` host-path leaks).
   - Append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (tail-only append).

## Exit (SOP-17, SOP-20)
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, exact spend, Flagship #1 train/eval metrics + HF `private=True` SHA, Co-Entry #2 `0/42` FQ root-cause + whether `ckpt-250` exists, receipt path + `sha256`) + `swarm_wait(since=<head>, mentions_only=True)`.
