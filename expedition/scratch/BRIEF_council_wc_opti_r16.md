# Brief: `council-wc-opti-r16` — Blinded 2-Arch H4 Pre-Spend R16 Audit (`wc-opti @ 959a1f12`)

## Role & Profile
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first and follow ALL `SOP-11`, `H4`, Clean-Prompt, Snapshot, and `SOP-17` rules strictly.

## Absolute Constraints
- **`$0.00` live spend.** NEVER launch Modal apps, NEVER invoke live White Circle / Hugging Face APIs, NEVER push git branches, and NEVER read/print `chabi/*` secrets.
- **H4 (0 Claude):** Do NOT invoke Claude. Route via `scripts/ext_worker_run.py` to 2 independent non-Claude architectures (`vibe` w/ `mistral-large-4-0` [fresh doubled Mistral account] + `hermes` w/ `deepseek-v4.1-flash-1017`; fallback `opencode-go/glm-5.3` or `devin` `fusion` if already wired).
- **Clean-Prompt Discipline:** ZERO model/vendor/tier/CLI names in external auditor prompts; log CLI/model identities ONLY in the final report and `AUDIT_LOG.md`.
- **Single Snapshot Hygiene:** Stage clean RO snapshot of the `wc-opti` diff/files under `$HOME/.cache/aletheia-snaps/wc_opti_r16_audit/` (`PYTHONDONTWRITEBYTECODE=1`, 0 secrets), delete + `rmdir` after verdict (`SNAP_GONE=1`).

## Audit Target
- **Repo & Commit:** `$HOME/Projects/wc-opti`, branch `feat/orthtriad-qsi-gate-p441 @ 959a1f127b6f7d54770fda8ba6369a14fef61d28` (delta vs R15 blinded-PASS `ccf54660`).
- **Closure Receipt:** `$HOME/Projects/expedition/scratch/HALO_WAVE2_R16_FIX_RECEIPT.md` (`sha256:476b2efce14b12053b10e449a93ba09d083c1c79e2e82d0e83c9e02c8cf4b4f2`).

## Independent Verification & Adversarial Checklist
1. Independently re-verify `git -C $HOME/Projects/wc-opti rev-parse HEAD` == `959a1f127b6f7d54770fda8ba6369a14fef61d28`, `dirty=0`, `PYCACHE=0`, and run `3x -I -B` / `-I -O -B` / `-I -B -W error` HALO test suite (`59/59`) + `audit-check`.
2. Have BOTH independent external auditors adversarially audit the `ccf54660..959a1f12` diff AND surrounding train/eval entrypoints for:
   - **`generate_eval_examples: false` & `HaloArgumentParser(allow_extra_keys=False)`:** Confirm EVERY RLVR stage emits `generate_eval_examples: false`, `save_strategy: steps`, `0 < save_steps < max_steps` (`128/384`, `250/500`), `save_total_limit: 2`, and that HALO's actual trainer honors these keys without silently overwriting or crashing at checkpoint save/final LoRA export!
   - **Fail-closed live WC defaults:** Confirm dummy `halo-dec13-*` / placeholder policy IDs fail closed BEFORE any WC API call in BOTH train and eval, while real `LIVE_WC_ENVIRONMENT_ID` + `LIVE_WC_POLICY_IDS` work cleanly and CLI overrides remain honored.
   - **`--reuse-rescored-data-dir` soundness & security:** Confirm strict `/orthtriad_runs/...` confinement (0 `..`/symlink escape, 0 eval-set contamination/leakage), legacy Run-2 compatibility (`flagship1-wave2_meta_20261205T221155Z_3814498c/data/`), zero live WC rescore calls when reused, pre-GPU fail-fast if volume path missing/corrupt, and full SHA-256 provenance logging.
   - **Zero R15 Regressions:** Confirm R15 closures (`to=user` fail-closed extraction, `>=90% to_user_coverage` kill gate in eval + uploader, non-overridable preset caps, `dr_grpo` card, `--eval-report-path`, zero `mlabs` billing) are 100% intact.
   - **Budget & Watchdog Safety:** Confirm remaining Wave-2 execution (`flagship1-wave2` reuse + `coentry2-wave2` train + `1024`-tok `to=user` live evals) fits cleanly within watchdog and budget guardrails with zero silent failure modes.

## Deliverables
1. Write blinded R16 report to `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_W2_R16_DEC05.md` with exact verdict (`CLEAR_FOR_LIVE_SPEND (0 P0 | 0 P1 | <N> P2)` or `HOLD_LIVE_SPEND`).
2. Append concise verdict + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
3. Clean up snapshot (`SNAP_GONE=1`) and verify `PYCACHE=0`.
4. Final turn (`SOP-17`): send `post_message` (`<=8L`, `<=1,500 B`) starting with `@coordinator [done]` with verdict, P0/P1/P2 counts, auditor families/RCs, report path + SHA-256, and call `swarm_wait`.
