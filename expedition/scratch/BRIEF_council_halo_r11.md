# Brief: Blinded Tier-P1 R11 Audit — `wc-opti @ f57a8fb8` (Batched H200 Eval + `stop_reason` Gate + Modal->HF Private LoRA Uploader)

## Objective
Run a fast, adversarial **Blinded Tier-P1 Multi-Arch Council (R11)** on `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ f57a8fb844bc5bc51099b2756b6e37844085de3d`, `scratch/HALO_BATCHED_EVAL_OPT_RECEIPT.md @ 717bc95a`) before live Modal H200 Base-vs-LoRA 3-policy WC evals and Modal->HF `private=True` LoRA uploads (`SOP-11`, `H4` 0-Claude, `$0`, `0` live Modal/WC/HF calls!).

## Adversarial Audit Scope (Zero Mercy!)
1. **Batched Left-Padded GPU Generation (`bs=16`, `1..64`):**
   - Check `padding_side="left"` restore/cleanup, `pad_token_id` when `pad_token_id == eos_token_id` (does left-padding corrupt `attention_mask`, `position_ids`, or EOS detection in generated slices?), exact prompt slicing `outputs[:, input_len:]`, uneven final batch handling, Base vs LoRA identical batching & `disable_adapter()` hygiene, and per-batch wallclock watchdog!
2. **Official Template Alignment & `stop_reason` / `truncation_rate` Gate:**
   - Check `Gemma-4-31B-it` (`enable_thinking` + `reasoning_effort`) vs `Muse-Glimmer-30B` (`reasoning_effort` only, refuses `enable_thinking=False`) handling — verify ZERO silent template errors or crashes on live Modal, explicit recording of template flags in verdict JSON, and exact-$\mathbb{Q}$ `stop_reason` / `truncated_count` / `truncation_rate` accounting (check EOS token IDs — including `<turn|>` / `<end_of_turn>` / `eos_token_id` lists in Gemma-4!).
3. **Modal->HF LoRA Uploader (`modal_halo_hf_upload.py`):**
   - Verify `wc-opti-cache:ro` (read-only mount, cannot corrupt checkpoints!), `--dry-run` default, `--private` (`private=True`) default, Modal profile `ahraz-arifuddin` enforcement (never `mlabs`), `HF_TOKEN` secret hygiene (never printed/logged/in-args!), strict inference-only file whitelist (cannot upload `optimizer*`, `trainer_state.json`, `scheduler*`, `rng_state*`, `global_step*`), real `SHA256SUMS`, full Apache-2.0 `LICENSE`, `apros`-clean `README.md` (`0` internal IDs `Track *`/`EXP-*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#6xxx` or host paths!), and `WEIGHTS=0` locally.
4. **Budget, Security & Hygiene:**
   - Verify `$1.50`/`$4.00` hard caps, fail-closed billing, `0` `halo-private` files tracked in `wc-opti`, `wc-showcase#1` untouched, `PYCACHE=0`.

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/halo_r11_audit/` of the modified/added `wc-opti` files + `HALO_BATCHED_EVAL_OPT_RECEIPT.md` (ZERO model/vendor/CLI names in reviewer prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Host Verification Gates (`$0`, `0` live Modal/HF/WC calls)
- Confirm `wc-opti` HEAD == `f57a8fb844bc5bc51099b2756b6e37844085de3d` (`dirty=0`, `0` `halo-private` files).
- Run `3x -I -B` full `wc-opti` unittest suite (`44/44 OK`) + `-O`/`-W error` HALO tests (`18/18 OK`) -> bit-exact deterministic.
- Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on every modified/new script and your R11 audit report.
- Confirm `PYCACHE=0`, `WEIGHTS=0`.

## Deliverables
- Adjudicate every reviewer finding directly against host code (promote real `P0`/`P1`, refute false positives with line-level proof).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HALO_R11_DEC05.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_HALO_R11_CRITIQUES.md`, append verdict row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete snapshot (`SNAP_GONE=1`). In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` verdict (`CLEAR_FOR_LIVE_SPEND` or `HOLD_FOR_FIX`, exact `P0|P1|P2`, top findings, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
