# Brief: `wc-opti-r16-fix` — Surgical R16 Runtime Fix for HALO Wave-2 (`wc-opti`, `$0.00` Spend)

## Role & Profile
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first. Work strictly in `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ ccf5466`).

## Absolute Constraints
- **`$0.00` live spend.** Do NOT launch any Modal apps, do NOT invoke live White Circle / Hugging Face uploads, and NEVER read or print `chabi/*` secrets.
- **Zero regressions** to R15 closures (`to=user` fail-closed extraction, `>=90% to_user_coverage` kill gate, non-overridable preset caps, 1x dedup rescore, `dr_grpo` card, `--eval-report-path`).
- **Hygiene:** `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`, zero host paths/internal IDs in code/cards, keep context `<300K`.

## Live Runtime Bugs Caught During Wave-2 Execution (Run 1 & Run 2)
During `halo-wave2-exec` on frozen `ccf5466`:
1. **`GenerateExamplesCallback` blew the `2180s` watchdog with `0` checkpoints:**
   - `build_stage_rlvr_recipe_yaml` omitted `generate_eval_examples: false`. HALO's `script_arguments.py:427` defaults `generate_eval_examples=True` on GRPO!
   - On `flagship1-wave2` Run 2, `eval_steps=64` triggered `GenerateExamplesCallback` twice (`8m03s x 2 = 16m06s` wasted vs `25s` for `eval_loss`!), hitting the `2180s` watchdog at step `181/384` with `0` saved checkpoints (because `save_steps` defaulted to `500 > 384`).
   - `coentry2-wave2` (`eval_steps=110`, `33` eval rows, `500` steps) would hit the exact same timeout with `0` checkpoints.
2. **Dummy default `environment_id` / missing default live policy IDs in `STAGE_SPECS`:**
   - `STAGE_SPECS` defaulted `environment_id` to dummy `halo-dec13-*`, causing Run 1 (`$0.4086`) to fail with HTTP 403 after 631 WC rescores before CLI override `--environment-id 23ef9924-f657-4a65-a67d-08a0593e4207 --policy-ids ...` worked on Run 2.
3. **Reusable persisted WC-rescored dataset on `wc-opti-cache`:**
   - Run 2 already persisted the WC-rescored `2x T2/T3` JSONL at `wc-opti-cache:/orthtriad_runs/flagship1-wave2_meta_20261205T221155Z_3814498c/data/`. Supporting an opt-in, strictly validated `--reuse-rescored-jsonl` (or `--reuse-data-dir`) flag lets Wave-2 re-run `flagship1-wave2` without repeating 631 WC API rescore calls!

## Required Surgical Fixes (R16)
1. **Disable `GenerateExamplesCallback` explicitly in RLVR recipe generation:**
   - Check HALO's exact YAML schema / `script_arguments.py` field name (e.g., `generate_eval_examples: false` — verify against existing recipe builders & tests in `wc-opti` and any local HALO checkout such as `$HOME/Projects/halo` if present).
   - Emit `generate_eval_examples: false` in `build_stage_rlvr_recipe_yaml` (for ALL RLVR presets/stages, including `flagship1-wave2` and `coentry2-wave2`).
2. **Checkpoint saving & watchdog safety:**
   - Set explicit `save_strategy: "steps"`, `save_steps` strictly `< max_steps` (e.g., `max(1, max_steps // 2)` or aligned to `eval_steps` such as `128` for `384`-step flagship1 and `250` for `500`-step coentry2, plus `save_total_limit: 2`), AND ensure `save_strategy`/`save_steps` are actually emitted into the generated YAML and verified by unit tests.
   - Verify whether `eval_steps` / `per_device_eval_batch_size` or `watchdog` needs any adjustment so a full 384-step or 500-step run completes well under timeout (`~8–12 min` without `GenerateExamplesCallback`) and ALWAYS saves mid-run + final LoRA checkpoints.
3. **Live `environment_id` & `LIVE_WC_POLICY_IDS` defaults (non-dummy, fail-closed):**
   - Inspect how `eval_orthtriad_wc.py`, `modal_halo_eval_h200.py`, and `STAGE_SPECS` already handle `LIVE_WC_POLICY_IDS` and `environment_id` (`23ef9924-f657-4a65-a67d-08a0593e4207`).
   - Replace dummy `halo-dec13-*` defaults with the verified live defaults (or fail-closed validation rejecting dummy `halo-dec13-*` prefixes before ANY WC rescore/API call so a misconfiguration NEVER wastes 631 calls then 403s!). Keep CLI `--environment-id` and `--policy-ids` overrides working cleanly.
4. **Validated `--reuse-rescored-data-dir` (or `--reuse-rescored-jsonl`) opt-in:**
   - Allow reusing an already-persisted WC-rescored dataset directory under `/orthtriad_runs/...` on the Modal volume (with strict path containment validation under `/orthtriad_runs`, existence/non-empty JSONL & manifest checks, 0 path traversal, and exact provenance logging in the run manifest).
   - When reused, skip live WC rescoring cleanly (`0` WC API calls) while still enforcing all dataset integrity & preset invariants.
5. **Non-vacuous R16 Regression Tests & Parity:**
   - Add dedicated unit tests (in `wc-opti`'s test suite) covering:
     - `generate_eval_examples is False` across all RLVR stage recipes;
     - `save_strategy == "steps"` and `0 < save_steps < max_steps` + `save_total_limit` across all RLVR presets;
     - Rejection of dummy `halo-dec13-*` `environment_id` BEFORE any rescoring occurs, plus verified live defaults;
     - `--reuse-rescored-data-dir` valid path reuse AND path-traversal / missing-file rejection.
   - Run full `wc-opti` test suite `3x -I -B`, `-I -O -B`, `-I -B -W error` (`0 B` stderr, `PYCACHE=0`) + `audit-check` (Rule 11 CLI invocation).
   - Commit cleanly on `feat/orthtriad-qsi-gate-p441` (do NOT push yet — wait for blinded R16 council first).

## Deliverables
1. Clean local commit on `feat/orthtriad-qsi-gate-p441` in `$HOME/Projects/wc-opti` (`dirty=0`, `PYCACHE=0`).
2. Save closure receipt to `$HOME/Projects/expedition/scratch/HALO_WAVE2_R16_FIX_RECEIPT.md` with exact commit SHA, changed files + SHA-256s, test parity counts, and exact Modal re-run commands for both `flagship1-wave2` (reusing persisted data dir) and `coentry2-wave2`.
3. Final turn (`SOP-17`): send `post_message` (`<=8L`, `<=1,500 B`) starting with `@coordinator [done]` containing commit SHA, test counts, receipt path + SHA-256, and call `swarm_wait` in the same turn.
