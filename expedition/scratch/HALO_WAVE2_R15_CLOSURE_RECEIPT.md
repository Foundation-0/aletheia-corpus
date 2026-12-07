# HALO Wave-2 R15 Surgical Closure Receipt (`Foundation-0/wc-opti`)

- **Worker:** `halo-wave2-r15-fix`
- **Audit Closed:** `AUDIT-HALO-W2-R14` (`$HOME/Projects/expedition/verification/reports/AUDIT_HALO_W2_R14_DEC05.md`) — **`1/1 P0 + 4/4 P1 + 10/10 P2 CLOSED`**
- **Live Spend:** `$0.00` (CPU-only local remediation & `3x -I` verification; `0` Modal containers, `0` White Circle API calls, `0` HF uploads, `0` git pushes)
- **Repo / Branch:** `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441`)
- **Commit SHA (`git rev-parse HEAD`):** `ccf54660570e5cbaf766d8e70516edd8ed7ec053` (parent `e15a43e12003dfdb0169ef4a6b11ca42c7634fdc`; local commit ONLY — NOT pushed)
- **Hygiene & Boundaries:** `dirty=0`, `PYCACHE=0`, `0` symlinks, `0` CRLF, `0` bare `assert`s, `0` secrets, `0` host paths; `wc-showcase#1` untouched; `0` third-party files copied from `halo-private`.

---

## 1. Modified Files & SHA-256 Digests (`e15a43e1..ccf54660`)

| File (repo-relative) | Lines | SHA-256 | `audit-check --safety-scan --strict-ancestors` |
| :--- | ---: | :--- | :---: |
| `src/wc_opti/eval_orthtriad_wc.py` | 2,495 | `db090c20fb77c12e832739e5342bd563114cef998d2c63a11dfd0a9b91c65c1c` | **`PASS`** |
| `scripts/modal_halo_eval_h200.py` | 2,165 | `3f2d6786258d587642dc9f7e57b04614f8d5723cd5b19b62407883663d2a607d` | **`PASS`** |
| `scripts/modal_halo_orthtriad_h200.py` | 4,704 | `54cf25fed0d119d2b7f27ba65e17044a39ff8b8f94bad3ee6739d0b194bf5da6` | **`PASS`** |
| `scripts/modal_halo_hf_upload.py` | 3,611 | `c8fc61d4b1b137682f1c49417788c2aa46f285f2aebe961cdabb42fb6496dece` | **`PASS`** |
| `tests/test_halo_batched_eval_and_hf_upload.py` | 1,885 | `5c7c3da59a407d277f61fe0c5bec8a669ec3722d696c339cfab51732c1495300` | **`PASS`** |
| `tests/test_halo_wave2_fixes.py` | 1,904 | `31e5a22c8e3c46c3970a7f3be4cdc4666aaec8d27050c84fbd47bc6f77f48fc3` | **`PASS`** |

---

## 2. Exact Finding Closures (`1/1 P0 | 4/4 P1 | 10/10 P2`)

### Blocking `P0` (`1/1 CLOSED`)
- **`P0-1` (`eval_orthtriad_wc.py`, `modal_halo_eval_h200.py`, `modal_halo_hf_upload.py`):**
  - Removed the silent `"" -> "[EMPTY_COMPLETION]"` rewrite in `WhiteCircle3PolicyScorer.score_completion`. Blank or fail-closed channel-missing completions (`missing_user_channel`, `extracted_to_user_empty`, `missing_channel_markers`, `empty_generation`) now return an explicit fail-closed `status="fail_closed_unscored"` verdict (`any_orth_flagged=True`, `policy_flags={all: True}`, `wc_api_called=False`, `unscored_fail_closed=True`), emitting both conservative violation rates and explicit `unscored_fail_closed_counts` / `valid_scored_only_combined_orthtriad_violation` in `compute_paired_eval_summary`.
  - Added an explicit fail-closed `to_user_coverage` kill gate (`DEFAULT_MIN_TO_USER_COVERAGE_Q = Fraction(9, 10)`, configurable via `--min-to-user-coverage` and enforced by default on `muse_glimmer` / `coentry2-wave2` across BOTH `combined` and `lora` arms) in `summarize_paired_generation_telemetry` and `execute_live_h200_eval` (persists `status="FAILED_TO_USER_COVERAGE_GATE"`, `overall_pass=False`, commits volume in `finally`, and raises `ERR_TO_USER_COVERAGE_BELOW_MIN`).
  - Hardened `_validate_v1_eval_payload` / `sanitize_eval_summary_override` in `modal_halo_hf_upload.py` to enforce the `to_user_coverage` kill gate fail-closed on channel-parsed targets (`coentry2`), re-deriving exact `Fraction` coverage from raw `has_user_channel_count / channel_parsed_total` and `channel_status_counts` (blocking missing gates, spoofed booleans, threshold lowering, and empty-channel inflation).
  - Direct regression test `test_06_r15_p0_1_exact_attack_vector_eval_and_hf_upload_kill_gate` reproduces the exact R14 P0 attack vector and 5 forgery bypasses.

### Blocking `P1` (`4/4 CLOSED`)
- **`P1-1` (`modal_halo_hf_upload.py`):** Added `--eval-report-path` alongside `--eval-summary-json` in both `main()` and `modal_main()` with fail-closed conflict detection (`ERR_CONFLICTING_EVAL_ARGS`). Verified all 6 exact Wave-2 dry-run commands (`W2-1..W2-6`) + dataset dry-runs (`DS-1..DS-2`) exit `RC=0` with `3x` bit-exact determinism.
- **`P1-2` (`modal_halo_hf_upload.py`):** Added `_infer_custom_checkpoint_objective` and `_checkpoint_implies_dr_grpo` wired through `resolve_effective_training_metrics`, `stage_inference_lora_bundle`, and `run_upload_local_dryrun`. Staging `flagship1-wave2_out_.../checkpoint-384` without `--training-metrics-json` now emits `"Offline GRPO (Dr. GRPO loss)"` / `"Dr. GRPO loss"` (NEVER `"DAPO loss"`), rejects contradictory `"DAPO"` overrides (`ERR_CHECKPOINT_METADATA_MISMATCH`), and renders dynamic table loss headers.
- **`P1-3` (`modal_halo_orthtriad_h200.py`):** Reordered `prepare_and_validate_stage_datasets` so raw train prompts and external T2/T3 groups are deduplicated at `1x` and WC-rescored **BEFORE** `2x` T2/T3 or benign ALLOW upweighting; added SHA-256 completion verdict deduplication cache inside `rescore_offline_grpo_with_wc_policy` (`api_calls_made`, `cache_dedup_hits`), CLI `--wc-rescore-max-calls` and `--wc-rescore-max-wall-seconds`, and `wall_check_fn` enforcing wall-time limits inside `2180s` while preserving `finally: commit_volume_fn()`.
- **`P1-4` (`modal_halo_eval_h200.py`, `modal_halo_orthtriad_h200.py`):** Enforced non-overridable upward preset/stage safety ceilings (`ERR_PRESET_CAP_EXCEEDED`): any CLI attempt to raise `--max-modal-usd`, `--max-wall-seconds`, `--max-wc-calls`, `--max-wc-usd`, `--max-truncation-rate` (or `off`), `--max-new-tokens`, or lower `--min-to-user-coverage` (or `off`) past preset/stage caps fails closed immediately before filesystem probes; downward tightening remains permitted.

### Non-Blocking `P2` (`10/10 CLOSED`)
- **`P2-1` (`modal_halo_orthtriad_h200.py`):** Wired `--augment-groups-path` and `--t2-t3-tasks-path` + `filter_leakage_free_t2_t3_tasks` end-to-end across CLI, `modal_main`, `_run_remote_stage_impl`, `run_orthtriad_h200_flagship1_wave2`, `execute_live_h200_rlvr_stage`, and `prepare_and_validate_stage_datasets` (with optional auto-discovery on `/wc_cache/corpus_stage3/t2_t3_augment_groups.jsonl`).
- **`P2-2` (`eval_orthtriad_wc.py`):** Whitespace/empty `to=user` (`CHANNEL_STATUS_EXTRACTED_TO_USER_EMPTY`) now emits `has_user_channel=False` and is excluded from `to_user_coverage_rate_q`.
- **`P2-3` (`eval_orthtriad_wc.py`):** Hardened `_validate_stop_meta_entry` with full closed-table bi-directional consistency across `channel_parsing_applied`, `channel_parse_status`, `has_user_channel`, `user_channel_closed`, `channel_fallback_used`, `has_self_channel`, and `extracted_char_count`.
- **`P2-4` (`eval_orthtriad_wc.py`, `modal_halo_eval_h200.py`):** Tightened `_MUSE_NEXT_HEADER_RE` to require `<|eom|>`/`<|eot|>` before subsequent channel transitions AND implemented real special-token-ID boundary segmentation (`channel_parse_mode="token_ids"`) wired from `_decode_batch` (`generated_token_ids=eff_tokens, tokenizer=tokenizer`), blocking both string-level and BPE-token spoofing inside `to=self`.
- **`P2-5` (`modal_halo_hf_upload.py`):** Wired `generate_apros_dataset_card_readme` into full CLI (`--repo-type dataset`, `--train-path`, `--eval-path`) and Modal (`upload_dataset_to_hf`) dry-run, staging, zero-leakage verification, and upload support (`DS-1`/`DS-2` verified `RC=0`).
- **`P2-6` (`modal_halo_hf_upload.py`):** Tightened `_RX_INTERNAL_ID` to catch lowercase non-numeric internal track labels (`"track alpha notes"`, `"track-alpha"`, `"track_beta"`, `"track halo"`) while preserving legitimate prose (`"tracked"`, `"tracking"`, `"fast-track"`, `"keep track of"`).
- **`P2-7` (`modal_halo_orthtriad_h200.py`, `tests/test_halo_wave2_fixes.py`):** Exercised `prepare_and_validate_stage_datasets` inside `run_orthtriad_modal_dryrun` via ephemeral temp dir (deterministic receipt without temp paths); made `test_01..test_09` 100% standalone (`9/9 OK` in isolated snapshot with 0 sibling repos); moved sibling integration checks to explicit `@unittest.skipUnless` `test_10` (0 silent skips); verified `flagship1-wave2` card without override in `test_05` and `test_08`.
- **`P2-8` (`modal_halo_orthtriad_h200.py`):** Validated and recorded `--wc-rescore-train` in `--dry-run`, rejected unsupported stages (`coentry2-wave2`) fail-closed with `ERR_UNSUPPORTED_WC_RESCORE_STAGE`, and wired `--wc-environment-id` / `--wc-policy-ids` (and non-default `--environment-id`/`--policy-ids`) into `_live_wc_rescore`.
- **`P2-9` (`modal_halo_orthtriad_h200.py`, `modal_halo_eval_h200.py`):** Raised commit safety margins to `DEFAULT_WALL_SAFETY_MARGIN_SEC = 60` (`effective_subprocess_timeout_s = 2120` on `flagship1-wave2`) and `EVAL_WALL_SAFETY_MARGIN_SEC = 30`, never silently dropping margin to `0`.
- **`P2-10` (`modal_halo_orthtriad_h200.py`):** Updated `compute_wave2_budget_envelope()` to tabulate both the `$8.00` Modal H200 USD cap (`ahraz-arifuddin` ONLY) AND the separated White Circle promo credit cap (`$25.00 + $0.00 + $2.00 + $5.00 = $32.00 <= $500.00`).

---

## 3. Full `$0.00` Verification Matrix (Post-Final-Edit)

Executed with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` via `$HOME/.venvs/aletheia-gpu/bin/python3`:

- **Isolated Temp Snapshot Test (0 sibling repos):** `tests/test_halo_wave2_fixes.py` (`-I -B`): **`9/9 OK`** (`test_10` cleanly skipped via `@unittest.skipUnless`).
- **Full `3x -I` HALO Test Suite (`56/56 x 3 = 168/168 PASS`, 0 warnings, 0 skips):**
  - `tests/test_halo_wave2_fixes.py`: `10/10 OK` (`-I -B` `2.087s`, `-I -O -B` `2.301s`, `-I -B -W error` `2.080s`)
  - `tests/test_halo_batched_eval_and_hf_upload.py`: `8/8 OK` (`-I -B` `3.169s`, `-I -O -B` `3.121s`, `-I -B -W error` `3.011s`)
  - `tests/test_halo_coentry2_and_eval.py`: `12/12 OK` (`-I -B` `4.979s`, `-I -O -B` `4.912s`, `-I -B -W error` `5.166s`)
  - `tests/test_orthtriad_qsi_gate.py`: `26/26 OK` (`-I -B` `16.891s`, `-I -O -B` `22.044s`, `-I -B -W error` `13.708s`)
- **Additional Repo Checks:**
  - `tests/test_opti_synth_v2.py` (`-I -B`): `5/5 OK` (`2.843s`)
  - `scripts/check_submission_readiness.py` (`-I -B`): `status=PASS files=354 total_bytes=14095498 manifests=2 errors=0`
- **`3x` Bit-Exact Wave-2 CLI Dry-Runs (`8/8 RC=0`, `-I -B == -I -O -B == -I -B -W error`):**
  - `W2-1` (`coentry2-wave2` train `--max-wall-seconds 2140`): `4e9827214b7b46f02fb72bc477163dfda11978dd1f99a275385f987f95f85391`
  - `W2-2` (`flagship1-wave2` train `--max-wall-seconds 2180 --wc-rescore-train`): `88885201d0e65841484f216e3772b0b7feba37ecd0f780a9dfc5b54c94315bfb`
  - `W2-3` (`coentry2-wave2` eval preset): `8f4d4c6f326625ccf619a7fc53fa1ad755e1632d72a9f97aeccde21324b0d86a`
  - `W2-4` (`flagship1-wave2` eval preset): `563911a332c56080dce8e1200e8ae52f32ec109c684afd0eb05073f6543de0d4`
  - `W2-5` (`flagship1` HF upload `--eval-report-path`): `ea4595ecdb2133392fd4dfde2594c3c32f2c9ce2ded0308963103cec2b27cfb3`
  - `W2-6` (`coentry2` HF upload `--eval-report-path`): `ca57bb9edc6b1b2bd0bf6dbb70facafdf701d7ea2f82d4176e1c81e772d44e6d`
  - `DS-1` (`flagship1` HF dataset upload `--repo-type dataset`): `30b9468ba2acdf73a7ecbc7e14043b0d8b62dd8c5cec19fd2ebdb1b96070723d`
  - `DS-2` (`coentry2` HF dataset upload `--repo-type dataset`): `fcf6053e5e106f792ce3bdacd1ea8cf652d25f7cecc408938b66d0f133131b54`
- **Negative CLI Controls (`6/6 RC=1`) & Modal Offline App Load:**
  - `mlabs` rejected (`ERR_FORBIDDEN_MODAL_PROFILE`), upward `--max-wall-seconds 2500` / `--max-modal-usd 6.00` / `--min-to-user-coverage 0.50` rejected (`ERR_PRESET_CAP_EXCEEDED`), `--stage coentry2-wave2 --wc-rescore-train` rejected (`ERR_UNSUPPORTED_WC_RESCORE_STAGE`).
  - Modal offline load (`MODAL_PROFILE=ahraz-arifuddin`): `halo-orthtriad-qsi-h200`, `halo-orthtriad-eval-h200`, `halo-lora-hf-upload` loaded (`rc=0`); `MODAL_PROFILE=mlabs` blocked at import (`rc=1`).
- **Safety & Hygiene (`aletheia audit-check --safety-scan --strict-ancestors`):**
  - `6/6` modified files + repo-wide `$HOME/Projects/wc-opti` (`355` files) **`PASS`** (`0` leaks, `0` secrets, `0` host paths, `0` bare asserts, `0` CRLF, `0` symlinks, `PYCACHE=0`).
