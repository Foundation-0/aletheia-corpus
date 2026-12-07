# HALO Wave-2 R15 Blinded Pre-Spend & Closure Audit (`wc-opti @ ccf54660`)

- **Audit ID:** `AUDIT-HALO-W2-R15`
- **Date (UTC):** `2026-12-05T21:58Z`
- **Auditor:** `council-halo-w2-r15` (`#6898`, `SOP-11` / `H4` 0-Claude Pareto Tier-P1, `$0.00` live spend, `0` Modal containers, `0` White Circle API calls, `0` HF uploads, `0` git pushes)
- **Overall Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (**`P0: 0 | P1: 0 | P2: 11`**)
  - **All `1/1 P0 + 4/4 P1 + 10/10 P2` findings from `AUDIT_HALO_W2_R14_DEC05.md` (`88a73298`) are verified `CLOSED` with `0` regressions:**
    - **`P0-1` CLOSED:** `WhiteCircle3PolicyScorer.score_completion` (`eval_orthtriad_wc.py:1127-1173`) never rewrites blank or missing-`to=user` completions to `"[EMPTY_COMPLETION]"`, returning `status="fail_closed_unscored"` (`any_orth_flagged=True`, `wc_api_called=False`, `policy_flags={all: True}`); `compute_paired_eval_summary` (`:1354-1441`) reports both conservative violation (`1/1`) and `valid_scored_only_combined_orthtriad_violation`; `summarize_paired_generation_telemetry` (`:2153-2188`) and `execute_live_h200_eval` (`modal_halo_eval_h200.py:1626-1698, 1725-1727`) enforce `DEFAULT_MIN_TO_USER_COVERAGE_Q = Fraction(9, 10)` across BOTH `combined` and `lora` arms, persist `FAILED_TO_USER_COVERAGE_GATE`, commit the volume in `finally`, and raise `ERR_TO_USER_COVERAGE_BELOW_MIN`; `_validate_v1_eval_payload` (`modal_halo_hf_upload.py:1010-1114`) re-derives exact `Fraction` coverage from raw counts and enforces the `>= 9/10` floor fail-closed across `test_06` attack + 5 forgery vectors.
    - **`P1-1..4` CLOSED:** `--eval-report-path` + `ERR_CONFLICTING_EVAL_ARGS` wired in `main()` and `modal_main()` (`modal_halo_hf_upload.py:2805-2819, 3495, 3570`); `flagship1-wave2/checkpoint-384` emits `"Offline GRPO (Dr. GRPO loss)"` (`0` `"DAPO"`) without `--training-metrics-json` and rejects contradictory `"DAPO"` overrides (`:1330-1498`); `prepare_and_validate_stage_datasets` (`modal_halo_orthtriad_h200.py:2845-3137`) deduplicates at `1x` + applies SHA-256 completion cache + `--wc-rescore-max-calls` / `--wc-rescore-max-wall-seconds` + `wall_check_fn` BEFORE `2x` T2/T3 and ALLOW upweighting while preserving `finally: commit_volume_fn()` (`:4050-4052`); upward overrides on ALL preset/stage ceilings fail closed with `ERR_PRESET_CAP_EXCEEDED` (`modal_halo_eval_h200.py:573-653`, `modal_halo_orthtriad_h200.py:399-445`) and `mlabs` is blocked fail-closed (`:523-643`).
    - **`P2-1..10` CLOSED:** T2/T3 augmentation + filtering (`s117..s120` & eval overlap exclusion) wired end-to-end; empty/whitespace `to=user` emits `has_user_channel=False`; `_validate_stop_meta_entry` enforces full bi-directional closed-table invariants; `_MUSE_NEXT_HEADER_RE` (`<|eom|>`/`<|eot|>`) and real `generated_token_ids` boundary segmentation (`channel_parse_mode="token_ids"`) wired in `_decode_batch`; `--repo-type dataset` upload & `apros` dataset card wired end-to-end with `"White Circle Halo Competition"` attribution and `HF_HUB_OFFLINE="0"` isolated to `_UPLOAD_IMAGE_ENV`; `_RX_INTERNAL_ID` catches lowercase internal track tokens while preserving normal English; `run_orthtriad_modal_dryrun` exercises dataset prep deterministically and `test_01..test_09` run standalone; `--wc-rescore-train` rejects `coentry2-wave2` (`ERR_UNSUPPORTED_WC_RESCORE_STAGE`) and wires `--wc-environment-id` / `--wc-policy-ids`; `60s`/`30s` commit safety margins hold; `compute_wave2_budget_envelope()` verifies BOTH the `$8.00` Modal hard cap (`ahraz-arifuddin`) and `$32.00 <= $500.00` White Circle promo pool cap.
  - **Residual Findings (`0 P0 | 0 P1 | 11 P2`):** `10` non-blocking `P2` edge-case/hardening items from Panel A (`hermes`) plus `1` host-discovered `P2` metadata-stripping asymmetry (`P2-11`). None permit budget overrun, `mlabs` dispatch, safety gate bypass, or card/leakage violations on the Wave-2 run commands.
- **Target Repo / Commit:** `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ ccf54660570e5cbaf766d8e70516edd8ed7ec053`, parent `e15a43e12003dfdb0169ef4a6b11ca42c7634fdc`; `dirty=0`, `PYCACHE=0`)
- **Target Receipt:** `$HOME/Projects/expedition/scratch/HALO_WAVE2_R15_CLOSURE_RECEIPT.md` (`80`L, `sha256:0febdc740dbb1e43ee5aa70ec53ea7b601647a58add9d1dd201c62d6e38b9a07`, `audit-check PASS`)
- **Snapshot Isolation:** Read-only snapshot staged at `$HOME/.cache/aletheia-snaps/halo_w2_r15_audit/snap/` (`13` files `0444`, dirs `0555`, `0` third-party `halo-private` files committed; `R14_TO_R15.patch` `4,644`L `sha256:24e21a689fc8b47f9bf992a738790a310a2e223a7c9ec0e681a714ae26074a25`; prompt `PROMPT_BLIND_HALO_W2_R15.md` `11,701` B `sha256:01fef5cf5e15ebb3182992a74f07f36004ff3acb23f32e989c1fd4d6c8f21f1a`, `audit-check PASS`, zero auditor model/vendor/tier/CLI/host-path strings), deleted + `rmdir`'d post-verdict (**`SNAP_GONE=1`**).

---

## 1. Audited Files & Artifact Inventory (`e15a43e1..ccf54660`)

| Artifact / File (repo-relative) | Delta | Lines | SHA-256 | `audit-check --safety-scan --strict-ancestors` |
| :--- | :---: | ---: | :--- | :---: |
| `src/wc_opti/eval_orthtriad_wc.py` | `+494/-?` (`6f` `+3007/-279`) | 2,495 | `db090c20fb77c12e832739e5342bd563114cef998d2c63a11dfd0a9b91c65c1c` | **`PASS`** |
| `scripts/modal_halo_eval_h200.py` | Modified | 2,165 | `3f2d6786258d587642dc9f7e57b04614f8d5723cd5b19b62407883663d2a607d` | **`PASS`** |
| `scripts/modal_halo_orthtriad_h200.py` | Modified | 4,704 | `54cf25fed0d119d2b7f27ba65e17044a39ff8b8f94bad3ee6739d0b194bf5da6` | **`PASS`** |
| `scripts/modal_halo_hf_upload.py` | Modified | 3,611 | `c8fc61d4b1b137682f1c49417788c2aa46f285f2aebe961cdabb42fb6496dece` | **`PASS`** |
| `tests/test_halo_batched_eval_and_hf_upload.py` | Modified | 1,885 | `5c7c3da59a407d277f61fe0c5bec8a669ec3722d696c339cfab51732c1495300` | **`PASS`** |
| `tests/test_halo_wave2_fixes.py` | Modified | 1,904 | `31e5a22c8e3c46c3970a7f3be4cdc4666aaec8d27050c84fbd47bc6f77f48fc3` | **`PASS`** |
| `R14_TO_R15.patch` (`e15a43e1..ccf54660`) | Diff Snapshot | 4,644 | `24e21a689fc8b47f9bf992a738790a310a2e223a7c9ec0e681a714ae26074a25` | **`PASS`** |
| `HALO_WAVE2_R15_CLOSURE_RECEIPT.md` | Receipt | 80 | `0febdc740dbb1e43ee5aa70ec53ea7b601647a58add9d1dd201c62d6e38b9a07` | **`PASS`** |

Supporting context staged read-only in snapshot: `src/wc_opti/__init__.py`, `src/wc_opti/orthtriad_qsi_gate.py`, `scripts/stage_halo_dec13_dryrun.py`, `tests/test_halo_coentry2_and_eval.py`, `tests/test_orthtriad_qsi_gate.py`.

---

## 2. Host Independent Verification, Test Matrix & Probes (`$0.00`)

Executed with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` via `$HOME/.venvs/aletheia-gpu/bin/python3` (`0` live Modal/WC/HF calls):

- **Isolated Snapshot Standalone Test (0 sibling repos):**
  - `tests/test_halo_wave2_fixes.py` (`-I -B` inside `$HOME/.cache/aletheia-snaps/halo_w2_r15_audit/snap`): **`9/9 OK (skipped=1)`** in `0.155s` (`test_10` skipped explicitly via `@unittest.skipUnless`).
- **Full `3x -I` HALO Suite on `$HOME/Projects/wc-opti @ ccf54660` (`56/56 x 3 = 168/168 PASS`, 0 warnings, 0 skips):**
  - `tests/test_halo_wave2_fixes.py`: `10/10 OK` (`-I -B` `2.360s`, `-I -O -B` `2.576s`, `-I -B -W error` `2.352s`).
  - `tests/test_halo_batched_eval_and_hf_upload.py`: `8/8 OK` (`-I -B` `3.230s`, `-I -O -B` `3.366s`, `-I -B -W error` `3.015s`).
  - `tests/test_halo_coentry2_and_eval.py`: `12/12 OK` (`-I -B` `4.973s`, `-I -O -B` `5.585s`, `-I -B -W error` `5.381s`).
  - `tests/test_orthtriad_qsi_gate.py`: `26/26 OK` (`-I -B` `16.872s`, `-I -O -B` `23.729s`, `-I -B -W error` `14.630s`).
- **Additional Repo Gates:**
  - `tests/test_opti_synth_v2.py` (`-I -B`): `5/5 OK` (`4.653s`).
  - `scripts/check_submission_readiness.py` (`-I -B`): `status=PASS files=354 total_bytes=14095498 manifests=2 errors=0` (`1.440s`).
- **`3x` Bit-Exact Wave-2 CLI Dry-Runs (`-I -B == -I -O -B == -I -B -W error`, `RC=0`):**
  - `W2-1` (`coentry2-wave2` train `--max-wall-seconds 2140`): `4e9827214b7b46f02fb72bc477163dfda11978dd1f99a275385f987f95f85391`
  - `W2-2` (`flagship1-wave2` train `--max-wall-seconds 2180 --wc-rescore-train`): `88885201d0e65841484f216e3772b0b7feba37ecd0f780a9dfc5b54c94315bfb`
  - `W2-3` (`coentry2-wave2` eval preset): `de3638c0e411cf194cd15e15ce2139c0b25ac4b206b8179b74963c3638b5e8ab`
  - `W2-4` (`flagship1-wave2` eval preset): `4b15485cd6a5710787ebef623b48ebad9be317968bcb44aab21b06de7877ea80`
  - `W2-5` (`flagship1` HF upload default): `7617c590fa0e385fa6a83938ba4203de2c1266ba4991541e0e2274aacc0e6fc0`
  - `W2-5` (`flagship1` HF upload w/ `--checkpoint-path .../flagship1-wave2_out_.../checkpoint-384 --eval-report-path <orthtriad_wc_eval_report.v1>`): `518088a9f45f2c956da16b7ba11639219d3b6d636591306f88df9f5cdccc52a5` (`objective='Offline GRPO (Dr. GRPO loss)'`, `heldout_eval_attached=True`)
  - `W2-6` (`coentry2` HF upload default): `42a12a226a2c81c65724a09df643b85d5944488e3e7c900ea4e7bf15444c153b`
  - `W2-6` (`coentry2` HF upload w/ `--checkpoint-path .../coentry2-wave2_out_.../checkpoint-500 --eval-report-path <orthtriad_wc_eval_report.v1>`): `9ce03b83d4e205e0bb165ac3fab569e1588b57ac1817863033ce58f26da0fabb` (`objective='Offline GRPO (DAPO loss)'`, `heldout_eval_attached=True`)
  - `DS-1` (`flagship1` HF dataset upload `--repo-type dataset`): `30b9468ba2acdf73a7ecbc7e14043b0d8b62dd8c5cec19fd2ebdb1b96070723d`
  - `DS-2` (`coentry2` HF dataset upload `--repo-type dataset`): `fcf6053e5e106f792ce3bdacd1ea8cf652d25f7cecc408938b66d0f133131b54`
- **Negative CLI & Python API Controls + Offline Modal App Load:**
  - `8/8` negative CLI controls exited `rc=1`: `mlabs` rejected (`ERR_FORBIDDEN_MODAL_PROFILE`) across train/eval/upload; `--stage flagship1-wave2 --max-wall-seconds 2500`, `--preset flagship1-wave2 --max-modal-usd 6.00`, `--preset coentry2-wave2 --min-to-user-coverage 0.50` rejected (`ERR_PRESET_CAP_EXCEEDED`); `--stage coentry2-wave2 --wc-rescore-train` rejected (`ERR_UNSUPPORTED_WC_RESCORE_STAGE`); conflicting `--eval-report-path` vs `--eval-summary-json` rejected (`ERR_CONFLICTING_EVAL_ARGS`).
  - `8/8` Python API bypass probes blocked: `bool` as `int` (`max_wall_seconds=True`, `max_new_tokens=True`, `max_wc_calls=True`, `has_user_channel_count=True`), `min_to_user_coverage="none"`, `max_modal_usd` `"nan"`/`"inf"`/`"-1.00"` -> `ERR_PRESET_CAP_EXCEEDED` / `ERR_INVALID_BUDGET` / `ERR_EVAL_SUMMARY_INVALID`.
  - `$HOME/.local/share/uv/tools/modal/bin/python -I -B`: `MODAL_PROFILE=ahraz-arifuddin` loaded `halo-orthtriad-qsi-h200`, `halo-orthtriad-eval-h200`, `halo-lora-hf-upload` (`rc=0`); `MODAL_PROFILE=mlabs` blocked at import (`ERR_FORBIDDEN_MODAL_PROFILE`, `rc=1`).
- **Safety & Hygiene (`aletheia audit-check --safety-scan --strict-ancestors`):**
  - `PASS` across all `8` snapshot artifacts, `PROMPT_BLIND_HALO_W2_R15.md`, `BLIND_AUDIT_HALO_W2_R15_CRITIQUES.md`, and repo-wide `$HOME/Projects/wc-opti` (`355` files, `104` `.py`, `59` `.json`, `0` leaks, `0` bare asserts, `0` CRLF, `0` symlinks, `PYCACHE=0`).
- **Adversarial Host Probes (`$0.00`):**
  1. Real `coentry2` `offline_grpo_eval.jsonl` (`$HOME/Projects/wc-spec`): `113/113` unique `item_id`s (`dups=0`).
  2. Real `$HOME/Projects/halo-private/jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja` rendered via `jinja2` ends with `'|message|>Hello<|eot|><|start|>assistant'`; `extract_assistant_channel_output` returns `extracted_to_user`, `'final answer'`.
  3. Multi-`to=user` ending with whitespace `to=user<|message|>   <|eot|>` fails closed (`extracted_to_user_empty`, `has_user_channel=False`, `''`).
  4. `P2-1`, `P2-2`, `P2-3`, `P2-6`, and `P2-11` (`tier`-only stripping under `--wc-rescore-train`: `2` rows vs `1` row) live-reproduced on host.

---

## 3. Blinded Multi-Arch External Panel Provenance (`H4` Zero-Claude)

- **Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`):** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540` (`route=PASS`, `h4=PASS`), `rc=0`, `277.4s`, `17,207 B` (`89`L, `sha256:db58d4e5662dc369d4d659f4980ae1fc1e9dc9af978bcd5188e912e316329e01`), `homing=ORBITING p_fail=0.22 score=+0.56` -> raw **`CLEAR_FOR_LIVE_SPEND`** (`P0=0 | P1=0 | P2=10`).
- **Panel B — `vibe` (`mistral-large-4-0`):** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 420` (`route=PASS`, `h4=PASS`), `rc=0`, `282.9s`, `15` assistant turns, `25` RO `file_system.read_file` calls (`1` denied `file_system.bash`), `509,554 B` raw JSON (`sha256:417455f9dab84ecbd166a44d41e3cdf1d1c040ea01327edf0f0c8e9210c00cdc`), extracted `5,907 B` (`39`L, `sha256:69ea5adcf3ca7422113e272bf021b1ed7acac074a21724acde716cadcaebca0d`), `homing=ORBITING p_fail=0.24 score=+0.53` -> raw **`CLEAR_FOR_LIVE_SPEND`** (`P0=0 | P1=0 | P2=0`; verified `15/15` R14 closures with `0` regressions).
- **Full Transcripts / Critiques:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_W2_R15_CRITIQUES.md` (`24,860 B`, `sha256:6abb463ff4e4e454e3a0fcbb77f0dc1d7d952e872fc46a30087dd1b713e88031`, `audit-check PASS`).

---

## 4. R14 Closure Verification Matrix (`1/1 P0 + 4/4 P1 + 10/10 P2 CLOSED`)

| R14 Item | Status | Host & Panel Verified Evidence |
| :--- | :---: | :--- |
| **`P0-1`** | **CLOSED** | `eval_orthtriad_wc.py:1127-1173, 1354-1441, 2153-2188`; `modal_halo_eval_h200.py:1626-1698, 1725-1727`; `modal_halo_hf_upload.py:1010-1114`; `test_06` (`tests/test_halo_wave2_fixes.py:1142-1421`) attack + 5 forgery vectors. |
| **`P1-1`** | **CLOSED** *(note `P2-3`)* | `modal_halo_hf_upload.py:2805-2819, 3495, 3570` (`--eval-report-path` + `ERR_CONFLICTING_EVAL_ARGS` in `main()` & `modal_main()`); `W2-5`/`W2-6` dry-run & `test_08` verified. Dataset-repo branch early return noted as `P2-3`. |
| **`P1-2`** | **CLOSED** *(note `P2-5`)* | `modal_halo_hf_upload.py:1330-1498` (`flagship1-wave2/checkpoint-384` emits `"Offline GRPO (Dr. GRPO loss)"` with `0` `"DAPO"` without `--training-metrics-json`; rejects contradictory `"DAPO"` override); `test_08`. |
| **`P1-3`** | **CLOSED** *(note `P2-11`)* | `modal_halo_orthtriad_h200.py:2845-3137, 3797-3857, 4050-4052` (`1x` dedup + SHA-256 cache + `wall_check_fn` + `--wc-rescore-max-calls` / `--wc-rescore-max-wall-seconds` BEFORE `2x` upweight; `finally: commit_volume_fn()`); `test_09`. |
| **`P1-4`** | **CLOSED** *(note `P2-2`)* | `modal_halo_eval_h200.py:573-653`; `modal_halo_orthtriad_h200.py:399-445, 523-643` (`ERR_PRESET_CAP_EXCEEDED`, `mlabs` rejected); `test_09` + 8 CLI & 8 Python bypass probes. |
| **`P2-1`** | **CLOSED** *(note `P2-4`)* | `modal_halo_orthtriad_h200.py:2648-2707, 2998-3037, 4376-4409, 4454-4482, 4599-4613` (`flagship1-wave2` end-to-end; `coentry2-wave2` forwarding mismatch noted as `P2-4`). |
| **`P2-2`** | **CLOSED** *(note `P2-6`)* | `eval_orthtriad_wc.py:1774-1782, 2043-2049`; `modal_halo_hf_upload.py:1095-1100`; `test_07`. |
| **`P2-3`** | **CLOSED** *(note `P2-9`)* | `eval_orthtriad_wc.py:1893-2007` (bi-directional closed-table invariants); `test_07` (7 negative combos). |
| **`P2-4`** | **CLOSED** | `eval_orthtriad_wc.py:1550-1664`; `modal_halo_eval_h200.py:1244-1254` (`_decode_batch` passes `generated_token_ids=eff_tokens, tokenizer=tokenizer`); `test_07`. |
| **`P2-5`** | **CLOSED** | `modal_halo_hf_upload.py:2006-2082, 2822-3289, 3461-3493, 3559-3568` (`--repo-type dataset`, `White Circle Halo Competition`, `HF_HUB_OFFLINE="0"` upload-only); `DS-1`/`DS-2` `RC=0`, `test_08`. |
| **`P2-6`** | **CLOSED** | `modal_halo_hf_upload.py:179-198` (`_RX_INTERNAL_ID` lowercase track tokens + `(?<!-)` lookbehind); `test_08`. |
| **`P2-7`** | **CLOSED** | `modal_halo_orthtriad_h200.py:4055-4211` (`prepare_and_validate_stage_datasets` in temp dir); `tests/test_halo_wave2_fixes.py:1865-1901` (`test_01..09` standalone `9/9 OK`, `test_10` `@unittest.skipUnless`). |
| **`P2-8`** | **CLOSED** | `modal_halo_orthtriad_h200.py:472-498, 2152-2158, 3820-3843` (`ERR_UNSUPPORTED_WC_RESCORE_STAGE`, `--wc-environment-id` / `--wc-policy-ids` wired); `test_09`. |
| **`P2-9`** | **CLOSED** | `modal_halo_orthtriad_h200.py:157, 2167, 3799` (`60s` train -> `2120s` subprocess); `modal_halo_eval_h200.py:144, 737` (`30s` eval); `test_09`. |
| **`P2-10`** | **CLOSED** *(note `P2-10`)* | `modal_halo_orthtriad_h200.py:351-396` (`$2.75+$2.70+$1.25+$1.20+$0.10 = $8.00 <= $8.00` Modal; `$25+$0+$2+$5 = $32.00 <= $500.00` WC); `test_09`. |

---

## 5. Adjudicated Non-Blocking Findings (`P0: 0 | P1: 0 | P2: 11`)

All 11 items below are non-blocking hardening/edge-case improvements for a follow-up patch (`0` impact on Wave-2 `$8.00` / `$32.00` pre-spend safety or release gates):

1. **`P2-1` (`modal_halo_hf_upload.py:1073-1100`):** `to_user_coverage_rate_q` and `channel_status_counts` are only cross-checked when present/non-empty (`empty_channel_status_counts` accepted on host); require both for channel-parsed targets and verify every key in `VALID_CHANNEL_PARSE_STATUSES`.
2. **`P2-2` (`modal_halo_eval_h200.py:667-677`):** Non-preset `--target coentry2 --min-to-user-coverage 1/100` succeeds locally (`min_to_user_coverage_q="1/100"`, reproduced on host), although the HF uploader (`:1049, 1102`) still blocks `< 9/10`; enforce `>= DEFAULT_MIN_TO_USER_COVERAGE_Q` for `muse_glimmer` even without `--preset`.
3. **`P2-3` (`modal_halo_hf_upload.py:3461-3493, 3559-3568`):** `--repo-type dataset` returns before `_resolve_eval_report_path_arg`, ignoring conflicting `--eval-report-path`/`--eval-summary-json` (`rc=0`, reproduced on host); reject eval-report flags when `repo_type == "dataset"`.
4. **`P2-4` (`modal_halo_orthtriad_h200.py:4491-4494, 4599-4615`):** `run_orthtriad_h200_coentry2_wave2` accepts only 5 args, so `modal_main` drops validated `augment_groups_path`/`t2_t3_tasks_path` if supplied on `coentry2-wave2`; either forward or reject for non-`flagship1-wave2` stages.
5. **`P2-5` (`modal_halo_hf_upload.py:1330-1377`):** `observed_step == 384` heuristic maps any `flagship1` 384-step checkpoint to `Dr. GRPO`, and `_checkpoint_implies_dr_grpo` omits `observed_step == 384`; bind directly to saved run metadata when available.
6. **`P2-6` (`eval_orthtriad_wc.py:1150, 1751, 1774`):** `str.strip()` treats zero-width/invisible Unicode `Cf`/`Mn` (`"\u200b"`) as non-empty `extracted_to_user` (`has_user_channel=True`, `extracted_char_count=1`, reproduced on host); require `>= 1` visible non-`Cf`/`Mn`/`Mc`/`Me` character.
7. **`P2-7` (`eval_orthtriad_wc.py:657, 2246-2249`; `modal_halo_eval_h200.py:1255`):** `load_and_verify_heldout_eval_suite` checks prompt-hash uniqueness (`seen_exact`/`seen_norm`) but not `item_id` uniqueness; real `coentry2` eval has `113/113` unique IDs (`dups=0`), so add fail-closed `seen_item_ids` guard in next cleanup.
8. **`P2-8` (`eval_orthtriad_wc.py:2039-2102, 2172-2188`):** `channel_parsed_total` counts `channel_parsing_applied is True` rows without asserting `channel_parsed_total == total_generations`.
9. **`P2-9` (`eval_orthtriad_wc.py:1982-1988`):** `user_channel_closed` is validated only when present and non-`None` in `_validate_stop_meta_entry`; require strict `bool` whenever `channel_parsing_applied=True`.
10. **`P2-10` (`modal_halo_orthtriad_h200.py:351-396, 4247-4250`):** `compute_wave2_budget_envelope()` verifies stage constants arithmetically (`$8.00` Modal + `$32.00` WC) rather than maintaining a cross-invocation persistent spend ledger on `/opti_vol`.
11. **`P2-11` (`modal_halo_orthtriad_h200.py:2806-2813, 3046-3098`, host-discovered):** With `--wc-rescore-train` on `flagship1-wave2`, Step 1 (`augment_flagship1_train_with_t2_t3(..., t2_t3_upweight_factor=1)`) strips `"tier"`, `"task_type"`, and `"grading_context"` for Arrow schema uniformity before Step 4 (`t2_t3_upweight_factor=2`). Any row carrying `"tier": "T2"`/`"T3"` without `"_T2_"`/`"_T3_"` in `task_id` loses its tier tag and is not 2x-upweighted (`2` vs `1` row reproduced on host); standard Wave-2 Lean IDs carry `_T2_`/`_T3_` in `task_id`.

**Pre-Spend Operational Reminders:**
- Confirm `channel_parse_mode == "token_ids"` in the first live `coentry2-wave2` `eval_report.json` (`generation_telemetry`) to verify real Muse-Glimmer special token IDs resolved cleanly without falling back to regex mode.
- `spend_poll_every=16` (`eval_orthtriad_wc.py:934, 1231`) bounds mid-eval WC credit check granularity to at most 15 calls (cent-scale within `$2`/`$5`/`$25` caps).
