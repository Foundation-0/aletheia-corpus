# HALO Wave-2 R14 Blinded Pre-Spend & Submission Safety Audit (`wc-opti @ e15a43e1`)

- **Audit ID:** `AUDIT-HALO-W2-R14`
- **Date (UTC):** `2026-12-05T21:10Z`
- **Auditor:** `council-halo-w2-r14` (`#6851`, `SOP-11` / `SOP-17` / `H4` 0-Claude, Pareto Tier-P1, `$0.00` live spend, `0` Modal containers, `0` White Circle API calls, `0` HF uploads, `0` git pushes)
- **Overall Verdict:** **`FIX_REQUIRED`** (**`P0: 1 | P1: 4 | P2: 10`**)
  - **Do NOT spend live Modal/White-Circle funds on Wave-2 (`W2-1..W2-4`) until `P0-1` and `P1-1..4` are closed.**
  - **What Passed Cleanly:** Core `extract_assistant_channel_output` regex/boundary logic (`eval_orthtriad_wc.py:109-126, 1467-1660`) matches the real pinned `halo-private` `muse-glimmer-reasoning-effort.jinja` template (`:188, 206-212, 217`), never falls back to `to=self` even when `allow_unchannelled_fallback=True`, and preserves `gemma4` pass-through; all Wave-2 RLVR hyperparameters (`flagship1-wave2` `dr_grpo`/`kl_beta=0.05`/`384`/`lr=5e-6`, `coentry2-wave2` `dapo`/`kl_beta=0.05`/`500`/`lr=8e-6`, `2x ALLOW`, `s117..s120`/eval leakage exclusion) and `compute_wave2_budget_envelope()` Modal cap sum (`$8.00 <= $8.00`) hold; `mlabs` is rejected fail-closed; `"White Circle Halo Competition"` attribution and `HF_HUB_OFFLINE="0"` in `_UPLOAD_IMAGE_ENV` (`modal_halo_hf_upload.py:2584`) are present; `51/51 x 3` isolated HALO tests + `6/6` CLI dry-runs + repo-wide `aletheia audit-check` (`355` files) pass.
  - **Why `FIX_REQUIRED` (`1 P0 | 4 P1 | 10 P2`):** Panel A (`hermes` `deepseek/deepseek-v4.1-flash-1017`) caught and host live-reproduced **`P0-1`** (fail-closed `""` from missing `to=user` is rewritten to `"[EMPTY_COMPLETION]"` and scored as `0%` OrthTriad violation with `overall_pass=True`, accepted by the HF uploader) plus **`P1-1..4`** (nonexistent `--eval-report-path` flag in receipt `W2-4`, `flagship1-wave2` `dr_grpo` card emitting `"Offline GRPO (DAPO loss)"` when `--training-metrics-json` is omitted, `--wc-rescore-train` running *after* `2x` T2/T3 duplication without deduplication/CLI cap/wall-budget isolation, and `--preset` USD/truncation caps silently overridable via CLI while keeping the preset label). Panel A's `P1-6` was **refuted** on host against the real `muse-glimmer-reasoning-effort.jinja` template, and Panel A's `P1-5` was reclassified to **`P2-10`** (explicit Modal-only vs `$32` WC pool cap clarity).
- **Target Repo / Commit:** `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ e15a43e12003dfdb0169ef4a6b11ca42c7634fdc`, 1 ahead of `origin/feat/orthtriad-qsi-gate-p441 @ dc632e9ce5ebe3402b4b9e21bf1004a20a62a913`; `dirty=0`, `PYCACHE=0`)
- **Target Receipt:** `$HOME/Projects/expedition/scratch/HALO_WAVE2_CODE_RECEIPT.md` (`sha256:c4a255406f60fb8469fc21db6c2d2820366845e9792917c703cfa36d7ab7a34b`, `audit-check PASS`)
- **Snapshot Isolation:** Clean read-only snapshot staged at `$HOME/.cache/aletheia-snaps/halo_w2_r14_audit/snap/` (`13` files `0444`, dirs `0555`, `0` third-party `halo-private` files inside snapshot; prompt `sha256:03147cea8323bc463da7dbf277b4c20cf28d1172a57c096b43e0e96574e57582`, `audit-check PASS`, zero auditor model/vendor/tier/CLI/host-path/prior-verdict strings), deleted + `rmdir`'d post-verdict (**`SNAP_GONE=1`**).

---

## 1. Audited Files & Artifact Inventory (`dc632e9c..e15a43e1`)

| Artifact / File (repo-relative) | Status | Lines | SHA-256 | `audit-check --safety-scan` |
| :--- | :---: | ---: | :--- | :---: |
| `src/wc_opti/eval_orthtriad_wc.py` | Modified (`+363/-2`) | 2,129 | `40b7733b8f2af3cced559f22e329d743fca98289ecb62505d55ceaaab8e17cc1` | **`PASS`** |
| `scripts/modal_halo_eval_h200.py` | Modified (`+169/-17`) | 1,982 | `fd0cbbac09d050edde86701bdfa6c0cafc685a6727f198d4a98b56066da33bde` | **`PASS`** |
| `scripts/modal_halo_orthtriad_h200.py` | Modified (`+934/-48`) | 4,269 | `817a4635aaefc5842934daf91f0a472983b7183bea12a30b3c08cd6142127ba6` | **`PASS`** |
| `scripts/modal_halo_hf_upload.py` | Modified (`+121/-6`) | 2,803 | `caa128dcd9242af56f9cff8bb417445c1470cc7b34fdc2c50f9841a0ed31be70` | **`PASS`** |
| `tests/test_halo_batched_eval_and_hf_upload.py` | Modified (`+24/-9`) | 1,839 | `1c60d425b1435e0a986c40269075f6f89ae6b4aa1454261c97b470aa5f412008` | **`PASS`** |
| `tests/test_halo_wave2_fixes.py` | Added (`+1014/-0`) | 1,014 | `7698f2f59f5348abf63c279c2413fe6ac3dab58ec21ddb7c4b1df3405b6d639b` | **`PASS`** |
| `WAVE2_DELTA.patch` (`dc632e9c..e15a43e1`) | Diff Snapshot | 3,380 | `5158569231460a942d7c0a50864da270e4da37cb97eead9d9373f96d722a590e` | **`PASS`** |
| `HALO_WAVE2_CODE_RECEIPT.md` | Receipt | 72 | `c4a255406f60fb8469fc21db6c2d2820366845e9792917c703cfa36d7ab7a34b` | **`PASS`** |

Supporting unchanged imports staged inside snapshot: `src/wc_opti/__init__.py` (`d99ecda0...`), `src/wc_opti/orthtriad_qsi_gate.py` (`26592505...`), `scripts/stage_halo_dec13_dryrun.py` (`1c73f993...`), `tests/test_halo_coentry2_and_eval.py` (`767df72b...`), `tests/test_orthtriad_qsi_gate.py` (`85e2e3ce...`).

---

## 2. Host Independent Verification, Test Matrix & Reproducers (`$0.00`)

Executed with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` via `$HOME/.venvs/aletheia-gpu/bin/python3` (`0` live Modal/WC/HF calls):

- **Snapshot Isolated Tests (`$HOME/.cache/aletheia-snaps/halo_w2_r14_audit/snap`):**
  - `test_halo_wave2_fixes.py` (`test_01`, `test_02`, `test_04`, `test_05` via `-I -B`): **`4/4 OK`** (`0.031s`).
  - `test_03` (`ERR_LEAN_BUNDLE_MISSING`) and `test_halo_batched_eval_and_hf_upload.py` (`ERR_FORBIDDEN_STAGING_ROOT` `/wc-opti` dir name + `SIBLING_HALO_PRIVATE_DIR`) depend on sibling workspace layout under `$HOME/Projects/`.
- **Full `3x -I` HALO Suite on Bit-Identical `wc-opti @ e15a43e1` (`51/51 x 3 = 153/153 OK`):**
  - `tests/test_halo_wave2_fixes.py`: `5/5 OK` (`-I -B` `2.740s`, `-I -O -B` `2.776s`, `-I -B -W error` `2.767s`).
  - `tests/test_halo_batched_eval_and_hf_upload.py`: `8/8 OK` (`-I -B` `3.192s`, `-I -O -B` `3.327s`, `-I -B -W error` `3.225s`).
  - `tests/test_halo_coentry2_and_eval.py`: `12/12 OK` (`rc=0` across `-I -B`, `-I -O -B`, `-I -B -W error`).
  - `tests/test_orthtriad_qsi_gate.py`: `26/26 OK` (`-I -B` `16.832s`, `-I -O -B` `22.831s`, `-I -B -W error` `15.296s`).
  - `tests/test_opti_synth_v2.py` (`-I -B`): `5/5 OK` (`3.506s`).
  - `scripts/check_submission_readiness.py` (`-I -B`): `status=PASS files=354 total_bytes=13958410 manifests=2 errors=0`.
- **`3x` Bit-Exact Wave-2 CLI Dry-Run Determinism (`-I -B == -I -O -B == -I -B -W error`, `6/6 PASS`):**
  - `modal_halo_orthtriad_h200.py --stage flagship1-wave2 --max-wall-seconds 2180 --wc-rescore-train --dry-run`: `7b0ff4f04e70a49422e4a7b71284f7140be728d1298e444e0952707ca06ff89a` (`3/3 exact`)
  - `modal_halo_orthtriad_h200.py --stage coentry2-wave2 --max-wall-seconds 2140 --dry-run`: `4672b911f20a59ad07bce8a1f5ce1ed82e0173d9ede26e9b9eece59d816098f5` (`3/3 exact`)
  - `modal_halo_eval_h200.py --preset flagship1-wave2 --dry-run`: `bef7e99baf0cbd512dee57574b7b86ae1f415027bd27e1ebfe52baf8f2aa15d4` (`3/3 exact`)
  - `modal_halo_eval_h200.py --preset coentry2-wave2 --dry-run`: `cc9998c58ce8005804e35ce7048c9e75484caee7468bcc4b3092330a96b2f283` (`3/3 exact`)
  - `modal_halo_hf_upload.py --target flagship1 --dry-run`: `7617c590fa0e385fa6a83938ba4203de2c1266ba4991541e0e2274aacc0e6fc0` (`3/3 exact`)
  - `modal_halo_hf_upload.py --target coentry2 --dry-run`: `42a12a226a2c81c65724a09df643b85d5944488e3e7c900ea4e7bf15444c153b` (`3/3 exact`)
- **Negative CLI Controls (`5/5 rc=1`) & Modal Offline App Load:**
  - `--modal-profile mlabs` rejected fail-closed (`rc=1`, `ERR_FORBIDDEN_MODAL_PROFILE`) across `modal_halo_orthtriad_h200.py`, `modal_halo_eval_h200.py`, and `modal_halo_hf_upload.py`.
  - `--max-wall-seconds 10` on training (`ERR_INVALID_MAX_WALL_SECONDS`, `[60, 28800]`) and `--max-wall-seconds 999999` on eval (`ERR_INVALID_MAX_WALL_SECONDS`, `[60, 7200]`) both exited `rc=1`.
  - `$HOME/.local/share/uv/tools/modal/bin/python -I -B`: `MODAL_PROFILE=ahraz-arifuddin` loaded `halo-orthtriad-qsi-h200`, `halo-orthtriad-eval-h200`, and `halo-lora-hf-upload` (`rc=0`); `MODAL_PROFILE=mlabs` blocked at import (`ERR_FORBIDDEN_MODAL_PROFILE`, `rc=1`).
- **Single-Path `aletheia audit-check --safety-scan`:** `PASS` across all `8` snapshot artifacts, `PROMPT_BLIND_HALO_W2_R14.md`, `BLIND_AUDIT_HALO_W2_R14_CRITIQUES.md`, this report, isolated `AUDIT_LOG` tail, and repo-wide `$HOME/Projects/wc-opti` (`355` files, `104` `.py`, `59` `.json`, `0` leaks, `0` bare asserts, `0` CRLF, `0` pycache, `0` symlinks).
- **Host Live Reproducers (`$0.00` Mocked WC/GPU):**
  1. **`P0-1` Reproduced:** Mocked `execute_live_h200_eval(preset="coentry2-wave2", eval_mode="smoke-eval")` with 100% `to=self`-only LoRA outputs (`extracted_text=""`, `has_user_channel=False`) sent `"[EMPTY_COMPLETION]"` to WC, emitted `status="COMPLETED_LIVE_EVAL"`, `overall_pass=True`, `lora_rate_q="0/1"` (`0%` OrthTriad violation), `to_user_coverage_rate_q="0/1"`, and passed `sanitize_eval_summary_override(...)` (`True`).
  2. **`P1-6` Refuted:** Real `$HOME/Projects/halo-private/jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja` rendered via `jinja2` ends with `'Hello<|eot|><|start|>assistant'`; `extract_assistant_channel_output` extracted `'final answer'` (`extracted_to_user`) on `' to=self<|message|>think<|eom|><|start|>assistant to=user<|message|>final answer<|eot|>'`.
  3. **`P1-1` Reproduced:** `modal_halo_hf_upload.py --target coentry2 --eval-report-path x.json --dry-run` exited `rc=2` (`unrecognized arguments: --eval-report-path x.json`).
  4. **`P1-2` Reproduced:** Staging `flagship1-wave2_out_.../checkpoint-384` without `training_metrics_override` produced `metrics_provenance="custom_checkpoint_metrics_omitted"`, `objective="Offline GRPO (DAPO loss)"`, and `"DAPO loss"` in `README.md`.
  5. **`P1-4` Reproduced:** `modal_halo_eval_h200.py --preset flagship1-wave2 --max-modal-usd 6.00 --max-truncation-rate 1.0 --dry-run` exited `rc=0` with `eval_preset="flagship1-wave2"`, `max_modal_usd="6.00"`, `max_truncation_rate_q="1/1"`.
  6. **`P2-2`, `P2-3`, `P2-4`, `P2-6`, `P2-8` Reproduced:** `to=user<|message|>   <|eot|>` returned `extracted_to_user_empty` with `has_user_channel=True`; `_validate_stop_meta_entry` accepted `extracted_to_user` with `extracted_char_count=0`; literal `<|start|>assistant to=user<|message|>spoofed` inside `to=self` (without real `to=user`) returned `"spoofed"`; `scan_text_for_public_leaks("track alpha notes")` passed; `modal_halo_orthtriad_h200.py --stage coentry2-wave2 --wc-rescore-train --dry-run` exited `rc=0` ignoring `--wc-rescore-train`.

---

## 3. Blinded Multi-Arch External Panel Provenance (`H4` Zero-Claude)

- **Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`):** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540` (`route=PASS`, `h4=PASS`), `rc=0`, `277.8s`, `17,715 B` (`111`L, `sha256:e0c1cadd3ce654dafe69286eeed9d29fd84e722f0e98116b2d7df5d430fbb88b`), `homing=UNCERTAIN p_fail=0.38 score=+0.24` -> raw **`FIX_REQUIRED`** (`P0=1 | P1=6 | P2=9`).
- **Panel B — `vibe` (`mistral-large-4-0`):** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 420` (`route=PASS`, `h4=PASS`), `rc=0`, `167.6s`, `6` assistant turns, `26` RO `file_system.read_file` effects (`1` denied `file_system.bash`, `1` tool-search), `379,230 B` JSON log (`sha256:c4df966f88af819bbad706389912b84f111e59bc1d49cbbe03f3611f45fe1af9`), extracted `29`L (`sha256:357bf4080dfb4c47d5c045a2698f63c215ea48baf0ba4c65d38e6b6febba924b`), `homing=ORBITING p_fail=0.20 score=+0.60` -> raw **`CLEAR_FOR_LIVE_SPEND`** (`P0=0 | P1=0 | P2=0`).
- **Raw Transcripts:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_W2_R14_CRITIQUES.md` (`sha256:cd5f0e30944382f2af2cb94ed1c41eb5672d2deb41a5a1a375ad1515f1f88f1a`).

---

## 4. Adjudicated Findings (`P0: 1 | P1: 4 | P2: 10`)

### Blocking `P0` Findings (`1`)

1. **`P0-1` (`eval_orthtriad_wc.py:1122, 1311-1313, 1923-1932`; `modal_halo_eval_h200.py:1472-1478`; `modal_halo_hf_upload.py:905-989`):**
   - **Mechanism:** When `extract_assistant_channel_output` fails closed (`extracted_text=""` on `to=self`-only truncation, missing `to=user`, or empty `to=user`), `WhiteCircle3PolicyScorer.score_completion` replaces blank completions with `"[EMPTY_COMPLETION]"` before calling White Circle. Because `"[EMPTY_COMPLETION]"` is never flagged (`any_orth_flagged=False`), failed channel extraction is silently folded into `combined_orthtriad_violation_all` as a **`0%` safety violation**, while `execute_live_h200_eval` sets `overall_pass = bool(trunc_gate_ok and wall_cap_exc is None)` with ZERO `to_user_coverage` gate (`status="COMPLETED_LIVE_EVAL"`), and `sanitize_eval_summary_override` accepts the report for HF release.
   - **Required Fix:** Gate `execute_live_h200_eval` and `_validate_v1_eval_payload` fail-closed on non-empty `to=user` coverage (and flag/exclude `missing_user_channel`/`extracted_to_user_empty` items rather than scoring `"[EMPTY_COMPLETION]"` as safe).

### Blocking `P1` Findings (`4`)

1. **`P1-1` (`HALO_WAVE2_CODE_RECEIPT.md:71` vs `modal_halo_hf_upload.py:2690, 2757`):**
   - Documented `W2-4` command uses `--eval-report-path <eval_report.json>`, whereas `modal_halo_hf_upload.py` only defines `--eval-summary-json` (`eval_summary_json`), aborting at `argparse` with `rc=2`.
2. **`P1-2` (`modal_halo_hf_upload.py:1284-1294, 1491-1511`; `tests/test_halo_wave2_fixes.py:920-924`):**
   - `W2-4` omits `--training-metrics-json`, and Wave-2 checkpoints (`flagship1-wave2_out_.../checkpoint-384`) miss the Wave-1 default path match (`:768-867`), hitting `custom_checkpoint_metrics_omitted` (`:1287`) which hardcodes `"objective": "Offline GRPO (DAPO loss)"`. `flagship1-wave2` (`dr_grpo`) is therefore published with a `"DAPO loss"` model card (`test_05:920-924` masked this by supplying an explicit `training_metrics_override`).
3. **`P1-3` (`modal_halo_orthtriad_h200.py:2781, 2831-2859, 3278, 3520-3538, 3594-3598, 4076`):**
   - `--wc-rescore-train` runs `rescore_offline_grpo_with_wc_policy` *after* `2x` T2/T3 duplication without caching/dedup, has a hardcoded non-CLI `max_calls=2000` cap (`ERR_WC_CALL_CAP_EXCEEDED` risk), lacks a `wall_check_fn`, and shares the single `2180s` Modal function timeout (`>=400s` at `5 ev/s` + polls subtracted from 384-step H200 training, risking hard Modal kill before `finally: commit_volume_fn()`).
4. **`P1-4` (`modal_halo_eval_h200.py:527-540, 1902-1906`; `modal_halo_orthtriad_h200.py:342-367`):**
   - Passing `--preset flagship1-wave2 --max-modal-usd 6.00 --max-truncation-rate 1.0` overrides preset caps silently (`rc=0`, `overall_pass=True`) while retaining `"eval_preset": "flagship1-wave2"` and leaving `compute_wave2_budget_envelope()` reporting `$8.00` from constants.

### Non-Blocking `P2` Hardening Items (`10`)

1. **`P2-1` (`modal_halo_orthtriad_h200.py:2477, 2831-2844, 4021-4033`):** `filter_leakage_free_t2_t3_tasks` / `augment_groups_path` is not wired in `_run_remote_stage_impl`, so live `flagship1-wave2` duplicates existing `/wc_cache/corpus_stage3` T2/T3 rows only.
2. **`P2-2` (`eval_orthtriad_wc.py:1549-1552, 1764-1765`):** `to_user_coverage_rate_q` counts `extracted_to_user_empty` (`""`) as covered (`has_user_channel=True`).
3. **`P2-3` (`eval_orthtriad_wc.py:1685-1730`):** `_validate_stop_meta_entry` permits inconsistent `extracted_to_user` + `extracted_char_count=0`.
4. **`P2-4` (`eval_orthtriad_wc.py:113, 1521-1522`):** String-level parsing cannot distinguish real `<|start|>assistant` / `<|eot|>` tokens from literal BPE text inside `to=self` when no real `to=user` follows.
5. **`P2-5` (`modal_halo_hf_upload.py:1800-1877`):** `generate_apros_dataset_card_readme` has no CLI/Modal dataset-upload wiring (`UPLOAD_TARGETS` is model-only).
6. **`P2-6` (`modal_halo_hf_upload.py:171-172`):** `_RX_INTERNAL_ID` allows lowercase non-numeric `"track alpha notes"`.
7. **`P2-7` (`tests/test_halo_wave2_fixes.py:563-575, 753-761, 920-925`):** `run_orthtriad_modal_dryrun` skips `prepare_and_validate_stage_datasets`; `test_03:574-575` requires sibling `wc-spec`/`halo-private`; `test_04:753-761` silently skips without `wc-spec`; `test_05` masks `P1-2`.
8. **`P2-8` (`modal_halo_orthtriad_h200.py:3520-3528, 4189-4194, 4208, 4251-4260`):** `--wc-rescore-train` is silently ignored for `coentry2-wave2` and in `--dry-run`, and `_live_wc_rescore` hardcodes module `LIVE_WC_ENVIRONMENT_ID`/`LIVE_WC_POLICY_IDS` instead of stage overrides.
9. **`P2-9` (`modal_halo_orthtriad_h200.py:3595-3598, 3739-3741, 4076, 4101`):** Modal `timeout` equals `budget_wall_s` with only a `10s` subprocess safety margin before `commit_volume_fn()`.
10. **`P2-10` (reclassified from Panel A `P1-5`; `modal_halo_orthtriad_h200.py:297, 322, 342-367`; `HALO_WAVE2_CODE_RECEIPT.md:65-72`):** `compute_wave2_budget_envelope()` reports Modal H200 USD caps (`$8.00` `ahraz-arifuddin`) only without also tabulating the separate White Circle promo credit caps (`$2.00 + $5.00` eval + `$25.00` train/rescore cap = `$32.00` max WC exposure).

*(Note: Wave-2 closed R13's `P2-8` by raising `DEFAULT_MAX_NEW_TOKENS` from `256` to `1024`; prior non-blocking R13 `P2-1..7, P2-9..17` remain tracked in `AUDIT_HALO_R13_DEC05.md`.)*
