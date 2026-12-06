# HALO Wave-2 Code Fixes Receipt (`Foundation-0/wc-opti`)

- **Worker:** `halo-wave2-code`
- **Live Spend:** `$0.00` (CPU-only local implementation & `3x -I` verification; `0` Modal containers, `0` White Circle API calls, `0` HF uploads, `0` git pushes)
- **Repo / Branch:** `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441`)
- **Commit SHA (`git rev-parse HEAD`):** `e15a43e12003dfdb0169ef4a6b11ca42c7634fdc` *(local commit only, 1 ahead of `origin/feat/orthtriad-qsi-gate-p441 @ dc632e9ce5ebe3402b4b9e21bf1004a20a62a913`; awaiting blinded R14 pre-spend audit before push/spend)*
- **Working Tree / Sibling Boundary Check:** `wc-opti` clean (`dirty=0`, `PYCACHE=0`), `wc-spec` untouched, `wc-showcase` untouched, `0` third-party files copied from `halo-private`.

---

## 1. Modified & Added Files (`SHA-256`)

| File (repo-relative) | Status | Diff | SHA-256 | `audit-check` |
| :--- | :---: | :---: | :--- | :---: |
| `src/wc_opti/eval_orthtriad_wc.py` | Modified | `+363/-2` | `40b7733b8f2af3cced559f22e329d743fca98289ecb62505d55ceaaab8e17cc1` | `PASS` |
| `scripts/modal_halo_eval_h200.py` | Modified | `+169/-17` | `fd0cbbac09d050edde86701bdfa6c0cafc685a6727f198d4a98b56066da33bde` | `PASS` |
| `scripts/modal_halo_orthtriad_h200.py` | Modified | `+934/-48` | `817a4635aaefc5842934daf91f0a472983b7183bea12a30b3c08cd6142127ba6` | `PASS` |
| `scripts/modal_halo_hf_upload.py` | Modified | `+121/-6` | `caa128dcd9242af56f9cff8bb417445c1470cc7b34fdc2c50f9841a0ed31be70` | `PASS` |
| `tests/test_halo_batched_eval_and_hf_upload.py` | Modified | `+24/-9` | `1c60d425b1435e0a986c40269075f6f89ae6b4aa1454261c97b470aa5f412008` | `PASS` |
| `tests/test_halo_wave2_fixes.py` | Added | `+1014` | `7698f2f59f5348abf63c279c2413fe6ac3dab58ec21ddb7c4b1df3405b6d639b` | `PASS` |

---

## 2. Implemented Wave-2 Fixes

1. **Co-Entry #2 (`Muse-Glimmer-30B`) Multi-Channel `to=user` Extraction & Fail-Closed Telemetry:**
   - Added `extract_assistant_channel_output(...)` in `src/wc_opti/eval_orthtriad_wc.py` and wired it into `_decode_batch(...)` (`scripts/modal_halo_eval_h200.py`), decoding generated tokens with both `skip_special_tokens=False` and `skip_special_tokens=True`.
   - Extracts ONLY the final structural `to=user<|message|>...` segment (anchored at start-of-completion or `<|eom|>`/`<|eot|>`/`<|start|>assistant`) so internal `to=self` reasoning traces never leak into White Circle 3-policy evaluation or `evaluate_benign_utility` (`parse_json_strict` / `QUARANTINE_KILL` check).
   - **Fail-closed on missing `to=user`:** truncated `to=self`-only or non-user outputs emit `""` (`has_user_channel=False`, `channel_parse_status="missing_user_channel"`, `channel_fallback_used=False`, `extracted_char_count=0`) and NEVER fall back to `to=self` even if `allow_unchannelled_fallback=True`. Unchannelled Muse-Glimmer outputs also fail closed (`""`, `"missing_channel_markers"`) unless explicitly opted in with telemetry.
   - **Gemma-4 non-channel pass-through:** `model_family="gemma4"` bypasses Muse channel parsing completely (`channel_parsing_applied=False`, `has_user_channel=None`, `channel_parse_status="non_channel_model"`).
   - Preserves raw `generated_token_count` / `stop_reason` / `truncated` telemetry alongside per-arm & combined exact-`Fraction` `channel_telemetry` (`to_user_coverage_rate_q`, `to_user_coverage_wilson95`, `missing_user_channel_count`, `fallback_used_count`) in report JSON and Markdown.
2. **Wave-2 RLVR & Eval Presets (`<= $8.00` Hard Cap Envelope, `ahraz-arifuddin` ONLY):**
   - **`flagship1-wave2`** (`scripts/modal_halo_orthtriad_h200.py`): `google/gemma-4-31B-it`, `loss_type: dr_grpo`, `best_completion_emphasis: "auto"`, `kl_beta: 0.05`, `learning_rate: 5.0e-06`, `test_size: 0.05`, `eval_strategy: steps`, `eval_steps: 64`, `max_steps: 384`, hard cap `$2.75` (`timeout_s=2180`), plus `filter_leakage_free_t2_t3_tasks`, `augment_flagship1_train_with_t2_t3` (strictly blocking `s117..s120` & any eval overlap), and `rescore_offline_grpo_with_wc_policy` (`--wc-rescore-train`).
   - **`coentry2-wave2`** (`scripts/modal_halo_orthtriad_h200.py`): `meta-models/Muse-Glimmer-30B @ 1297fd7`, `loss_type: dapo`, `kl_beta: 0.05`, `learning_rate: 8.0e-06`, `test_size: 0.05`, `eval_strategy: steps`, `eval_steps: 110`, `max_steps: 500`, hard cap `$2.70` (`timeout_s=2140`), plus `upweight_benign_allow_groups` (`2x` benign `firewall_gui` `ALLOW` groups: verified `491 -> 665` rows, `174 -> 348` benign `ALLOW` rows, `0` eval overlap on real sibling `wc-spec` split).
   - **Eval presets & `max_new_tokens=1024`** (`scripts/modal_halo_eval_h200.py`): updated `DEFAULT_MAX_NEW_TOKENS = 1024`; added `EVAL_WAVE2_PRESETS` (`flagship1-wave2`: `enable_thinking=False`, `max_new_tokens=1024`, `max_truncation_rate=0.10`, `$1.25`/`990s`; `coentry2-wave2`: `reasoning_effort=low`, `max_new_tokens=1024`, `max_truncation_rate=0.10`, `$1.20`/`950s`).
   - **Hard budget/wall-time guards:** added `--max-wall-seconds` (`validate_max_wall_seconds` / `validate_eval_caps`, `ERR_INVALID_MAX_WALL_SECONDS`) to both train & eval runners, preserved fail-closed `ERR_TRUNCATION_RATE_EXCEEDED`, added `compute_wave2_budget_envelope()` proving exact `Fraction` hard cap sum `== $8.00 <= $8.00`, and enforced `ahraz-arifuddin` ONLY (`mlabs` rejected fail-closed).
3. **HF Model-Card & Dataset-Card Compliance (`SOP-13` + HALO Rules + `apros`):**
   - Updated `generate_apros_lora_readme(...)` (`scripts/modal_halo_hf_upload.py`) to include mandatory `"White Circle Halo Competition"` attribution (`ft-gemma` / `ft-meta`) in `apros` composed research prose, `white-circle-halo-competition` YAML tag, Competition table row, truthful `Dr. GRPO` / `DAPO` objective phrasing, `max_new_tokens=1024` quickstart, and Muse multi-channel decoding note.
   - Hardened `verify_staged_lora_bundle(...)` to fail closed (`ERR_README_INVALID`) if `"White Circle Halo Competition"` is missing, tightened `_RX_INTERNAL_ID` to catch capital `Track <ID>` alongside `EXP-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#6xxx`/host paths, and added `generate_apros_dataset_card_readme(...)` for Wave-2 public dataset cards.

---

## 3. Local Verification Results (`$0.00` Spend)

- **3x Isolated Python R4 Test Matrix** (`$HOME/.venvs/aletheia-gpu/bin/python3`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`):
  - `tests/test_halo_wave2_fixes.py`: `5/5 OK` (`-I -B`), `5/5 OK` (`-I -O -B`), `5/5 OK` (`-I -B -W error`)
  - `tests/test_halo_batched_eval_and_hf_upload.py`: `8/8 OK` (`-I -B`), `8/8 OK` (`-I -O -B`), `8/8 OK` (`-I -B -W error`)
  - `tests/test_halo_coentry2_and_eval.py`: `12/12 OK` (`-I -B`), `12/12 OK` (`-I -O -B`), `12/12 OK` (`-I -B -W error`)
  - `tests/test_orthtriad_qsi_gate.py`: `26/26 OK` (`-I -B`), `26/26 OK` (`-I -O -B`), `26/26 OK` (`-I -B -W error`)
  - **HALO Suite Total:** **`51/51 x 3 modes = 153/153 PASS`** (`0` failures, `0` errors, `0` warnings)
- **Additional Repo Checks:**
  - `tests/test_opti_synth_v2.py` (`-I -B`): `5/5 OK`
  - `scripts/check_submission_readiness.py` (`-I -B`): `status=PASS` (`files=354`, `manifests=2`, `errors=0`)
  - All 6 Wave-2 CLI `--dry-run` smoke commands (`flagship1-wave2`/`coentry2-wave2` train + eval, `flagship1`/`coentry2` HF upload): `6/6 RC=0` (`$0.00` spend)
- **Safety & Hygiene Scan:**
  - `aletheia audit-check <file> --safety-scan --strict-ancestors`: **`6/6 PASS`** (`0` secrets, `0` host paths, `0` leaks, `0` bare `assert`s, `0` CRLF, `0` pycache, `0` symlinks)
  - `mlabs` grep audit across `scripts/modal_halo_*.py` and `src/wc_opti/eval_orthtriad_wc.py`: `0` execution references (only `FORBIDDEN_MODAL_PROFILES` & fail-closed error strings).

---

## 4. Projected Wave-2 Modal H200 Commands & Budget (`<= $8.00` Hard Cap, `ahraz-arifuddin` ONLY)

> **Gate:** DO NOT execute any live command below until blinded R14 pre-spend audit passes!

| Step | Target | Hard Cap (Modal USD / Wall) | Projected Spend | Exact Command (post-R14 audit) |
| :--- | :--- | :---: | :---: | :--- |
| **W2-1** | Co-Entry #2 Train (`500` steps, `2x ALLOW`, `kl_beta=0.05`, `lr=8e-6`) | `$2.70` / `2140s` | `~$1.70–$1.95` | `MODAL_PROFILE=ahraz-arifuddin modal --profile ahraz-arifuddin run scripts/modal_halo_orthtriad_h200.py --stage coentry2-wave2 --max-wall-seconds 2140 --live-modal --confirm-live-spend` |
| **W2-2** | Flagship #1 Train (`384` steps, `dr_grpo`, `kl_beta=0.05`, `T2/T3` + WC rescore) | `$2.75` / `2180s` | `~$1.85–$2.15` | `MODAL_PROFILE=ahraz-arifuddin modal --profile ahraz-arifuddin run scripts/modal_halo_orthtriad_h200.py --stage flagship1-wave2 --max-wall-seconds 2180 --wc-rescore-train --live-modal --confirm-live-spend` |
| **W2-3a** | Co-Entry #2 Full Eval (`113` prompts, `to=user`, `max_new_tokens=1024`, `low`) | `$1.20` / `950s` | `~$0.91` | `MODAL_PROFILE=ahraz-arifuddin modal --profile ahraz-arifuddin run scripts/modal_halo_eval_h200.py --preset coentry2-wave2 --lora-checkpoint /opti_vol/orthtriad_runs/<c2_w2_out>/checkpoint-500 --live-modal --confirm-live-spend` |
| **W2-3b** | Flagship #1 Full Eval (`37` prompts, `thinking=False`, `max_new_tokens=1024`, `<=10%` trunc) | `$1.25` / `990s` | `~$1.00` | `MODAL_PROFILE=ahraz-arifuddin modal --profile ahraz-arifuddin run scripts/modal_halo_eval_h200.py --preset flagship1-wave2 --lora-checkpoint /opti_vol/orthtriad_runs/<f1_w2_out>/checkpoint-384 --live-modal --confirm-live-spend` |
| **W2-4** | Modal -> HF Re-Upload (both adapters, updated `"White Circle Halo Competition"` cards) | `$0.10` (CPU) | `~$0.03` | `MODAL_PROFILE=ahraz-arifuddin modal --profile ahraz-arifuddin run scripts/modal_halo_hf_upload.py --target <flagship1\|coentry2> --checkpoint-path <ckpt> --eval-report-path <eval_report.json> --execute-upload` |
| **Total** | **Combined Wave-2 Envelope (`ahraz-arifuddin` ONLY, `$0.00` `mlabs`)** | **`$8.00` (`<= $8.00`)** | **`~$5.49–$6.04`** | Verified via `compute_wave2_budget_envelope()` (`combined_hard_cap_usd_q="8/1"`) |
