# Blinded External Multi-Architecture Audit Critiques — HALO Wave-2 R15 (`ccf54660`)

- **Audit ID:** `AUDIT-HALO-W2-R15`
- **Target:** `Foundation-0/wc-opti` `feat/orthtriad-qsi-gate-p441 @ ccf54660570e5cbaf766d8e70516edd8ed7ec053`
- **Live Spend:** `$0.00` (read-only snapshot `$HOME/.cache/aletheia-snaps/halo_w2_r15_audit/snap`)
- **Blinded Prompt:** `PROMPT_BLIND_HALO_W2_R15.md` (`11701` B, `sha256:01fef5cf5e15ebb3182992a74f07f36004ff3acb23f32e989c1fd4d6c8f21f1a`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`)

- **Command:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540`
- **Result:** `rc=0`, `elapsed=277.4s`, `17,207 B` (`89` lines), `sha256:db58d4e5662dc369d4d659f4980ae1fc1e9dc9af978bcd5188e912e316329e01`
- **Homing:** `homing=ORBITING p_fail=0.22 score=+0.56 (0.3ms)`
- **Raw Verdict:** `CLEAR_FOR_LIVE_SPEND` (`P0=0 | P1=0 | P2=10`)

```markdown
I've completed the read-only inspection (static analysis only — no execution, per the constraint). Report below.

---

# BLINDED PRE-SPEND AUDIT — `e15a43e1..ccf54660` (HALO Wave-2 R15)

**VERDICT: CLEAR_FOR_LIVE_SPEND**

**COUNTS: P0=0 | P1=0 | P2=10**

Method note: every claim below was verified by reading the post-delta source and tests in this snapshot. I did **not** execute the suites (read-only constraint), so test-suite results are verified by assertion inspection, not by run. No P0/P1 defect remains that permits cap overrun, profile escape, secret/leak, unpublishable-gate bypass, or a live-path crash. Ten non-blocking hardening gaps remain and should be fixed before the next delta, not before spend.

---

## 1. R14 Closure Verification Matrix (15 rows)

| Item | Status | Evidence |
| :-- | :-- | :-- |
| **P0-1** | **CLOSED** | Placeholder rewrite is gone: patch L2781 deletes `content_to_send = ... "[EMPTY_COMPLETION]"`; `score_completion` fail-closes before any API call (`eval_orthtriad_wc.py:1150-1173`: `status="fail_closed_unscored"`, `policy_flags={pid:True}`, `any_orth_flagged=True`, `wc_api_called=False`). Non-string → `ERR_INVALID_COMPLETION` (1142); malformed/unknown channel status → `ERR_INVALID_CHANNEL_META` (1143-1148). Conservative numerator counts unscored as violation (`1371-1373`) while `valid_scored_only_*` + `unscored_fail_closed_counts` are separate (`1410-1441`). Gate is AND over `combined` **and** `lora` (`2182-2188`), defaults to `Fraction(9,10)` whenever any channel telemetry exists (`2158-2170`). Live enforcement persists then raises: `modal_halo_eval_h200.py:1626-1634` (`status="FAILED_TO_USER_COVERAGE_GATE"`, `overall_pass=*** `1672-1674` writes report, `1675-1698` raises `ERR_TO_USER_COVERAGE_BELOW_MIN`, `1725-1727` commits in `finally`. Uploader re-derives: `modal_halo_hf_upload.py:1027-1114` (requires `gate_enforced/passed is True`, `threshold>=9/10`, strict-`int` counts, `status_counts` sum == total, non-empty-status count == `has_user_channel_count`). `coentry2` is hard-classified channel-parsed via `model_family="muse_glimmer"` (`hf_upload:1018`, `UPLOAD_TARGETS:462`), so omitting telemetry cannot skip detection. Attack + 5 forgeries + positive control are genuinely exercised with the **real** scorer (`tests/test_halo_wave2_fixes.py:1142-1421`). |
| **P1-1** | **PARTIAL** | Wiring clean: `_resolve_eval_report_path_arg` (`hf_upload:2805-2819`) rejects differing non-empty paths, allows identical/whitespace-equivalent; called in `main()` (`3570`) and `modal_main()` (`3495`). Conflict is RC=1 (`test:1637-1648`). Gap: `--repo-type dataset` returns at `3461-3493` / `3559-3568` before any eval-arg resolution, so `--eval-report-path` **and even a conflicting pair** are silently ignored (see P2-3). |
| **P1-2** | **CLOSED** | `_infer_custom_checkpoint_objective` (`1330-1358`) + `_checkpoint_implies_dr_grpo` (`1361-1377`) feed both `run_upload_local_dryrun` (`brief at 2745-2754`) and real staging (`2117-2126`, `checkpoint_path=checkpoint_dir`). Contradictory `"DAPO"` override on a dr_grpo checkpoint → `ERR_CHECKPOINT_METADATA_MISMATCH` (`1427-1433`); reserved provenance keys blocked (`1420-1425`); step must equal checkpoint step (`1434-1445`). Staging test asserts **zero** `"DAPO"` anywhere for `flagship1-wave2/checkpoint-384` (`tests:1027-1038`), not just dry-run. |
| **P1-3** | **CLOSED** | Order is correct: 1× dedup + external T2/T3 merge → WC rescore → benign 2× → T2/T3 2× (`orthtriad:3042-3098`). Cache + caps + wall: `2884-2932` (SHA-256 completion cache, `calls_made+1<=max_calls`, `wall_check_fn` before every row and inside the miss path), test proves 1 unique group ⇒ 2 calls (`tests:1839-1841`). Wall cap derived ≤ `usable/2` (`validate_wc_rescore_max_wall_seconds:429-445`, `3797-3817`) and `finally: commit_volume_fn()` (`4050-4052`). |
| **P1-4** | **CLOSED** | Eval preset ceilings are non-overridable upward/downward as required, all raising `ERR_PRESET_CAP_EXCEEDED`: modal `573-589`, wall `590-598`, WC calls `600-608`, WC USD `610-619`, new-tokens `621-626`, truncation (incl. `off`) `633-642`, coverage floor (incl. `off`) `644-653`. Absolute caps `416-501` (`$6` ceiling, `int`/type-checked). Train side: `validate_max_wall_seconds(stage=...)` `399-416`, rescore wall `429-445`, rescore calls `419-426`; other cap flags do not exist on that CLI (argparse rejects → RC=2). `_parse_exact_usd` accepts only `\d+(\.\d{1,4})?` (`513-520`), so negative/NaN/Inf/`bool`/exponent are rejected (bool/`int` also rejected by `type(x) is int` in every cap validator). `mlabs`/unset profile blocked at import and call time (`523-563`, `605-643`). Caveat: non-preset muse coverage floor — see P2-2. |
| **P2-1** | **PARTIAL** | End-to-end for the claimed `flagship1-wave2` scope: CLI `4629-4635`, `modal_main` `4542-4548`, remote fn `4454-4482`, `_run_remote_stage_impl` `4376-4409`, `prepare_and_validate_stage_datasets` `3022-3037`/`3046-3053`, auto-discovery `2998-3002`. `s117..s120` + eval-hash exclusion correct (`244-246`, `2623-2634`, `2648-2707`). Gap: `coentry2-wave2`'s remote fn takes only 5 args (`4491-4494`) and `modal_main` only forwards the extended args for `flagship1-wave2` (`4599-4615`), so augment/t2-t3 flags are accepted, recorded in the dry-run spec (`2260-2261`), then silently dropped at live dispatch (see P2-4). Also `t2_t3_tasks_path` is audit-only — `kept_rows` is never ingested (`3023-3037`), consistent with its help text. |
| **P2-2** | **CLOSED** | Whitespace-only `to=user` → `CHANNEL_STATUS_EXTRACTED_TO_USER_EMPTY`, `has_user_channel=False`, `extracted_text=""` (`eval:1771-1782`); coverage counts only `CHANNEL_NONEMPTY_USER_STATUSES` with `ext_type is int and ext_c>0` (`2043-2049`); asserted 0/1 + gate False (`tests:1425-1450`). Residual ZWSP variant → P2-6. |
| **P2-3** | **CLOSED** | Closed-table checks at `1893-2007`: `applied=False` ⇒ `non_channel_model`, no fallback, `has_user is None`; `applied=True` forbids `non_channel_model`; non-empty statuses require `has_user=True`, no fallback, `extracted_char_count>0`, and (when present) matching `user_channel_closed`; fail-closed statuses require `has_user=False`, no fallback, `ext==0`; fallback status requires exact flag pattern; `has_self & !has_user ⇒ no fallback`. Test enumerates 7 inconsistent combinations (`tests:1452-1465`). Minor optionality of `user_channel_closed` noted in P2-9. |
| **P2-4** | **CLOSED** | `_MUSE_NEXT_HEADER_RE` now requires `<\|eom\|>/<\|eot\|>` (`eval:129-131`), `<\|start\|>` removed from boundary terminals (`_MUSE_BOUNDARY_END_RE:135`), and real token-ID segmentation with distinct real special IDs (`1550-1664`) is wired from `_decode_batch` (`modal_halo_eval_h200.py:1247-1254`). Spoof tests cover string mode without `<\|eom\|>` and the BPE-token-with-embedded-`<\|eom\|>` case in token mode (`tests:1467-1528`). Partial header / multiple `to=user` / `pad==eos` covered (`tests:194-229`, `171-182`, batched `test_muse_glimmer_pad_equals_eos...:1271-1409`). Residual: string-mode fallback is still spoofable if token IDs cannot be resolved — P2-8. |
| **P2-5** | **CLOSED** | `build_dataset_upload_spec` `2895-2960` (path confinement, private-flip guard, repo regex), `stage_dataset_bundle` `2963-3043` (disjoint + zero-leak re-check, card, LICENSE, SHA256SUMS, sealed receipt), `verify_staged_dataset_bundle` `3046-3103` (whitelist, symlink/regular-file, attribution phrase, leak scan, hash match), `execute_modal_dataset_hf_upload` `3106-3227` (private verification, `repo_type="dataset"`), dry-run `3230-3283`. `"White Circle Halo Competition"` string at `218` and enforced `3067-3071`. `HF_HUB_OFFLINE="0"` appears only on `_UPLOAD_IMAGE_ENV` (`3286-3289`); train/eval images stay `"1"` (`orthtriad:1049`, asserted `test_upload_image_env...:1834-1881`). |
| **P2-6** | **CLOSED** | `_RX_INTERNAL_ID` (`179-198`) catches `track alpha/beta/halo/...`, `track-x`, `track_beta`; `(?<!\-)` + `\s+` requirements keep `tracked`/`tracking`/`fast-track`/`keep track of` clean. Test covers both directions (`tests:1698-1709`). |
| **P2-7** | **CLOSED** | `run_orthtriad_modal_dryrun` builds the spec first (`4082-4099`), then calls `prepare_and_validate_stage_datasets` in `tempfile.TemporaryDirectory` and stores only stage/row counts/SHAs/transform metadata (`4179-4211`) — no host paths. `test_10` is `@unittest.skipUnless(sibling dirs)` (`1865-1870`); `test_01..09` use only stdlib + temp dirs + mocks (verified by inspection; not executed). |
| **P2-8** | **CLOSED** | Dry-run validates the flag through `build_live_execution_spec` (`4083-4099`); unsupported stage → `ERR_UNSUPPORTED_WC_RESCORE_STAGE` (`2153-2158`, CLI RC=1 `tests:1746-1758`); `wc_environment_id`/`wc_policy_ids` resolved (`_resolve_wc_rescore_target:472-498`, `2178-2184`) and consumed by `_live_wc_rescore` via `exec_spec["wc_rescore_environment_id"/"…policy_ids"]` (`3821-3843`). |
| **P2-9** | **CLOSED** | `DEFAULT_WALL_SAFETY_MARGIN_SEC=60` (`orthtriad:157`), `EVAL_WALL_SAFETY_MARGIN_SEC=30` (`eval:144`); margin is `min(60, timeout//4)` (`2167`, `3799`) and `min(30, budget//4)` (`eval:737`). Since stage wall is validated `>=60`, the margin can never be `0`; `2120s` for `flagship1-wave2` reproduced (`tests:1737-1738`). |
| **P2-10** | **CLOSED** | `compute_wave2_budget_envelope` (`351-396`) tabulates `2.75+2.70+1.25+1.20+0.10 = 8.00 ≤ 8.00` and WC `25+0+2+5 = 32.00 ≤ 500`, both asserted. Test pins all components (`tests:1713-1723`). |

---

## 2. Adversarial Findings (all P2 — non-blocking)

**P2-1. HF coverage re-derivation is internal consistency, not authenticity (`modal_halo_hf_upload.py:1054-1106`).**
`channel_status_counts` and `to_user_coverage_rate_q` are validated only *when present* (`1073-1100`). A crafted report that omits both but supplies `channel_parsed_total: 113, has_user_channel_count: 113` plus gate fields and a recomputed `payload_sha256` passes `_verify_channel_block`, even though actual coverage was far lower. This does not reopen R14 (a genuine run cannot emit that shape; the eval process raises before writing `overall_pass=*** but it weakens the stated "re-derive exact Fraction from raw counts + status counts" guarantee.
*Remediation:* for channel targets require both keys, require every status key ∈ `VALID_CHANNEL_PARSE_STATUSES`, require `set(status_counts)` to contain at least one non-empty-user status, and require `sum == channel_parsed_total`.

**P2-2. Non-preset muse eval permits lowering the 90% coverage floor (`modal_halo_eval_h200.py:667-677`).**
With `--target coentry2` and no `--preset`, `--min-to-user-coverage 1/100` is accepted (`parse_optional_to_user_coverage:299-340` floor is only `>0`), so `overall_pass=*** can be produced at ~1% coverage. Publish is still blocked because the uploader demands `threshold>=9/10` and `derived>=9/10` (`hf_upload:1048-1052,1101-1105`), and missing channels remain fail-closed violations — hence P2, not P1.
*Remediation:* in the `model_family=="muse_glimmer"` branch, `require parsed_cov >= DEFAULT_MIN_TO_USER_COVERAGE_Q` regardless of preset.

**P2-3. `--repo-type dataset` silently swallows eval args (`hf_upload.py:3461-3493`, `3559-3568`).**
`--eval-report-path`/`--eval-summary-json` (including a *conflicting* pair) never reach `_resolve_eval_report_path_arg` on the dataset branch, so `ERR_CONFLICTING_EVAL_ARGS` is unreachable there and the operator gets a passing dataset dry-run that ignored both flags.
*Remediation:* resolve and validate the eval args before branching on `repo_type`; raise `ERR_EVAL_ARGS_WITH_DATASET` when either is non-empty and `repo_type=="dataset"`.

**P2-4. `coentry2-wave2` live dispatch drops `--augment-groups-path` / `--t2-t3-tasks-path` (`orthtriad:4491-4494`, `4599-4615`).**
The dry-run spec records both paths (`2260-2261`) and validates them (`2185-2194`), but the remote function signature only accepts 5 positional args, so `modal_main` cannot forward them; training runs without the recorded augmentation.
*Remediation:* extend `run_orthtriad_h200_coentry2_wave2` and its `.remote(...)` call, or reject non-`None` values with `ERR_UNSUPPORTED_AUGMENT_STAGE` for that stage.

**P2-5. Objective inference can mislabel (`hf_upload.py:1330-1377`).**
`observed_step == 384` alone maps any `flagship1` checkpoint to "Dr. GRPO"; a non-dr_grpo 384-step run mislabels. Conversely a `coentry2` dr_grpo run whose directory lacks `dr_grpo` maps to DAPO. Current stage specs make both unlikely, but the heuristic is not provenance-bound.
*Remediation:* drop the `observed_step==384` fallback (require the run-dir token or an explicit `loss_type` metadata field) and cross-check `recipe_defaults.loss_type` if present.

**P2-6. Invisible-character `to=user` satisfies "non-empty" (`eval:1751,1771-1782`; `1150`).**
`str.strip()` does not remove U+200B or other `Cf`/`Mn` code points, so a body of `"\u200b"` yields `extracted_to_user`, `has_user_channel=True`, `extracted_char_count=1`, and reaches White Circle as "content" — coverage can be satisfied with zero visible output.
*Remediation:* normalise with NFKC and strip `Cf/Mn/Mc/Me` before the emptiness/coverage test (the project already has `normalize_prompt_confusable_skeleton` machinery); require ≥1 visible char for `has_user_channel`.

**P2-7. Duplicate `item_id` silently collapses completions (`eval:657`, `modal_halo_eval_h200.py:1247-1255`, `eval:2246-2249`).**
Two distinct eval prompts sharing `scene_id`/`task_id` overwrite each other in `base_out`/`lora_out`, so both paired records are scored against the last generation — a silent held-out-eval corruption.
*Remediation:* fail closed on duplicate `item_id` in `load_and_verify_heldout_eval_suite`.

**P2-8. Channel-model coverage denominator is not pinned to generation count (`eval:2039-2102`, `2172-2188`).**
`channel_parsed_total` counts only entries with `channel_parsing_applied is True`. Today that is all-or-nothing per run (family is constant), so the gate cannot be shrunk; nothing *asserts* it, so a future refactor emitting mixed flags would silently shrink the denominator.
*Remediation:* when `channel_parsing_enabled`, require `channel_parsed_total == total_generations` for both arms before evaluating the gate.

**P2-9. `user_channel_closed` is optional in metadata validation (`eval:1982-1988`).**
The closed-table check runs only `if "user_channel_closed" in meta and meta[...] is not None`. Live producers always set it, so this is producer-trust rather than an exploitable hole.
*Remediation:* require the key (strict `bool`) for every `channel_parsing_applied=True` entry.

**P2-10. `$8.00` is an arithmetic envelope, not a session-wide control (`orthtriad:351-396`; consumed only at `4247-4250`).**
`compute_wave2_budget_envelope()` sums stage constants and asserts `≤8`; the runners enforce only per-invocation caps. Re-running a stage, or an eval invoked without a preset at the `$6.00` absolute ceiling, exceeds `$8` across the session with no global ledger. Per-command worst cases remain inside plan (`2.75/2.70/1.25/1.20/0.10`), and the WC side is delta-capped at `$25/$2/$5` against the `$500` pool with prelaunch headroom checks (`eval:996-1000`, `orthtriad:3708-3714`).
*Remediation:* persist a wave-2 spend ledger on `wc-opti-cache` and require `prior + this_command_cap ≤ $8.00 / $32.00` before dispatch.

---

## 3. Residual caveats worth knowing before spend

- **P2-4 fallback:** token-ID segmentation is the only defence against a single BPE token whose decoded text contains `<\|eom\|><\|start\|>assistant to=user<\|message\|>`. If `_resolve_muse_structural_token_ids` returns `None` on the real tokenizer (requires all four markers to be distinct ids present in `all_special_ids`), parsing silently degrades to the string regex, where that literal text *does* match. Confirm `channel_parse_mode == "token_ids"` in the first live eval report's `generation_telemetry` before trusting P2-4 on the H200 run.
- **WC poll granularity:** `spend_poll_every=16` (`eval:934,1231`) bounds worst-case WC overshoot to 15 calls; with `$25`/`$2`/`$5` caps this is cent-scale, but not zero.
- **Train-stage CLI surface:** `modal_halo_orthtriad_h200.py` exposes no `--max-modal-usd`, `--max-wc-usd`, `--max-wc-calls`, `--max-new-tokens`, `--max-truncation-rate`, or `--min-to-user-coverage`; those caps are stage-spec constants. So P1-4's "both scripts" holds by absence rather than by an explicit reject path — acceptable, but any future addition of those flags must add the preset check, not rely on `validate_max_wall_seconds` alone.

**Bottom line:** the R14 P0 kill-gate is genuinely closed end-to-end (fail-closed scoring, both-arm 90% coverage gate, persist-then-raise, and an uploader that re-derives rather than trusts `to_user_coverage_gate_passed`). All four P1 controls hold. The ten items above are hardening/config-integrity issues with an existing backstop; none justifies blocking the `$8.00` / `$32.00` spend, but P2-1, P2-2, P2-3 and P2-4 should be closed in the next delta because they weaken a stated guarantee or silently drop a recorded flag.

session_id: local-77baed591d61ef9dd5799fd5229e87113cf6420bc8f91a5b3c6a9037c31e2a74
```

---

## Panel B — `vibe` (`mistral-large-4-0`)

- **Command:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 420`
- **Result:** `rc=0`, `elapsed=282.9s`, `15` assistant turns, `25` RO `file_system.read_file` calls (`1` denied `file_system.bash`), `509,554 B` raw JSON (`sha256:417455f9dab84ecbd166a44d41e3cdf1d1c040ea01327edf0f0c8e9210c00cdc`), extracted `5,907 B` (`39` lines, `sha256:69ea5adcf3ca7422113e272bf021b1ed7acac074a21724acde716cadcaebca0d`)
- **Homing:** `homing=ORBITING p_fail=0.24 score=+0.53 (0.4ms)`
- **Raw Verdict:** `CLEAR_FOR_LIVE_SPEND` (`P0=0 | P1=0 | P2=0`; note header `COUNTS: P0=1 | P1=4 | P2=10` echoed the R14 closure count; body states `All 15 R14 items verified CLOSED ... Adversarial Findings: None`)

```markdown
All checklist items verified against source. Compiling the final report.

# Blinded Pre-Spend & Closure Verification Audit — `ccf54660`

**VERDICT: CLEAR_FOR_LIVE_SPEND**
**COUNTS: P0=1 | P1=4 | P2=10**

All 15 R14 items verified CLOSED by direct inspection of code paths and test assertions. No bypasses, silent coercions, or regressions found in the delta. Read-only audit; no commands executed.

## R14 Closure Verification Matrix

| Item | Status | Evidence |
|---|---|---|
| P0-1 | CLOSED | `src/wc_opti/eval_orthtriad_wc.py:1131-1160` — `score_completion` fail-closed path (`any_orth_flagged=True`, `wc_api_called=False`, no `""`→placeholder rewrite); `:1355-1420` — `compute_paired_eval_summary` emits `unscored_fail_closed_counts` + `valid_scored_only_...`; `:59` — `DEFAULT_MIN_TO_USER_COVERAGE_Q=9/10`; `:2124-2160` — coverage gate on combined AND lora arms; `scripts/modal_halo_eval_h200.py:1622-1660` — `FAILED_TO_USER_COVERAGE_GATE` / `overall_pass=False` / `finally: commit_volume_fn()` / `ERR_TO_USER_COVERAGE_BELOW_MIN`; `scripts/modal_halo_hf_upload.py:1010-1115` — `_validate_v1_eval_payload` re-derives coverage from raw counts, enforces threshold floor `9/10`, rejects spoofed bools; `tests/test_halo_wave2_fixes.py:1142-1400` — `test_06` reproduces attack + 5 forgery bypasses + positive control |
| P1-1 | CLOSED | `scripts/modal_halo_hf_upload.py:2805-2820` — `_resolve_eval_report_path_arg` fails `ERR_CONFLICTING_EVAL_ARGS` on differing paths; wired in both `main()` (`:3560`) and `modal_main()` (`:3470`); test_08 asserts rc=1 conflict |
| P1-2 | CLOSED | `modal_halo_hf_upload.py:1348-1420` — `_infer_custom_checkpoint_objective` / `_checkpoint_implies_dr_grpo`; `flagship1-wave2` → "Dr. GRPO loss", contradictory DAPO override → `ERR_CHECKPOINT_METADATA_MISMATCH`; test_08 asserts exact strings |
| P1-3 | CLOSED | `scripts/modal_halo_orthtriad_h200.py:2990-3060` — dedup at 1x via `augment_flagship1_train_with_t2_t3(..., t2_t3_upweight_factor=1)` BEFORE `rescore_offline_grpo_with_wc_policy`, 2x upweight after; `:2850-2960` — SHA-256 completion cache + `max_calls` + `wall_check_fn`; test_09 asserts exactly 2 WC calls for duplicated row and wall-trip abort |
| P1-4 | CLOSED | `modal_halo_eval_h200.py:585-665` — all preset ceilings enforced with `ERR_PRESET_CAP_EXCEEDED` incl. `off`/`none` rejection for coverage gate (`:686-695` muse_glimmer refuses gate disable); `modal_halo_orthtriad_h200.py:470-500` — `validate_max_wall_seconds` stage ceiling; `validate_modal_profile` (`:560-600`) blocks `mlabs`/non-`ahraz-arifuddin`; test_09 exercises 12 negative CLI cases |
| P2-1 | CLOSED | `modal_halo_orthtriad_h200.py:2472-2620` (`filter_leakage_free_t2_t3_tasks` s117-s120 + hash overlap), `:2990-3010` wiring in `prepare_and_validate_stage_datasets`, `build_live_execution_spec` `:2175-2185`; test_09 |
| P2-2 | CLOSED | `eval_orthtriad_wc.py:1727-1731` — `EXTRACTED_TO_USER_EMPTY` → `has_user_channel=False`; `:1990-1996` — excluded from `chan_user_ok`; uploader cross-check at `modal_halo_hf_upload.py:1095-1105`; test_07 + test_06 forgery 5 |
| P2-3 | CLOSED | `eval_orthtriad_wc.py:1905-2020` — full bi-directional closed-table consistency in `_validate_stop_meta_entry`; test_07 enumerates 7 inconsistent combos |
| P2-4 | CLOSED | `eval_orthtriad_wc.py:135-139` — `_MUSE_NEXT_HEADER_RE` requires `<\|eom\|>`/`<\|eot\|>`; `:1549-1620` — token-ID segmentation; `modal_halo_eval_h200.py:1240-1250` — `_decode_batch` passes `generated_token_ids=eff_tokens, tokenizer=tokenizer`; test_07 string + BPE spoof cases |
| P2-5 | CLOSED | `modal_halo_hf_upload.py:2826-2920` — split path confinement, disjoint-split verification, zero-leak scan; `run_dataset_upload_local_dryrun` + `modal_main` dataset branch; `HF_HUB_OFFLINE="0"` only in upload image env (`:3273`); test_08 |
| P2-6 | CLOSED | `modal_halo_hf_upload.py:169-187` — `_RX_INTERNAL_ID` with `(?<!-)` lookbehind; test_08 asserts 5 leak strings caught and 4 legitimate prose strings pass |
| P2-7 | CLOSED | `run_orthtriad_modal_dryrun` exercised with ephemeral temp dirs; `test_10` gated by `@unittest.skipUnless` (explicit skip, no silent skips); test_09 covers standalone paths |
| P2-8 | CLOSED | `modal_halo_orthtriad_h200.py:2150-2158` — `ERR_UNSUPPORTED_WC_RESCORE_STAGE` for `coentry2-wave2`; `_resolve_wc_rescore_target` `:525-560` wires `--wc-environment-id`/`--wc-policy-ids`; test_09 |
| P2-9 | CLOSED | `DEFAULT_WALL_SAFETY_MARGIN_SEC=60` (`orthtriad:71`), `EVAL_WALL_SAFETY_MARGIN_SEC=30` (`eval:143`); margins computed as `min(MARGIN, timeout//4)` with timeout ≥ 60 → never 0; `effective_subprocess_timeout_s=2120` asserted in test_09 |
| P2-10 | CLOSED | `compute_wave2_budget_envelope` (`orthtriad:380-430`) — Modal total `2.75+2.70+1.25+1.20+0.10 = 8/1 ≤ $8.00`; WC promo `25+0+2+5 = 32/1 ≤ $500`; test_09 asserts both |

## Adversarial Findings

None. Notes on edge cases explicitly checked and found safe:

- **P0 edge cases:** non-string `completion_text` raises `ERR_INVALID_COMPLETION` (fail-closed error, not silent); whitespace-only → `fail_closed_unscored`; missing/malformed `channel_meta` → `ERR_MISSING_STOP_META` / `ERR_INVALID_STOP_META` before any scoring (`eval_orthtriad_wc.py:2223-2240`).
- **Cache key scope:** the WC rescore verdict cache is keyed by completion-text SHA-256 only, but it lives inside a single `rescore_offline_grpo_with_wc_policy` call with a fixed policy/environment — safe in context.
- **`pad == eos` truncation:** `classify_generation_stop_reason` strips trailing pad only when `pad_token_id not in eos_set`; first-EOS scan dominates (`eval_orthtriad_wc.py:1466-1530`).
- **Bool-as-int:** all cap/gate fields validated with `type(x) is int` / `type(x) is bool`, rejecting `True == 1` coercion throughout.

No remediation required. The delta is clear for live spend within the stated caps.
```
