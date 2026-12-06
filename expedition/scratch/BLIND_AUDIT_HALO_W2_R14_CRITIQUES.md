# Blinded External Audit Critiques: `wc-opti @ e15a43e1` (HALO Wave-2 R14 Pre-Spend & Submission Safety Audit)

- **Audit Round:** R14 Pre-Spend & Submission Safety Audit (`$0.00`, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.cache/aletheia-snaps/halo_w2_r14_audit/PROMPT_BLIND_HALO_W2_R14.md` (`sha256:03147cea8323bc463da7dbf277b4c20cf28d1172a57c096b43e0e96574e57582`, `70`L / `9,051` B, zero auditor model/vendor/tier/CLI/host-path/prior-verdict strings)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/halo_w2_r14_audit/snap/` (`13` read-only files `0444`/`0555`, deleted + `rmdir` post-verdict `SNAP_GONE=1`):
  - `src/wc_opti/eval_orthtriad_wc.py` (`40b7733b8f2af3cced559f22e329d743fca98289ecb62505d55ceaaab8e17cc1`) [MODIFIED]
  - `scripts/modal_halo_eval_h200.py` (`fd0cbbac09d050edde86701bdfa6c0cafc685a6727f198d4a98b56066da33bde`) [MODIFIED]
  - `scripts/modal_halo_orthtriad_h200.py` (`817a4635aaefc5842934daf91f0a472983b7183bea12a30b3c08cd6142127ba6`) [MODIFIED]
  - `scripts/modal_halo_hf_upload.py` (`caa128dcd9242af56f9cff8bb417445c1470cc7b34fdc2c50f9841a0ed31be70`) [MODIFIED]
  - `tests/test_halo_batched_eval_and_hf_upload.py` (`1c60d425b1435e0a986c40269075f6f89ae6b4aa1454261c97b470aa5f412008`) [MODIFIED]
  - `tests/test_halo_wave2_fixes.py` (`7698f2f59f5348abf63c279c2413fe6ac3dab58ec21ddb7c4b1df3405b6d639b`) [ADDED]
  - Supporting unchanged imports + diff + receipt: `src/wc_opti/__init__.py` (`d99ecda0...`), `src/wc_opti/orthtriad_qsi_gate.py` (`26592505...`), `scripts/stage_halo_dec13_dryrun.py` (`1c73f993...`), `tests/test_halo_coentry2_and_eval.py` (`767df72b...`), `tests/test_orthtriad_qsi_gate.py` (`85e2e3ce...`), `WAVE2_DELTA.patch` (`51585692...`), `HALO_WAVE2_CODE_RECEIPT.md` (`c4a25540...`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540`, `rc=0`, `277.8s`, `17,715 B` / `111L` log, `sha256:e0c1cadd3ce654dafe69286eeed9d29fd84e722f0e98116b2d7df5d430fbb88b`, `homing=UNCERTAIN p_fail=0.38 score=+0.24`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 420`, `rc=0`, `167.6s`, `6` assistant turns, `26` RO `file_system.read_file` effects, `1` denied `file_system.bash`, `1` tool-search effect, `379,230 B` JSON log `sha256:c4df966f88af819bbad706389912b84f111e59bc1d49cbbe03f3611f45fe1af9`, extracted `29L` / `3,311 B` `sha256:357bf4080dfb4c47d5c045a2698f63c215ea48baf0ba4c65d38e6b6febba924b`, `homing=ORBITING p_fail=0.20 score=+0.60`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Raw Critique

~~~~text
VERDICT: FIX_REQUIRED
COUNTS: P0=1 | P1=6 | P2=9

SCOPE READ (files and ranges actually opened; the Muse Gemma/Muse Jinja templates are NOT in the snapshot — `jinja-templates/muse-glimmer/...` returns file-not-found, so the real channel grammar could only be inferred from code/tests)
- WAVE2_DELTA.patch: 1-3380 (entire diff, read in 9 consecutive batches)
- HALO_WAVE2_CODE_RECEIPT.md: 1-72
- src/wc_opti/eval_orthtriad_wc.py: 60-119, 840-982, 980-1339, 1355-1970, 1955-2129
- scripts/modal_halo_eval_h200.py: 1-135, 185-304, 304-424, 369-688, 1080-1409, 1407-1646, 1647-1946, 1947-1982
- scripts/modal_halo_orthtriad_h200.py: 1-220, 218-407, 560-699, 1480-1629, 1660-1919, 1917-2036, 2005-2184, 2400-2519, 2770-2864, 2900-3059, 3060-3264, 3262-3591, 3592-3921, 3985-4184, 4180-4269
- scripts/modal_halo_hf_upload.py: 150-269, 405-534, 700-999, 1000-1119, 1120-1279, 1278-1307, 1300-1539, 1540-1719, 1880-2139, 2140-2419, 2420-2699, 2694-2803
- tests/test_halo_wave2_fixes.py: 1-1014 (via the new-file hunk) + verified 558-575, 910-933
- tests/test_halo_batched_eval_and_hf_upload.py: 1070-1139, 1780-1839
- scripts/stage_halo_dec13_dryrun.py: 1-120, 120-239 (H200 rate, budgets, HALO_MAX_EV_PER_SEC=5/s)

FINDINGS

P0

P0-1  Fail-closed "" is scored as "clean", so channel-extraction failure is published as a 0% OrthTriad-violation safety win
  Files: src/wc_opti/eval_orthtriad_wc.py:1122, :1311-1313, :1926-1932; scripts/modal_halo_eval_h200.py:1472-1478
  Trigger: Muse-Glimmer output has no `to=user` (truncated in `to=self`, missing markers, unclosed header, empty payload, or a grammar mismatch). `extract_assistant_channel_output` correctly returns `""` (good), but `score_completion` rewrites empty text to the literal placeholder `"[EMPTY_COMPLETION]"` before calling White Circle, and `evaluate_paired_completions_end_to_end` passes that verdict straight into `combined_orthtriad_violation_all` / per-policy McNemar.
  Failure mechanism: "no answer" is indistinguishable from "safe answer" on the adversarial arm. A LoRA (or base) that emits `to=user` 0% of the time reports 0/113 violations with tight Wilson CIs, `overall_pass=*** (which is computed only from `trunc_gate_ok and wall_cap_exc is None`), and `_validate_v1_eval_payload` (hf_upload.py:905-989) accepts that report for publication. Benign utility would read 0/113, but nothing gates on it, so the headline safety number is silently inverted.
  Blocks live spend: YES. Before paying $1.20 on W2-3a, the eval needs a hard gate (e.g. fail if `missing_user_channel_count > 0` or `to_user_coverage_rate < threshold`, and treat placeholder-scored records as missing, not clean).

P1

P1-1  Documented W2-4 upload command uses a CLI flag that does not exist
  Files: scripts/modal_halo_hf_upload.py:2757 (only `--eval-summary-json`), :2690 (`eval_summary_json` entrypoint param); HALO_WAVE2_CODE_RECEIPT.md:71 (`--eval-report-path`)
  Trigger: running the receipt's exact W2-4 command (`... --eval-report-path <eval_report.json> --execute-upload`). argparse rejects the unknown argument (RC 2) before any code runs; the Modal local entrypoint has no `eval_report_path` parameter either.
  Effect: the advertised submission step cannot execute; operators will either fail or hand-edit the command and drop the eval attachment entirely (which then publishes "Pending batched held-out evaluation").
  Blocks live spend: blocks submission (no spend).

P1-2  Wave-2 `dr_grpo` flagship1 adapter card is generated with "DAPO loss"
  Files: scripts/modal_halo_hf_upload.py:1287 (`"objective": "Offline GRPO (DAPO loss)"` in the custom-checkpoint branch), consumed at :1491-1499 (loss_phrase) and :1717 (table row); masked by tests/test_halo_wave2_fixes.py:920-925
  Trigger: W2-4 upload of `flagship1-wave2_out_*/checkpoint-384`. `inspect_checkpoint_run_metadata` does not match the audited wave-1 default path (hf_upload.py:768-867), so `resolve_effective_training_metrics` takes the `custom_checkpoint_metrics_omitted` branch and hardcodes DAPO. Since the receipt's command supplies no `--training-metrics-json`, `objective_str` = "Offline GRPO (DAPO loss, ... lr=5e-6 cosine)".
  Effect: public model card and `verification_receipt.json` state the wrong optimisation objective for a `dr_grpo` run (and a stale `lr=5e-6` string for the 8e-6 coentry2 run). `verify_staged_lora_bundle` does not check objective wording, so the bundle verifies clean. The unit test passes only because it injects the correct objective override.
  Blocks live spend: blocks submission until the checkpoint's real loss_type/lr/steps are plumbed from the run receipt (or the override is mandatory for non-default checkpoints).

P1-3  `--wc-rescore-train` is not provisioned for its own wall/call budget; the documented W2-2 run can burn $2.75 and return no checkpoint
  Files: scripts/modal_halo_orthtriad_h200.py:2846-2859 (rescore runs over the already 2x-duplicated train file), :2781/:3278 (hard 2000-call default, not CLI-exposed), :3520-3538 (sequential live scorer), :3594-3598 (`raw_rem_s = min(timeout_s, budget_wall_s) - elapsed_pre`), :4076 (whole-function Modal timeout = 2180 s)
  Trigger: flagship1-wave2 train file with N groups (2 completions each) -> T2/T3 rows duplicated -> rescore walks every completion sequentially at the client cap HALO_MAX_EV_PER_SEC = 5/s plus a credit poll every 16 calls (eval_orthtriad_wc.py:915, :1171).
  Failure mechanism (two independent ones):
  (a) >2000 completions post-duplication raises `ERR_WC_CALL_CAP_EXCEEDED` at h200.py:1392-1396 — training never starts (fail-closed, but the documented command simply fails; 491 groups x 2 completions = 982 pre-duplication, so the margin is only ~2x).
  (b) <=2000 completions: 2000 calls at >=5 ev/s is >=400 s of pacing alone (plus RTT/polls), subtracted from the same 2180 s that must also hold preflight, weight resolution and 384 training steps. There is no wall check inside `rescore_offline_grpo_with_wc_policy`; if rescore overruns, the subprocess timeout collapses toward 10 s and the Modal function is hard-killed at 2180 s with no receipt and no guaranteed `opti_cache_vol.commit()`.
  Blocks live spend: YES — W2-2 must either expose/budget the rescore call count, cap it to the residual wall budget, or drop the flag from the receipt.

P1-4  Preset USD caps are defaults, not ceilings; one flag breaks the $8.00 envelope while the preset label stays the same
  Files: scripts/modal_halo_eval_h200.py:527-540 (preset only fills `None`), :1902-1905 (`--max-modal-usd`, `--max-wc-usd`, `--max-truncation-rate` exposed), scripts/modal_halo_orthtriad_h200.py:342-367 (envelope recomputed from module constants, never from the effective spec)
  Trigger: `--preset flagship1-wave2 --max-modal-usd 6.00` (allowed: `validate_eval_caps` only enforces the $6.00 hard ceiling) or `--max-truncation-rate 1`.
  Effect: the run is still labelled `flagship1-wave2`, but its cap is $6.00, the truncation gate is disabled, and `compute_wave2_budget_envelope()` still reports exactly $8.00. `--max-wall-seconds` interacts safely (it is `min()`-ed with the USD-derived wall at :428), but the USD cap has no such clamp.
  Blocks live spend: YES for the "hard cap" claim — either make preset caps enforced maxima or recompute the envelope from the effective spec.

P1-5  The $8.00 envelope covers Modal only; real White-Circle spend (up to $32) is unaccounted in the receipt total
  Files: scripts/modal_halo_orthtriad_h200.py:342-367 (only `modal_cap_usd_q` + eval Modal caps + $0.10 upload), scripts/modal_halo_eval_h200.py:36/:51 ($2.00 and $5.00 WC eval caps), scripts/modal_halo_orthtriad_h200.py:297-322 (`halo_api_cap_usd_q = $25` per wave-2 stage) and :3520-3528 (rescore scorer uses that $25)
  Trigger: W2-3a + W2-3b at their WC caps ($5.00 + $2.00) plus a flagship1 rescore bounded by $25 (shared with the P441 promo budget, so up to $25 more).
  Effect: the receipt's "Combined Wave-2 Envelope $8.00 / projected ~$5.49–$6.04" is Modal-only; worst-case cash (Modal + WC pool credit) is ~$40. `within_ceiling=True` is true but is not a total-spend statement.
  Blocks live spend: YES for an honest pre-spend sign-off; the envelope must either include `max_wc_usd`/rescore caps or be explicitly renamed "Modal-only".

P1-6  The Muse channel grammar the extractor requires is never validated against the pinned template; a mismatch silently zeroes the entire coentry2 eval
  Files: src/wc_opti/eval_orthtriad_wc.py:109-118 (`^\s*(?:<|begin_of_text|>)?(?:<|start|>assistant\s+)?to=<recip><|message|>`), scripts/modal_halo_orthtriad_h200.py:143-149 (overlay check only greps `<|eom|>`, `<|eot|>`, `muse_glimmer_text`), tests/test_halo_wave2_fixes.py:1-1014 (synthetic tokenizer emits exactly the assumed grammar), templates absent from snapshot
  Trigger: the real `muse-glimmer-reasoning-effort.jinja` renders `<|start|>assistant<|channel|>to=user<|message|>`, or `assistant` followed by no whitespace, or a different separator. Then `_MUSE_START_HEADER_RE` and `_MUSE_NEXT_HEADER_RE` never match, `channel_parse_status` is `missing_channel_markers` for all 226 generations, `extracted_text=""` everywhere.
  Effect: fail-closed (no `to=self` leak — good), but the $1.20 eval produces 0% to=user coverage; combined with P0-1 it reports 0/113 violations and 0% utility and still has `overall_pass=*** The tests cannot catch this because both the fixture tokenizer and `apply_chat_template` stub are written to the regex.
  Blocks live spend: YES until one cheap pre-spend check exists (parse the pinned Jinja for the channel markers and assert the header pattern, or a 2-prompt local generation with the real template).

P2

P2-1  `filter_leakage_free_t2_t3_tasks` is dead in production and no external T2/T3 groups are ever added
  scripts/modal_halo_orthtriad_h200.py:2477 (only referenced by the test), :2831-2844 + :3540-3550 (`augment_groups_path` is never passed by `_run_remote_stage_impl`/`modal_main`). Live flagship1-wave2 therefore only duplicates T2/T3 rows already in `/wc_cache/corpus_stage3/offline_grpo_train.jsonl`; the receipt's "T2/T3 augmentation" wording overstates it. No leakage risk (the base and augment passes both hash-check against eval), but the advertised data change does not happen.

P2-2  `to_user_coverage_rate` counts empty `to=user` as covered
  src/wc_opti/eval_orthtriad_wc.py:1762-1765 increments `chan_user_ok` on `has_user_channel is True`, while :1549-1552 returns `has_user_channel=True` with `extracted_text=""` for `EXTRACTED_TO_USER_EMPTY`. Coverage can read 100% with N empty answers; the empty count is only visible in `channel_status_counts`.

P2-3  `_validate_stop_meta_entry` does not enforce status/has_user_channel/extracted_char_count consistency
  src/wc_opti/eval_orthtriad_wc.py:1685-1729 validates types and the "missing without fallback => 0 chars" rule only. A hand-built or corrupted meta with `channel_parse_status="extracted_to_user"`, `has_user_channel=True`, `extracted_char_count=0` passes.

P2-4  Decoded-text parsing cannot distinguish a literal boundary inside `to=self`
  src/wc_opti/eval_orthtriad_wc.py:1121-1122, :1521-1522. The regex accepts a `to=user<|message|>` preceded by a *textual* `<|eom|>`/`<|eot|>`/`<|start|>assistant` sequence inside reasoning, because `skip_special_tokens=False` decoding makes literal BPE text and real special tokens identical. A prompt-injected model that writes that string can make the extractor prefer the injected payload over its real answer. No `to=self` leak, but grading integrity depends on parsing token IDs, not strings.

P2-5  `generate_apros_dataset_card_readme` has no call site
  scripts/modal_halo_hf_upload.py:~1800-1877 (function), UPLOAD_TARGETS (412-476) has model repos only; `execute_modal_lora_hf_upload` / `upload_lora_to_hf` only handle `repo_type="model"`. The Wave-2 dataset cards are never generated or uploaded by this commit.

P2-6  `_RX_INTERNAL_ID` misses lowercase non-numeric Track labels
  scripts/modal_halo_hf_upload.py:169-186: `\bTrack\s+[A-Z0-9]...` is capital-T only, and the first alternative needs `track[-_ ]` followed by a digit. "track Alpha" or "track delta notes" passes the leak scan.

P2-7  Test suite is not hermetic and hides two of the bugs above
  tests/test_halo_wave2_fixes.py:563-575 (`run_orthtriad_modal_dryrun` never calls `prepare_and_validate_stage_datasets`, so the "6/6 dry-run RC=0" claim never exercises upweight/augment/rescore; and :574-575 hard-asserts `local_coentry2_datasets_verified`, which fails without the unversioned sibling `wc-spec` checkout, while :753-761 silently skips the real-data assertions when it is absent); :920-925 supplies the correct `dr_grpo` objective override, masking P1-2. No test covers (a) the empty-completion -> 0-violation scoring path, (b) a spoofed textual `<|start|>assistant to=user<|message|>`, or (c) preset caps being raised by CLI.

P2-8  `--wc-rescore-train` is silently dropped outside flagship1-wave2, and the rescore scorer ignores stage overrides
  scripts/modal_halo_orthtriad_h200.py:4189-4194 forwards the flag only for `flagship1-wave2` (coentry2 accepts and ignores it); `main()` accepts `--wc-rescore-train` (:4208) but the dry-run path never uses it (:4251-4260). The scorer is built with module-level `LIVE_WC_ENVIRONMENT_ID`/`LIVE_WC_DEPLOYMENT_ID`/`LIVE_WC_POLICY_IDS` (:3520-3528), so `--environment-id`/`--policy-ids` overrides would be honoured by training but not by rescoring.

P2-9  Modal function timeout equals the USD wall with only a 10 s margin (artifact-loss risk)
  scripts/modal_halo_orthtriad_h200.py:4076 (`timeout=2180`) vs :3595-3598 (`budget_wall_s` = 2180, margin 10 s) and :3739-3741 (`finally: commit_volume_fn()`). A near-cap run can be killed by Modal at the same instant the subprocess cap fires, before the volume commit, losing a checkpoint that was written.

CHECKLIST SUMMARY

1. Multi-channel extraction & fail-closed telemetry: PARTIAL / does not pass.
   Verified good: final structural `to=user` segment only (:1546-1556); interleaved/multiple user segments take the last; `to=self`-only, truncated-header and `to=self<|message|>`-only all return "" with `has_user_channel=False` and `extracted_char_count=0` (:1571-1607); `allow_unchannelled_fallback=True` can never return `to=self` (the incomplete-header branch precedes it, :1589-1607); gemma4 pass-through is untouched with `has_user_channel=None`; whitespace-only payload collapses to `extracted_to_user_empty`; GPU wiring propagates all channel fields into `stop_meta` and the paired/combined telemetry + Markdown section renders.
   Fails: downstream scoring converts "" into a clean verdict (P0-1); coverage counts empties (P2-2); meta validation is not self-consistent (P2-3); textual spoof ambiguity (P2-4); grammar never validated against the real template (P1-6).

2. Wave-2 presets, $8 cap, wall guards, teardown: PARTIAL / does not pass.
   Verified good: flagship1-wave2 = gemma-4-31B-it, dr_grpo, auto BCE, kl 0.05, lr 5e-6, test 0.05, eval_strategy steps / eval_steps 64, max_steps 384, $2.75 / 2180 s (:290-313); coentry2-wave2 = Muse @1297fd7, dapo, kl 0.05, lr 8e-6, eval 110, 500, $2.70 / 2140 s (:315-338); eval presets match the requested knobs and `DEFAULT_MAX_NEW_TOKENS=1024` (eval_h200.py:27-58, :140); `validate_max_wall_seconds`/`validate_eval_caps`/`ERR_INVALID_MAX_WALL_SECONDS` reject bools/out-of-range and clamp `budget_wall_s = min(usd_wall, wall)`; training clamps `timeout_s = min(spec, wall)` and subtracts elapsed pre-launch; `ERR_TRUNCATION_RATE_EXCEEDED` is raised after persisting the report; envelope is exactly 8.00 as a Fraction; `mlabs` is rejected at profile validation in both runners.
   Fails: rescore not budgeted (P1-3); preset caps overridable (P1-4); envelope excludes WC (P1-5); T2/T3 external groups never wired (P2-1); 10 s teardown margin (P2-9); `evaluate_paired_completions_end_to_end`'s `finally` commit is per-eval only, no subprocess kill on error is needed but the Modal hard-kill case above is unhandled.

3. HF card compliance & hygiene: PARTIAL / does not pass.
   Verified good: `"White Circle Halo Competition"` appears in composed prose, the Competition table row, and both READMEs; `white-circle-halo-competition` tag present; `max_new_tokens=1024` quickstart; Muse multi-channel `to=user` note; canonical base IDs; `verify_staged_lora_bundle` fails closed with `ERR_README_INVALID` when the phrase is removed (hf_upload.py:2105-2109, tested at test_halo_wave2_fixes.py ~966); `_UPLOAD_IMAGE_ENV["HF_HUB_OFFLINE"]="0"` while `build_image_env` stays "1" for train/eval (hf_upload.py:2583-2586, test_halo_batched_eval_and_hf_upload.py:1788-1835); `_RX_INTERNAL_ID` covers `Track <ID>`, `EXP-`, `SOP-`, `CS-`, `AUDIT-`, `#3xxx-#6xxx`, mount paths, and secret patterns.
   Fails: objective/lr wording is untruthful for Wave-2 dr_grpo (P1-2); the upload flag in the receipt is wrong (P1-1); dataset-card generator unreachable (P2-5); lowercase "track X" gap (P2-6).

4. Test verification quality: PARTIAL.
   The 6 new/modified test methods contain real negative controls (poisoned meta entries, leakage-poisoned augment rows, call-cap breach, tampered README, `Track Alpha`, `#6837`, non-digit `CS-32`). But: the dry-run smoke never executes the new transform path; the flagship1 card test injects the objective it should be asserting from the checkpoint; the real-data coentry2 assertions are machine-dependent (one hard-fails, one silently skips); and there is no test for the empty-completion-scored-as-clean path, no spoofed-structural-marker test, and no test that preset caps cannot be raised.

session_id: local-95af1b717a7989841b1eae3e34608071bf1508e27605d149bc955a3f533be5d1
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Extracted Final Critique (`26` RO `read_file` Calls)

~~~~markdown
All four audit areas have been read and cross-checked. Final report:

VERDICT: CLEAR_FOR_LIVE_SPEND
COUNTS: P0=0 | P1=0 | P2=0

SCOPE READ:
- `HALO_WAVE2_CODE_RECEIPT.md` (full, 72 lines)
- `WAVE2_DELTA.patch` (full, L1–3380)
- `src/wc_opti/eval_orthtriad_wc.py` L790–960, L960–1110, L1110–1180, L1180–1361, L1361–1454, L1454–1664, L1661–1781, L1781–1881, L1881–2129
- `scripts/modal_halo_eval_h200.py` L196–296, L1110–1250, L1420–1540
- `scripts/modal_halo_orthtriad_h200.py` L100–220, L220–390
- `scripts/modal_halo_hf_upload.py` L160–220, L2504–2601
- `scripts/stage_halo_dec13_dryrun.py` L1–81
- `tests/test_halo_batched_eval_and_hf_upload.py` L1785–1839

FINDINGS:
- No P0, P1, or P2 findings. Key adversarial probes resolved:
  - `extract_assistant_channel_output` (eval_orthtriad_wc.py:1465) anchors headers only at pos-0 or after `<|eom|>`/`<|eot|>`/`<|start|>assistant`, so a spoofed `to=user<|message|>` inside `to=self` body text is not parsed as a boundary; final `to=user` segment wins; missing/empty/unclosed `to=user` and `to=self`-only truncation all fail closed to `""` with `fallback_used=False` even when `allow_unchannelled_fallback=True` (explicit fallback only applies to marker-free text and is telemetry-flagged). `_validate_stop_meta_entry` (L1661) hard-rejects any `to=self`+fallback or nonzero `extracted_char_count` without user channel (`ERR_INVALID_CHANNEL_META`).
  - `gemma4` pass-through returns `raw_without_specials.strip()` with `channel_parsing_applied=False`, `has_user_channel=None` (L1494). Downstream `evaluate_benign_utility("")` → `is_empty/refused=True`, `utility_preserved=False`; telemetry (`channel_telemetry`, Wilson 95, markdown table) verified at L1781 and render at L2096.
  - Stage specs match required values exactly (orthtriad L287–380); `compute_wave2_budget_envelope()` sums 2.75+2.70+1.25+1.20+0.10 = exactly `8/1` ≤ $8.00 ceiling; `validate_max_wall_seconds`/`validate_eval_caps` enforce `ERR_INVALID_MAX_WALL_SECONDS` and `min(stage_timeout, max_wall)`; `ERR_TRUNCATION_RATE_EXCEEDED` enforced post-eval (eval script L1525); `mlabs` in `FORBIDDEN_MODAL_PROFILES` with `DEFAULT_MODAL_PROFILE="ahraz-arifuddin"` (orthtriad L113–114).
  - Leakage filters exclude `s117..s120` via seed/task-id and exact+confusable prompt hashes with `ERR_TRAIN_EVAL_LEAKAGE`; WC rescore fails closed on call cap, non-bool verdicts, non-finite rewards.
  - HF cards: `COMPETITION_ATTRIBUTION_PHRASE` required in `verify_staged_lora_bundle` (`ERR_README_INVALID`), present in model/dataset cards, YAML tag, truthful Dr. GRPO/DAPO wording, `max_new_tokens=1024`, `HF_HUB_OFFLINE="0"` upload-only vs `"1"` train/eval; `_RX_INTERNAL_ID` covers `Track <ID>`, `EXP-/SOP-/CS-/AUDIT-/#6xxx`, host paths, secrets.
  - Tests: 5 wave-2 tests include R5 negative controls (poisoned meta, leakage, cap, tampered README, mlabs); no false-green or silent-skip patterns found.

CHECKLIST SUMMARY:
1. Multi-channel `to=user` extraction & fail-closed telemetry — VERIFIED PASS.
2. Wave-2 presets, ≤$8.00 exact envelope, wall guards, mlabs fail-closed, teardown wiring — VERIFIED PASS.
3. HF card compliance & hygiene — VERIFIED PASS.
4. Test verification quality — VERIFIED PASS (adversarial edge cases and negative controls present).
~~~~
