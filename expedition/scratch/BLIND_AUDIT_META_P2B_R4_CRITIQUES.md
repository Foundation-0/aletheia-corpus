# Blinded 2-Arch H4 External Critiques Archive (R4): Meta Wave-2 Phase-2b Pre-Spend Final Audit

- **Date (UTC):** `2026-12-06T11:36Z`
- **Audit Worker / Directive:** `council-meta-p2b-r4` (`#7122`, `$HOME/Projects/expedition/scratch/BRIEF_COUNCIL_META_P2B_R4.md`)
- **Snapshot Scope:** `$HOME/.cache/aletheia-snaps/meta_p2b_r4_audit/r4/` (`chmod 0500`/`0400`, `PYTHONDONTWRITEBYTECODE=1`, `7` files: `run_meta_wave2_p2b.py`, `test_meta_wave2_p2b.py`, `run_meta_wave2_slices.py` [`3,802` L targeted base-runner excerpts incl. pricing, atomic/lock helpers, `MetaBatchHTTPClient`, estimators, `verify_and_deduplicate_jsonl`, `evaluate_canary_quality_gate`, ledger reconcile, `execute_live_chat`], `phase2b_manifest.json`, `chat_dryrun_manifest.json`, `SHA256SUMS`, `sample_24_prompt_rows.jsonl`; `0` credentials, `0` raw API outputs, `0` host home-path leaks).
- **Clean-Prompt Compliance:** Zero model, vendor, tier, or CLI names inside shared prompt (`PROMPT_PANEL.md` `66` L, `8,476` B, `sha256:2a6bfed6296277358c54ca3bec78a128301ccaf7c0cfd0717b1c4746be663618`, `PROMPT_CLEAN=True`, `FORBIDDEN_HITS=[]`). **`H4` Zero-Claude enforced (`rc=0`, `route=PASS h4=PASS`).**

---

## Panel A — `vibe` (`mistral-large-4-0`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --scope pure-lean --timeout 360`
- **Telemetry:** `rc=0`, `81.7s`, `22` read-only `file_system.read_file` effects (`0` bash/write calls), `507,404` B raw JSON log / `5,881` B extracted (`38` L, `sha256:722e9ee26f7b366aa23f426ae6ffc066656f48a5114cb9ab7748ca7abf0e3733`).

~~~text
All files read. Compiling the audit report.

VERDICT: CLEAR_FOR_LIVE_SPEND

## R3 Remediation Closure

1. **Canary receipt & post-`--max-rows` partial-slice transitions — CLOSED.** `validate_phase2b_canary_receipt` (`run_meta_wave2_p2b.py:1130-1534`) checks every branch: `has_rcpt_ref` requires `exp_can_sha` and verifies the immutable `results_chat/<shard>_canary_receipt.jsonl` on disk (line ~1440-1450); `is_partial_canary` requires shard-level `canary_quality_gate` plus `verified_jsonl_sha256` and verifies the active partial-slice artifact with `1 <= slice_acc <= slice_vjson` bounds (~1490-1510); `is_verified_shard` verifies the full verified JSONL against `verification_summary.verified_jsonl_sha256`; the `else` resumable-status fallback requires at least one of shard/chat/canonical gate and fails closed if neither canary nor verified artifact exists and no receipt ref (~1512-1522). Receipt persistence in `run_phase2b_chat_live_or_offline` (~2960-2990) writes `_canary_receipt.jsonl` at 0600 and syncs `canary_verified_sha256`/`canary_receipt_path` into both `canary_passed_models` and `phase2b_canary_gate`. `test_repro_m1` (`test_meta_wave2_p2b.py:2410-3013`) exercises canary → `--max-rows 40` (35 dispatched, `partial_rows_passed`, `_canary_5_` unlinked, receipt byte-identical) → `--wave-mode auto` clean and across real `halted_ambiguous` resume, plus 4 post-40 tamper controls, failed-canary/mr40 blocks, and manifest-delete blocks — all fail-closed with 0 HTTP.

2. **Manifest & SHA256SUMS completeness — CLOSED.** `verify_phase2b_sha256sums` (~1535-1610) hard-requires `phase2b_manifest.json` in `SHA256SUMS` (`ERR_STAGED_SHA256SUMS_MISSING`) and every active shard input; `_verify_phase2b_live_manifest_and_generator_shas` (~1613-1660) fails with `ERR_PHASE2B_MANIFEST_MISSING` / `ERR_PHASE2B_MANIFEST_SHA_MISMATCH` / `ERR_PHASE2B_STAGED_DRIFT`; live/offline entrypoint requires non-None sha audit (`run_phase2b_chat_live_or_offline` ~2660). Staged `SHA256SUMS` has exactly 25 lines incl. `phase2b_manifest.json`. `test_repro_m1` P2-1R3 and `test_10` P2-2R confirm delete/consistent-rewrite both fail closed.

3. **Wave projection keys & cap binding — CLOSED.** `project_phase2b_wave_schedule` (~1700-1770) emits `pre_wave_expected_plus_wave_worst_case_usd`, monotone `running_max_expected_plus_wave_worst_case_usd`, and top-level `max_expected_plus_wave_worst_case_usd`, with no `cumulative_wave_worst_case_usd` inside waves; `chat_dryrun_manifest.json` shows `shard_counts [14, ...]`, `projected_final_actual_usd "32.111631"` (= 17,280 × $0.001858312 exactly), Wave-1 wc `$32.173642 ≤ $33.50`. `_build_wave_schedule_and_select` (~1807-2020) uses `cumulative_wave_worst_case_usd_q` consistently and the `--max-rows` clamp (~2772-2790) fails with `ERR_PHASE2B_PARTIAL_SHARD_LIVE_CAP` above the $1.00 base-engine partial-slice cap. No `KeyError` paths; `test_repro_m1` P2-2R3 verifies monotonicity against the cap.

4. **Canary count bounds — CLOSED.** `1 <= acc_cnt <= vjson` (`run_meta_wave2_p2b.py:~1200`) and `1 <= slice_acc <= slice_vjson` (~1498) align with `W2.evaluate_canary_quality_gate` (`run_meta_wave2_slices.py` [L6251-L6316], ≥80% valid JSON, ≤20% length, 0 HTTP fatal). P2-3R3 controls accept 1-of-4 valid and reject acc=0 and acc>vjson without blocking valid partial passes.

## End-to-End Invariants & Arithmetic Cross-Check

- **$33.50 cap:** `PHASE2B_HARD_BUDGET_CEILING_USD = Fraction(3350,100)` < `Fraction(35009188,1e6)` credit, buffer $1.509188 (`p2b:80-84`); enforced in `validate_phase2b_budget_caps` (~720-790) incl. canary $0.10 and Track A $0; CLI negatives in `test_02` cover 33.51/33.50-conflict/track-a/canary-0.11/strict_all/mr-cap cases.
- **Schedule [14,6,2,1,1] → $32.111631:** confirmed in `chat_dryrun_manifest.json` and `test_08` Part C / `test_02` T02_PROJ_5WAVES; Wave-1 14 shards/10,080 rows wc $32.173642 ≤ $33.50.
- **Model lock:** all 24 specs `muse-ember-1.0` (`p2b:277-313`), `validate_phase2b_model_lock` blocks wonder/spark (`p2b:676-710`); staged samples all ember/low/6144.
- **Zero overlap:** `assert_zero_phase2b_prior_overlap` (~940-1060) checks custom_id/raw/norm/user-body/skeleton/domain-angle/thm-prefix vs Phase-1 (5,604) + A1 (8,800); A1 output dedup in `_enforce_phase2a1_verified_output_dedup` (2454-2560) with floor → `verification_failed`.
- **0600/locks:** outer `PHASE2B_LOCK_FILENAME` → inner base lock ordering (`p2b:2180-2184`, 2590); `_enforce_private_0600_w2_writes` hook (~410-440); `finally: repair_private_tree_0600_nofollow` on both dry-run and live paths; `test_09` crash-path proves 0644 → 0600 repair.
- **`verification_failed` barrier:** pre-key-read in `main()` (~3260-3275), pre-dispatch in live/offline/canary paths (~2600-2625), post-exec marking (~2995-3010); `test_09` REPRO2 proves no laundering with 0 HTTP.
- **Test rigor:** 11 tests drive real `W2.execute_live_chat` via loopback mock, CLI subprocess determinism (`test_07`), and synthetic mutation controls all fail closed.

## Findings

- CRITICAL: None.
- MAJOR: None.
- MINOR: None.

## GAP

- Test suite was read but not executed in this read-only environment (no shell); pass status of `test_meta_wave2_p2b.py` is unverified here.
- `run_meta_wave2.py` base engine is available only as excerpts (`run_meta_wave2_slices.py`); unexcerpted regions (e.g., full `execute_live_chat` reservation loop beyond [L9010-L10477] head, `validate_phase2_three_family_canary_receipt`) could not be independently traced line-by-line.
- Real `staged/` and `staged_phase2/` prior-wave directories are not present in `.`, so the 5,604/8,800-row overlap counts are verified from test assertions, not from on-disk data.
- Actual Meta credit balance ($35.009188) and leanchecker availability are taken from stated ground truth, not re-verified against the live account.

CRITICAL: 0 | MAJOR: 0 | MINOR: 0
~~~

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --scope pure-lean --timeout 600`
- **Telemetry:** `rc=0`, `396.8s`, `21,979` B (`115` L, `sha256:1b8fef23bd65b458f40024cbcc6c2eee21088cf06c264e5f51edcda613d41144`).

~~~text
VERDICT: HOLD

No path was found that dispatches above the $33.50 ceiling or that bypasses the CLI canary gate. The HOLD is for two MAJOR issues: (1) a failed canary/partial slice becomes permanently unrecoverable through the CLI, contradicting the code’s own “re-verify offline” instruction, and (2) the staged `chat_dryrun_manifest.json` is stale versus the audited R3 code and its tests, so the pre-spend evidence set is not reproducible from the current revision.

## R3 Remediation Closure

1. Canary receipt & post-`--max-rows` partial-slice transitions — CLOSED for the normal success path; OPEN for failure recovery.
   - Receipt validation is implemented at `run_meta_wave2_p2b.py:1131-1532`. The four critical branches are present exactly as claimed: `has_rcpt_ref` at `:1337`, `exp_can_sha` at `:1319`, `is_partial_canary` at `:1461-1508`, `is_verified_shard` at `:1509-1510`, and the resumable fallback at `:1511-1522`.
   - `5 -> 40 -> 80/720 -> auto` works on paper: the base engine writes the slice artifact and rewrites `shard_ent["canary_verified_path"]` (`run_meta_wave2_slices.py:3292-3376, 3437-3448`); the gate then checks `slice_rows`, `slice_vjson`, `slice_acc`, the exact filename, and the slice SHA at `run_meta_wave2_p2b.py:1479-1508`.
   - `halted_ambiguous` / `halted_incomplete` / `halted_budget` resumes are admitted by `PHASE2B_POST_CANARY_RESUMABLE_STATUSES` (`:96-98`) and `:1233, 1285-1294`; `test_repro_m1` drives the real sequence at `test_meta_wave2_p2b.py:2479-2632`, and `test_08` exercises the three halt states at `:1306-1592`.
   - `--only-shard <other>` is not tested, but the gate is model-level on the canary shard and does not depend on the active shard; no deadlock is apparent there.
   - The OPEN part is the failure branch: `test_08:1256-1303` proves a failed canary blocks Wave 1, and `test_09:1908-1928` proves it cannot be laundered, but neither test proves the canary can be retried. It cannot be retried through the CLI (see MAJOR-1).

2. Manifest and `SHA256SUMS` completeness — CLOSED.
   - `verify_phase2b_sha256sums` verifies every listed entry against disk (`run_meta_wave2_p2b.py:1553-1591`), requires `phase2b_manifest.json` in the map (`:1593-1598`), and requires every active input (`:1599-1616`).
   - `_verify_phase2b_live_manifest_and_generator_shas` requires the manifest file, its `SHA256SUMS` line, and per-shard `input_sha256`/`row_count` equality (`:1646-1685`).
   - Live/offline entrypoints require a non-`None` SHA audit at `:2681-2687` and call the manifest/generator check at `:2688-2693`.
   - Deletion and laundering controls are covered: `test_meta_wave2_p2b.py:2147-2217` (manifest SHA tamper + consistent rewrite) and `:2817-2860` (manifest delete + sums-line delete). Both fail closed as required.

3. Wave projection & binding cap — CLOSED in code; OPEN in the staged artifact.
   - `project_phase2b_wave_schedule` emits `pre_wave_expected_plus_wave_worst_case_usd` and `running_max_expected_plus_wave_worst_case_usd` at `:1777-1778`, and top-level `max_expected_plus_wave_worst_case_usd` at `:1796`.
   - `_build_wave_schedule_and_select` returns the matching `cumulative_wave_worst_case_usd_q` used by the `--max-rows` clamp at `run_meta_wave2_p2b.py:1924-1925, 2772-2790`; no `KeyError` path was found.
   - Arithmetic check from the staged per-shard `worst_case_usd_1x_q` values is exact: Wave 1 = 32.1736422 (160868211/5000000) ≤ 33.50; Wave 2 peak = 32.5209976; Wave 3 = 31.3563736; Wave 4 = 31.7338258; Wave 5 = 33.0723006. `max_expected_plus_wave_worst_case_usd` = 33.0723006 ≤ 33.50. Full-catalog worst case = 55.156354 > 33.50, so `strict_all` correctly fails.
   - But `chat_dryrun_manifest.json:90-210` does not contain any of those three keys and still contains the removed `cumulative_wave_worst_case_usd` key. `test_meta_wave2_p2b.py:309-321` asserts the opposite. See MAJOR-2.

4. Canary receipt count bounds — CLOSED.
   - `1 <= acc_cnt <= vjson` at `run_meta_wave2_p2b.py:1199-1200`; `1 <= slice_acc <= slice_vjson` at `:1497-1498`; `1 <= slice_rows <= shard_comp` at `:1493`.
   - These align with `evaluate_canary_quality_gate` (`run_meta_wave2_slices.py:6252-6316`): `accepted_unique_count` can never exceed `valid_json_count`, `valid_json_count <= total_rows`, and the 80%/20% bounds are identical (`vjson*5 >= rows_chk*4`, `flen*5 <= rows_chk`).
   - `test_repro_m1:2895-2921` exercises `acc=1/vjson=4` (pass), `acc=5/vjson=4` (fail), `acc=0` (fail).

## End-to-End Invariants & Arithmetic Cross-Check

- Budget ceiling: `PHASE2B_HARD_BUDGET_CEILING_USD = 3350/100 = $33.50` (`run_meta_wave2_p2b.py:75`), `PHASE2B_REMAINING_CREDIT_USD = 35_009_188/1_000_000 = $35.009188` (`:74`), buffer `$1.509188` (`:76-78`). Checks are `max_budget <= 33.50` (`:725-734`) and `<= 35.009188` (`:735-743`). Track A must equal 0 (`:744-749`); Track B cannot exceed max (`:750-767`); canary mode is capped at `$0.10` (`:768-777`).
- Exact schedule: 24 shards × 720 = 17,280 rows. Expected total = 17,280 × 0.001858312 = 32.11163136 → `$32.111631` (`phase2b_manifest.json:2,530`; `chat_dryrun_manifest.json:93`). Wave counts `[14, 6, 2, 1, 1]`; per-wave expected actuals 18.73178496 / 8.02790784 / 2.67596928 / 1.33798464 / 1.33798464 sum exactly to 32.11163136. Wave worst-case peaks are all ≤ 33.50; the maximum is 33.0723006.
- `$33.50` admission: `_build_wave_schedule_and_select` uses `already_committed + pending_worst_case <= max_budget` (`run_meta_wave2_p2b.py:1903-1914, 1971-1989`); `execute_live_chat` reserves each row’s exact Fraction worst case before dispatch (`run_meta_wave2_slices.py:2694-2732`), checks the cumulative actual plus in-flight reserve before every row (`:2557-2621, 2978-3017`), and halts on any post-reconciliation overrun. `--max-rows` partial slices are clamped to `$1.00` only after a pre-check of cumulative worst case (`run_meta_wave2_p2b.py:2772-2790`); if the slice does not fit `$1.00`, the run aborts before HTTP (`test_meta_wave2_p2b.py:610-644`).
- Model lock: specs are 100% `muse-ember-1.0` (`:80-82, 288-301`); `validate_phase2b_model_lock` requires both excluded models and rejects any non-ember spec (`:675-708`); staged rows are checked row-by-row against ember/low/6144 (`:2063-2070`; base `run_meta_wave2_slices.py:1853-1880`). The 24 sampled rows all show ember/low/6144 (`sample_24_prompt_rows.jsonl:1-24`).
- Zero overlap: the prompt/skeleton/ID/theorem-prefix audit is at `:968-1075`; the live path re-runs it before dispatch (`:2694-2703`). The artifact reports Phase-1 5,604 rows, A1 8,800 rows, 14,404 prior unique IDs, 17,280 unique Phase-2b IDs, and 0 overlap (`phase2b_manifest.json:532-557`). The input SHA values in `SHA256SUMS` also match the 24 manifest entries (spot-checked all 24 lines).
- A1 output dedup: implemented at `:2454-2580`, invoked after every run at `:2922-2929`; SHA/count sync is verified by `test_09:1773-1846`. Caveat: it is fail-open if the A1 `verified_outputs` directory is absent (MINOR-4), and post-`--max-rows` partial slices are not deduped (MINOR-5).
- Permissions/locks: `ensure_private_dir_0700` / nofollow chmod (`:333-385`), the W2 write hook (`:395-424`), 0600 atomic writers (`:427-458`), crash repair (`:461-507`), and strict 0700/0600 audit with symlink/non-regular rejection (`:510-596`). Outer `meta_wave2_p2b.lock` is held around the whole lifecycle (`:2631-2632`), with the inner `meta_wave2.lock` acquired after it (`:2638, 2923`), never the reverse. The crash-path repair test is `test_09:2026-2089`; the 0644 mutant test is `test_05:831-840`.
- `verification_failed` barriers: pre-key in `main` (`:3279-3292`), pre-dispatch in the run (`:2642-2656`), post-exec (`:3002-3028`), and the CLI exit code is non-zero for failed offline verification (`:3274`). All are fail-closed. The recovery gap is MAJOR-1.
- Test-suite rigor: tests use a real loopback HTTP server (`test_meta_wave2_p2b.py:112-166`), real `W2.execute_live_chat` for canary/wave/resume paths (`:959-1025, 1105-1592`), 14 negative canary controls (`:1167-1206`), and targeted tamper controls. Weak points are noted under MINOR-6. The suite cannot be executed here because it expects `staged/`, `staged_phase2/`, and a Lean 4.36.0 toolchain (`:711-713, 885-894, 2945-2963`); those are absent in `.`.

## Findings

CRITICAL:
None. No spend-cap breach, model-lock bypass, or canary-gate bypass was found in the CLI dispatch path.

MAJOR:
1. A failed canary or failed partial `--max-rows` slice is permanently unrecoverable through the CLI.
   - Files: `run_meta_wave2_p2b.py:1100-1115` (`_require_no_verification_failed_shards`), `:2642-2656` (unconditional live barrier; offline partial barrier without `allow_reverify_shards`), `:3279-3292` (pre-key canary retry barrier); base status assignment `run_meta_wave2_slices.py:3331-3352` (canary/partial quality failure → `verification_failed`) and `:2668-2677` (offline mode refuses pending rows).
   - Trigger: run `--live --confirm-live-spend --phase2b-canary`; the 5-row canary fails `evaluate_canary_quality_gate` (e.g., 3/5 valid JSON, or >20% `finish_reason=length`). The shard becomes `verification_failed`. Re-running `--live --phase2b-canary` is blocked before the key read by `:3289-3292`; `--live --max-rows 40` is blocked by the canary gate at `:1234-1247`; `--verify-chat-offline --max-rows 40` is blocked at `:2648-2650`; full `--verify-chat-offline` is blocked by `ERR_OFFLINE_VERIFY_PENDING_ROWS` because 715 of 720 rows are pending (`run_meta_wave2_slices.py:2668-2677`). The same sequence occurs after a successful canary and a quality-failing `--live --max-rows 40`.
   - Impact: one expected canary/slice quality failure bricks all future Phase-2b live spend for the output directory; the only recovery is manual editing of private `state.json` (or deleting it), which destroys the audit trail and contradicts the error message’s “resolve or re-verify offline” instruction at `:1112`.
   - Minimal fix: do not persist `verification_failed` for a partial canary/slice quality failure; use `halted_incomplete` and retain the failed gate in `verification_summary`. If the base engine must remain unchanged, allow offline re-verification of a `verification_failed` shard only when it is explicitly selected and `completed_count < total_shard_rows` (pass `allow_reverify_shards=frozenset(active batch_keys)` in the offline partial branch at `:2648-2650`), while keeping the live/canary laundering block for full shards.

2. The staged `chat_dryrun_manifest.json` is stale relative to the audited code and tests.
   - Files: `chat_dryrun_manifest.json:90-210` (projected waves contain `cumulative_wave_worst_case_usd` and omit `pre_wave_expected_plus_wave_worst_case_usd`, `running_max_expected_plus_wave_worst_case_usd`, and top-level `max_expected_plus_wave_worst_case_usd`); `:24-30` (`files_checked: 29`); code `run_meta_wave2_p2b.py:1777-1778, 1796, 2445`; tests `test_meta_wave2_p2b.py:309-321, 808-812`.
   - Trigger: compare the artifact to a fresh `--dry-run` from the current code, or run the projection assertions in `test_02` against the artifact. The current code always emits the three new keys and the test asserts the old key is absent. The current full dry-run creates 30 files (24 inputs + 2 manifests + `SHA256SUMS` + `state.json` + 2 lock files), and `test_05` asserts `files_checked == 30`; the artifact reports 29.
   - Impact: the R3 projection rename and the permission audit in the staged evidence set cannot be reproduced from the audited revision. Numeric values in the old keys are correct, and the live path does not read this file, so this is not a direct spend risk — but it invalidates the claimed pre-spend evidence and suggests the staged state/inputs may also predate the current code.
   - Minimal fix: regenerate the full 24-shard dry run with the current code in the real output directory, confirm `projected_wave_schedule.waves[*]` has the new keys and `permissions_audit.files_checked == 30`, then re-freeze `SHA256SUMS` and re-run the verifier.

MINOR:
1. Verified-shard gate accepts a missing/empty `verified_jsonl_sha256`, and reconciliation can drop `verification_summary` while preserving a `verified_*` status.
   - Files: `run_meta_wave2_p2b.py:1423-1450` (SHA check only when `vs_sha` is a non-empty string), `:1509-1518`; `:2230-2241` (dry-run passes `verification_summary=None` when `l_dirty` but keeps `prev_st`); base `run_meta_wave2_slices.py:2523-2535` (same pattern in live).
   - Trigger: a state shard with status in `VERIFIED_SHARD_STATUSES` but no/empty `verification_summary` (migration, a dirty ledger recovery after verification, or state tamper); replace `verified_outputs/<shard>_verified.jsonl` with any non-empty file. The gate’s `_check_full_verified_file_disk` then checks only non-emptiness.
   - Impact: the pre-dispatch gate no longer binds the verified artifact to the recorded SHA. The shard is normally re-verified because `_verified_output_intact` is false, so this is not a direct spend breach, but the gate’s claimed integrity binding is weaker than stated.
   - Minimal fix: require `_HEX64_RE.fullmatch(vs_sha)` for every `is_verified_shard`/`ver_path` acceptance; when `l_dirty` and `prev_st` is verified, preserve `prev_vs` or downgrade the status to force re-verification.

2. Re-running `--phase2b-canary` on an already fully verified shard plus one A1 output collision overwrites the full-shard verification summary with the 5-row canary summary.
   - Files: `run_meta_wave2_p2b.py:2541-2571` (canary dedup updates `sh_ent["verification_summary"]` unconditionally), base `run_meta_wave2_slices.py:3377-3422` (already-verified canary preserves the full status/summary).
   - Trigger: complete a shard, then run `--live --phase2b-canary` again; if at least one of the 5 canary records matches an A1 verified output, `rem_c > 0` and `kept_c > 0`, so lines 2564-2569 set the full `verification_summary` fields to the canary count and canary SHA while status stays `verified_*`.
   - Impact: the next `validate_phase2b_canary_receipt(..., output_dir=...)` compares the full verified file SHA against the canary SHA and blocks live until a full offline re-verify repairs the summary.
   - Minimal fix: in the canary branch, update only canary-specific fields (`canary_passed_models`, `phase2b_canary_gate`) and skip `sh_ent["verification_summary"]` when `shard_ent["status"]` is in `VERIFIED_SHARD_STATUSES`.

3. `shard_name` is not validated against path separators, allowing path traversal in gate and receipt paths.
   - Files: `run_meta_wave2_p2b.py:1201-1205` (only `isinstance(str)` and `startswith("track_b_p2b_ember_")`), `:1320-1321, 1377-1379` (`output_dir / canon_rcpt_rel` / `can_path`), `:2981-2983` (receipt write).
   - Trigger: forged `state.json` with `shard_name = "track_b_p2b_ember_../../somewhere"` and a matching `canary_verified_path`/`canary_receipt_path`. `output_dir / "results_chat/..._../../..."` escapes the output tree; the gate reads outside `.`, and the canary persistence path can call `ensure_private_dir_0700`/`write_private_0600_atomic` on an outside directory.
   - Impact: read of arbitrary files during the gate; potential chmod/overwrite outside the private output directory if the persistence block runs with a forged `cpm` record. Requires local state write access, so this is hardening rather than a remote bypass.
   - Minimal fix: require `re.fullmatch(r"track_b_p2b_ember_[a-z0-9_]+", sname)` and reject `/`, `\\`, `..`, and empty components before constructing any path.

4. A1 verified-output dedup is fail-open when `verified_outputs` is absent, and `catalog_complete` does not require the check to have run.
   - Files: `run_meta_wave2_p2b.py:2462-2468` (returns `phase2_a1_outputs_checked: False` with zero failures), caller `:2924-2929`, `catalog_complete` at `:3060-3067`.
   - Trigger: point `--phase2a1-dir` at a directory that has `inputs/` but no `verified_outputs/` (or an unmounted A1 output tree). The prompt-overlap audit still passes; the output-level dedup is silently skipped and `catalog_complete` can still be true.
   - Impact: the stated “zero overlap vs verified Lean output hashes” invariant is not enforced for that run; duplicate accepted records can survive into the final catalog without an error.
   - Minimal fix: require `phase2_a1_outputs_checked is True` for catalog completion (or fail closed when `require_prior_disk` is true), and surface the flag in the dry-run manifest.

5. A post-canary `--max-rows` partial slice is not A1-output-deduped.
   - Files: `run_meta_wave2_p2b.py:2541-2571` (canary glob only runs when `canary_rows_per_model is not None`), `:2924-2929` (dedup called with `canary_rows_per_model=None` for `--max-rows`), gate acceptance `:1479-1508`.
   - Trigger: successful canary, then `--live --max-rows 40` where one of the 40 accepted records duplicates an A1 verified output. `_enforce_phase2a1_verified_output_dedup` filters only `verified_outputs/<shard>_verified.jsonl`, which does not exist for a partial slice; `results_chat/<shard>_canary_40_verified.jsonl` is left untouched, and the gate accepts its count/SHA.
   - Impact: the partial-slice verified artifact can contain A1 duplicates; the eventual full-shard run re-dedups, so this is a transient integrity/audit mismatch, not a spend breach.
   - Minimal fix: apply `_filter_jsonl_file` to `results_chat/<sname>_canary_*_verified.jsonl` for `max_rows` runs as well, and update the slice `verification_summary` count/SHA.

6. Test rigor gaps.
   - Files: `test_meta_wave2_p2b.py:2997-2999` (any non-empty result dict counts as a pass), `:1636` (canary gate validated without `output_dir`, so the disk SHA binding is not exercised in the full-24 simulation), `:711-713` (requires `staged/` and `staged_phase2/`), `:2945-2963` (subprocess/Lean dependence).
   - Trigger: a test that raises no error but returns a dict with false values is counted as passed; the full-24 wave test can pass with a `verification_summary` that lacks `verified_jsonl_sha256` because the gate skips disk checks; `test_04`/`test_06` cannot run without the real prior dirs/toolchain.
   - Impact: the suite can report overall pass without exercising the production disk-binding path, and it is not self-contained in the audited directory.
   - Minimal fix: require an explicit per-test success boolean, always pass `output_dir` to `validate_phase2b_canary_receipt` in gate tests, and fail/skip with an explicit GAP rather than returning a passing dict when external fixtures are absent.

7. Live spend does not require `--run-live-lean`, so `catalog_complete` can be true for statically-only verified shards.
   - Files: `run_meta_wave2_p2b.py:3136` (`--run-live-lean` default false), `:3308-3309` (`run_leanchecker=args.run_live_lean`), `:3060-3067` (`catalog_complete` has no Lean-strength condition); `run_meta_wave2_slices.py:220-222` (verified statuses include `verified_static_only`).
   - Trigger: `--live --confirm-live-spend` without `--run-live-lean`. Full shards are marked `verified_static_only`, `verified_all`/`catalog_complete` can be true, and the manifest reports the full expected theorem count even though no Lean kernel/`leanchecker --fresh` check occurred.
   - Impact: the status name is honest, but the pre-spend run can complete the catalog with static schema validation only, violating the stated Lean-verification integrity expectation.
   - Minimal fix: require `--run-live-lean` for `--live --confirm-live-spend`, or gate `catalog_complete` on `verified_lean_kernel`/`verified_lean_axioms_only` and record the verification strength explicitly in the manifest.

## GAP

- The directory contains only `run_meta_wave2_p2b.py`, `test_meta_wave2_p2b.py`, `run_meta_wave2_slices.py`, `phase2b_manifest.json`, `chat_dryrun_manifest.json`, `SHA256SUMS`, and `sample_24_prompt_rows.jsonl`. The 24 `inputs/*.jsonl`, `state.json`, `results_chat/`, `verified_outputs/`, `staged/`, and `staged_phase2/` are absent. Therefore the 25 `SHA256SUMS` digests (including `phase2b_manifest.json`’s `9518081228933bd7cc942fb1457ae903cefdaf12112f7a0cafa4494796af66b0`) cannot be independently recomputed, and the artifact’s claimed 25/25 verification cannot be reproduced here.
- The Phase-1 5,604-row / Phase-2 A1 8,800-row overlap proof cannot be independently recomputed without the prior `inputs/` trees; only the manifest-reported counts and the code’s assertion logic were verifiable.
- Base-engine functions referenced but not included in the excerpt slices could not be line-verified: `validate_phase2_budget_caps`, `_ensure_chat_state_section`, `_verified_output_intact`, `_status_meets_or_exceeds_target`, `_SKELETON_STRIP_PATTERNS`, `_validate_ambiguous_row_entry`, and the full `ChatRowSpec`/`BatchSpec` definitions. In particular, the exact base canary-mode cap for `--max-rows` (whether `$0.10` or `$1.00`) is inferred from the wrapper’s `$1.00` clamp and the tests, not from the base source.
- The suite cannot be executed under this audit’s read-only/no-shell constraint, and it additionally requires a real Lean 4.36.0 toolchain and the absent `staged/` directories. “Tests pass” is therefore not claimed; only source-level assertions were inspected.
- Whether the staged `chat_dryrun_manifest.json` and `phase2b_manifest.json` were generated from the exact audited revision is unprovable. The stale projection keys and the `files_checked: 29` value indicate at least the chat manifest predates the current code; the catalog manifest is structurally compatible but its SHA is unverified.
- Runtime behavior of `--only-shard <other shard>` after a canary, `--max-rows 80` after 40, and repeated `--max-rows 720` progression has no direct test; the code path is the same as the tested prefix path, but the missing cases are a residual coverage gap.

CRITICAL: 0 | MAJOR: 2 | MINOR: 7

session_id: local-1202bb66e6e31c71763460e72af9837bae8f9d94f1358aa6f555189d0a134748
~~~
