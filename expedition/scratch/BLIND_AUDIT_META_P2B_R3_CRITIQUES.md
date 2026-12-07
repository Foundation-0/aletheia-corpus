# Blinded 2-Arch H4 External Critiques Archive (R3): Meta Wave-2 Phase-2b Pre-Spend Final Clearance

- **Date (UTC):** `2026-12-06T10:42Z`
- **Audit Worker / Directive:** `council-meta-p2b-r3` (`#7094`, `$HOME/Projects/expedition/scratch/BRIEF_COUNCIL_META_P2B_R3.md`)
- **Snapshot Scope:** `$HOME/.cache/aletheia-snaps/meta_p2b_r3_audit/r3/` (`chmod 0700`/`0600`, `PYTHONDONTWRITEBYTECODE=1`, `8` files: `run_meta_wave2_p2b.py`, `test_meta_wave2_p2b.py`, `run_meta_wave2_slices.py` [targeted base-runner excerpts], `phase2b_manifest.json`, `chat_dryrun_manifest.json`, `SHA256SUMS`, `META_WAVE2_P2B_FIX_R2_RECEIPT.md`, `sample_20_prompt_rows.jsonl`; `0` credentials, `0` raw API outputs, `0` `/home/` leaks).
- **Clean-Prompt Compliance:** Zero vendor, model, tier, or CLI names inside shared prompt (`PROMPT_PANEL.md` `49` L, `6,503` B, `sha256:4040a0426593f1846bbaf32f3ef04e55532d9b32794c7768f5a8c462c44f5a82`, `PROMPT_CLEAN=1`). **`H4` Zero-Claude enforced (`rc=0`, `route=PASS h4=PASS`).**

---

## Panel A — `vibe` (`mistral-large-4-0`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --scope pure-lean --timeout 360`
- **Telemetry:** `rc=0`, `69.4s`, `26` read-only `file_system.read_file` effects (`0` bash/write calls), `635,163` B raw JSON log / `4,429` B extracted (`28` L, `sha256:328a4785a276c83692e22dce9610a7060f047a9fddfbd3ea427550662b8288e9`).

~~~text
All files read. Final audit below.

VERDICT: CLEAR_FOR_LIVE_SPEND

## Closure Matrix

| ID | Status | Evidence |
|---|---|---|
| P0-1R | CLOSED | `run_meta_wave2_p2b.py:104-107` (resumable status set), `:1131-1464` (`validate_phase2b_canary_receipt`: receipt field/rate checks, `shard_comp >= rows_chk`, `input_sha256` match, non-blank/non-`verification_failed` status, canonical `phase2b_canary_gate`/`canary_quality_gate` required, on-disk ledger `[0..rows_chk-1]` prefix at `:1296-1330`, on-disk canary/verified SHA-256 + line-count at `:1332-1454`). Traced against base transitions `run_meta_wave2_slices.py` `[L9453-9458]` (`halted_ambiguous`), `[L9828-9840]` (`halted_incomplete`/`halted_budget`), `[L9649]` (`in_progress`), `[L10281]` (`complete`); `t08` REPRO1a/b/c resumes + 14 negative controls (`test_meta_wave2_p2b.py:1150-1420`). No lockout path found. |
| P1-3R | CLOSED | `main()` pre-key-read `run_meta_wave2_p2b.py:3185-3196` (non-canary: canary receipt + `_require_no_verification_failed_shards`; canary w/ state: verification-failed check); pre-dispatch `:2558-2573` (all live runs unconditional; partial/canary offline unconditional; full offline with `allow_reverify_shards` for selected only); post-execution `:2869-2891` (failed_after → overall_pass=False, RC=1); dry-run reconcile `:2166` reports failed shards. `t09` REPRO2 blocks live canary, offline canary, non-selected offline, CLI pre-key-read with `ERR_PRIOR_SHARD_VERIFICATION_FAILED` (`test_meta_wave2_p2b.py:1900-2000`). |
| P2-1R | CLOSED | `_build_wave_schedule_and_select` `:1855-1865` — `pending == 0` requires status in `VERIFIED_SHARD_STATUSES`, else stays uncompleted; `t10` `T10_P2_1R_BLANK_STATUS` (`test_meta_wave2_p2b.py:2090-2113`). |
| P2-2R | CLOSED | `verify_phase2b_sha256sums` `:1481-1547` (all 25 entries incl. manifest) + `_verify_phase2b_live_manifest_and_generator_shas` `:1551-1607` (generator-byte parity `ERR_PHASE2B_STAGED_DRIFT`, manifest-in-SHA256SUMS binding + per-shard SHA/row_count `ERR_PHASE2B_MANIFEST_SHA_MISMATCH`), called live `:2597-2609`; `t10` tamper + consistent-rewrite drift blocks. |
| P2-3R | CLOSED | `run_phase2b_dry_run` outer `PHASE2B_LOCK_FILENAME` + inner lock `:2072-2075`; live/offline `:2547-2554`; `t10` `P2_3R_DRYRUN_OUTER_LOCK`, `t08` outer-lock contention. |
| P2-4R | CLOSED | Offline partial `--max-rows` pre-check `:2708-2762` raises `ERR_PHASE2B_OFFLINE_PARTIAL_MAX_ROWS_CAP` when committed > $1.00; whole-shard pass-through `w2_max_rows=None`; `t10` `P2_4R_OFFLINE_MAX_ROWS_GT1` + `T10_P2_4R_OFFLINE_WHOLE_SHARD_OK`. |
| P2-5R | CLOSED | `catalog_complete` 24-shard scope `:2958-2969`; `track_b_cap <= max_budget` `:759-767` (`ERR_PHASE2B_TRACK_B_EXCEEDS_MAX_BUDGET`) and `_resolve_budget_args` default `:3096-3100`; `finally` `OSError`/`Wave2Error` guards in `repair_private_tree_0600_nofollow` `:440-507` and atomic-writer finally blocks `:425-432`; `t10` 5RA/5RB/5RC. |
| P2-6R | CLOSED | Disk canary SHA/count `:1296-1454`; thread-safe `_enforce_private_0600_w2_writes` hook `:395-425` forces `0o600` into all `W2.write_lf_file_atomic` under output_dir (base writes at `[L9190,L9473,L9478,L9640,L10279]` all routed through it; append path `[L596-647]` already `0o600`); crash-guard `finally repair_private_tree_0600_nofollow` `:2379` / `:2950`; offline non-selected barrier `:2564-2572`; `t09` zero-mid-wave-0644 + rogue-0644 crash repair, `t08` `CANARY_DISK_SHA_TAMPER`. |

## Budget / Schedule / Lock / Test Rigor
Exact-`Fraction` arithmetic throughout; `$33.50 = Fraction(3350,100) < Fraction(35009188,1e6) = $35.009188` (`:78-81`, `:722-744`); Wave-1 worst-case $32.173642 <= $33.50 and projection `[14,6,2,1,1]` → $32.111631 confirmed in `chat_dryrun_manifest.json`; model lock rejects wonder/spark in every path (`:680-706`); zero-overlap audit dual-phase with 0 overlaps; tests exercise real `W2.execute_live_chat` via loopback mock, not vacuous stubs.

## New Issues
None.

## GAP (unverifiable from this snapshot only, not defects)
- Full `run_meta_wave2.py` (11,230 lines) is present only as excerpt slices; regions outside the cited `[Lxxxx]` ranges (e.g., `verify_and_deduplicate_jsonl`, HTTP client) were not independently re-read.
- Full prior-wave inputs (`staged/`, `staged_phase2/` full JSONLs) and all 24 full shard inputs are outside this snapshot; overlap/drift conclusions rely on the recorded manifests + test suite.

CRITICAL: 0 | MAJOR: 0 | MINOR: 0
~~~

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --scope pure-lean --timeout 480`
- **Telemetry:** `rc=0`, `230.0s`, `14,072` B (`80` L, `sha256:975f2904cecc538f10c7e8f0ffaeb81d199ee14307fef0bea7a847d850f50346`).

~~~text
VERDICT: HOLD

Scope note: read-only review of all nine snapshot files (full orchestrator, full test suite, base-runner excerpts, manifests, sums, sample rows). No execution, no writes, no network. Arithmetic below was re-derived by hand in exact rationals and cross-checked against the manifest's stored rationals.

────────────────────────────────────────
1. CLOSURE MATRIX (Round-3 claims)
────────────────────────────────────────
P0-1R — CLOSED (for the defined post-canary halt/resume paths)
  Evidence: run_meta_wave2_p2b.py:96-98 (resumable set), :1226-1247 (status/ambiguous/completed>=rows_checked, verification_failed rejected), :1249-1294 (canonical gate required; shard-level gate required for partial_canary), :1296-1319 (receipt vs canonical canary SHA consistency), :1321-1356 (ledger input_sha + [0..rows_chk-1] prefix), :1358-1454 (on-disk artifact presence/count/SHA).
  Base transitions exercised: run_meta_wave2_slices.py [L9454-L9459] halted_ambiguous, [L9821-L9884] halted_budget/halted_ambiguous/halted_incomplete, [L9888-L9922] verified reuse.
  Negative/positive controls are real, not vacuous: test_meta_wave2_p2b.py:1145-1184 (12 controls incl. blank/unknown/verification_failed and gate removal on every resumable status), :1284-1406 (REPRO1a halted_ambiguous via real W2 on HTTP 500 + resume + Wave-2 on shard 1), :1408-1489 (REPRO1b halted_incomplete at completed==rows_checked), :1491-1570 (halted_budget). Counts reconcile: 7 + 5 + 1 + 1 = 14, matching the receipt.
  Caveat: one *different* fail-closed lockout path remains (MAJOR-1 below); it is not the halted_* resume path itself.

P1-3R — CLOSED
  Evidence: :2561-2566 (unconditional barrier on every live run incl. --phase2b-canary; partial/canary offline; else allow-reverify only for selected specs), :2569-2572 (non-selected offline barrier), :3178-3195 (pre-key-read barrier on both CLI live branches), :2904-2930 (post-execution re-assertion from state + per-shard reports), :2130-2181 (dry-run reconcile preserves prev status verbatim — _summarize_chat_ledger passes status through, slices [L8507-L8559]).
  Laundering check: no code path writes partial_canary over verification_failed; the only status writer in the dedup helper sets verification_failed ( :2447, :2474). Tests: :1826-1912 (REPRO2 live + canary + status unchanged), :1914-1951 (offline canary + non-selected offline), :1953-1982 (CLI pre-key-read with 0o000 probe).

P2-1R — CLOSED. :1855-1865 requires `st_s in verified_statuses` when pending==0; test :2087-2109.

P2-2R — CLOSED, with a residual gap. :1474-1542 verifies every SHA256SUMS entry on disk; :1551-1570 deterministic-generator byte parity for each active shard; :1572-1607 manifest input_sha256/row_count parity; :2597-2609 requires non-null audit before dispatch. Tests :2111-2195 (manifest tamper + fully consistent input/manifest/sums rewrite). Residual: MINOR-1.

P2-3R — CLOSED. Outer→inner ordering at :2072-2075 (dry-run) and :2547-2554 plus inner re-acquire :2839 (live); W2 itself takes only the inner lock (slices [L9105]), so ordering is globally outer→inner. Test :2197-2217.

P2-4R — CLOSED. :2707-2762 reconciles cumulative spend and raises ERR_PHASE2B_OFFLINE_PARTIAL_MAX_ROWS_CAP before clamping to the base engine's $1.00 partial-slice cap; whole-shard multiples pass `w2_max_rows=None`. Test :2219-2309 (offline $5 committed + --max-rows 2 blocked; --max-rows 4 succeeds).

P2-5R — CLOSED. :2958-2969 full 24-shard scope for catalog_complete; :759-767 track_b<=max_budget; :3096-3100 default track_b=raw_max; :333-507 OSError/Wave2Error-guarded fchmod in every repair/finally path. Tests :2253-2261, :2311-2377.

P2-6R — CLOSED. :1296-1454 disk canary SHA/count; :395-425 thread-safe global write hook forcing 0o600 into os.open for everything under output_dir; :2780-2836 scope of the hook covers the whole W2 execution; :2564-2572 offline barrier. I traced every base-runner write path in the excerpts: write_lf_file_atomic (ledger, verified outputs, canary files, temp files), save_json_pretty_lf→write_lf_file_atomic (state.json, global name lookup so the patch applies), append_lf_line_sync_nofollow (results jsonl, explicit 0600), plus wrapper writers at explicit 0600. No write inside output_dir escapes 0600; a rogue externally-created 0644 is repaired in finally (:2992) and the strict audit fails closed (:2934). Test :2004-2067 proves the hook is live mid-wave (0o600 at the instant of a default-mode W2 write) and repairs a planted 0644 after a crash.

Budget / schedule / model lock / overlap — CONFIRMED
  Constants: :74-78 ($33.50 vs $35.009188 → $1.509188 buffer), :90 rate 14,866,496/8,000,000,000.
  Re-derived exactly: per-shard actual 1.33798464; Wave-1 admitted 14 shards, cumulative worst case 321,736,422/10,000,000 = 32.1736422 ≤ 33.50 (headroom 1.3263578); 15 shards = 34.4716023 → correctly excluded; schedule [14,6,2,1,1] (13.7892126 ≤ 14.76821504; 4.5966205 ≤ 6.7403072; 2.2986542 ≤ 4.06433792; 2.2986542 ≤ 2.72635328); final 32.11163136. All match chat_dryrun_manifest.json:37, :99-105, :93-96 and phase2b_manifest.json:2,34.
  Full-catalog worst case 55.156354 (manifest :221-222) — the catalog is only completable because admission is re-run each wave against *actual* committed spend (：1754-1763, :1820-1831, :1898-1906); if actual drifts toward worst case the run halts with deferred shards rather than overspending. Correct fail-closed direction.
  Model lock is three-deep (spec construction :277-304 + :614-626, lock validator :675-708, staged-row reload with expected_model :1980-1988/:2585-2593) and W2 re-filters excluded rows (:9334-9341). Zero-overlap is bound to real prior dirs with deterministic hashing (:968-1075) and the manifest records 0/0/0/0 with 14,404 prior rows (:712-737).

────────────────────────────────────────
2. NEWLY FOUND ISSUES
────────────────────────────────────────
CRITICAL
  None. No spend-cap leak, no model-lock escape, no output/permission bypass, and no verification_failed laundering path found. The $33.50 bound holds at both admission and per-row reservation (slices [L9370-L9407], [L9654-L9675]); permissions hold on every write path I could trace.

MAJOR

M1. A sanctioned partial-slice run on the canary shard destroys the canary artifact and rewrites the shard's verified SHA, permanently (until re-canary) invalidating the canary receipt — the next live run is blocked with ERR_PHASE2B_CANARY_REQUIRED.
  Evidence chain:
    - run_meta_wave2_p2b.py:2688-2692 — with `--max-rows 40` and a 720-row spec, `max_rows < sel_total_rows`, so `w2_max_rows=40` (partial path) and `w2_max_budget` is clamped to $1.00 (:2694-2696). Help text advertises exactly this mode (:3025-3032).
    - run_meta_wave2.py [L9968-L10049] (slices :2193-2276) — because `is_partial_slice`, the shard is written with `shard_st="partial_canary"`, a new `results_chat/<shard>_canary_40_verified.jsonl`, and `_remove_stale_canary_files(..., keep_name=<40-row file>)` [L10046-L10047], which unlinks the 5-row canary file the receipt was hashed against ([L7131-L7147]).
    - run_meta_wave2_p2b.py:2344-2346 — that summary (status partial_canary, `verification_summary.verified_jsonl_sha256` = the 40-row SHA) is persisted to state.json.
    - run_meta_wave2_p2b.py:1427-1442 — the next live run takes the `is_partial_canary` branch and requires `vs.verified_jsonl_sha256 == rec_canary_sha` (= the 5-row SHA still stored in `canary_passed_models`/`phase2b_canary_gate`, set at :2891-2893). Guaranteed mismatch; also `_check_canary_file_disk(results_chat/<shard>_canary_5_verified.jsonl)` fails on the deleted file (:1365-1369).
  Trigger (minimal): `--phase2b-canary --live` → `--live --max-rows 40` → any subsequent `--live` (receipt validated at :2560 and again pre-key-read at :3189) ⇒ rc=1, ERR_PHASE2B_CANARY_REQUIRED, 0 HTTP.
  Impact: fail-closed; no spend, permission, or verification-integrity breach; recoverable with `--verify-chat-offline --phase2b-canary` ($0, :1002-1028 path) or a $0.03 live re-canary. But it locks the pipeline on a documented CLI mode and contradicts the P0-1R "resume cleanly" guarantee, since the artifact named in the attestation is deleted by a legitimate run.
  Why tests miss it: test_meta_wave2_p2b.py:565-609 exercises `--max-rows 40` then `45` with `require_canary_pass=*** so the receipt is never re-validated; no test re-validates the canary receipt after a partial slice.
  Minimal fix (either): (a) in `_remove_stale_canary_files` call sites [L10046-L10047]/[L2506], pass `keep_name` for the path recorded in `chat_state.canary_passed_models[*].canary_verified_path` and never unlink it; or (b) in the `is_partial_canary` branch (:1427-1442) resolve the artifact from `rec.canary_verified_path` + `rec.canary_verified_sha256` (present on disk, line count == acc_cnt) instead of insisting on `results_chat/{sname}_canary_{rows_chk}_verified.jsonl`, and drop the `vs_sha == exp_can_sha` equality when the shard's current slice is a different (larger) partial run whose ledger prefix still covers [0..rows_chk-1]. Option (a) is one-line and preserves the attestation.

MINOR

m1. P2-2R manifest parity is bypassable by deleting the catalog file.
  run_meta_wave2_p2b.py:1572-1574 returns early when `phase2b_manifest.json` is absent, and :1525-1542 never requires a manifest entry in SHA256SUMS. Deleting the file (and its sums line) leaves live/offline runs proceeding on generator parity alone — the manifest half of the claimed P2-2R closure is then unenforced. Impact is limited (specs come from code constants; inputs still bound to generator bytes), but the receipt's "manifest parity required" statement is too strong. Fix: `W2.require(man_path.exists(), "ERR_PHASE2B_MANIFEST_MISSING", ...)` instead of returning, and require `has_man_in_sums` before the early exit.

m2. `cumulative_wave_worst_case_usd` is mislabeled and non-monotone.
  :1685-1697 computes it as expected-actual committed + one wave's worst case; chat_dryrun_manifest.json:141 (32.520998) → :162 (31.356374) → :179 (31.733826) → :195 (33.072301) decreases mid-schedule. The binding admission check (:1820-1831) is correct, but a reviewer reading the projection could conclude a later wave has more worst-case headroom than an earlier one. Fix: rename to `post_wave_expected_plus_wave_worst_case_usd` and add a separate monotone `max_cumulative_expected_plus_wave_wc`.

m3. Canary receipt does not cross-check `accepted_unique_count` against the gate's `valid_json_count`/`rows_checked`.
  :1199-1200 accepts `acc_cnt >= 1`; the file check only requires line count == acc_cnt (:1382-1388). A state.json claiming rows_checked=5, valid_json_count=4, accepted_unique_count=1 plus a 1-line artifact with matching SHA passes. Self-asserted attestation nit (no spend/permission effect). Fix: require `acc_cnt * 5 >= rows_chk * 4` (mirror of the valid-json floor) and `acc_cnt <= vjson`.

────────────────────────────────────────
3. GAP (unverifiable confined to this snapshot — not code defects)
────────────────────────────────────────
G1. The spend ceiling proof rests on `estimate_request_worst_case_usd` (and `_reconcile_chat_usage_cost`, `verify_and_deduplicate_jsonl`, `MetaBatchHTTPClient`, `_slice_chat_rows`, `validate_phase2_three_family_canary_receipt`), which are outside the snapshot: run_meta_wave2_slices.py contains only ~1,436 of the base runner's 11,230 lines. I verified the *caller* fail-closed behaviour (reserve per row, halt when `eff_cost > worst_case`, halt when actual+reserved > cap — slices [L9370-L9407], [L9654-L9692]) but cannot prove the estimator is a true upper bound, so the guarantee is "cap + (≤ concurrency × per-row excess)" if the estimator were ever low.
G2. Prior-wave and staged inputs are absent: `staged/` (5,604), `staged_phase2/` (8,800), and `staged_phase2b/inputs/*.jsonl` (24 files) are not in the snapshot (only SHA256SUMS digests and 20 sample rows). The 17,280-vs-14,404 overlap counts, the 26/26 byte-parity claim, and all 24 input digests therefore cannot be recomputed here.
G3. Runtime/state artifacts (`staged_phase2b/state.json`, `results_chat/*`, `verified_outputs/*`) and the base files `run_meta_wave2.py`, `test_meta_wave2.py` are absent, so the suite cannot even import in this directory (test_meta_wave2_p2b.py:50, :713 hard-require them), and the receipt's own digests/sizes and the 10/10 + 3x run logs cannot be re-verified without hashing/execution.

────────────────────────────────────────
4. COUNTS
────────────────────────────────────────
CRITICAL: 0 | MAJOR: 1 | MINOR: 3

Bottom line: the money, model-lock, overlap, and file-permission invariants are sound and I could not construct a cap overshoot or a verification_failed laundering path. The hold is narrow: one fail-closed lockout (M1) triggered by the documented `--max-rows` partial-slice mode on the canary shard, which deletes the very artifact the canary attestation hashes, plus the manifest-deletion gap in P2-2R. If you accept the $0 workaround (always run `--verify-chat-offline --phase2b-canary` immediately after any partial-slice probe, or avoid partial `--max-rows` on the canary shard altogether), spend can proceed with M1 and m1 tracked as pre-spend follow-ups; otherwise apply the one-line keep_name fix and re-run t02/t09.

session_id: local-de4f64024232ad60d48714414fb48a461a164f614e7247b50d7f26e30c1ad13e
~~~
