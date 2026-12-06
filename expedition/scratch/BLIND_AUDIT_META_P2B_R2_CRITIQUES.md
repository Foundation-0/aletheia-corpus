# Blinded 2-Arch H4 External Critiques Archive (R2): Meta Wave-2 Phase-2b Pre-Spend Re-Audit

- **Date (UTC):** `2026-12-06T09:42Z`
- **Audit Worker / Directive:** `council-meta-p2b-r2` (`#7072`, `$HOME/Projects/expedition/scratch/BRIEF_COUNCIL_META_P2B_R2.md`)
- **Snapshot Scope:** `$HOME/.cache/aletheia-snaps/meta_p2b_r2_audit/r2/` (`chmod 0700`/`0600`, `PYTHONDONTWRITEBYTECODE=1`, `9` files: `run_meta_wave2_p2b.py`, `test_meta_wave2_p2b.py`, `run_meta_wave2.py` [targeted interaction slices only], `phase2b_manifest.json`, `chat_dryrun_manifest.json`, `SHA256SUMS`, `META_WAVE2_P2B_DESIGN_RECEIPT.md`, `META_WAVE2_P2B_FIX_RECEIPT.md`, `sample_20_prompt_rows.jsonl`; `0` credentials, `0` raw API outputs, `0` `/home/` leaks).
- **Clean-Prompt Compliance:** Zero vendor, model, tier, or CLI names inside shared prompt (`PROMPT_PANEL.md` `68` L, `8,189` B, `sha256:5083d0f6cb795bcec6a3a956a53724d190f7c080cb8f2dbc093849042a52d88b`, `PROMPT_CLEAN=1`). **`H4` Zero-Claude enforced (`rc=0`, `route=PASS h4=PASS`).**

---

## Panel A — `vibe` (`mistral-large-4-0`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --scope pure-lean --timeout 360`
- **Telemetry:** `rc=0`, `55.4s`, `30` read-only `file_system.read_file` effects (`0` bash/write calls), `537,440 B` raw JSON log / `5,013 B` extracted (`29` L, `sha256:112b122b6b0eaa58015d4f0cbbc37f1945108067a360b6114e7470b56ffde582`).

~~~text
All in-scope files and targeted base-runner slices are read. Compiling the adversarial audit.

VERDICT: CLEAR_FOR_LIVE_SPEND

| Finding | Status | Evidence |
|---|---|---|
| P0-1 | CLOSED | `run_meta_wave2_p2b.py:1027-1120` `validate_phase2b_canary_receipt` validates immutable `canary_passed_models` receipt (passed=True, reason OK, model/effort/6144, rows 1..5, vjson≥4/5, flen≤1/5, hfat=0, acc≥1, hex64 `input_sha256` == shard entry) across `partial_canary` (amb==0, comp≥rows) / `VERIFIED_SHARD_STATUSES` / post-canary `in_progress` (comp>rows or amb>0); requires shard-level `canary_quality_gate` when present and canonical `phase2b_canary_gate`/`canary_quality_gate` after W2 overwrites shard vs (`run_meta_wave2.py:10151-10475` omits `canary_quality_gate` on full-shard verify). Canonical gate persisted at p2b:2465-2485; pre-key-read gate in `main()` p2b:2695-2705 before `load_meta_api_key`; negative controls (missing cpm, passed=False, gates removed/false, shard0=verification_failed, failed canary→0 HTTP) all in `test_08` (test_meta_wave2_p2b.py:1063-1230). |
| P1-1 | CLOSED | `_resolve_budget_args` p2b:2755-2800 uses `canary_mode=bool(args.phase2b_canary)`; `[1,100000]` range enforced at p2b:2756, 1720, 2180; `--phase2b-canary`+`--max-rows` → `ERR_MUTUALLY_EXCLUSIVE_MODES` (p2b:2680, W2:9088-9093). Live alignment p2b:2330-2355: whole-shard (`max_rows>=sel_total`) → `w2_max_rows=None` (no $1 clamp, up to $33.50); partial ≤$1.00 wc → clamp to `PHASE2_CANARY_HARD_BUDGET_CAP_USD`; partial >$1.00 → `ERR_PHASE2B_PARTIAL_SHARD_LIVE_CAP` pre-HTTP. Matches W2's `canary_mode=(canary_rows_per_model is not None or max_rows is not None)` at W2:9088-9093. Tests t02 cover 40/45/720/400/0 (test:501-700). |
| P1-2 | CLOSED | Hand-check: 17,280 × $14,866,496/8e9 = $32.111631 (`12543606/390625`); $35.009188−$33.50=$1.509188; Wave-1 wc `160868211/5000000`=$32.173642≤$33.50; schedule `[14,6,2,1,1]` in `chat_dryrun_manifest.json:135-141` matches `project_phase2b_wave_schedule` (p2b:1245-1310) and `wave_summary`/`wave_verified_all`/`catalog_complete`/`wave_status` surfaced at p2b:2520-2560; receipts §2/§6 consistent. |
| P1-3 | CLOSED | `_enforce_phase2a1_verified_output_dedup` p2b:2040-2160 recomputes `verified_jsonl_sha256`, syncs `accepted_unique_count/records`, sets `verification_failed` on floor failure, compatible with `W2._verified_output_intact` (W2:7094-7110). `_require_no_verification_failed_shards` at pre-key-read (p2b:2705), pre-dispatch (p2b:2232), and post-execution (p2b:2490-2510, forces overall_pass=False→RC=1); t09 Parts A/B verify SHA sync, reuse, RC=1. |
| P1-4 | CLOSED | `_fchmod_nofollow` p2b:280-300; `write_private_0600_atomic`/`save_private_0600_json` finally-chmod p2b:315-345; `repair_private_tree_0600_nofollow` in try/finally of both `run_phase2b_dry_run` (p2b:2035) and live wrapper (p2b:2565); strict `fix_created_files=False` audit p2b:2495; crash-path test t09 Part C. |
| P1-5 | CLOSED | Byte-compare vs generator with `ERR_PHASE2B_STAGED_DRIFT` p2b:1660-1680; t05 launders SHA256SUMS then still blocked. |
| P2-1 | CLOSED | t01 exact 24/17,280/8×3/seeds `range(10000,27280,720)` (test:265-300). |
| P2-2 | CLOSED | `verify_phase2b_sha256sums` verifies all 25 entries incl. `phase2b_manifest.json` (p2b:1135-1200); SHA256SUMS has 25 lines; t05 tamper test. |
| P2-3 | CLOSED | dry-run persists dirty ledger/state at 0600 (p2b:1800-1830); t02 `T02_P2_3_PERSIST_RECONCILE`. |
| P2-4 | CLOSED | `uncompleted` empty → `wave_mode="complete"` return (p2b:1540-1565); live wrapper 0-HTTP integrity pass (p2b:2360-2390); t08 `T08_WAVE_COMPLETE_NOOP`. |
| P2-5 | CLOSED | Outer `meta_wave2_p2b.lock` held across preflight→W2→dedup→audit (p2b:2205), inner W2 lock separate; `ERR_LOCK_CONTENTION` test t08. |
| P2-6 | CLOSED | canary dedup syncs counts/SHA + clears `phase2b_canary_gate` on zero-kept (p2b:2100-2130, 2465-2485); t06 dual P1+A1 dedup assertions. |

CRITICAL: None
MAJOR: None
MINOR:
- `run_phase2b_chat_live_or_offline` skips the pre-dispatch `_require_no_verification_failed_shards` when `offline_verify_only=True` (p2b:2230 gate is inside `not offline_verify_only`); fail-closed is preserved via the post-execution `failed_after` check forcing RC=1 (p2b:2495-2510, proven by t09 Part B CLI RC=1), but the barrier is post-hoc in offline mode rather than pre-dispatch. No spend risk ($0 offline); cosmetic hardening only.

GAP (disk outside this snapshot, not defects):
- `test_04` requires real `staged/inputs` (5,604 rows) and `staged_phase2/inputs` (8,800 rows); only the recorded audit digests (`prior_prompt_set_sha256=93f9cfcd…`, counts) in `phase2b_manifest.json`/`chat_dryrun_manifest.json` are verifiable here.
- The 24 `staged_phase2b/inputs/*.jsonl` shards are absent (only `sample_20_prompt_rows.jsonl`), so `SHA256SUMS` 25/25 cannot be re-verified against disk in this snapshot; the manifest's `sha256sums_audit.entries_verified=25` is receipt-level evidence only.

CRITICAL: 0 | MAJOR: 0 | MINOR: 1
~~~

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --scope pure-lean --timeout 480`
- **Telemetry:** `rc=0`, `228.9s`, `10,301 B` (`140` L, `sha256:e76e32dc8b8df26535d48162be22ce600d32b27be2721a90a0fd03f034c7057b`).

~~~text
VERDICT: HOLD

CLOSURE STATUS (Round-1 findings, Round-2 adversarial re-check)

  ID    Status    Evidence
  P0-1  CLOSED    Handoff proven: canary snapshot copied to state.chat.phase2b_canary_gate
                  (run_meta_wave2_p2b.py:2465-2482); validation accepts partial_canary /
                  VERIFIED_SHARD_STATUSES / post-canary in_progress and requires shard-level
                  OR canonical chat-level gate after full-shard completion (:1106-1176);
                  W2 drops canary_quality_gate on auto full verify (run_meta_wave2.py:10177-10188,
                  10290-10297) exactly as assumed. All 6 negative controls fail closed pre-key-read
                  (:2750-2762, test:1141-1162). Residual liveness edge: MINOR-2.
  P1-1  CLOSED    canary_mode decoupled from --max-rows (:620-677, :2635-2679, :1712-1726,
                  :2182-2196); strict [1,100000] range in 4 places; partial-shard $1.00 clamp and
                  >$1.00 pre-HTTP refusal (:2320-2339) match W2's canary_mode gate
                  (run_meta_wave2.py:9088-9093). Residual semantic caveat: MINOR-6.
  P1-2  CLOSED    Arithmetic re-derived exactly: 14-shard W1 worst case = 32.1736422
                  (160868211/5000000) <= 33.50, headroom 1.326358; full catalog 55.1563536;
                  projection 32.111631 (12543606/390625), 5 waves [14,6,2,1,1], all admitted
                  (chat_dryrun_manifest.json:90-211). Exit-code caveat: MINOR-1.
  P1-3  OPEN      SHA-256 re-sync itself is correct (:2068-2114, :2431-2444; res+state both
                  updated, _verified_output_intact compatible). But the fail-closed
                  verification_failed barrier is bypassable via --phase2b-canary (MAJOR-1).
  P1-4  CLOSED    _fchmod_nofollow / write_private_0600_atomic / save_private_0600_json /
                  repair_private_tree_0600_nofollow + try/finally around both entry points
                  (:325-416, :2025-2026, :2566-2567); crash-path test proves 0644 -> 0600
                  (test:1604-1645). Residual SIGKILL window: MINOR-5.
  P1-5  CLOSED    Byte-for-byte drift gate independent of SHA256SUMS (:1622-1641); laundering
                  SHA256SUMS still fails (test:853-875). Live-path caveat: MINOR-4.
  P2-1  CLOSED    Exact 24/17,280/8x3/range(10000,27280,720)/27,279 bounds (test:194-233).
  P2-2  CLOSED    All 25 entries verified incl. phase2b_manifest.json (:1228-1270; test:813-829;
                  manifest :740-745, SHA256SUMS:25).
  P2-3  CLOSED    Dry-run persists reconciled chat_state/ledgers at 0600 (:1778-1873; test:411-417);
                  lock-scope caveat MINOR-7.
  P2-4  CLOSED    "complete" returns ()/wave_mode=complete (:1528-1548) and 0-HTTP integrity pass
                  (:2372-2400; test:1167-1192). Blank-status gap: MINOR-3.
  P2-5  CLOSED    Outer meta_wave2_p2b.lock spans preflight->W2->dedup->audit (:2202-2430), inner
                  default lock nested inside, order never inverted; contention test (:1194-1213).
  P2-6  CLOSED    cpm.accepted_unique_count + vs counts/SHA synced on dual P1/A1 dedup
                  (:2090-2145; test:932-1000).

CRITICAL: None
MAJOR: 1 MINOR: 8

MAJOR

MAJOR-1  P1-3 barrier is erasable by a canary run (status laundering).
  Trigger trace:
  1. Shard 1 fails the A1-dedup floor -> _enforce_phase2a1_verified_output_dedup sets
     status="verification_failed", deletes verified file (run_meta_wave2_p2b.py:2101-2105).
  2. Operator follows runbook Step 2: --phase2b-canary --live. Both barriers are skipped because
     they are gated on canary_rows_per_model is None (:2213-2217); main's pre-key barrier is also
     skipped for --phase2b-canary (:2752-2762).
  3. W2 re-uses the already-ledgered rows, takes the partial-slice branch
     (run_meta_wave2.py:9968-10051) and rewrites the entry with status="partial_canary"
     (:10113-10121), discarding the 720-row verification_summary.
  4. Post-run check reads the now-laundered state (:2484-2510) -> no failure; the next
     --wave-mode auto run passes _require_no_verification_failed_shards and dispatches/spends
     on the deferred shards.
  Impact: a fail-closed P1-3 control is defeated by a normal, documented command; ~$13 of
  remaining budget can be spent under a condition the control was meant to stop. Total spend
  stays bounded by W2's cumulative cap, so not CRITICAL.
  Minimal fix: call _require_no_verification_failed_shards(state) unconditionally before
  dispatch (drop the canary_rows_per_model is None guard at :2213), and in the partial branch
  refuse/preserve when prev_status == "verification_failed" (same pattern already used for
  verified shards at :10053-10111).

MINOR

MINOR-1  Exit code does not distinguish wave-complete-with-deferred from catalog-complete.
  :2536-2556 sets wave_status="wave_complete_deferred_remaining" but leaves overall_pass=***
  main returns 0 if overall_pass (:2788, :2748). Automation keyed on RC stops after Wave 1
  (~$18.73 spent, 10 shards uncollected). Fix: return 2 (or RC=0 only when catalog_complete)
  when deferred_rows > 0.
MINOR-2  Post-canary in_progress lockout boundary. is_post_canary_in_progress requires
  shard_comp > rows_chk (:1112-1117, :1126). A run interrupted with exactly rows_chk completed
  while status="in_progress" is rejected with ERR_PHASE2B_CANARY_REQUIRED despite a valid
  receipt and passing phase2b_canary_gate. Fail-closed but liveness-hostile; fix: >= with an
  explicit "canary rows are a prefix of the ledger" check.
MINOR-3  Blank shard status treated as complete. _build_wave_schedule_and_select skips a shard
  with pending==0 when st_s is falsy (:1524-1527), so it is never added to uncompleted, never
  appears in deferred_shards (:1569-1589), and can be absent while catalog_complete=True after
  the last wave (state written but status key lost/restored-old). Fix: require
  st_s in verified_statuses for the pending==0 case.
MINOR-4  P1-5 is dry-run-only. The live wrapper re-validates SHA256SUMS only
  (:2242), never generator parity (:1622-1641 is not called) and never compares in_shas to
  phase2b_manifest.json's recorded input_sha256 (:1659-1679). Input + SHA256SUMS + manifest all
  rewritten consistently passes live. Fix: compare each in_sha to the catalog manifest value
  (manifest hash is already bound in SHA256SUMS, :2008-2013).
MINOR-5  Verified output is created world-readable. W2 writes
  verified_outputs/<shard>_verified.jsonl with default mode 0644 (run_meta_wave2.py:535, :10280);
  the 0600 repair happens only after each wave returns (p2b :2512-2516). Multi-hour 0644 window
  per wave, permanent on SIGKILL. Fix: pre-create the path 0600 and/or run W2 under a wrapper
  that rejects non-0600 verified files before each shard.
MINOR-6  Partial --max-rows only works pre-spend. The clamp decision uses cumulative worst case
  including already_committed (:2326-2329), so after Wave 1 (~$18.73) every partial slice,
  however small, raises ERR_PHASE2B_PARTIAL_SHARD_LIVE_CAP. The fix receipt's "partial slices
  <= $1.00 clamp cleanly" holds only at ~$0 committed. Fail-closed; document or compare only
  the selected-slice worst case.
MINOR-7  Dry-run lock scope. run_phase2b_dry_run takes only the default lock (:1733), not the
  outer meta_wave2_p2b.lock (:2202). It can interleave in the gap between the wrapper's inner
  lock release (:2370) and W2's acquisition (run_meta_wave2.py:9105), rewriting state.json,
  ledgers, SHA256SUMS and manifests during a live wave's setup. Fix: take PHASE2B_LOCK_FILENAME
  in the dry run too (outer lock is already ordered outer->inner, so no inversion).
MINOR-8  Canary evidence is self-asserted. validate_phase2b_canary_receipt never checks that
  canary_verified_path exists, nor that verified_jsonl_sha256/accepted_unique_count match the
  canary file on disk (:1042-1186); only ints/ranges/hex64 are validated. Fix: hash-compare the
  canary artifact. Related claim inflation: test t08 hardcodes
  negative_canary_controls_passed=6 (test:1429; 5 state mutations + 1 failed-canary case are
  actually exercised), and t08 Part C fabricates verified_lean_kernel states + ledgers
  (test:1328-1396) rather than running W2 verification, so it proves the scheduler and canary
  gate, not real 24-shard verification; t02's "--max-rows 45 whole-shard" is a 45-row synthetic
  spec (test:542-609), not a 720-row shard. Also note validate_phase2b_budget_caps does not
  require track_b_cap <= max_budget (:659-667), and repair_private_tree_0600_nofollow can raise
  from inside the finally (:390-414) if an entry is unreadable, masking the original exception.

GAP (depends on disk outside this snapshot; not scored as defects or passes)

  G1  staged/ and staged_phase2/ absent. t04 (test:709-730) and the 14,404-row zero-overlap
      proof (manifest :536-553) cannot be reproduced; only self-reported counts exist.
  G2  staged_phase2b/inputs/*.jsonl (24 shards) absent. 25/25 SHA256SUMS verification, the
      29-file NON600=0 tree, the 3x bit-exact dry-run digest 455a0f65..., and the
      "24/24 inputs untouched" claim cannot be re-derived here.
  G3  No hashing/execution tools permitted, so the delivered digests (9562f893..., 3e1da627...,
      22b08521..., 95180812..., 5b9e2fea..., test-output 5e30e8c9...) and the 9/9 leanchecker
      run (7m13s, live_spend 0.000000) are unverified receipt claims.
  G4  Numeric value of W2.PHASE2_CANARY_HARD_BUDGET_CAP_USD, _slice_chat_rows_per_model,
      budget_halted and offline_verify budget semantics sit outside the permitted slices; the
      "$1.00 == base engine partial cap" equivalence is inferred from
      run_meta_wave2_p2b.py:2335-2336, not read. Consequence: the
      --verify-chat-offline --max-rows < shard interaction ($1.00 budget passed to an offline
      verify after >$1 cumulative) could mark budget_halted/RC=1 and is unresolved.
  G5  canonical_json_bytes / serialize_jsonl_deterministic definitions are outside the slices;
      LF termination is inferred (t02 response_sha256 == sha256(stripped+"\n"), test:363 vs
      run_meta_wave2.py:8311-8359). Under that reading, the dedup rewrite
      b"".join(kept) (:2083) is valid JSONL, not corruption.

CRITICAL: 0 | MAJOR: 1 | MINOR: 8

session_id: local-25032d58dbe326ba138d7d1c57d527aeb1d05508d2c5edb9290f5d74694f4459
~~~
