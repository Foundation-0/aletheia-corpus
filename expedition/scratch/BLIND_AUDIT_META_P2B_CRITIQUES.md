# Blinded 2-Arch H4 External Critiques Archive: Meta Wave-2 Phase-2b Pre-Spend Audit

- **Date (UTC):** `2026-12-06T08:42Z`
- **Audit Worker / Directive:** `council-meta-p2b` (`#7058`, `$HOME/Projects/expedition/scratch/BRIEF_COUNCIL_META_P2B.md`)
- **Snapshot Scope:** `$HOME/.cache/aletheia-snaps/meta_p2b_audit/r1/` (`chmod 0555`/`0444`, `7` files, `4,332` lines total: `run_meta_wave2_p2b.py`, `test_meta_wave2_p2b.py`, `phase2b_manifest.json`, `chat_dryrun_manifest.json`, `SHA256SUMS`, `META_WAVE2_P2B_DESIGN_RECEIPT.md`, `sample_20_prompt_rows.jsonl`; `0` credentials, `0` raw API outputs, `0` `/home/` leaks).
- **Clean-Prompt Compliance:** Zero vendor, model, tier, or CLI names inside prompts (`PROMPT_VIBE.md` `sha256:ca7556f6eaf92947d7a7dfa196b3a2a3be811be8ba8b5f0c46fddda48a64a1dc`, `PROMPT_HERMES.md` `sha256:810da63ae18afe96a1182d63c7525486074899cbc59aa9a7f61ecb2765450f80`). **`H4` Zero-Claude enforced (`rc=0`, `route=PASS h4=PASS`).**

---

## Panel A — `vibe` (`mistral-large-4-0`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --scope pure-lean --timeout 360`
- **Telemetry:** `rc=0`, `50.2s`, `21` read-only `file_system.read_file` effects (`0` bash/write calls), `304,602 B` raw JSON log / `3,920 B` extracted (`29` L, `sha256:d24d128d746851b39d538e50e55d445b366ffd2df7f9348b8b35ff311b2b44d6`).

~~~text
All seven files read in full. Here is the audit.

VERDICT: CLEAR_FOR_LIVE_SPEND

Findings:

- **[MINOR] `run_meta_wave2_p2b.py:1353-1357` + `_resolve_budget_args` L1990-2005** — Passing `--max-rows` without `--phase2b-canary` silently switches the default budget to the $0.10 canary cap (`canary_mode=(canary_rows_per_model is not None or max_rows is not None)`). Fail-closed, so no overshoot, but a Wave-2 re-run with a stray `--max-rows` would be capped at $0.10 instead of $33.50. Fix: decouple `canary_mode` from `max_rows is not None` in `validate_phase2b_budget_caps` call sites, or document the coupling in `--help`.
- **[MINOR] `test_meta_wave2_p2b.py:184-190` (test_01)** — Catalog assertions use loose bounds (`20 <= shards <= 24`, `17_000 <= rows <= 18_000`) rather than exact 24/17,280, so a truncated catalog would still pass T01. The exact counts are only proven in the manifest, not by the test. Fix: assert `len(specs) == 24 and total_rows == 17_280`.
- **[MINOR] `run_meta_wave2_p2b.py:1187-1200` (auto wave mode)** — Admission is a strict prefix `break` on first non-fitting shard; order-dependent but conservative and correct. No defect.
- **GAP (external, not a defect)**: Real-time mid-run budget halt (`T02_RT_HALT`), secret redaction (`W2.redact_secrets`), worst-case estimator `W2.estimate_request_worst_case_usd`, ledger reconciliation `W2._reconcile_chat_shard_state`, and the H4/secret scan all live in `W2` (`run_meta_wave2.py`), which is outside this snapshot and cannot be independently verified here. Mock-server tests (T02/T06) bypass real 429/5xx/partial-billing failure modes; those paths are delegated to `W2.execute_live_chat`.
- **GAP (environmental)**: `test_04` requires real `staged/` and `staged_phase2/` dirs (not in snapshot), so the 14,404-prior-prompt zero-overlap proof cannot be re-executed from this snapshot alone; the manifests' audit block (`chat_dryrun_manifest.json:595-616`) records all overlap counts = 0, digests match the receipt.

Verified clean:
- **Budget**: `Fraction(3350,100)` ceiling < `Fraction(35_009_188,1_000_000)` (L76-77); CLI conflict/ceiling/track-A-zero/canary-cap validation all fail closed (L498-590, L1990-2005); Wave 1 = 14 shards/10,080 rows at `160868211/5000000` = $32.173642 ≤ $33.50 with $1.326358 headroom (`chat_dryrun_manifest.json:37-77`); Wave 2+ re-admission recomputes `already_committed_total` from state+ledgers (L1440-1465) and test_02 proves unlock under simulated $18.73 actual spend. Lifecycle (dry-run → canary → live W1 → live W2 → offline verify) composes without self-lockout: canary receipt gate fires pre-key-read (L2020-2028), offline verify skips it by design.
- **Model lock**: both blocked models must be present in `--exclude-models` and every spec must be `muse-ember-1.0` (L498-532); all 24 manifest shards and all 20 sample rows are ember-only.
- **Canary/dedup/digests**: `validate_phase2b_canary_receipt` (L896-990) cross-checks receipt vs shard state and input SHA; A1 output dedup (L1579-1660) fails closed on floor failures; SHA256SUMS covers 24 inputs + manifest (25/25) and matches receipt digests.
- **Overlap/integrity**: seeds 10000–27279, 24×720=17,280 unique custom_ids/prompts/prefixes, 312=24×13 skeletons; sample rows' seeds fall inside their shard ranges; no CR/symlink tolerated.
- **Privacy**: 0700 dirs / 0600 files enforced on normal and post-live paths (`fix_created_files=True` at L1859), tamper mutants rejected in T05, errors redacted via `W2.redact_secrets`, no external upload code present.

| Check | Result |
|---|---|
| Hard budget cap & wave resumption | PASS |
| Single-model lock | PASS |
| Canary gate / dedup / digest consistency | PASS |
| Zero overlap & payload integrity | PASS |
| Privacy 0700/0600 & secret hygiene | PASS |
| Test coverage vs receipt claims | GAP (mock/W2-dependent paths unverifiable in-snapshot) |

CRITICAL: 0 | MAJOR: 0 | MINOR: 3
~~~

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --scope pure-lean --timeout 480`
- **Telemetry:** `rc=0`, `176.7s`, `15,490 B` (`100` L, `sha256:fd57af53daf97f5f5dfddd9e40c0611bdcc1209de7a8d581c752eb89f9ad0096`).

~~~text
VERDICT: HOLD

Scope note first, because it bounds every claim below. I read all 2,116 + 881 + 558 + 617 + 115 + 25 + 20 lines with read-only tools and executed nothing. `run_meta_wave2.py` (W2), `staged/`, and `staged_phase2/` are NOT in this snapshot, so: (a) the suite cannot even import here (`test_meta_wave2_p2b.py:59` loads `run_meta_wave2.py`; `test_04` hard-requires `staged/inputs` at :549), (b) every W2 symbol (`estimate_request_worst_case_usd`, `_reconcile_chat_shard_state`, `execute_live_chat`, `_load_existing_verified_dedup_state`, `canonical_json_bytes`, `VERIFIED_SHARD_STATUSES`) is an unverified assumption, flagged inline. Arithmetic below is hand-checked against the manifests (no compute tools used).

Verified-correct baseline (so the findings are read in proportion): 24 shards x 720 = 17,280 rows; 14 x 720 = 10,080; seed offsets contiguous 10,000..27,279 in 720 steps (24 x 720 = 17,280); the 14 selected shards span exactly 8/8 pillars and are the maximal prefix (14-shard wc 32.173642 + 15th shard 2.297960 = 34.47 > 33.50); `Fraction(3350,100)` = 67/2 = 33.50 < `35009188/1000000` = 35.009188; buffer 1.509188; expected 17,280 x 0.001858312 = 32.111631; full-catalog wc 55.156354 = 27,578,177/500,000; 17280 x 2.115 = 36,547.2 -> 36,547; 24 x 13 = 312 skeletons. All SHA256SUMS digests match `phase2b_manifest.json` and the receipt's 12-char prefixes; all 24 `jsonl_bytes` match the receipt table. I reproduced `sample_20_prompt_rows.jsonl` from the generator formula (variant = g//720, angle = (g+local)%13, k = 2+g%19, m = 3+(g//19)%17, prefix = dom_slug[4:13], 5-digit seed) on rows 10, 2, 12, 17, 6, 9 — all identical, including the double-underscore prefixes (`w2p2b_constant__11440`, `w2p2b_nullspace__24400`).

FINDINGS

F1 [MAJOR] Wave 2+ is not one re-run; the documented lifecycle under-delivers 4 shards and still exits 0.
  Files: run_meta_wave2_p2b.py:1206-1235 (prefix admission), :1804 (`active_specs, _wsum = ...` discards the wave summary), :2075 (exit on `overall_pass`); META_WAVE2_P2B_DESIGN_RECEIPT.md:109-115; test_meta_wave2_p2b.py:354-360.
  Trace: after Wave 1, committed = 14 x 1.337985 = 18.7318, remaining_cap = 33.50 - 18.7318 = 14.768. The 10 deferred shards are 2.297960, 2.298538, 2.298280, 2.298052, 2.298132, 2.298250, 2.298225, 2.298456, 2.298164, 2.298654; the accumulator admits 6 (13.7892) and stops at 7 (16.0874 > 14.768). So invocation 2 = 6 shards, 3 = 2 (4.5965 <= 6.7403), 4 = 1, 5 = 1 — five live invocations, four re-runs. The test itself only asserts `active_wave_shards >= 6` (:355), i.e. it encodes the shortfall. Worse, `_wsum` is dropped at :1804, so the live JSON contains no `deferred_shards`/`selected_shard_names`, and the exit code at :2075 depends only on W2's `overall_pass`. Concrete trigger: run receipt Step 3 twice as written -> shards 21-24 (merkle, hall, and 2 others) never dispatch, exit 0, nothing printed. Second-order: the last shard needs 23 x actual + 2.298654 <= 33.50, i.e. actual <= 1.3565/shard; a +1.4% calibration drift makes shard 24 unreachable forever (hard fail-closed error at :1216-1224, ~$1.19 stranded).
  Fix: (a) surface `_wsum` in the returned object and set `overall_pass=*** (or emit `status: partial`) whenever `deferred_rows > 0`; (b) fix receipt §6 to "re-run Step 3 until `deferred_rows == 0` (>= 4 re-runs)" or add `--max-rows`-free `--wave-only N`; (c) assert `deferred_rows == 0` at the end of the sequence.

F2 [MAJOR] Canary gate is bound to mutable whole-shard counters -> self-lockout on every Wave 2+ run.
  File: run_meta_wave2_p2b.py:963-997 (esp. :976-989).
  Trace: the gate requires `shard_ent["ambiguous_count"] == 0`, `completed_count >= rows_checked`, and `verification_summary.canary_quality_gate.passed` on the live shard entry, not on the immutable `rec`. The canary shard is `PHASE2B_BATCH_SPECS[0]` (group_ring). During Wave 1 that shard runs 715 more rows; one loopback timeout -> `ambiguous_rows` tombstone -> `ambiguous_count > 0` -> `ERR_PHASE2B_CANARY_REQUIRED` at the *start* of Wave 2, before any dispatch, for all 24 shards. Same class of breakage if W2 rebuilds `verification_summary` during full-shard verification and omits `canary_quality_gate`. Test coverage cannot see this: test_06 only does canary -> canary-offline (test_meta_wave2_p2b.py:741-794), never canary -> full wave.
  Fix: validate only the immutable canary snapshot (`rec`); drop :976-989 or compare against a `rec["shard_state_at_canary"]` snapshot taken in Step 2. (Assumes W2 keeps `ambiguous_count` cumulative, which the persistent tombstone model implies.)

F3 [MAJOR] `--max-rows` is silently force-coupled to the $0.10 canary ceiling and is unusable above ~31 rows.
  Files: run_meta_wave2_p2b.py:1947, :1960, :1966, :1351, :1708, :1162-1186; help at :1902.
  Trace: per-row wc = 2.298167/720 = $0.003192; 0.10/0.003192 = 31.3. `--max-rows 40` -> `raw_max = 0.10` (:1947) -> scheduler takes 40 rows ($0.1277) -> `ERR_BUDGET_CAP_EXCEEDED` (:1176-1186). `--max-rows 40 --max-usd 33.50` instead sets `canary_mode=True` (:1966) -> `ERR_PHASE2B_CANARY_BUDGET_CEILING` because 33.50 > 0.10. So the flag fails two different ways and never does what its help text says. No test touches `--max-rows` at all.
  Fix: `canary_mode=bool(args.phase2b_canary)` at :1966 and :1351/:1708; remove `or args.max_rows is not None` from :1947 and :1960 (give `--max-rows` the hard-ceiling default); add a positive `--max-rows 720 --max-usd 33.50` test.

F4 [MAJOR] Receipt claims output-stage dedup against Phase-1 `verified_outputs/`; only Phase-2 A1 is implemented.
  Files: run_meta_wave2_p2b.py:1579-1596 (signature has only `phase2a1_dir`; single `_load_existing_verified_dedup_state(output_dir=phase2a1_dir, ...)`); META_WAVE2_P2B_DESIGN_RECEIPT.md:50 ("against `staged/verified_outputs/` and `staged_phase2/verified_outputs/`").
  Trace: a Phase-2b verified theorem identical to a Phase-1 theorem (same `lean4_code`) is never detected; it survives into `verified_outputs/` and inflates the "unique Pure-Init" yield the receipt sells (36,547). Grep of the whole runner shows `verified_outputs` appears only at :427 (mkdir), :1587, :1601.
  Fix: run `_load_existing_verified_dedup_state(output_dir=phase1_dir, track="track_b", ...)` too and union `a1_hashes/a1_rids` before filtering; or delete the Phase-1 claim from the receipt.

F5 [MAJOR] A 1-record A1 collision can terminally destroy a shard's verified output, and every later run exits 0.
  Files: run_meta_wave2_p2b.py:1636-1645 (floor fail -> `_remove_regular_file_nofollow(vpath)`, `status="verification_failed"`), :1196 + :1424-1429 / :1778-1783 (pending is ledger-based, not status-based), :1197-1204, :2075.
  Trace: Wave 1 dedup removes 1 of 720 -> kept 719 (or any count below `evaluate_phase2_acceptance_floor(kept, 720)`) -> file deleted, status `verification_failed`, this run exits 1. Re-run Wave 1: all 720 rows are in `completed_rows`, so `shard_pending_cnt_map` = 0, the shard is skipped, `deferred_shards` is empty, `overall_pass` is untouched -> exit 0. `--verify-chat-offline` re-derives the same collision and fails again. Net: 720 rows of real spend, zero verified artifact, green exit thereafter.
  Fix: treat `status == "verification_failed"` as a hard terminal state that fails every subsequent run (`W2.require` before wave selection), and record `lost_spend_usd`/`lost_rows` in state so the loss is auditable.

F6 [MAJOR] Staged bytes are never compared to freshly generated bytes; the manifest mixes two corpora and SHA256SUMS is rebuilt from disk.
  Files: run_meta_wave2_p2b.py:1257-1289 (`if not in_path.exists(): write`, else mode-only), :1285 (wc/token stats from `reqs`), :1276-1284 (rows/hashes from disk), :1560-1568 (SHA256SUMS regenerated from `in_shas`), :1471-1473.
  Trace: change `PHASE2B_PROOF_ANGLES`/`PHASE2B_PILLAR_DOMAINS` (or any template text) after staging, then re-run Step 1. `reqs` (fresh) drive `worst_case_usd_1x_*`, `payloads`, and the overlap audit; `rows` (disk) drive `row_count`, `input_sha256`, and the dispatched bodies. The 25-entry SHA256SUMS is rebuilt from the stale disk files. Result: the budget figure is computed for prompts that are not the prompts sent, and nothing in the snapshot asserts equality. Old-SHA256SUMS catches a *tamper* on the next dry run (:1057-1063), but not generator drift, because a second dry run launders the sums.
  Fix: after generating `raw_jsonl`, hard-fail when `in_path.exists() and W2.read_regular_file_bytes(in_path) != raw_jsonl` (`ERR_PHASE2B_STAGED_DRIFT`); or always atomically regenerate and bump a `generation_sha256` in state.

F7 [MAJOR] Live-path permissions are repaired, not enforced, and only after success; the receipt's NON600=0 evidence is tautological.
  Files: run_meta_wave2_p2b.py:1864 (`enforce_and_verify_private_0600(..., fix_created_files=True)`), :1572 (dry run is strict), test_meta_wave2_p2b.py:758-761, :796-797, :644-648.
  Trace: `fix_created_files=True` chmods every file to 0600 *before* checking (:381-394), so the returned `non_600_files` is always 0 — the assertion in T06 and the receipt line 12 prove nothing for the live path. If W2 writes `results_chat/*.jsonl` at 0644 (umask), the window lasts the whole run, and on any exception (`execute_live_chat` raise, dedup raise at :1844) line 1864 never executes, leaving raw model output world-readable. There is no `try/finally` permission enforcement and no test for the exception path.
  Fix: wrap the live call in `try: ... finally: enforce_and_verify_private_0600(output_dir, fix_created_files=False)` (strict in `finally`), and keep one repair pass only at first creation; add a crash-path test that raises inside `execute_live_chat` and asserts `NON600=0` on the resulting tree.

F8 [MINOR] SHA256SUMS coverage is narrower than advertised.
  Files: run_meta_wave2_p2b.py:1047-1077 (iterates `specs` only), :1560-1568.
  The 25th entry `phase2b_manifest.json` is written into the manifest but never verified by `verify_phase2b_sha256sums`; `chat_dryrun_manifest.json`, `state.json`, and `sample_20_prompt_rows.jsonl` are outside SHA256SUMS entirely. `sha256sums_audit: {active_shards_verified: 24, total_sha256sums_entries: 25}` confirms 1 unverified entry. Impact is low (the manifest is never read — confirmed by grep), but the receipt's "25/25 OK" overstates coverage.
  Fix: verify every `sums_map` entry against disk, not just the active shards.

F9 [MINOR] T01 does not prove the catalog headline it is cited for.
  File: test_meta_wave2_p2b.py:190-204.
  `20 <= len(specs) <= 24`, `17_000 <= total_rows <= 18_000`, `len(domains) >= 20`, `seeds[0] >= 10_000`. Deleting one shard (23/16,560 rows) passes. No assertion on the 720 stride, the 27,279 terminal seed, seed contiguity, or exactly 8 pillars x 3 domains. T02 pins wave 1 at 14/10,080, which implies >= 14 shards but not 24.
  Fix: assert `len(specs) == 24`, `total_rows == 17_280`, `seeds == list(range(10_000, 27_280, 720))`, `len(domains) == 24`, and per-pillar domain counts == 3.

F10 [MINOR] Two verified copies of the canary rows, and a stale count field after dedup.
  Files: run_meta_wave2_p2b.py:1647-1664 (`results_chat/*_canary_*_verified.jsonl`) vs :1629-1645 (`verified_outputs/*_verified.jsonl`); :1643 sets `accepted_unique_records` only.
  The same 5 records persist in both trees; any harvest globbing `*_verified.jsonl` double-counts them. Dedup updates `accepted_unique_records` but leaves `accepted_unique_count` (the field the canary receipt reads at :931) at the pre-dedup value.
  Fix: delete the canary verified copy once folded into the shard, and update both count fields.

F11 [MINOR] Dry run never persists reconciled `chat_state`, and the live wave summary is never returned.
  Files: run_meta_wave2_p2b.py:1383-1416 (no `save_private_0600_json(state_path, ...)` after reconcile), :1804.
  Reconcile-derived status repairs are discarded on every dry run; `state.json` can stay stale (e.g. shard entry absent while the ledger is complete). Line 1804 also drops `_wsum`, so live JSON has no wave accounting at all (see F1).
  Fix: persist once when reconcile reports dirty; attach `wave_summary` to `res`.

F12 [MINOR] "All shards complete" branch misreports a full-catalog run as admitted.
  File: run_meta_wave2_p2b.py:1197-1204.
  With every shard at 0 pending it returns `tuple(specs)` (all 24), `active_wave_worst_case_usd: "0.000000"`, `deferred_shards: []`, `within_hard_cap: true`. The manifest then reads as if a 24-shard wave fits the cap.
  Fix: return `selected_shard_names: []` and a distinct `wave_mode: "complete"`.

F13 [MINOR] No exclusion spanning preflight -> dispatch.
  Files: run_meta_wave2_p2b.py:1713-1817 (lock at :1715 released before `execute_live_chat`).
  Two concurrent live invocations each compute `already_committed` from the same pre-state and each admit a 14-shard wave. Overspend is prevented only by W2's inner reservation (unverified here). Intra-run safety holds; the admission decision is racy.
  Fix: hold the output-dir flock across selection and dispatch, or pass a pre-computed admission token bound to a state revision.

Checks summary

  Check                                                            Result
  $33.50 hard cap, exact Fraction arithmetic, buffer < credit      PASS
  CLI flag validation (all 8 flags)                                FAIL   (F3: --max-rows)
  Wave 1 = 14 shards / 10,080 rows / 32.173642 <= 33.50            PASS
  Wave 2+ / full-catalog lifecycle composition                     FAIL   (F1, F12)
  Single-model lock across 24 shards                               PASS
  Blocked models via CLI / override / manifest tamper              PASS   (manifest is never read)
  Canary gate integrity across waves                               FAIL   (F2)
  A1 verified-output dedup                                         PASS
  Phase-1 verified-output dedup (receipt claim)                    FAIL   (F4)
  Dedup failure -> state consistency / exit code                   FAIL   (F5)
  SHA256SUMS & digest consistency                                  GAP    (F8)
  Zero prompt/seed/skeleton/thm-prefix overlap                     PASS   (17,280/312/0, recomputed by hand)
  Payload integrity (sample vs manifest vs sums)                   PASS   (20/24 shards sampled; 4 unsampled)
  Privacy 0700/0600, normal path                                   PASS
  Privacy 0700/0600, crash/exception path                          GAP    (F7)
  Secret hygiene, no external uploads                              PASS   (no net/upload symbol in the runner)
  Test coverage vs receipt claims                                  FAIL   (F2, F3, F5, F7, F9)
  Receipt vs code consistency                                      FAIL   (F1, F4)

  CRITICAL: 0 | MAJOR: 7 | MINOR: 6

Why HOLD rather than CLEAR: nothing in this snapshot can breach $33.50 (the wave gate, the exact rationals, and W2's inner reservation all bound spend, and the model lock is airtight), but the documented five-step sequence provably does not execute the catalog it pays for — Steps 3-5 end with 4 shards never dispatched and exit 0 (F1), with a plausible pre-dispatch lockout on Wave 2 (F2), and the receipt asserts a Phase-1 output-dedup control that does not exist (F4). Fix F1/F2/F4/F5 and add tests for `--max-rows`, canary->wave, and the crash-path permissions, then re-audit; I'd expect CLEAR at that point.

session_id: local-e0a8443e33acf8faba54a889c1d0a01deb273d882c13841ef23e2690a73d7d19
~~~
