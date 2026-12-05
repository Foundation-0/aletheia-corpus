# Blinded External Panel Critiques — Meta Wave-2 `--mode chat` R5 Delta Audit

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-metaw2-r5` (`#6713`, `SOP-11` / `H4` Strict Zero-Claude Tier-P1 Pareto Panel, `$0.00` CPU-only)
- **Blinded Prompt:** `PROMPT_BLIND.md` (`5878 B`, `sha256:d70d234b10f420aa26670f546ba473e4146957e936de2e2e686e56ba3b165200`, zero vendor/model/tier/CLI/prior-verdict mentions)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/metaw2_r5_audit/snap/` (`chmod -R a-w`, `run_meta_wave2.py` `5180b3b7`, `test_meta_wave2.py` `26d0e885`, `staged/SHA256SUMS` `b922e506`, `staged/state.json` `520366d2`)

---

## 1. Panel A (`hermes` — `deepseek/deepseek-v4.1-flash-1017`, `146.6s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --prompt .../PROMPT_BLIND.md --log .../hermes.log --cwd .../snap --timeout 360`
- **Routing / H4 Gate:** `route=PASS h4=PASS`
- **Log SHA-256:** `05274d9ac736414ae881ff2ced8dc134df6d65c8c82bc2ede30faa5f6dc42fa7` (`199` lines, `15,241 B`)
- **Raw Verdict:** `BLOCK_SPEND` (`P0: 1 | P1: 4 | P2: 5`)

````markdown
I completed a line-by-line static audit of both files (no execution, no writes — read-only per instruction). Findings are traced through the code, not hypothesized from naming.

```
FINDINGS
========
```

P0-1 — Cross-shard dedup self-poisoning deletes valid canonical outputs on any second pass
  run_meta_wave2.py:7629-7638, 7643-7652, 7714-7723 (chat); 5736-5756 (batch); 5329-5378 (loader); 4832-4839 (dedup)
  run_meta_wave2.py:5352 (status filter), 7752-7754 (zero-accepted handling), 7599/7654 (unlink)

  Mechanism. Phase 2 loads every sibling `verified_outputs/*_verified.jsonl` for the shard's track
  (`exclude_bkey=sname`, 7629-7634), then merges those hashes/record_ids into the *shared per-track*
  accumulator (`track_seen.update(sibling_hashes)`, 7635-7638). That same object is then passed by
  reference as `external_seen_hashes` to `verify_and_deduplicate_jsonl` (7720-7721), which mutates it
  further (4725, 4839) and drops every record whose hash or record_id is already present (4832-4837).

  Trace (chat, all 7 track_a shards already verified in an earlier run — a plain repeat of the same
  command with 0 rows pending):
    1. Shard 1 `track_a_wonder_flagship`: exclude=self → siblings = files for spark_boundary_p1/p2,
       ember_calib_p1..p4. track_seen := those 6 files' hashes. Its own records are not in that set →
       all accepted, canonical rewritten (unchanged content).
    2. Shard 2 `track_a_spark_boundary_p1`: track_seen now contains shard 2's own hashes (loaded in
       step 1). Every line hits `d_hash in seen_hashes` → `duplicates += 1; continue` (4835-4837);
       `record_id` hits `ERR_DUPLICATE_RECORD_ID` first (4832-4834). `accepted == []`.
    3. 7752-7766: `ERR_ZERO_ACCEPTED_RECORDS`, `_remove_regular_file_nofollow(ver_out_path)` deletes
       the previously valid `verified_outputs/track_a_spark_boundary_p1_verified.jsonl`, and
       `state.chat.shards[...]` is persisted as `verification_failed`.
    4. Steps 2-3 repeat for every remaining same-track shard (6 of 7 track_a, 5 of 6 track_b).
       `all_full_shards_verified=False` → `verified_all=False` (7810-7813), `overall_pass=***

  The dedup hash is computed from the same JSONL lines that produced the canonical file
  (`_record_dedup_hash`, 4678-4709), so this is deterministic, not probabilistic — no partial match.
  Recovery is only by running a third time (which then destroys the odd-indexed shards instead), because
  `results_chat/<shard>.jsonl` is never deleted. No spend is lost, but canonical artifacts are destroyed
  and state.json is falsified to `verification_failed` on a no-op re-run.

  Batch mode shares the identical code shape (5736-5756), but is normally shielded by the
  `already_at_target` early-`continue` (5695-5708) which is absent from the chat loop. Batch still hits
  it on a verification *upgrade* resume: run without `--run-live-lean` → `verified_static_only`; re-run
  with `--run-live-lean --poll` → shard is `can_verify` (5700-5706) and not `already_at_target`, so it is
  re-verified with its own sibling-seeded hashes and its canonical file is unlinked (5775-5791).

  This is reachable during the actual spend sequence: 5,604 rows at a $28 cap will plausibly require
  several invocations, and each invocation that ends after ≥2 same-track shards is verified arms the bug
  for the next one.

P1-1 — Retry-exhausted 5xx is classed as "not billed", inverting the tombstone doctrine; retry ladder is unaccounted
  run_meta_wave2.py:1609-1628, 1687-1700 (raises plain `Wave2Error`), 1709-1714 (network → ambiguous),
  7350-7368 (release reserve, no tombstone), 7206-7244 (one reservation per row), 1568-1572 (5 attempts)

  `RETRYABLE_CHAT_HTTP_CODES = {429,500,502,503,504}` (209). On exhaustion for *any* of them the client
  raises `Wave2Error("ERR_CHAT_RETRY_EXHAUSTED")` (1622, 1694) — not `ChatAmbiguousBillingError`. In
  `_run_single_row` that hits the `except Wave2Error` arm (7350), which releases the reservation and
  records nothing. So a 502/504 returned by an edge proxy *after* the origin generated and billed the
  completion is accounted at $0.00, while a `TimeoutError` during TCP connect — where billing is
  provably impossible — is charged the full worst case (1709-1714 → 7342). The heuristic is exactly
  inverted for the one status class where post-generation failure is realistic.

  Compounding: one worst-case reservation (7219) covers up to 5 POST attempts (`retries_cap + 1`, 1568).
  Idempotency is achieved for *completion* (the row is only recorded once) but not for *billing*: the
  retried attempts are invisible to `actual_spent_total`, so up to 4× one row's worst case can be spent
  outside the reserve/ cap arithmetic. Financial magnitude is small (avg row ≈ $0.0048, so ≤ ~$0.02), and
  the run halts on the failure, so this is a bounded accounting error rather than an unbounded bypass.

P1-2 — Unguarded region between HTTP 200 and the durable append can lose a billed row and re-POST it
  run_meta_wave2.py:7317-7329 (the only try), 7385-7402, 7404, 7551-7553

  The `try` in `_run_single_row` wraps only `client.create_chat_completion(...)` (7322-7329). Everything
  after the 200 — `_redact_json_values` (7386), `_reconcile_chat_usage_cost` (7388),
  `canonical_json_bytes`/`sha256`/`decode` (7400-7402) — executes outside any handler. If any of those
  raises (MemoryError on a large body, RecursionError on deeply nested JSON that `json.loads` accepted
  but `json.dumps` recurses differently on), the exception propagates out of the worker and is re-raised
  by `dfut.result()` at 7553, which is also unguarded. The `ThreadPoolExecutor` context then waits for
  the remaining workers and the whole run aborts.

  Consequence: the request was billed (200 received) but no line was appended to
  `results_chat/<shard>.jsonl` and no tombstone exists — the row is invisible to `state.json`, to the
  ledger, and to `compute_chat_committed_breakdown`. On the next resume it is simply "pending" and is
  POSTed again. That is double spend with zero accounting, i.e. the P0 outcome class, gated behind a
  low-probability exception. The `except Exception` at 7369 covers the pre-response window only.

P1-3 — A canary run downgrades an already-verified shard's status, silently excluding its canonical file from dedup
  run_meta_wave2.py:7693-7701 (status `partial_canary`), 5350-5353 (loader skips non-verified statuses),
  5354-5357 (track filter), 5345-5347

  `--max-rows N --only-shard X` on a shard that is already fully completed: `scope_complete` is True
  (7584), `is_partial_slice` is True (7585), `full_shard_complete` is True (7586-7590) → control enters
  the canary branch (7640). The canonical file is correctly *not* deleted, but 7701 unconditionally
  writes `status="partial_canary"` over the shard's `verified`/`verified_lean_kernel` state, and 7703
  persists it.

  Every later run then calls `_load_existing_verified_dedup_state` with `state_batches=combined_state_view`
  (7629-7633); 5350-5353 sees `partial_canary not in VERIFIED_SHARD_STATUSES` and `continue`s, so a
  verified canonical file is dropped from cross-shard dedup. Subsequent same-track shards can then
  re-emit records already accepted in that shard. Test 25 (4661-4669) asserts the loader ignores
  `partial_canary`, but no test asserts that a canary must not *create* that status over a verified shard.

P1-4 — Weaker verification overwrites a stronger canonical artifact (no `already_at_target` guard in chat mode)
  run_meta_wave2.py:5319-5326 (`_target_verified_status`), 7714-7730, 7767-7771, 7769 (unconditional
  `write_lf_file_atomic`); contrast 5695-5708, 5838-5842 (batch-mode downgrade guard)

  Batch mode refuses to re-verify/downgrade a shard already at a stronger status (5695-5698,
  `already_at_target`). Chat mode has no equivalent: a completed `track_b` Lean shard verified with
  `verified_lean_kernel` is re-verified by a later `--mode chat --live` run *without* `--run-live-lean`,
  `eff_target` becomes `verified_static_only` (7730-7736), and 7769 overwrites
  `verified_outputs/<shard>_verified.jsonl` with the weaker artifact — dropping every `victory_audit`
  block (`theorems`, `axioms_by_theorem`, `leanchecker_rc`) that `verify_and_deduplicate_jsonl` adds at
  4870-4879. Provenance of the strongest evidence is silently destroyed by a parameter omission.

P2-1 — Non-`Wave2Error` escapes `main`; `pool.submit` failure leaks a reservation
  run_meta_wave2.py:8343 (only `except Wave2Error`), 8354; 7517-7524, 7551-7553
  A `RuntimeError` from `pool.submit` (after shutdown) or any non-`Wave2Error` raised by a worker
  propagates through `main` with no JSON error envelope and no `execute_live_chat` post-condition run.
  If `submit` raises after `_try_reserve_row` succeeded (7519-7523), `reserved_inflight_total` keeps a
  permanent increment and `next_idx` has advanced — the row is silently skipped for the rest of the run.

P2-2 — Test suite has no multi-shard-same-track already-verified case, which is what masks P0-1
  test_meta_wave2.py:2884-2906 (test 18 uses exactly one shard per track), 4560-4584 (test 25 uses a
  single track_a shard), 3036-3049 / 3199-3212 (tests 19/20 single shard), 4027-4045 / 4231-4244 /
  4558-4560 (tests 23/24 single shard). Every Phase-2 test therefore runs with `sibling_hashes == {}` or
  with a sibling that is never itself re-verified. A two-shard, one-track, run-twice test would have
  caught P0-1 immediately. The remaining failure injection is authentic and good (raw socket chunked
  truncation with an explicit MRO assertion at 4029-4033 and 4047-4055; real `IncompleteRead`/`BadStatusLine`
  over loopback; monkeypatched `append_lf_line_sync_nofollow` ENOSPC at 4506-4536; LF-less trailing line
  at 4461-4485; state-lag cross-mode cap at 4350-4378), so the gap is coverage of the dedup ordering, not
  mock realism.

P2-3 — Stale canary artifacts for other slice sizes are never removed
  run_meta_wave2.py:7592 (`canary_ver_path` keyed on `len(chosen_indices)`), 7655-7688
  `canary_5_verified.jsonl` from an earlier canary survives a later `--max-rows 8` run and keeps
  asserting partial verification for a slice that no longer corresponds to any recorded run. Nothing
  reads these files (the dedup loader is scoped to `verified_outputs/`), so impact is artifact hygiene
  and operator confusion.

P2-4 — Tombstone-write failure is swallowed, leaving a billed row unrecorded when the disk is failing
  run_meta_wave2.py:7497-7510 (`except Exception: pass` at 7505-7506, then `raise`)
  If the post-200 append fails *and* the tombstone persistence also fails, the only durable record of
  the billed request is lost; the run aborts (correct), but the next resume sees the row as pending and
  re-POSTs it. Fail-closed would be to refuse to start any subsequent run while an unrecorded
  post-200 exists (e.g. a marker file written before the POST), rather than relying on the abort.

P2-5 — Prompt-token bound can underestimate for dense-tokenizer content
  run_meta_wave2.py:1746-1768 (`max((2*b_len+4)//5, w_cnt*2) + 192`, i.e. 2.5 bytes/token)
  The staged corpus is program-generated English/Lean, so this is conservative in practice (English BPE
  ≈ 4 bytes/token). For high-entropy or CJK-heavy text a tokenizer can run near 1.5-2 bytes/token,
  which would under-reserve. The post-reconciliation halt (7472-7492) bounds the damage to one row and
  test 20 Case C (3305-3357) proves that halt works, so this is hardening, not a blocker.

```
VERIFIED SOUND (spot-checked, not exhaustive)
============================================
```
- Exception taxonomy is otherwise complete: `http.client.HTTPException` (IncompleteRead, BadStatusLine,
  RemoteDisconnected, LineTooLong) is not an `OSError` subclass and is caught explicitly at 1278 (GET)
  and 1709 (POST); `ssl.SSLError`/`TimeoutError`/`URLError`/`ValueError` ride the same arm. Response
  reads are bounded at both call sites (1237, 1642) and the oversize case maps to a billing-ambiguous
  error on POST (1644-1647).
- `Retry-After` is parsed for both delta-seconds and HTTP-date, clamped to 60 s (1005-1027), honoured on
  POST retries (1563-1565) and GET retries (1161-1168). POST is never retried on 4xx (1701-1708).
- Redirects are blocked at the handler (1030-1045) and re-raised (1673); proxies are disabled
  (1133-1144); URL validation is host/path/port/userinfo/traversal-strict (873-1002) and the loopback
  test validator is gated behind an explicit bool (1099-1105).
- Ambiguous tombstones are genuinely single-counted: rk-keyed merge with conflict detection and
  max(worst_case) (6079-6096), state∪ledger∪siblings dedup with completion-wins (6098-6160), and
  crash-lag protection via `max(state.shards[q], Σ ledger.completed_rows[q])` (5022-5058, 6621-6653).
  `--retry-ambiguous` reserve arithmetic is correct: delta reservation `max(0, wc - prior_tomb_wc)`
  (7212-7217), tombstone replaced not double-charged on 200 (7420-7431), and re-failure produces
  `wc_delta = 0` (7262-7268).
- Durability ordering is right: JSONL append+fsync precedes ledger write precedes `state.json`
  (7406-7469); recovery rebuilds missing ledger rows from JSONL (6523-6554) and refuses a ledger row
  with no JSONL backing (6463-6467), a missing trailing LF (6363-6367) or a response-SHA mismatch
  (6468-6472).
- Budget arithmetic is `Fraction` end-to-end with per-row worst-case reservation before each dispatch
  (7206-7244), a post-reconciliation halt after each completion (7472-7492), and a pre-dispatch
  zero-HTTP refusal when already over cap (7136-7154). Cross-mode is wired both ways: batch sums chat
  spend and ledgers (`include_chat=True` default via 5098-5102, called at 5438-5442) and chat sums
  `state.batches` plus non-selected chat shards plus selected prior spend (7090-7132).
- Canonical writes are correctly gated on whole-shard completeness (`scope_complete`,
  `full_shard_complete`, 7584-7594) — a partial slice cannot create `verified_outputs/` unless the shard
  was already complete (which is the correct exception).
- Locking is deadlock-free: one `ledger_lock` plus the leaf `_TMP_SEQ_LOCK` (526-528) taken strictly
  after it, no inverse order anywhere; `flock` is non-blocking and fails closed on contention
  (677-684); `O_NOFOLLOW`/`O_EXCL`/`O_APPEND`+fsync used consistently (512-624).

```
VERDICT: BLOCK_SPEND
COUNTS: P0=1 P1=4 P2=5
```

The single blocker is P0-1: it is deterministic, it fires on the ordinary second invocation, and it
destroys verified artifacts and falsifies state for 6 of 7 Track A and 5 of 6 Track B shards. The fix is
one-function-sized: do not feed sibling hashes into the shared per-track accumulator
(7629-7638 / 5736-5745) — pass `set(sibling_hashes) | set(track_seen_before_this_run)` per shard, or
exclude the current shard from the sibling load by also excluding shards already verified in this run.
P1-1 through P1-4 should be closed before the first live POST; P2-2 (the missing two-shard-same-track
regression test) is the cheapest insurance against P0-1 recurring.

session_id: local-c91dd4bbb649edc1f5687c77b8d1e0b3ec0b128daeb5c4fbbb575f905e6fd1c1
````

---

## 2. Panel B (`vibe` — `mistral-large-4-0`, `129.1s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --prompt .../PROMPT_BLIND.md --log .../vibe.log --cwd .../snap --timeout 600` *(initial `--timeout 360` run hit `rc=3` deadline on final read turn at `360.8s`; completed on retry with `--timeout 600` using identical `PROMPT_BLIND.md` `d70d234b`)*
- **Routing / H4 Gate:** `route=PASS h4=PASS` (`--enabled-tools read_file`, `--thinking low`, `9` assistant turns, `19` RO `read_file` calls, `0` write/shell calls)
- **Log SHA-256:** `4ad790d961c7f4af69f3c60efe035735e62a597e18a5f1bf5c3f921da3449136` (`415,626 B` JSON log; extracted text `2db50b17`, `27` lines)
- **Raw Verdict:** `CLEAR_FOR_LIVE_SPEND` (`P0: 0 | P1: 0 | P2: 5`)

````markdown
I have now read all the scoped sections of both files plus the staged artifacts. Here is the audit.

## Findings

**P0: none.** No double-spend, cap-bypass, uncaught-crash-losing-accounting, or canonical-output-spoofing path was found. Every ambiguous failure mode terminates in a durable `ambiguous_billed` tombstone written to both `results_chat/<shard>.ledger.json` and `state.json` under `ledger_lock` before the row can be re-dispatched.

**P1: none.** Resume, tombstone merge (`_collect_all_chat_ambiguous_spend`, run_meta_wave2.py:6180-6290), `--retry-ambiguous` reserve replacement (`_try_reserve_row` delta logic, ~7205-7225; tombstone clear on 200, ~7420-7435), and canary isolation (partial canary writes only `results_chat/<shard>_canary_<N>_verified.jsonl`, never `verified_outputs/<shard>_verified.jsonl`, and `_load_existing_verified_dedup_state` skips non-`verified*` shard statuses, ~5380-5400) are all consistent under the crash timings I traced.

**P2 (hardening / edge cases):**

1. **P2 — Retried POST on 429/5xx has no tombstone if the server billed the failed attempt.** run_meta_wave2.py:1600-1612 (transport branch) and ~1695-1706 (urllib branch) blindly `continue` on `RETRYABLE_CHAT_HTTP_CODES`. Client-side accounting charges the row once (worst-case reserve), so the cap is never bypassed in *recorded* spend, but real server-side billing of a 503/429'd request would be under-recorded. Acceptable given 429/5xx semantics, but worth noting.
2. **P2 — `SecurityGuardError` (e.g., blocked redirect) is treated as non-billable.** run_meta_wave2.py:~7330-7342 re-raises without a tombstone. A 3xx arriving *after* Meta processed a POST would be unaccounted; unrealistic for this endpoint, but it is the one exception class not conservatively charged.
3. **P2 — `main` catches only `Wave2Error`.** run_meta_wave2.py:8345-8352. A non-`Wave2Error` bug escaping `execute_live_chat` would print a raw traceback instead of the JSON error object. Accounting remains safe because row-level tombstones are persisted first (`_run_single_row` catch-all, ~7355-7368), so this is cosmetic/exit-code only.
4. **P2 — Stale canary files with a different N are not removed.** run_meta_wave2.py:~7560-7575 removes only the current-`N` canary path on halt; a leftover `<shard>_canary_<M>_verified.jsonl` from a different `--max-rows` run persists in `results_chat/`. Harmless (never canonical, never read by dedup), but untidy.
5. **P2 — Hardcoded credit ceiling.** run_meta_wave2.py:78 (`REMAINING_CREDIT_EST_USD = 93.37`) gates `--max-budget-usd`; if the actual remaining Meta credit is lower than the estimate, the $28 cap could exceed real funds. Operational assumption, not a code defect.

## Verified sound invariants

- All `http.client.HTTPException` / `URLError` / `TimeoutError` / `OSError` / `ValueError` paths in `create_chat_completion` terminate as `ChatAmbiguousBillingError` → durable tombstone; 4xx = zero retries; Retry-After honored and clamped to 60s; retries ≤ 4; responses bounded at 128 MiB; proxies disabled; zero-redirect; loopback only behind an explicit test flag.
- Exact `Fraction` budget enforcement with pre-dispatch reserve, post-reconcile re-check, per-track and global caps, cross-mode merge of `state.batches` + `state.chat` + `*.ledger.json` (max of state vs ledger, so `state.json` lag cannot under-count).
- Crash ordering: JSONL append+fsync → ledger → `state.json`, with JSONL→ledger recovery on resume (`_reconcile_chat_shard_state`), LF-less trailing line rejected, `flock` contention aborts, single `ledger_lock` (no lock-ordering issue), `ThreadPoolExecutor` shutdown waits for in-flight rows.
- Missing/malformed `usage` falls back to worst-case reserve; response-model mismatch takes the max of the two model costs.
- Dual gate `--live --confirm-live-spend` enforced before any I/O; default is zero-HTTP dry-run.
- Tests 18-25 use real loopback servers including raw-socket truncated chunked 200, simulated ENOSPC post-200, LF-less JSONL, state-lag, cross-mode cap, and canary isolation — no masking mocks observed.

VERDICT: CLEAR_FOR_LIVE_SPEND
COUNTS: P0=0 P1=0 P2=5
````
