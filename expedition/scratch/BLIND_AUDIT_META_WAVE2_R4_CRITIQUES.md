# Blinded External Panel Critiques — Meta Wave-2 `--mode chat` R4 Delta Audit

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-metaw2-r4` (`#6689`, `SOP-11` / `H4` Strict Zero-Claude Tier-P1 Pareto Panel, `$0.00` CPU-only)
- **Blinded Prompt:** `PROMPT_BLIND.md` (`4814 B`, `sha256:61a9f6fc6eb13684bcfc2d0b9f09393f0eee48d2876550510e46603ffa75f1bf`, zero vendor/model/tier/CLI/prior-verdict mentions)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/metaw2_r4_audit/snap/` (`chmod -R a-w`, `run_meta_wave2.py` `c7dba372`, `test_meta_wave2.py` `602ab673`, `staged/SHA256SUMS` `b922e506`, `staged/state.json` `520366d2`)

---

## 1. Panel A (`hermes` — `deepseek/deepseek-v4.1-flash-1017`, `155.2s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --prompt .../PROMPT_BLIND.md --log .../hermes.log --cwd .../snap --timeout 360`
- **Routing / H4 Gate:** `route=PASS h4=PASS`
- **Raw Verdict:** `BLOCK_SPEND` (`P0: 1 | P1: 3 | P2: 8`)

```markdown
## 1. Verdict

**`BLOCK_SPEND`**

Reasoning: the zero-double-spend invariant that all of `t18`–`t22` are built around is broken by one exception class that no handler in the chat path covers. `create_chat_completion` reads the response body at `run_meta_wave2.py:1620` inside a `try` whose handlers are only `SecurityGuardError/SafeIOError/ChatAmbiguousBillingError` (1651), `HTTPError` (1653), and `(URLError, TimeoutError, OSError)` (1687). `http.client.IncompleteRead`, `BadStatusLine`, `LineTooLong` are `http.client.HTTPException` — **not** `OSError` — so a 200 whose body is truncated mid-read (proxy reset, CDN cut, chunked stream terminated) escapes as a raw exception. `_run_single_row` (6857–6917) has no catch-all either, so it propagates through `dfut.result()` (7057) out of `execute_live_chat`, and `main` only catches `Wave2Error` (7717) → traceback, RC=1, no report. The row is not in `results_chat/*.jsonl`, not in `ledger.json`, not charged to `ambiguous_spend`, and there is no durable record that the provider almost certainly billed it. The next resume re-POSTs it → real double bill plus budget under-count. That is exactly the failure mode the audit asks about, and it is untestable with the current mock (see P2-7). Secondary blockers: verification accepts partial results as `verified`, and ambiguous rows have no tombstone.

(Static audit only — read-only mandate, so `test_meta_wave2.py` was not executed; findings are from line-level reading of all 4 files.)

## 2. Findings Table

Format: severity | location | symbol | failure scenario | minimal fix

**P0 (1)**

```
P0-1  run_meta_wave2.py:1620 (also 1224, 1651-1692, 6857-6917, 7057, 7717)
      MetaBatchHTTPClient.create_chat_completion / execute_live_chat._run_single_row / main
      Truncated 200 body -> http.client.IncompleteRead (a HTTPException, not OSError) is not
      ChatAmbiguousBillingError, is not caught by any worker except-clause, aborts the run with a
      traceback after Pool.__exit__ (7019) drains other in-flight posts; row is never persisted and
      is re-POSTed on resume => double bill + spend omitted from ambiguous_spend/cumulative totals.
      FIX: wrap resp.read()/decode/parse in `except http.client.HTTPException` AND `except Exception`
      -> ChatAmbiguousBillingError; add a terminal `except Exception` in _run_single_row that
      charges row.worst_case_usd to ambiguous_spend, appends a failure, sets halt_event, returns;
      same wrap for the GET path (_request:1223-1224). Add a mock test with Content-Length > body
      then close (see P2-7).
```

**P1 (3)**

```
P1-1  run_meta_wave2.py:6873-6899, 6883-6884, 6747-6757, 7248
      execute_live_chat ambiguous branch / chat_state["ambiguous_spend_usd_q"]
      Ambiguity is recorded only as an anonymous running total; no per-row tombstone is persisted
      (failures[] lives only in the stdout report), and ambiguous_spend is additive-only (grep:
      6883 is the sole writer, nothing ever releases it). On resume the same key is still pending
      (6800-6806) and is POSTed again -> possible second real charge; if it succeeds, the phantom
      worst-case charge stays forever and later blocks legitimate spend.
      FIX: persist state.chat["ambiguous_rows"][row_key] = {worst_case_usd_q, reason_code,
      request_id}; skip those keys on resume unless an explicit --retry-ambiguous flag is passed;
      release/replace the charge when a retried key completes.
P1-2  run_meta_wave2.py:7114-7182 (esp. 7152-7171), 7204-7213, 4809-4859
      execute_live_chat Phase 2 / verify_and_deduplicate_jsonl
      Only `len(accepted) == 0` is a failure. One accepted record plus N schema-rejected rows (or N
      Lean/leanchecker failures, whose reasons go only to rejected_counts) still yields
      status = eff_target ("verified"/"verified_lean_kernel"), all_shards_verified = True and
      overall_pass = True. The check at 7170 is dead (every status is in verified_states).
      A shard can be declared a verified victory while rows were silently dropped.
      FIX: require len(accepted) == len(chosen_indices) (Track B: lean_passed == lean_candidates);
      otherwise append ERR_CHAT_ACCEPT_COUNT_MISMATCH to failures and set verification_failed.
P1-3  run_meta_wave2.py:7063-7079, 7099, 7166-7182
      execute_live_chat shard_complete / verified_outputs
      shard_complete is computed over the --max-rows prefix only, then verified_outputs/
      <shard>_verified.jsonl is overwritten with the prefix and state.json stores status="verified"
      with completed_count < total_shard_rows; overall_pass=True. The halted-incomplete branch (7099)
      continues without deleting a stale canary verified file. Downstream Track A/Track B consumers
      see a "verified" shard that was never fully fetched.
      FIX: gate verified status on completed_count == total_shard_rows; write partial artifacts under
      a distinct name (or not at all); _remove_regular_file_nofollow(ver_out_path) in the
      shard_complete == False branch.
```

**P2 (8)**

```
P2-1  run_meta_wave2.py:6096-6139
      _reconcile_chat_shard_state
      A torn trailing line (crash mid-append) makes the whole run fail ERR_CHAT_RESULT_CORRUPT with
      no repair path; conversely a complete-but-LF-less last line is accepted by splitlines(), and the
      next append glues onto it, destroying that row on the following resume.
      FIX: require res_text.endswith("\n") and truncate to the last complete line under the dir lock
      (fsync), or fail with an explicit repair instruction.
P2-2  run_meta_wave2.py:1587-1606, 1665-1678
      create_chat_completion retryable-exhausted path
      Exhausted 429/5xx raises plain Wave2Error (unbilled, reserve released). A 500/502 emitted after
      ingestion may have been billed; a 3xx is likewise treated as free (1651-1652).
      FIX: treat exhausted 5xx (not 429) as ChatAmbiguousBillingError.
P2-3  run_meta_wave2.py:1724-1746, 1814-1827, 6989-7009
      estimate_prompt_tokens_conservative
      2.5 bytes/token is a heuristic, not a bound (dense/CJK/emoji UTF-8 can exceed 1 token per 2.5
      bytes), so the pre-dispatch reserve can under-shoot and the "hard" cap is only detected
      post-hoc after actual > reserve (budget_overrun_usd).
      FIX: use a 1 byte/token bound (or min(max_context, bytes)) for the prompt component.
P2-4  run_meta_wave2.py:134-141 vs 1581-1595
      SAFE_RESPONSE_HEADERS / create_chat_completion transport branch
      "retry-after" is not in SAFE_RESPONSE_HEADERS and line 1584 filters incoming keys through it,
      so a transport-based 429 can never supply Retry-After (only the urllib HTTPError path, 1660,
      works). Asymmetric, and hides the header from provenance.
      FIX: read retry-after before filtering; add it to the recorded safe headers.
P2-5  run_meta_wave2.py:4973-5016 vs 5379, stale window 6975-6986
      compute_chat_committed_breakdown
      Reads state.chat shard summaries only. Crash between ledger.json (6975) and state.json (6986)
      leaves state lagging the ledger; a later --mode batch run (5379, include_chat=True) then
      under-counts chat spend. _sum_other_chat_shards_spend already does max(state, ledger) (6326-6328).
      FIX: refresh chat_state["shards"] from ledgers on every reconciliation, or take max(ledger, state)
      in compute_chat_committed_breakdown.
P2-6  run_meta_wave2.py:7360-7386 vs live path 7655-7672
      run_dry_run writes SHA256SUMS; nothing ever verifies it at live time
      First --live --mode chat run trusts whatever is in inputs/ (sha only pinned into state.json after
      the fact). staged/ also contains no chat_dryrun_manifest for the audited inputs.
      FIX: verify SHA256SUMS (and the chat dry-run plan) fail-closed before dispatch.
P2-7  test_meta_wave2.py:2718-2725, 3651, 3755, 2977, 3126-3137
      _LocalMockChatServer / t18-t22
      The mock always sends an exact Content-Length and Connection: close, so no test can produce a
      torn/partial body; t22's "malformed 200" is a complete invalid-JSON body (3755). No test for:
      ambiguous-200 resume, --max-rows live canary then full resume, partial acceptance, torn trailing
      line (3651 writes a well-formed bad line). `1 <= max_inflight <= 4` (2977) cannot distinguish a
      serialized executor from a concurrent one.
      FIX: add the five cases above; assert max_inflight >= 2 and accepted == expected.
P2-8  run_meta_wave2.py:6923-6933 vs 4733-4786
      envelope construction / verify_and_deduplicate_jsonl
      Envelope hardcodes "error": None and status_code 200 regardless of content-level errors, and
      verification never binds envelope custom_id/shard_name/row_index to inner record_id — a
      hallucinated record_id is accepted as the row's answer.
      FIX: assert inner["record_id"] == outer["custom_id"] before accepting.
```

## 3. Key Invariants Verified

Concurrency / budget
- All mutations of `reserved_inflight_*`, `actual_spent_*`, `amb_*`, `failures`, and ledger maps occur under `ledger_lock` (6822-6850; 6866-6917; 6938-7009). `halt_event` is re-checked inside the lock in `_try_reserve_row` (6825), so the lock-free `halt_event.is_set()` in the dispatch predicate (7021) cannot cause a post-halt dispatch.
- Reserve-before-POST against exact `Fraction` worst case, per-track and total (6827-6849); post-reconciliation cap check halts further dispatch (6989-7009); `actual > reserve` is detected and reported (`budget_overrun_usd`, 7215-7217).
- Cross-mode accounting is complete and non-double-counting on the happy path: `state.batches` (6737-6741) + other chat shards via max(state, ledger) (6289-6336) + selected shard ledgers (6761-6766) + `ambiguous_spend` (6747-6757). Pre-flight 0-HTTP refusal at 6776-6794.
- `Pool.__exit__` semantics: a worker exception stops new dispatch and `shutdown(wait=True)` drains in-flight rows (7019, 7051-7057) so they still fsync; up to `conc-1` already-reserved requests can complete after the failure (bounded, but see P0-1 for the unaccounted variant).
- `flock` exclusive non-blocking output-dir lock prevents two processes from double-spending (649-694; contention → `ERR_LOCK_CONTENTION`).

Resume / idempotency
- Key is injective: `_SHARD_NAME_RE`/`_CUSTOM_ID_RE` (5859-5860) exclude `|`, so `shard|row_index|custom_id` (5877-5893) cannot collide.
- Durable order is append JSONL + fsync → ledger.json atomic → state.json atomic (6941-6986); recovery rebuilds ledger rows from JSONL (6211-6242); ledger row must exist in JSONL with matching `response_sha256` (6191-6200); drift on `input_sha256`/`body_sha256` fails closed (6078-6082, 6156-6160, 6184-6188).
- Completed rows are skipped before dispatch (6800-6806); t19 proves pass-3 emits 0 HTTP (3126-3137) and that the pre-ledger crash window recovers exactly 1 row (3115-3122).

HTTP / secrets
- Bounded 429/5xx retry (max 4 → 5 attempts), `Retry-After` delta-seconds and HTTP-date parsed and clamped to [0,60] (1001-1023, 1530-1543, 1587-1598, 1665-1678); 400/401/403/404 and all other non-retryable statuses get exactly 0 retries (1679-1686); verified by t21 A/B/C (3436-3437, 3476, 3524-3531).
- URL pinning `https://api.meta.ai/v1/...` with scheme/userinfo/host/port/path/traversal checks (869-932); loopback validator restricted to `http://127.0.0.1:<1024-65535>/v1/...` (935-998); redirects blocked in the handler (1026-1041); env proxies disabled (1129-1140); `allow_insecure_loopback_for_tests` is never set from `main` (7650, 7658, 7674).
- Redaction covers exception strings, HTTP error bodies, response headers, JSONL bodies, `request_id`, `halted_reason`, `failures[].detail`, and `state.json` (1205, 1251-1254, 1602, 1610-1613, 1674-1685, 6871, 6874, 6901, 6920-6921, 7721); t22 exercises both `LLM|`-prefixed and raw tokens against a 401 echo (3710-3734).

Output → verifier fidelity
- Chat envelope (`custom_id`/`error`/`response.body`/`status_code`) is consumed by the unmodified `verify_and_deduplicate_jsonl` "response" branch (4733-4763), so Track A schema/H4/secret validation and Track B lean + `#print axioms` + `leanchecker --fresh` run unchanged; t18 round-trips the shard file offline (3004-3012).
- Phase 2 orders strictly by `row_index` (7101-7102), so thread completion order cannot affect byte-exact output; cross-shard dedup/record_id state is loaded per track from sibling verified outputs excluding self (7103-7122, 5272-5319); duplicate `record_id` rejected (4809-4817).
- Caveat: ordering and dedup are sound, but the accept-count gate is not (P1-2/P1-3), so "verified" is not yet a faithful signal for full-wave completion.

Staged state
- `staged/state.json` is clean and vacuous: `"batches": {}` and `schema_version` `meta_wave2_synth.v1` matching `SCHEMA_VERSION` (run_meta_wave2.py:71) — zero committed spend, no `chat` section yet (created on first run, 5900-5926).
- `staged/SHA256SUMS` has exactly 14 well-formed two-space lines (13 `inputs/*.jsonl` + `dryrun_manifest.json`), matching the writer format at 7366/7386; it was produced by `--mode batch --dry-run`, so no chat-mode manifest binds these inputs (P2-6).

session_id: local-915fde29ba7c471e6674bf076c546f339d00acff7ff659c5da694d3a0df73c0f
```

---

## 2. Panel B (`vibe` — `mistral-large-4-0`, `69.3s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --prompt .../PROMPT_BLIND.md --log .../vibe.log --cwd .../snap --timeout 360`
- **Routing / H4 Gate:** `route=PASS h4=PASS` (`--enabled-tools read_file`, `--thinking low`, `--time-limit 360`, `3` assistant turns, `0` write/shell calls)
- **Raw Verdict:** `CLEAR_FOR_LIVE_SPEND` (`P0: 0 | P1: 0 | P2: 4`)

```markdown
All manifest sections read. Audit below.

# Pre-Live-Spend Adversarial Audit: `--mode chat` Transport

## 1. Verdict: `CLEAR_FOR_LIVE_SPEND`

Every spend-safety path fails closed: exclusive `flock` on the output dir (`acquire_output_dir_lock`, run_meta_wave2.py:640-680), canonical injective row keys `shard|row_index|custom_id` (`make_chat_row_key`, :5876-5896), pre-dispatch exact-`Fraction` reservation under `ledger_lock` with post-reconciliation cap re-check (:6868-6910, :6990-7010), durable append-then-ledger-then-state write ordering with fsync (:6955-6985), ambiguous-200/network failures charged worst-case to `state.chat.ambiguous_spend_usd_q` before halting (:6930-6965), and crash recovery that reconciles jsonl rows missing from the ledger without re-dispatch (:6200-6245). Tests t18-t22 exercise real failure modes (mid-write crash, budget halt, 429/503 retry, fatal 4xx, secret echo, malformed 200), not tautologies. Remaining findings are P2 hardening only; none permit double-spend or cap breach.

## 2. Findings Table

| Severity | Location | Symbol | Failure scenario | Fix |
|---|---|---|---|---|
| P2-1 | run_meta_wave2.py:6115-6125 | `_reconcile_chat_shard_state` | A crash mid-append leaving a torn/LF-less trailing line in `results_chat/<shard>.jsonl` raises `ERR_CHAT_RESULT_CORRUPT` forever — fail-closed (no double-spend) but shard is permanently unresumable; no test covers it | Truncate a trailing partial (non-JSON) last line before the strict scan, then re-verify; add a t23 case |
| P2-2 | run_meta_wave2.py:6985-6995 | `_run_single_row` IO-exception path | If `append_lf_line_sync_nofollow`/ledger write throws after a billed 200, reserve is released without ambiguous worst-case charge and the row is re-dispatched on resume — a narrow accounting gap (requires disk failure at exactly that point) | Charge worst-case to `ambiguous_spend_usd_q` on IO failure after HTTP success, as the `ChatAmbiguousBillingError` path already does |
| P2-3 | run_meta_wave2.py:1660-1680 | `create_chat_completion` retry-exhausted 5xx | `ERR_CHAT_RETRY_EXHAUSTED` (Wave2Error) releases the reserve without ambiguous charge; a server that billed then 503'd would be unaccounted (reserve did cap in-run spend, so no cap breach) | Optionally charge worst-case to ambiguous on retry exhaustion |
| P2-4 | test_meta_wave2.py:2672-4013 | t18-t22 | No test for socket-timeout `ChatAmbiguousBillingError` via a transport that raises, nor for P2-1 torn-line recovery | Add transport-raises and torn-trailing-line cases |

**0 P0, 0 P1, 4 P2.**

## 3. Key Invariants Verified

- **Concurrency/budget:** sliding-window dispatch only reserves under `ledger_lock` with total + per-track `Fraction` checks (:6868-6905); completion swaps reserve→actual under the same lock and re-halts on breach (:6946-7010); `ChatAmbiguousBillingError` persists ambiguous worst-case to `state.json` while holding the lock (:6940-6960).
- **Resume idempotency:** jsonl rows are validated against staged `custom_id`/`body_sha256` and cross-checked to ledger `response_sha256`; ledger-without-jsonl → `ERR_CHAT_RESULT_MISSING`, jsonl-without-ledger → recovered, never re-sent (:6090-6245); SHA drift → `ERR_CHAT_INPUT_DRIFT` (:6060-6075, :6160-6170); t19 proves 0 re-sends across 3 passes incl. simulated mid-write crash.
- **HTTP safety:** POST never auto-retried except bounded 429/5xx (≤4) with clamped `Retry-After` ≤60s (:1560-1640); 400/401/403/404 fail-closed 0-retry (:1660-1680); malformed/truncated 200 and network errors → `ChatAmbiguousBillingError` (:1600-1655); redirects blocked, proxies disabled, loopback test URL strictly `http://127.0.0.1:[1024,65535]/v1` (:920-990, :1040-1050, :1160-1175).
- **Secret safety:** all exception strings, error bodies, headers, JSONL envelopes, ledger, and `state.json` pass through `redact_secrets`/`_redact_json_values` (:690-720, :6920-6955); t22 verifies no leak for both `LLM|` and raw keys.
- **Verifier fidelity:** Phase 2 orders lines by `row_index` before `verify_and_deduplicate_jsonl` (:7055-7095), writes `verified_outputs/<shard>_verified.jsonl`, removes it on failure, and dedups against sibling verified outputs via `_load_existing_verified_dedup_state` (:5270-5320); t18 round-trips `results_chat/*.jsonl` offline through the same verifier.
- **Staged state:** `staged/state.json` is clean (`batches: {}`, no `chat` section — handled by `_ensure_chat_state_section`, :5900-5925); `SHA256SUMS` covers 13 input shards + manifest only.
```
