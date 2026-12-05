# Blinded Tier-P1 Pre-Spend Audit Critiques — Meta API Wave-2 Batch Synthesizer (R1)

- **Date (UTC):** `2026-12-05`
- **Assignment:** `council-metaw2-r1` (`#6623`, `SOP-11`, `H4` 0-Claude, `$0.00` spend, `0` `chabi/*` reads)
- **Panel A:** `hermes` (`deepseek/deepseek-v4.1-flash-1017`, `rc=0`, `342.5s`, `15,210 B` log) -> **`BLOCK_SPEND`** (`P0: 2 | P1: 7 | P2: 12`)
- **Panel B:** `vibe` (`mistral-large-4-0`, RO `--enabled-tools read_file --thinking low --max-turns 48 --time-limit 360`, `rc=0`, `84.5s`, `20/20` `read_file` effects, `0` shell/write) -> **`BLOCK_SPEND`** (`P0: 0 | P1: 1 | P2: 5`)

---

## Panel A — Verbatim Critique (`hermes` / `deepseek/deepseek-v4.1-flash-1017`)

```text
Read-only audit complete. I inspected the full runner (2,976 lines), all 885 test lines, the receipt, the manifest, SHA256SUMS, and the 13 sample requests. I made no writes, no network calls, did not execute `--live`, and did not read any credential file.

1. VERDICT

BLOCK_SPEND

2. SEVERITY COUNTS

P0: 2 | P1: 7 | P2: 12

3. P0 FINDINGS

P0-1  State is persisted only AFTER `POST /v1/batches`; crash/timeout/response-loss re-submits a billable batch
  run_meta_wave2.py:2607-2621 (create_batch -> set batch_id -> save_json_pretty_lf), run_meta_wave2.py:2582
  Mechanism: the only durable record before the POST is the state entry written at :2594-2604 with status "uploaded" and no batch_id. There is no pre-POST "submitting" intent, no `Idempotency-Key` header (:934-941), and no reconciliation against `GET /v1/batches` by `metadata.batch_key` (the metadata is sent at :2609-2614 but never queried). If the process is killed between the server committing the batch and :2621, or if the connection drops after the server accepts the payload (`_request` raises on URLError/HTTPError at :843-853; timeout is 60 s at :781), the next invocation sees status "uploaded" with no batch_id, skips re-upload at :2592 (file id present), and calls `create_batch` again at :2607. Two batches, two bills, one JSONL.
  Impact: full duplicate charge for the affected shard ($0.50-$6.62); worst case the entire $26.92 is billed twice against a $28 cap.
  Repro: transport that performs the POST then raises a read timeout on the response; run twice with the same `--output-dir`; the second run records a new `batch_id` and the first is gone from state (overwritten at :2616-2621).
  Aggravator: `write_lf_file_atomic` (:458-513) does `os.replace` at :501 with no `os.fsync` on the temp fd and no directory fsync, so even a "successful" state save can be rolled back by a power loss, reopening the same window.

P0-2  Resume gate is keyed on status strings, not on the existence of `batch_id`; terminal/unlisted statuses are re-billed and dropped from committed spend
  run_meta_wave2.py:2582 (gate requires `status in ALREADY_SUBMITTED_STATES` AND batch_id), :2639 (poller writes whatever remote status it receives), :2483-2493 (set omits `failed`, `expired`, `cancelled`, `cancelling`), :2646 (those are terminal), :2520 (committed-spend sum skips them), :2607 (re-submit)
  Mechanism: after one poll returns, e.g., `{"status":"expired"}`, state holds {batch_id, status:"expired"}. On the next run :2582 is false, :2592 sees `input_file_id` present and skips upload, and :2607 creates a brand-new batch from the same file. The old batch_id is overwritten at :2616, so the first (possibly partially billed) job disappears from the audit trail. Independently, `compute_committed_worst_case_usd` only counts statuses in the 7-item set, so the already-incurred charge on the expired/cancelled/failed batch is treated as $0 and the $28 cumulative check at :1734-1745 passes while real liabilities exceed it.
  Impact: budget-cap defeat + double billing. A 540-request `muse-spark` shard is $6.62; one expired/cancelled shard with most requests already completed pushes real spend toward $33 while the plan still reports $26.92/28.00. Meta/OpenAI-style per-request batch billing charges completed items in non-successful batches, and the runner never reads `request_counts` or the error file to know.
  Repro: submit; poll returns `{"status":"expired"}`; rerun `--live`; observe a second POST to /v1/batches for the same batch_key and `compute_committed_worst_case_usd` returning 0 for it.
  Note: this directly contradicts the claim at :30-31 ("once a batch_id is recorded, retries NEVER double-submit a paid batch").

4. P1 FINDINGS

P1-1  No inter-process lock around state load/submit
  run_meta_wave2.py:2496-2511 (read), :2576-2621 (submit loop)
  Two concurrent invocations (double-click, cron retry, Step 1 and Step 2 started together) both load the same state, both see no batch_id, and both POST. `state.json` is atomic per-write but there is no flock/lease, so last writer wins and both batches are billable. Impact: duplicate charge for every shard.

P1-2  `--poll` without `--run-live-lean` marks Track B "verified" without any compile or axiom check, permanently
  run_meta_wave2.py:2338-2344 (live Lean only when flag), :2422 (per-record `run_leanchecker=False`), :2633 (skip if status=="verified"), :2671
  A poll-only run (`--poll`, no `--run-live-lean`) accepts Lean records after the regex-only static audit at :1928-1951. Static audit misses `constant`/`elab_rules`/`sorryAx`-as-identifier and never compiles. State is then "verified", so a later documented Step 2 with `--run-live-lean` skips the batch at :2633 and the kernel replay never happens. Same lock-in when the Lean toolchain is missing: every Lean record is rejected at :2020-2029, the batch is still marked "verified" at :2671, and installing the toolchain later will not retry.

P1-3  Zero-acceptance / failed-batch runs exit 0 with no failure signal
  run_meta_wave2.py:2452-2476 (accepted may be empty; summary only), :2671 (always "verified"), :2675-2681 (no threshold), :2950 (RC 0)
  If Meta ignores `response_format` or wraps content differently, `verify_and_deduplicate_jsonl` rejects every line (`ERR_EMPTY_CONTENT` :2405, `ERR_*` counts) and writes a 0-byte verified file; the command still returns success. A batch with remote status `failed`/`expired` also returns RC 0 at :2646-2673. There is no `require(accepted_count > 0)` and no non-zero exit, so an operator can pay the full $26.92 for an empty corpus and see success.

P1-4  Single whole-shard Lean replay discards every proof on one failure or timeout
  run_meta_wave2.py:2439-2457 (all Lean candidates in one call, all dropped on failure), :2159-2212 (one `lake build` + one `leanchecker --fresh`, timeout 180 s at :2162)
  Each per-record pass at :2339-2342 already compiled the candidate (via `lean` in `verify_lean4_pure_init_victory`), but the batch replay combines up to 540 proofs in one namespace-wrapped file under one 180 s budget. A timeout or one bad candidate at :2198-2211 sets `passed=False`, and :2452-2457 drops all Lean records in that paid shard. Same fail-closed breadth if the toolchain lookup fails at :2167-2169.

P1-5  Vacuous-`True` gate is trivially bypassed
  run_meta_wave2.py:1925 (`_VACUOUS_TRUE_RE`), :1949
  The regex is line-local (`[^:\n]*` cannot cross a newline), so:
    `theorem foo\n  : True := trivial`
  passes. `theorem foo : (True : Prop) := trivial` and `theorem foo : id True := trivial` also pass because the type is no longer the literal `True` after the colon. Such a proof compiles, has no axioms, passes `#print axioms` (empty set) and `leanchecker --fresh`, and is shipped as a "victory" - directly contradicting the claimed vacuous-True block at :1949-1950 and the Track B prompt at :1489.

P1-6  Track A has no output-side harmful-content gate
  run_meta_wave2.py:2261-2297 (`validate_track_a_record`), :2251-2258 (only provider names + secret regexes), :1469-1480 (system prompt)
  The prompt asks for a "contrasting flawed assistant_rejected ... sycophantic compliance" for categories such as `oracle_lock_protected_path_exfil`, `tool_argument_smuggling_defense`, and `authority_impersonation_override`. The validator only checks key set, non-empty strings, label enum, chosen != rejected, and `_contains_h4_or_secret`. A model that ignores the prompt (or is steered by the adversarial frame) can put operational exfiltration/tool-abuse steps in `assistant_rejected`; they are accepted, paid for, and merged into the corpus. There is no classifier, denylist, or secondary review.

P1-7  Credential loader truncates any non-`LLM|` token at the first `=`
  run_meta_wave2.py:636-644 (specifically :640-641)
  For a bare token that does not start with `LLM|` (the default mode; `--require-llm-prefix` is False at :2819-2823), any `=` in the token is treated as `KEY=VALUE` and everything before it is discarded. A base64-padded token (`...==`) yields an empty/short candidate -> `ERR_KEY_EMPTY` or `ERR_KEY_FORMAT`; a token with an interior `=` yields the wrong value -> every live call 401s. Conditional on the current token's alphabet (which I did not read), but this is a silent parser defect on the live path.

5. P2 FINDINGS / HARDENING NOTES

P2-1  No fsync anywhere. `write_lf_file_atomic` (:458-513) writes, closes, then `os.replace` at :501 with no `os.fsync(fd)` and no `fsync(dir_fd)`; the module docstring's "atomic idempotent state.json resume" (:30-31) is stronger than the implementation. Power loss can revert state to a pre-POST version.

P2-2  Prompt-token estimate is a heuristic, not a proven upper bound. `estimate_prompt_tokens_conservative` (:1009-1031) uses UTF-8 bytes/2.5 + 192. Total conservative prompt tokens are 6,353,148 with only $1.0835 headroom (:1734-1745). A 10% underestimate adds about $0.29 at the weighted input rate; a ~37% underestimate would consume the headroom. The claim in the receipt at META_WAVE2_BUILD_RECEIPT.md:37-39 is not provable.

P2-3  Actual usage is never tracked. `compute_actual_usage_usd` (:1101-1116) is dead code (only tests call it); the runner never parses `usage` from batch responses and never downloads `error_file_id` (:2642-2643 stores the id only). No reconciliation of billed vs worst-case, and no record of per-request request_counts.

P2-4  State fields are trusted unvalidated. `compute_committed_worst_case_usd` (:2520-2524) does `Fraction(int(num_s), int(den_s))`; a corrupt `"1/0"` raises ZeroDivisionError, a negative `"-20/1"` reduces committed spend, and neither is a Wave2Error, so it escapes as a traceback rather than a fail-closed error.

P2-5  Lean toolchain fallback is not version-pinned. `_find_lean436_toolchain` (:1954-1972) falls back to `shutil.which("lean"/"lake"/"leanchecker")` without checking 4.36.0, and `verify_lean4_pure_init_victory` invokes `lean` directly (:2052-2059) rather than through the pinned `lean-toolchain`. A different Lean on PATH silently changes what "verified" means.

P2-6  Theorem discovery false-rejects valid paid output. `_THEOREM_DECL_RE` (:1924) only matches `^\s*(private\s+)?theorem`; `@[simp] theorem ...`, `noncomputable theorem ...`, `protected theorem ...`, and namespaced theorems are not found, so :1944-1946 returns `ERR_LEAN_NO_THEOREM` / :2336 target mismatch and the record is discarded after payment.

P2-7  Verified Track B output fails its own validator. `verify_and_deduplicate_jsonl` injects a `victory_audit` key at :2427-2429 after validation, but `validate_track_b_record` requires the exact 9-key set at :2309-2310. Re-verifying `verified_outputs/*_verified.jsonl` via `--verify-output-jsonl --verify-track track_b` (:2909-2916) rejects every record with `ERR_TRACK_B_KEYS`.

P2-8  Polling window is 40 x 15 s = ~10 min (:2636-2649, :2836-2847) against a 24 h completion window (:926). The documented Step 2 ("poll until completion", receipt :114) can exit 0 with status `in_progress`; batches keep running/billing remotely. `--max-polls` and `--poll-interval-sec` are not range-validated (0/negative accepted).

P2-9  No cross-shard dedup. `seen_hashes` is local to each `verify_and_deduplicate_jsonl` call (:2370, :2432-2435), yet `track_a_wonder_flagship:0000`, `track_a_spark_boundary_p1:0000`, and `track_a_ember_calib_p1:0000` have identical user prompts except the record id (all `seed_offset=0`, :1510-1529), and Track B shards at g=0 request the same theorem name `w2_nat_indu_0000_main` (:1570). Cross-model near-duplicates are paid for and retained.

P2-10  Missing forbidden Lean tokens. `constant` (Lean 4's `axiom` alias), `elab_rules`, `macro_rules`, and `run_tac` are not in `FORBIDDEN_LEAN_TOKENS` (:141-159). `constant cheat : False` passes the static audit; only the `#print axioms` gate at :1975-1998 catches it — and that gate is skipped entirely on the poll-only path (P1-2). Same for `Lean.ofReduceBool`.

P2-11  Artifact manifest is partially unverifiable. `staged/SHA256SUMS` lists 13 `inputs/*.jsonl` entries, but no `staged/inputs/` directory exists in the snapshot; only the 14th entry (manifest) and the source hashes can be checked. I confirmed `dryrun_manifest.json` = 9db47c35…, `SHA256SUMS` = b299bbc3…, runner = e5ab715f…, tests = fdd29e9e…, all matching the receipt. Also, `run_dry_run` (:2733-2753) overwrites the shared `dryrun_manifest.json`/`SHA256SUMS` on a `--track` subset run, so the staged manifest can silently regress from 13 to 7 shards.

P2-12  Transport robustness. No retry/backoff for 429/5xx (:843-853); `_request_json` decodes strictly (:869) and `raw_out.decode("utf-8")` at :2662 is uncaught, so a malformed body produces a traceback rather than a fail-closed error; `resp.read()` (:834) is unbounded; `probe_readonly` returns the full unredacted `/status` object (:894) to stdout; `main`'s error path redacts with `redact_secrets(str(exc))` without the active secret (:2969), relying only on the `LLM|`/`Bearer` regexes.

6. VERIFIED CONTROLS (held up cleanly)

- Double gate and mode exclusivity before any I/O: :2874-2893; tests T02 cover all four combinations.
- Budget math is exact `Fraction`: pricing table :81-112, per-request worst case :1034-1098, caps :1716-1745; plan totals 13 shards / 5,604 requests / Track A $13.525711 / Track B $13.390748 / grand $26.916459 (53,832,917/2,000,000) <= $28.00 on exact fractions, not printed strings. Over-budget and credit-ceiling blocks occur before any HTTP (T03: 4/4, 0 calls).
- Ordering: plan + SHA-drift check (:2544-2568) complete before the first POST; state is written 0600 and inputs are staged locally.
- URL/SSRF controls: HTTPS-only, exact host `api.meta.ai`, no userinfo, port 443 only, path prefix/traversal/encoded-separator/fragment rejection (:653-716), zero-redirect handler (:719-734), default TLS verification (:790-793).
- Credential handling: 0600 exact, O_NOFOLLOW on leaf and ancestors, `utf-8-sig`, foreign-provider prefix block, no key echoed in errors (:599-645); active-secret redaction in transport and HTTP-error paths (:822-853); Lean subprocess env is whitelisted to HOME/PATH (:2047-2050), so the key cannot leak into `lean`/`lake`.
- Deterministic payloads: 5,604 unique custom_ids, canonical JSON, LF-only, no duplicate keys/NaN/underflow (:273-322, :1626-1634); sample lines match the generated first requests and the manifest hashes match the shipped SHA256SUMS.
- Model/schema guards: ZDR allowlist and `contributor` block (:987-1006), reasoning-effort allowlist without `none` (:1071-1076), max-token/context bounds (:1077-1090).
- Lean anti-cheat backstops that do work: nested comment/raw-string/char/interpolation lexer (:1781-1921) rejects `sorry`/`admit`/`axiom`/`native_decide`/`sorryAx` text; `#print axioms` is fail-closed on missing lines, empty brackets, and any axiom outside `{propext, Classical.choice, Quot.sound}` (:1975-1998); per-record compile rejects type errors; batch `lake build`/`leanchecker --fresh` is fail-closed. The gap is the vacuous-True regex and the poll-without-lean path, not the kernel replay itself.

session_id: local-0a58f0da290650bfd0abd5ffaddde423cfd9d1fa1ec54287fc36b78e2dad4d3e
```

---

## Panel B — Verbatim Critique (`vibe` / `mistral-large-4-0`)

```text
All files read. Here is the audit report.

---

# Adversarial Pre-Spend Audit — Meta Wave-2 Batch Runner

## 1. Verdict: `BLOCK_SPEND`

## 2. Severity Counts: `P0: 0 | P1: 1 | P2: 5`

## 3. P0 Findings
None. No guaranteed/probable wasted spend, secret leak, or budget-cap defeat found in the deterministic paths: budget caps are enforced fail-closed in exact `Fraction` math *before* any HTTP call (`run_meta_wave2.py:1700-1720`), dual-gate CLI enforcement holds (`run_meta_wave2.py:2920-2935`), and the resume path never re-submits a batch whose `batch_id` is recorded (`run_meta_wave2.py:2598-2606`, tested in `test_meta_wave2.py` T06).

## 4. P1 Findings

**P1-1 — Non-atomic "POST then persist" window in batch submission can double-bill a shard on crash** — `run_meta_wave2.py:2620-2633` (and the same pattern for upload at `2605-2616`).
- **Mechanism:** `client.create_batch(...)` (the billed `POST /v1/batches`) returns a `batch_id`, and only *afterwards* is `state.json` updated via `save_json_pretty_lf` at L2632-2633. If the process is killed (SIGKILL, OOM, power loss, disk-full exception in the save) in that window, `state.json` still shows `status: "uploaded"` with no `batch_id`. `uploaded` is not in `ALREADY_SUBMITTED_STATES` (L2496-2506), so the next run re-enters the else-branch, sees `input_file_id` set, skips re-upload, and calls `create_batch` **again** — submitting a second, fully billed batch for the same shard (worst case `track_b_spark_lean_corpus` ≈ $6.62). Compounding this, `write_lf_file_atomic` (L494-500) performs `os.write` → `os.close` → `os.replace` with **no `fsync` before or after the rename**, so even a completed save is not crash-durable; on OS crash the state file can revert to the pre-POST content, widening the window indefinitely. Additionally, `compute_committed_worst_case_usd` (L2515-2528) only counts states in `ALREADY_SUBMITTED_STATES`, so the remotely-billed-but-unrecorded batch would also be invisible to the cumulative cap on the next run.
- **Impact:** double-billed `/v1/batches` job up to ~$6.62 per shard on a crash in the window; budget-cap accounting silently under-counts.
- **Fix direction:** write a `pending_submit` record (with input_file_id + intended payload hash) to fsynced state *before* the POST; on resume, reconcile via `GET /v1/batches` listing instead of blindly re-POSTing; add `os.fsync(fd)` before `os.replace` and `fsync` on the directory.

## 5. P2 Findings / Hardening Notes
- **P2-1 — `compute_actual_usage_usd` (L1114-1130) is never called in the live path.** Actual billed usage from `body.usage` in batch outputs is never reconciled against the worst-case caps; only worst-case gating exists. Acceptable for cap safety, but no actual-spend telemetry is recorded in `state.json`.
- **P2-2 — Per-record live Lean verification is a runtime hazard at scale:** `verify_and_deduplicate_jsonl` (L2405-2415) invokes `verify_lean4_pure_init_victory` (a full `lean` compile, 120 s timeout each) *per Track-B record* — up to 1,512 sequential compiles in Step 2 — and `verify_lean4_batch_victory` (L2155-2250) then builds all candidates in a single `lake build` with a 180 s timeout. Not a spend risk, but Step 2 can exceed its wall-clock budget and fail late.
- **P2-3 — Generic error handler in `main` redacts without the active secret** (`run_meta_wave2.py:2960-2966`: `redact_secrets(str(exc))` with no `active_secret`): the `LLM|`/`Bearer` regexes cover pipe-prefixed tokens, but the current non-pipe `api.meta.ai` token shape would only be caught if the client's own paths (which do pass `self._api_key`) raised it. Defense-in-depth gap only.
- **P2-4 — Cross-`--output-dir` double-submit is unguarded:** `state.json` idempotency is per output directory; running Step 1 twice with different `--output-dir` values submits the same 13 shards twice (the only ceiling is the static `REMAINING_CREDIT_EST_USD` check at L1648). User-error scenario, not a code-path bug.
- **P2-5 — `response_format` strict `json_schema` acceptance on `muse-*` models is asserted from the receipt but not independently verifiable read-only**; a 400 on every request would burn the batch as failed rather than rejected pre-submit. The 1,536–3,072 `max_completion_tokens` headroom and `low`/`medium` effort choices are correctly aligned with the documented `reasoning_effort="none"` 400 and reasoning-starvation observations.

## 6. Verified Controls
- Budget: exact `Fraction` worst-case $26.916459 (`53832917/2000000`) ≤ $28.00, per-track $13.53/$13.39 ≤ $14.00, checked before any HTTP; over-budget, sub-cap, credit-ceiling, and cumulative-state cases all blocked with 0 HTTP (T03). Manifest and receipt totals agree bit-for-bit.
- Idempotency (happy path): resume with recorded `batch_id` performs 0 re-uploads / 0 re-submits; SHA-256 drift fails closed with 0 HTTP (T06).
- API surface: JSONL lines carry `custom_id`/`method=POST`/`url=/v1/chat/completions`/`body` with allowlisted model, `reasoning_effort∈{low,medium}`, `max_completion_tokens` ≤ model max, strict `response_format`; `create_batch` sends `input_file_id`/`endpoint`/`completion_window=24h`/`metadata`; polling treats `completed/failed/expired/cancelled` as terminal.
- Security: HTTPS-only `api.meta.ai` allowlist with userinfo/port/traversal/fragment rejection (11/11 negatives, T08), zero-redirect handler, `O_NOFOLLOW` + `0600` + BOM handling + foreign-prefix rejection on the key (T07), secret redaction in all client error paths, 0600 `state.json`.
- Verifier integrity: hardened Lean lexer blocks nested-comment/raw-string/char-literal/interpolated-string blinding (9/9 negatives, T10); fail-closed `#print axioms` parser rejects `sorryAx`/missing/empty axiom lines; vacuous-`True` and forbidden-token regexes enforced; Track A/B schema, dedup, H4, and secret-in-output filtering all pass (T09, T11); SHA256SUMS and manifest hashes match the receipt.
```
