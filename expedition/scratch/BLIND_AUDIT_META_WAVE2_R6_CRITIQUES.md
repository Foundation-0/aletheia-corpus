# Blinded External Panel Critiques — Meta Wave-2 `--mode chat` R6 Delta Audit

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-metaw2-r6` (`#6753`, `SOP-11` / `H4` Strict Zero-Claude Tier-P1 Pareto Panel, `$0.00` CPU-only)
- **Blinded Prompt:** `PROMPT_BLIND.md` (`7562 B`, `sha256:98fb4f4991d77205fe0aea137669862398889b0543330e7b7234c667fd26687f`, zero vendor/model/tier/CLI/prior-reviewer mentions)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/metaw2_r6_audit/snap/` (`chmod -R a-w`, `run_meta_wave2.py` `ba3d22ae`, `test_meta_wave2.py` `79a6c097`, `META_WAVE2_CHAT_PIVOT_RECEIPT.md` `1c6c2b84`, `AUDIT_META_WAVE2_R5_DEC05.md` [reviewer CLI/model/family identifiers redacted for blinding])

---

## 1. Panel A (`hermes` — `deepseek/deepseek-v4.1-flash-1017`, `223.1s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --prompt .../PROMPT_BLIND.md --log .../hermes.log --cwd .../snap --timeout 360`
- **Routing / H4 Gate:** `route=PASS h4=PASS`
- **Log SHA-256:** `b54b52dc65d4e335cf01da52c0d171981ec5bc5a5b1bcd2b7fa22b3388d18190` (`43` lines, `11,185 B`)
- **Raw Verdict:** `CLEAR_FOR_LIVE_SPEND` (`P0: 0 | P1: 0 | P2: 7`)

````markdown
VERDICT: CLEAR_FOR_LIVE_SPEND

COUNTS: P0=0 | P1=0 | P2=7

R5 CLOSURE VERIFICATION TABLE

Finding | Status | Exact evidence
--- | --- | ---
P0-1 (shared per-track dedup self-poisoning) | CLOSED | `run_meta_wave2.py:7744-7745` per-shard maps replace `seen_by_track`; `:7867-7880` builds fresh `per_shard_hashes/per_shard_rids` = disk siblings (`exclude_bkey=sname`) ∪ in-run sets of *other* shards only; `:7886-7895` / `:7984-7993` pass those copies; `:8046-8048` publishes accepted sets only *after* the canonical write; `:8010-8011`, `:8026-8027` clear on failure. Batch mirror: `:5811-5812`, `:5877-5890`, `:5962-5964`. Helper: `:5422-5436`. Mutation hazard that made copies mandatory is still live at `:4754-4755` (caller's set is mutated), and no call site passes a shared object (grep: only `:5898-5899`, `:7892-7893`, `:7990-7991`). Reproducer `test_meta_wave2.py:4779-5203` covers chat A-run-twice, forced simultaneous re-verify, chat Lean upgrade, batch Lean upgrade, and genuine cross-shard `ERR_DUPLICATE_RECORD_ID` (`:5189-5196`).
P1-1 (unguarded post-200 region / recursion) | CLOSED | `:735-775` `_redact_json_values` is a pure explicit-stack rewrite (no Python recursion, list/dict/str/scalar handled, key order preserved). All post-200 pre-append work (`redact`, `_reconcile_chat_usage_cost`, `canonical_json_bytes`, `sha256_bytes`) is inside `try` at `:7549-7580` → `ERR_CHAT_PERSIST_AMBIGUOUS` tombstone + `halt_event`; pre-response fallbacks at `:7501-7545`; disk path guarded at `:7582-7688` with `reserve_released` preventing double release. Reproducer `test:5206-5435` (depth 2000 direct, depth 1500 live HTTP 200 + on-disk redaction, injected post-200 `RuntimeError` → tombstone, 0-HTTP resume, `main()` envelope).
P1-2 (`--max-rows` canary over verified shard) | CLOSED | `:7790-7794` `already_verified_on_disk = full_shard_complete and prev_status ∈ VERIFIED_SHARD_STATUSES and _verified_output_intact(...)`; `:7882-7982` canary branch writes only `results_chat/<shard>_canary_<N>_verified.jsonl` (`:7930`), deletes canonical only when `not full_shard_complete` (`:7896-7897`), and at `:7937-7961` re-installs the *previous* `status` + `verification_summary` verbatim; `:7831-7863` preserves on full re-runs; `:5439-5455` stale-canary cleanup called at `:7842`, `:7931`, `:8044`. Reproducer `test:5438-5667` (Track A 4/4 → canary 1 stays `verified`, byte-identical canonical, 4/4 dedup hashes/rids; Track B Lean stays `verified_lean_axioms_only` with `victory_audit`, 2/2 dedup; canary_1/canary_2/full transitions clean).
P1-3 (verification downgrade / masking) | CLOSED | `:5365-5399` total order `verified_lean_kernel(3) > verified_lean_axioms_only(2) > verified_static_only(1)` with `had_lean_records` handling; `:5402-5419` `_verified_output_intact` requires presence, non-empty, and SHA-256 parity when recorded. Chat guard `:7831-7841` requires *both* intactness and status≥target, so a missing/corrupt canonical forces genuine re-verification (`:7984`) and a weaker re-run cannot downgrade; batch mirror `:5833-5848`. Reproducer `test:5670-5874` (non-Lean re-run alone and alongside an unrelated Track A shard preserves status/`leanchecker_batch_audit`/bytes; `static → lean_axioms` still upgrades).
P2-2 (multi-shard same-track regression coverage) | CLOSED | `test:5919-5922` registers `t26`–`t29`; all four are true end-to-end tests (real `execute_live_chat`/`execute_live_batches`, real `http.server` loopback or full transport fake, real dedup/verify/state files). Only two seams are monkeypatched, each as an explicit fault injector: `_reconcile_chat_usage_cost` (`test:5337-5363`) and `run_chat_dry_run` (`test:5405-5418`). No tautological mocks of the code under test.
P2-3 (`pool.submit` reserve leak / `main()` envelope) | CLOSED | `:7699-7708` pops `reserved_delta_by_rk`, decrements total+track reserve, sets halt, re-raises; `:8629-8637` top-level `except Exception` emits redacted `{"overall_pass":false,"error_code":"ERR_UNEXPECTED"}` with `RC=1`. Reproducer `test:5404-5428`.
P2-4 (stale canary files) | CLOSED | `:5439-5455` unlinks every `<shard>_canary_*_verified.jsonl` except `keep_name`, invoked on new canary size (`:7931`), full verification (`:8044`), and preserved full re-runs (`:7842`). Reproducer `test:5515-5547` (`canary_1` removed by `canary_2`; `canary_2` removed by full verify).

FINDINGS

P0: none confirmed.

P1: none confirmed. I specifically traced and could not construct: multi-shard/partial-canary/failed-shard/Lean-upgrade self-poisoning or valid `_verified.jsonl` deletion (per-shard copies + publish-after-write + clear-on-failure at `:7867-7880`, `:8010-8027`, `:8046-8048`); a post-200 path that double-spends, leaks a secret, unbalances `reserved_inflight_total`, or skips `ERR_CHAT_PERSIST_AMBIGUOUS` short of a dual disk-write failure (P2-6); a `--max-rows` path that mutates `verified_outputs/` or downgrades `state.chat.shards[*].status`/`verification_summary`; a non-Lean re-run that strips `victory_audit` while the canonical file is intact.

P2 (non-blocking hardening; none of these change the spend ceiling or corrupt data in the planned chat run):

P2-1 — Batch-mode "verified without a canonical file" false green. `run_meta_wave2.py:5840-5846` omits `"verified"`/`"verified_lean_kernel"` from `can_verify`, and `:5833-5839` `already_at_target` never calls `_verified_output_intact` (unlike chat's `:7790-7794`). Trigger: `state.batches[bk].status="verified"` (or `verified_lean_kernel`) with `verified_outputs/<bk>_verified.jsonl` deleted/corrupted → shard skipped, then `:5988-5999` derives `spec_verified_ok` from status alone → `verified_all=True` with no canonical artifact. Impact: false-green report only; zero spend risk, and `--mode batch` is unreachable against the current account (`POST /v1/batches` → 404). Fix: mirror chat — add `_verified_output_intact(...)` as a conjunct in the batch `already_at_target` expression and include both kernel statuses in `can_verify`.

P2-2 — `l_dirty` reconcile silently drops `verification_summary`. `:7224-7229` builds `cur_summary` with `verification_summary=prev_vs if not l_dirty else None`, and `:7247-7249` installs it whenever `l_dirty`. A crash between the JSONL append (`:7586`) and the ledger replace (`:7636`) makes `l_dirty=True` on the next run, replacing the shard entry and losing `verified_jsonl_sha256`/`had_lean_records`. `:5415-5419` then degrades `_verified_output_intact` to a presence-only check, so a corrupt-but-non-empty canonical file would be treated as intact. Not reachable for a *fully* verified shard (no pending rows can crash), so impact today is limited to partial shards; still a latent integrity weakening. Fix: always pass `prev_vs` (only the counts/status need the dirty branch).

P2-3 — Canary slices do not participate in cross-shard dedup. `:7882-7895` seeds from `verified_outputs/*` siblings only; `_load_existing_verified_dedup_state` (`:5468-5473`) never reads `results_chat/*_canary_*_verified.jsonl`, and the canary branch never publishes `_extract_accepted_dedup_sets` into `in_run_*` (contrast `:8046-8048`). Trigger: `--max-rows N` with more than one shard in scope where two shards yield duplicate content → both canaries verify. Impact: duplicate rows are paid for and only rejected on the subsequent full run. Fix: after a successful canary write, union its accepted sets into a run-scoped canary map consulted with the same `other != sname` rule.

P2-4 — Merged status view is last-writer-wins. `:7754-7756` overlays `chat.shards` on `batches`, and that merged view is the status filter in `_load_existing_verified_dedup_state` (`:5477-5482`). If the same key is `verified` in `state.batches` but `partial_canary` in `state.chat.shards`, the canonical file is skipped for sibling dedup. Unreachable while batch is 404; fix by treating "verified in any section" as sufficient rather than by precedence.

P2-5 — Exhausted 5xx releases the reserve with no tombstone. `:1638-1657`, `:1716-1729` raise `ERR_CHAT_RETRY_EXHAUSTED`, handled as a plain `Wave2Error` at `:7512-7530` (reserve released, row not tombstoned), so a 5xx the server actually processed would be re-POSTed on resume. Bounded to one worst-case row cost per occurrence; this is the explicitly deferred R4/R5 item (429 correctly excluded — 429 is not billable). Fix if tightening: map exhausted 5xx (not 429) to `ChatAmbiguousBillingError`.

P2-6 — Dual write failure still swallows the tombstone. `:7671-7688`: if the JSONL append fails and the fallback `_record_ambiguous_tombstone_locked` also fails (e.g. ENOSPC), the inner `except Exception: pass` (`:7683`) leaves a billed row with no durable marker and the run aborts. Pre-existing R5 P2-5; only reachable on filesystem exhaustion. Fix: pre-POST inflight marker, or persist a marker outside the failing directory.

P2-7 — Deep-body handling is fail-closed but coarse. `parse_json_strict_text` (`:350-363`) converts only `ValueError/TypeError`, so a `json.loads` `RecursionError` escapes; `canonical_json_bytes` (`:366-376`) is itself recursive. A 200 body deeper than the C encoder limit therefore lands in the post-200 guard and becomes a worst-case-charged, unpersisted tombstone rather than a stored result, and on the GET/`_request_json` path would surface as `ERR_UNEXPECTED`. No double-spend and no secret leak; the depth-1500 live assertion at `test:5236-5303` is the empirical bound on this host.

Verified sound (re-checked, unchanged): non-blocking exclusive `flock` + `O_NOFOLLOW`/`O_EXCL`/fsync writes; strict JSON (dup keys, NaN/Inf, CR rejection); tombstone union is single-counted across `state.chat.ambiguous_rows` ∪ selected ledgers ∪ sibling ledgers (`:6224-6347`) and never double-counted with `completed_rows`; `--retry-ambiguous` replaces (not adds) the prior worst-case reserve (`:7375-7381`, `:7599-7611`); exact `Fraction` reserve/reconcile against global + per-track caps including cross-mode `state.batches` and sibling chat shards (`:7252-7316`); 0-retry `4xx`, bounded `429/5xx` with `Retry-After` clamped to 60 s (`:1034-1056`, `:1581-1594`); proxy-free, zero-redirect, host/port/path-pinned URLs with the loopback allowance unreachable from the CLI (`:968-1031`, `:1158-1178`, `:8384-8388`); dual-gate `--live --confirm-live-spend` and `--max-rows`/`--retry-ambiguous` chat-only enforcement (`:8446-8511`).

Residual operational risk (not a code defect): genuine semantic duplicates produced across two shards are detected only after the rows are paid for (t26-D demonstrates the intended `ERR_DUPLICATE_RECORD_ID` + `verification_failed` behavior), so the $28.00 ceiling is a worst-case cost bound, not a guarantee that every paid row lands in `verified_outputs/`. The planned canary (`--only-shard track_b_ember_stem_p1 --max-rows 5`, 450-row spec, `$0.005571`) will terminate as `partial_canary` with `overall_pass=*** `verified_all=false`, `RC=0`, writing only `results_chat/track_b_ember_stem_p1_canary_5_verified.jsonl` and leaving `verified_outputs/` untouched — which is the intended R5 P1-2 semantics.

session_id: local-67fd53a187aa0062cfecddf62299a316a8eb4aba004474754848009acd8f3975
````

---

## 2. Panel B (`vibe` — `mistral-large-4-0`, `133.8s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --prompt .../PROMPT_BLIND.md --log .../vibe.log --cwd .../snap --timeout 360`
- **Routing / H4 Gate:** `route=PASS h4=PASS` (`--enabled-tools read_file`, `--thinking low`, `7` assistant turns, `17` RO `file_system.read_file` effects, `0` write/shell calls)
- **Log SHA-256:** `6ee01b56ca6c8c78200ca2f37ca47b8fbfe0d8a7f93388b618743d2ac5cabe21` (`428,310 B` JSON log; extracted text `7712edef`, `18` lines)
- **Raw Verdict:** `CLEAR_FOR_LIVE_SPEND` (`P0: 0 | P1: 0 | P2: 0`)

````markdown
All slices read. I have full coverage of the R5 closure claims and the regression-hunt areas. Here is the verdict.

VERDICT: CLEAR_FOR_LIVE_SPEND
COUNTS: P0=0 | P1=0 | P2=0

**R5 Closure Verification Table**

| Finding | Status | Evidence |
| :--- | :--- | :--- |
| `P0-1` | CLOSED | `run_meta_wave2.py:5810-5848` (batch) and `:7870-7893` (chat) build fresh `per_shard_hashes`/`per_shard_rids` = copy of disk-sibling sets ∪ other shards' in-run sets (`other != sname`); shared accumulators only receive the shard's own `_extract_accepted_dedup_sets` after canonical write (`:5866-5868`, `:8067-8069`) and are popped on failure. `t26` (`test_meta_wave2.py:4779-5337`) is a genuine loopback E2E: 2-shard chat resume + forced re-verify, chat & batch Lean upgrades, plus a genuine cross-shard duplicate still rejected `ERR_DUPLICATE_RECORD_ID`. |
| `P1-1` | CLOSED | `_redact_json_values` (`run_meta_wave2.py:735-776`) is fully iterative with an explicit stack — no recursion at any depth; post-200 region wrapped in `try/except Exception` → `ERR_CHAT_PERSIST_AMBIGUOUS` tombstone with reserve release (`:7549-7580`), disk-IO path tombstones when reserve not yet released (`:7630-7645`). `t27` (`test_meta_wave2.py:5070-5412`) exercises depth=2000 direct, depth=1500 live HTTP 200, injected post-200 `RuntimeError` with redacted tombstone + 0-resend resume. |
| `P1-2` | CLOSED | `already_verified_on_disk = full_shard_complete ∧ prev_status ∈ VERIFIED_SHARD_STATUSES ∧ _verified_output_intact(...)` (`:7790-7796`); partial branch preserves `prev_status`/`verification_summary` and never touches canonical file when `already_verified_on_disk` (`:7937-7960`); `_remove_stale_canary_files` (`:5439-5456`). `t28` (`test_meta_wave2.py:5415-5650`) verifies Track A + Track B Lean preservation, byte-exact canonical file, 4/4 and 2/2 dedup sets, stale canary cleanup. |
| `P1-3` | CLOSED | `_status_meets_or_exceeds_target` (`:5365-5400`) with total order over `_VERIFIED_LEAN_RANK` and `had_lean_records` handling; `_verified_output_intact` SHA-parity check (`:5402-5420`); chat guard at `:7831-7848` requires intact file and refuses downgrade; batch guard at `:5833-5848`. `t29` (`test_meta_wave2.py:5653-5900`) proves non-Lean re-run (standalone and mixed with Track A shard) preserves `verified_lean_axioms_only` + `victory_audit` byte-exact, while static→lean upgrade still works. |
| `P2-2` | CLOSED | Multi-shard same-track resume/upgrade coverage added as `t26`–`t29`, all genuine `execute_live_chat`/`execute_live_batches` loopback E2E runs (no tautological mocks — real `_LocalMockChatServer` sockets, real state.json/ledger round-trips). |
| `P2-3` | CLOSED | `pool.submit` exception releases reserve + sets halt (`:7700-7712`); `main()` top-level `except Exception` emits redacted `ERR_UNEXPECTED` JSON with RC=1 (`:8629-8638`); verified by `t27` `T27_MAIN_UNEXPECTED_JSON`. |
| `P2-4` | CLOSED | `_remove_stale_canary_files` (`:5439-5456`) invoked on new canary size (`keep_name=canary_ver_path.name`, `:7927`) and on canonical full verification (`keep_name=None`, `:8065`); verified by `t28` `T28_C2_CLEAN_STALE` / `T28_FULL_VER`. |

**Regression hunt (concurrency, locks, budget, redaction, state consistency):** no confirmed defects. `ledger_lock` is strictly nested inside the outer `flock` (`acquire_output_dir_lock`) with no inverse ordering anywhere; `--retry-ambiguous` reserve delta arithmetic (`wc - tomb_wc`, tombstone replaced by actual on completion, `:7395-7412`, `:7607-7620`) nets to a single charge; post-reconciliation cap halt and pre-flight cap checks are exact `Fraction`; redaction is applied to every error path, ledger, state.json, and stdout envelope. Two non-blocking observations, not counted as findings: (1) `execute_live_batches`' `already_at_target` does not call `_verified_output_intact`, so a manually deleted `_verified.jsonl` with a persisted `verified*` status would be skipped on a batch re-run (0 HTTP, no spend risk; chat path does check intactness) — optional hardening; (2) `_redact_json_values` collapses two distinct keys that both redact to `[REDACTED_SECRET]` (last-wins value) — redaction-only data loss, no leak.
````
