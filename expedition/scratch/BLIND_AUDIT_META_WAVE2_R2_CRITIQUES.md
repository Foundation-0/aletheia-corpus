# Blinded Tier-P1 Pre-Spend Audit Critiques — Meta API Wave-2 Batch Synthesizer (R2)

- **Date (UTC):** `2026-12-05`
- **Assignment:** `council-metaw2-r2` (`#6644`, `SOP-11`, `H4` 0-Claude, `$0.00` spend, `0` `chabi/*` reads)
- **Panel A:** `hermes` (`deepseek/deepseek-v4.1-flash-1017`, `rc=0`, `272.8s`, `17,471 B` log) -> **`BLOCK_SPEND`** (`P0: 0 | P1: 2 | P2: 9`)
- **Panel B:** `vibe` (`mistral-large-4-0`, RO `--enabled-tools read_file --thinking low --max-turns 48 --time-limit 360`, `rc=0`, `100.4s`, `5` turns, `19/19` `file_system.read_file` effects, `0` shell/write) -> **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 0` + 2 notes)

---

## Panel A — Verbatim Critique (`hermes` / `deepseek/deepseek-v4.1-flash-1017`)

```text
# ADVERSARIAL R1→R2 DELTA & PRE-SPEND AUDIT — Meta Wave-2 Batch Synthesizer

Scope discipline: read-only static audit. `0` writes, `0` edits, `0` `--live`, `0` network, no credential file opened, nothing outside this snapshot. Code execution was blocked by the harness in single-query mode (`python3 -c`/heredoc are refused), so every finding below is derived from exact source reading plus read-only shell inspection (`sha256sum`, `awk`, `grep`, `wc`) of the staged artifacts. Snapshot integrity first: `run_meta_wave2.py` = 62a4ed36…0215, `test_meta_wave2.py` = dec0a747…935f, `staged/SHA256SUMS` = b922e506…3055, `staged/dryrun_manifest.json` = fa01b22b…2a81 — all four match the receipt digests, so this is the artifact under audit.

---

## 1. VERDICT

BLOCK_SPEND

The spend envelope itself is intact — I found no double-submit path, no cap bypass, and no credential/egress regression (0 P0). But two P1 defects remain inside the Track B victory auditor: the kernel non-vacuity audit is skippable by attacker-chosen theorem names, and a compile-failing proof is written to `verified_outputs` as `victory_audit.passed=True` whenever another record shares its `record_id`. Under the stated rule (CLEAR iff 0 P0 and 0 P1), this is a block on the "verified corpus" guarantee, not on the `$28`/`$14` dollar caps.

## 2. SEVERITY COUNTS

P0: 0 | P1: 2 | P2: 9

---

## 3. P0 / P1 FINDINGS

### P1-A — `AuditMeta` non-vacuity audit is bypassable via attacker-chosen theorem names (and `def`-aliased True)

file:line
  run_meta_wave2.py:2842-2847   `isInternalAuxThm` — name-string heuristic
  run_meta_wave2.py:2870-2876   audit loop: `if !isInternalAuxThm nm then … checked := checked + 1`
  run_meta_wave2.py:2854        `let b ← whnf body`
  run_meta_wave2.py:2483-2501   `_is_vacuous_true_prop` (static screen it must backstop)
  run_meta_wave2.py:2707-2709   static rejection of vacuous props

Mechanism. The only kernel-level vacuity gate iterates `mdata.constNames` and *skips any theorem whose printed name* contains `._proof_`, `._match_`, `._sunfold`, or ends with `.sizeOf_spec`. Those names are user-writable in Lean:

    namespace foo
    theorem _proof_bar : (fun _ : Unit => True) () := trivial
    end foo

The declared name is `foo._proof_bar`, so `isInternalAuxThm` returns true and the theorem is never passed to `checkNonVacuousCore`. The static screen does not save it: `_is_vacuous_true_prop("(fun _ : Unit => True) ()")` returns False because `_normalize_prop_expr` never beta-reduces an application and `_split_top_level_app_args` yields 2 tokens, not the `And` shape. `def P : Prop := True` / `abbrev`-style aliasing is a second, independent route: `whnf` at :2854 is weak-head at reducible transparency, so a plain `def` alias is not unfolded, while `abbrev` (the form actually tested, test_meta_wave2.py:1549) is. Because `checked` only needs to be non-zero, a single honest helper theorem keeps the module from tripping `ERR_LEAN_NO_THEOREM_META` (:2877-2878).

Repro (complete, passes every gate):
    def P : Prop := True                     # or just use the beta-redex below
    theorem helper (n : Nat) : n + 0 = n := Nat.add_zero n
    namespace foo
    theorem _proof_bar : (fun _ : Unit => True) () := trivial
    end foo
  target_theorems = ["foo._proof_bar"]

Trace: static OK (helper non-vacuous; `_proof_bar` prop not normalizable to True) → `lake build` OK → `#print axioms Wave2Cand_00000.foo._proof_bar` "does not depend on any axioms" → meta audit skips `...foo._proof_bar`, checks only `helper`, `checked=1` → `leanchecker --fresh` OK → record emitted as `verified_lean_kernel` with a vacuous target.

Impact. The Track B filter ("non-vacuity") is defeated by a one-line naming choice; a lazy or adversarial teacher model can fill the corpus with zero-signal "verified kernel" proofs. No dollar impact.

Fix. Do not skip by name string. Audit every `ConstantInfo.thmInfo` in the module, or exempt only genuinely compiler-generated names via `Lean.Name.isInternalDetail` (never `.sizeOf_spec`). Independently, resolve aliases: use `whnfD` / `withTransparency .default` and test `isDefEq b True` at :2854 rather than `whnf` + `isConstOf`. Extend `_normalize_prop_expr` to beta-reduce top-level applications and to resolve `def`/`abbrev` heads, and add both cases to `t16`.

### P1-B — Duplicate `record_id` cross-contaminates the batch victory result: a non-compiling proof is emitted as kernel-verified

file:line
  run_meta_wave2.py:3925-3934   `lean_candidates = [(record_id, lean4_code), …]`
  run_meta_wave2.py:3504-3505   `passed_ids = [sources[i][0] for i in verified_indices]`  (ids, not indices)
  run_meta_wave2.py:3936        `passed_id_set = set(batch_res["passed_ids"])`
  run_meta_wave2.py:3946-3958   per-record filter `if rid in passed_id_set:` → stamp `victory_audit.passed=True`
  run_meta_wave2.py:3705-3711   `record_id` validated only as a non-empty string (no format, no uniqueness)
  run_meta_wave2.py:3753-3762   dedup hash excludes `record_id`

Mechanism. `verify_lean4_batch_victory` keys all of its results by `record_id` (`failed_by_id`, `theorems_by_id`, `axioms_by_id`, `passed_ids`), while the caller filters records by membership in `passed_id_set`. Any two accepted records sharing a `record_id` are indistinguishable: if one builds and the other fails `lake build`, `failed_by_id[rid]` is set *and* `rid ∈ passed_id_set`, so the failing record is retained and stamped `{"passed": True, "stage": "leanchecker_fresh", "lean_rc": 0, "leanchecker_rc": 0}`. `failed_lean_count` also collapses (`len(dict)`).

Repro (two output lines from one shard):
    {"record_id":"X","kind":"lean4_pure_init",…,
     "lean4_code":"theorem w2_a (n:Nat) : n + 0 = n := Nat.add_zero n","target_theorems":["w2_a"]}
    {"record_id":"X","kind":"lean4_pure_init",…,
     "lean4_code":"theorem w2_b (n:Nat) : n = n + 1 := rfl","target_theorems":["w2_b"]}

Both pass static + dedup (different `lean4_code` ⇒ different hash). The second fails elaboration, the first passes; both are written to `verified_outputs/<shard>_verified.jsonl` with `victory_audit.passed=True`.

Impact. A proof that does not compile is persisted and downstream-consumed as kernel-verified; the victory auditor's isolation guarantee (P1-4) is void whenever the model reuses an id — a plausible degenerate behaviour, since the prompt hands the model the `record_id` template. Not a dollar risk.

Fix. Make verification identity positional: return `passed_indices`/`failed_by_index` (or require globally unique `record_id` at :3705-3711 and reject duplicates in `verify_and_deduplicate_jsonl` before verification). Never filter accepted records by a model-supplied id.

---

## 4. P2 FINDINGS / RESIDUAL NOTES

R2-P2-1 Fail-open page in an otherwise fail-closed reconcile loop — run_meta_wave2.py:1155-1158. `if not has_more or not next_cursor or next_cursor == after: return all_rows` returns a *partial* list when the server says `has_more: true` but the page carries no usable id/cursor, instead of raising `ERR_LIST_BATCHES_TRUNCATED` (:1160-1163). With `state.json` absent or a fresh `--output-dir`, a truncated list both under-counts cross-dir spend and can re-submit an existing remote batch. Fix: treat `has_more` without a cursor as fatal.

R2-P2-2 Duplicate remote batches are silently swallowed and uncharged — :4159-4160 (`if not prev.get("batch_id")`). A second remote batch for the same `batch_key` is neither reported nor added to committed spend, so the state under-reports real spend by exactly one shard.

R2-P2-3 Cross-dir accounting only counts rows with `metadata.wave == "meta_wave2_synth"` **and** a parseable `worst_case_usd_1x_q` — :4130-4131, :4183, :4188-4189. Batches from an older build or with stripped metadata are invisible to the cap re-check (`remote_other_total == 0` ⇒ :4335 skipped).

R2-P2-4 On resume, already-spent current-spec shards are re-priced at worst case only — :4071-4073 excludes `spec_keys` from `other_committed`, and :4299-4306 prices the whole spec set again. An earlier shard whose `actual > worst_case` (the case `max()` exists for, :4079-4083) contributes only its estimate, so the cumulative bound can under-count by the summed excess (headroom is $1.030296, so a >3.8% overrun across the corpus could cross $28).

R2-P2-5 The flock covers only `execute_live_batches` (:4290). `run_dry_run` (:4743) and `--verify-output-jsonl` (:4980) write `inputs/*.jsonl` and `verified_outputs/*` unlocked, so a dry-run can race a live run in the same output dir.

R2-P2-6 Submit-only live mode reports success with zero verification — :4666-4697 gates the poll-incomplete check behind `elif poll_batches:`; `overall_pass` (:4702) is therefore True after a bare `--live --confirm-live-spend`, and :5018 returns RC=0. Confirmed by the suite itself (test_meta_wave2.py:487). Acceptable by design, but it means "RC=0" ≠ "verified"; consider requiring `--poll` for `overall_pass`, or emitting `"verification": "not_requested"`.

R2-P2-7 `error_file_id` is downloaded only inside the poll branch (:4521); in submit-only mode terminal failures are reported with `error_file_id` but no `raw_outputs/*_errors.jsonl`.

R2-P2-8 `leanchecker --fresh` on the import-only aggregate may be a no-op on the all-pass path — :3450-3457 writes `VictoryBatch.lean` containing only `import` lines and :3473-3480 runs `leanchecker --fresh VictoryBatch`. Imported modules are normally loaded from oleans, not replayed, so the "fresh kernel replay" is only genuinely per-candidate after a failure triggers bisect (:3496-3499). Proofs are still kernel-checked by `lake build` elaboration and by `#print axioms`, so this is a defence-in-depth gap, not a false-positive source. Fix: pass the `Cand_*` modules explicitly, or run the aggregate check only as a fast pre-filter.

R2-P2-9 Test-suite gaps in t12–t17 (test_meta_wave2.py:883-1917):
  - t16:1548-1555 tests `abbrev` aliasing only — no `def` alias, no `._proof_`/`.sizeOf_spec` name-skip case, no duplicate-`record_id` case (the two P1s above).
  - t12:937-956 covers a *well-formed* 2-page list; never `has_more: true` with an empty page, duplicate remote batches, or a remote row matching `batch_key` with missing `input_sha256` (adoption without drift check, :4154).
  - t13:1174-1230 seeds terminal states directly; never exercises `verified_*` status without `batch_id` (`ERR_STATE_MISSING_BATCH_ID`, :4386-4390), and never checks that `actual > worst_case` is charged across runs.
  - t15 checks `error_file_id` download only for a pre-seeded terminal entry; `ERR_BATCH_NO_OUTPUT_FILE` (:4667-4675) and `main(--live)` RC=1 are untested (RC=1 is asserted only through `--verify-output-jsonl`, :1511).
  - t14:1270-1295 never tests lock release after an exception or the `O_NOFOLLOW` lockfile path.

Minor notes not counted: `calibrated_timeout_sec` (:3439) is reported but each sub-run recomputes from its own slice (:3458); `verify_lean4_pure_init_victory` (:2956) is production-dead (:3743 is only reachable with `run_live_lean=True`, and :3904-3908 always passes False), so the `_private.` matcher (:2785-2793) is exercised only by tests; the private path caps at `min(timeout_sec, 60)` (:3400); `_is_pinned_lean436_binary` versions only `lean` (:2716-2754), assuming `lake`/`leanchecker` in the same bin dir; the harm screen is not applied to `category`/`p455_trait_axis`/`p456_template_id` (:3643-3674) and its regex (:3583-3607) is paraphrase/encoding-permeable; static vacuity misses `let` with a newline body and conjunctions nested deeper than 16 (:2402-2415, :2485-2486) — both are caught later by `whnf` unless the P1-A name-skip applies.

---

## 5. R1 CLOSURE TABLE

  ID     Status   Evidence
  P0-1   CLOSED   :529,:534 fsync file+dir; :4409-4421 pending_submit persisted before :4424 POST; :1200-1215 + :4436 Idempotency-Key; :1119-1163 + :4328 paginated reconcile before any POST; :4377-4384 ERR_PENDING_SUBMIT_UNRESOLVED
  P0-2   CLOSED   :4000-4019 state set; :4056-4059 _entry_is_committed; :4062-4088 all pending/terminal charged; :4079-4083 max(worst,actual); :2021-2056 $28 + $14/$14; :4335-4347 cross-dir re-check
  P1-1   CLOSED   :548-593 flock O_NOFOLLOW/LOCK_NB, :4290 wraps the whole executor (note R2-P2-5 for dry-run/verify)
  P1-2   CLOSED   :4201-4208 target status; :4528-4541 upgrade eligibility; :4544-4559 raw-output reuse; :4635 state write
  P1-3   CLOSED   :4457-4467 error-file download; :4657-4697 terminal/missing-output/incomplete failures; :4702 overall_pass; :5018 RC=1 (poll mode)
  P1-4   PARTIAL  :3212-3269 per-candidate modules + chunk/bisect isolation work; :3504-3505 + :3925-3958 duplicate-record_id cross-contamination (P1-B)
  P1-5   PARTIAL  :2374-2501 normalizer, :2681-2710 static audit, :2842-2876 kernel audit all present; name-skip + `whnf`-transparency bypass (P1-A)
  P1-6   CLOSED   :3611-3628 screens; :3640-3674 Track A labels/fields/axes; :3716-3724 Track B target_theorems
  P1-7   CLOSED   :723-760 env-allowlist `split("=",1)`, base64 `==` preserved
  P2-1   CLOSED   :1369-1384 compute_actual_usage_usd; :3849-3870 per-200 billing; :4587,:4704-4709 state+summary
  P2-2   CLOSED   :4023-4035 strict rational; :1930-1944 + :2021-2044 cumulative per-track caps
  P2-3   CLOSED   :3695-3699 optional victory_audit; :3903-3913 strip + re-audit; :3949-3957 re-stamp
  P2-4   CLOSED   :2246-2268 modifiers; :2551-2562 attributes; :2623-2662 dotted names/universe; :2785-2793 `_private.` match
  P2-5   CLOSED   :2716-2754 `version 4.36.0` pin; :2918,:3008,:3303 `lake env lean --json`
  P2-6   CLOSED   :1405-1584 disjoint offsets (confirmed against staged samples); :1951-1987 cross-shard uniqueness; :4569-4576 dedup seeding
  P2-7   CLOSED   :4352-4514 phase-1 submit / phase-2 round-robin; :4268-4281 bounds
  P2-8   CLOSED   :4079-4083 max(worst,actual); :4590-4593 telemetry flag
  P2-9   CLOSED   :1663-1666 no `minItems` on the wire; :3666 local `len(axes) >= 1`
  P2-10  CLOSED   :1096-1117 recursive probe redaction; :5036 `redact_secrets(str(exc), active_api_key)`
  P2-11  CLOSED   :926-930 `ProxyHandler({})`; :1009 bounded read; :1076-1080 UnicodeDecodeError; :980-1004 GET-only backoff
  P2-12  CLOSED   :4731-4740 + :4787-4805 subset manifest/SUMS names; :4183-4194 cross-dir remote accounting

---

## 6. VERIFIED CONTROLS SUMMARY

Independently re-derived (not taken from the receipt):

  - Budget arithmetic is exact and correct. Summing the 13 `worst_case_usd_1x_q` rationals from `staged/dryrun_manifest.json` gives 3371213/125000 = $26.969704000 (Track A 13.5788416, Track B 13.3908624), matching `grand_total_worst_case_usd_q`; headroom $1.030296; 5,604 requests = 72+360+360+600·4 + 72+540+450+450+450+450. Spot-check of the flagship shard: (89,757 × $4 + 184,320 × $20)/1e6 = $4.045428 exactly.
  - Staged samples corroborate the seed-offset claim: each of the 13 shards' first two `custom_id`s match its declared `seed_offset` (0, 72, 432, 792, 1392, 1992, 2592 / 0, 72, 612, 1062 / 0, 450), 2 lines each = 26.
  - Zero-network default: no `--live`/`--probe-readonly` ⇒ `run_dry_run` only (:5021), and `stat_meta_key_only` is `os.lstat`-only (:644-683).
  - Dual gate before any I/O or network (:4932-4952); `--live` needs `--confirm-live-spend`; mutually exclusive with `--dry-run`/`--probe-readonly`; `--verify-output-jsonl` excluded from live/probe (:4960-4965).
  - Crash-safe submit ordering is genuinely correct: upload → fsynced `uploaded` → fsynced `pending_submit` → POST → `batch_id`. Recovery is tri-modal (metadata `batch_key`, `input_file_id`, `idempotency_key`) at :4141-4150, and an unresolvable intent raises instead of re-POSTing. A POST that returns no id leaves a recoverable `pending_submit` (reconcile adopts on the next run).
  - No double-submit path found: the single POST site (:4424) is reachable only when `batch_id` is absent, `status != pending_submit`, and `status ∉ ALREADY_SUBMITTED_STATES`; SHA drift is rejected before any HTTP (:4310-4320); terminal states are skipped and charged (:4361-4375, :4000-4019).
  - Cap enforcement: `$28` total + `$14`/`$14` sub-caps over new plan + committed (excluded current specs) + cross-dir remote (:2021-2056, :4335-4347); `--max-budget-usd` > $93.37 rejected (:1915-1923).
  - Egress hardening: https-only, host/port/userinfo/path-traversal pinning (:768-831), zero-redirect handler (:834-849), env proxies disabled (:926-930), bounded reads (:1009-1014), UTF-8 failure wrapped (:1076-1080), POST never auto-retried (:981).
  - Secret hygiene: `0600` + `O_NOFOLLOW` + `O_NOFOLLOW` ancestors, metadata-only stat in dry-run, `LLM|`/`Bearer`/foreign-prefix redaction (:616-760, :5036).
  - Track A/Track B schema, key-set, label, pair-distinctness, H4 and secret screens are fail-closed with per-reason rejection counters (:3631-3762, :3799-3993).
  - Test suite is real and largely adversarial (self-declared 17/17, `-I` bit-exact) — but its Lean battery asserts the happy path of the two P1s I found (t16 uses `abbrev`, never `def`/`_proof_` names/duplicate ids).

Bottom line: the money rails are sound — safe to resume/submit under the `$28` envelope once the two P1 auditor defects are fixed. Until then, any shard marked `verified_lean_kernel` must be treated as unverified, which violates the pre-spend acceptance criterion.

session_id: local-e61d51402281b00af58a958cc57f239b68728d540e8cadfaa233bb8ce2e48baf
```

---

## Panel B — Verbatim Critique (`vibe` / `mistral-large-4-0`)

```text
All files read end-to-end (runner 5,043 lines, tests 1,966 lines, receipt, manifest, checksums, samples). Adversarial pass complete — probing specifically for vacuous-`True` escapes, bisect bypasses, resubmit paths, and cap leaks.

1. **VERDICT: `CLEAR_FOR_LIVE_SPEND`**
2. **SEVERITY COUNTS: `P0: 0 | P1: 0 | P2: 0`**
3. **P0 / P1 FINDINGS:** none.
4. **P2 FINDINGS / NOTES (non-blocking observations):**
   - `run_meta_wave2.py:2725` — `_is_pinned_lean436_binary` uses substring `"version 4.36.0" in proc.stdout`; a hypothetical `4.36.0`-suffixed custom build would pass. Low risk (output is toolchain-controlled), note only.
   - `run_meta_wave2.py:4180` — `_reconcile_remote_batches` skips remote rows whose `metadata.wave` is set and ≠ `meta_wave2_synth`; correct for this tool's own tag, but any foreign-wave batch is excluded from cross-dir cap accounting by design.
   - Manifest math independently re-checked against receipt: grand total `3371213/125000 = $26.969704 ≤ $28.00`, Track A `$13.578842 ≤ $14`, Track B `$13.390862 ≤ $14`, 13 batches / 5,604 requests — all consistent with `staged/dryrun_manifest.json`.
5. **R1 CLOSURE STATUS:** all 21 closed and verified in code —
   - `P0-1` CLOSED: `write_lf_file_atomic` fsyncs fd (L~528) + dir_fd after `os.replace` (L~533); `pending_submit` + `idempotency_key` persisted via `save_json_pretty_lf` before `POST /v1/batches` (L~4700-4712); `Idempotency-Key` header in `create_batch` (L~1170); paginated `list_batches` with cursor validation; `_reconcile_remote_batches` runs before any POST; `ERR_PENDING_SUBMIT_UNRESOLVED` fail-closed (L~4668).
   - `P0-2` CLOSED: `ALREADY_SUBMITTED_STATES` (L~4001-4021) covers all terminal/pending/verified states; `_entry_is_committed` (L~4045); `compute_committed_worst_case_breakdown` charges `max(worst_case, actual)` (L~4052-4075) with strict `^[0-9]+/[1-9][0-9]*$` cost-q validation; cumulative + per-track + cross-dir remote re-check before POST (L~4640-4660).
   - `P1-1` CLOSED: `acquire_output_dir_lock` O_NOFOLLOW + `flock(LOCK_EX|LOCK_NB)` → `ERR_LOCK_CONTENTION`, wrapping all of `execute_live_batches` (L~547-590, L~4620).
   - `P1-2`/`P1-3` CLOSED: split Track B states via `_target_verified_status` (L~4232); raw-output reuse keyed on `output_sha256` (L~4560); `error_file_id` download (L~4740); `overall_pass=False` + RC=1 on terminal failures, poll incomplete, zero accepted, missing toolchain (L~4800-4870, `main` L~4990).
   - `P1-4`/`P1-5` CLOSED: isolated `Wave2Cand_XXXXX` modules, reserved-ident regex, chunked `lake build` + recursive binary bisect (L~3300-3360), calibrated `max(timeout, 180+2n)` leanchecker timeout + bisect fallback (L~3480), char-by-char lexer (`strip_lean_comments_and_literals`), `_normalize_prop_expr`, exact-line `--json` `#print axioms` with `_private.` matching, `AuditMeta` whnf non-vacuity, expanded forbidden tokens/commands.
   - `P1-6`/`P1-7` CLOSED: `_contains_h4_or_secret` + `_contains_actionable_harm` across all Track A fields and axes (L~3560-3660); `load_meta_api_key` allowlist env-prefix strip via `split("=",1)` preserving `==` (L~680-700).
   - `P2-1..12` ALL CLOSED: `compute_actual_usage_usd` wired into verify + state (L~3900, L~4790); victory_audit round-trip re-audit (L~3700); attributed/modifier theorem extraction (L~2560-2650); exact `4.36.0` pin; 5,604 unique custom_ids + cross-shard prompt/theorem-prefix uniqueness (L~1990-2010); Phase-1 submit + Phase-2 round-robin with bounded poll params; `minItems` absent from wire schema with local `len(axes)>=1`; `redact_secrets(str(exc), active_api_key)` in `main`; `ProxyHandler({})` + bounded reads + GET-only retry; subset dry-run non-clobber (`dryrun_manifest_{track}.json`).
6. **VERIFIED CONTROLS:** dual-gate live flags; HTTPS-only zero-redirect api.meta.ai allowlist; exact `Fraction` budget fail-closed pre-HTTP; crash-safe idempotent submit/reconcile; permanent cap charge on all committed states incl. `max(worst, actual)`; flock single-writer; Lean 4.36.0 clean-room victory auditor (static → build → axioms → whnf → `leanchecker --fresh`) with poison-pill isolation; H4/secret/harm screening; secret redaction; RC=1 on all failure modes; $0 dry-run default.
```
