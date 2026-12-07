# Blinded 2-Arch H4 External Critiques Archive (R5): Meta Wave-2 Phase-2b Pre-Spend Final Audit

- **Date (UTC):** `2026-12-06T13:22Z`
- **Audit Worker / Directive:** `council-meta-p2b-r5` (`#7152`, `$HOME/Projects/expedition/scratch/BRIEF_COUNCIL_META_P2B_R5.md`)
- **Snapshot Scope:** `$HOME/.cache/aletheia-snaps/meta_p2b_r5_audit/r5/` (`chmod 0500`/`0400`, `PYTHONDONTWRITEBYTECODE=1`, `8` files: `MANIFEST_INDEX.md`, `run_meta_wave2_p2b.py`, `test_meta_wave2_p2b.py`, `run_meta_wave2_slices.py` [`4,979` L targeted base-runner excerpts incl. constants/exceptions, IO/locks/redaction, `MetaBatchHTTPClient`, estimators, `BatchSpec`, `verify_and_deduplicate_jsonl`, canary/floor gates, dedup loaders, chat ledger reconcile, `execute_live_chat`], `phase2b_manifest.json`, `chat_dryrun_manifest.json`, `SHA256SUMS`, `sample_24_prompt_rows.jsonl`; `0` credentials, `0` raw API outputs, `0` host home-path leaks).
- **Clean-Prompt Compliance:** Zero reviewer model, vendor, tier, or CLI harness names inside shared prompt (`PROMPT_PANEL.md` `50` L, `6,936` B, `sha256:48c6a5b49d742eaad0028550989313904714974bc4fb3879b133ad7158d32adb`, `FORBIDDEN_HITS=[]`). **`H4` Zero-Claude enforced (`rc=0`, `route=PASS h4=PASS`).**

---

## Panel A — `vibe` (`mistral-large-4-0`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --scope pure-lean --timeout 360`
- **Telemetry:** `rc=0`, `99.2s`, `20` read-only `file_system.read_file` effects (`0` bash/write calls), `613,072` B raw JSON log / `5,315` B extracted (`30` L, `sha256:ce064860c92e16da32b11fd29adb520d72cc39cc2f7a95d4883041361c2b8a19`).

~~~text
All cross-checks are complete. Compiling the audit.

VERDICT: CLEAR_FOR_LIVE_SPEND

## Delta & State-Machine Audit

- **Full-shard lock is unconditional.** `_classify_verification_failed_shards` (`run_meta_wave2_p2b.py:1085-1144`) classifies a shard as partial only when `0 < comp < tot` AND the on-disk ledger exists and is valid AND `sname in PHASE2B_SHARD_KEY_SET`, using `eff_comp = max(state_comp, disk_comp)` (L1128-1131). Missing/corrupt ledger, unknown shard key, malformed counts, or `comp >= tot` all fall through to `full_failed`. Lowering `state.json` `completed_count` cannot downgrade a full failure because `disk_comp` is the max. Every gating call site (`_require_no_verification_failed_shards` at L1185-1242, live/offline branches at L2800-2845, `main()` pre-key-read at L3560-3585) passes `output_dir`; the only call without it (`run_phase2b_dry_run` L~2480) is report-only inside the dry-run manifest, not a gate.
- **Partial failure semantics match spec.** Failed canary / post-canary `--max-rows < 720` flips in-scope `verification_failed` partial shards to `partial_verification_failed` and immediately pops `canary_passed_models[model]`, `phase2b_canary_gate`, and deletes `*_canary_receipt.jsonl` for all affected shards (L3255-3300). Since `main()` live non-canary pre-key-read calls `validate_phase2b_canary_receipt` first (L3565-3573), live `--wave-mode auto` is blocked until a fresh canary repopulates the gate. Anti-shrink (`40->5`, `5->2`) is blocked live & offline, pre-key & post-load via `shard_slice_limits[sname] < eff_comp` (L1218-1242); offline re-verify `--only-shard <s0> --max-rows <completed>` passes because slice >= completed; fresh canary on another shard passes because the failed shard isn't in the canary slice map.
- **W2 interaction edges traced** (`run_meta_wave2_slices.py`): a `partial_verification_failed` shard resumed to 720 in `--wave-mode auto` re-enters `W2.execute_live_chat` (L9010+) which only skips completed/tombstoned rows (L9299-9332); if it fails at 720, `completed_count == total` makes it full-fail-closed on the next run. `halted_*` statuses are in `PHASE2B_POST_CANARY_RESUMABLE_STATUSES` (L97-99) and accepted by the receipt gate. `_remove_stale_canary_files` (L7131-7147) only unlinks `{sname}_canary_*_verified.jsonl`, never `_canary_receipt.jsonl`. A1 dedup floor: `kept_c == 0` or failed floor sets `verification_failed` and strips the canary gate + receipt (L2690-2705 of runner); `kept_cnt < floor` on full shards likewise (L2640-2660).

## Manifest, Budget, Permissions & Base-Engine Cross-Check

- **Canary receipt**: `sname in PHASE2B_SHARD_KEY_SET` exact check rejects path traversal (L1330); `_HEX64_RE.fullmatch` enforced on `input_sha256`, `canary_verified_sha256`, `verified_jsonl_sha256` (L1339, L1446-1460); `1 <= acc_cnt <= vjson`, `vjson*5 >= rows_chk*4`, `flen*5 <= rows_chk` exactly match `W2.evaluate_canary_quality_gate` (slices L6251-6292). Immutable receipt verified on disk by SHA + line count when referenced.
- **SHA256SUMS**: 25 entries = 24 `inputs/*.jsonl` + `phase2b_manifest.json`; `verify_phase2b_sha256sums` (L1666+) requires `phase2b_manifest.json` present (L1725-1731) and rejects absolute/`..`/duplicate paths; `_verify_phase2b_live_manifest_and_generator_shas` (L1756+) re-checks it live plus generator-byte drift. `phase2b_manifest.json` shard `input_sha256` values match SHA256SUMS entries; sample rows confirm `muse-ember-1.0` / `low` / `6144`.
- **Dry-run manifest parity**: `permissions_audit` `dirs_checked=4` (root+inputs+results_chat+verified_outputs), `files_checked=30` (24 inputs + state.json + 2 manifests + SHA256SUMS + 2 lock files) — consistent with the lock pair `PHASE2B_LOCK_FILENAME` then base `meta_wave2.lock` (L2308-2310). `projected_wave_schedule` has all required keys; `shard_counts [14,6,2,1,1]`, `max_expected_plus_wave_worst_case_usd = 33.072301 <= 33.50`, `projected_final_actual_usd = 32.111631`.
- **Budget/arithmetic**: `$33.50 <= $35.009188` enforced in `validate_phase2b_budget_caps` (L713-780); exact `Fraction` throughout; Track A `== 0` (L748); canary cap `$0.10` (L79, L770-780); `$1.00` partial-slice alignment with `W2.PHASE2_CANARY_HARD_BUDGET_CAP_USD` (slices L102) at L3095-3115 and offline L3145-3175. 0600/0700 no-symlink IO (`_fchmod_nofollow`, `write_private_0600_atomic`), `_enforce_private_0600_w2_writes` hook, and `finally: repair_private_tree_0600_nofollow` all present. Test suite `main()` (test L3697-3738) runs test_01..test_11 (incl. test_08 multi-wave and test_repro_m1 with mock server and receipt-tamper controls) and tallies explicit `"passed": True`.

## Findings

- CRITICAL: None.
- MAJOR: None.
- MINOR: None.

## GAP

- Static inspection only: the test suite (`test_meta_wave2_p2b.py`) and dry-run were not executed; `lean`/`leanchecker` binaries and live Meta API behavior cannot be confirmed from this snapshot.
- `run_meta_wave2.py` itself is not in the snapshot — only excerpts in `run_meta_wave2_slices.py`; W2 symbols outside those excerpts (e.g., `load_or_init_state`, `compute_committed_worst_case_breakdown`) were relied on by name only.
- Actual on-disk `staged_phase2b/` layout and `staged/`/`staged_phase2/` prior-wave directories are inferred from manifest counts, not directly observed.

CRITICAL: 0 | MAJOR: 0 | MINOR: 0
~~~

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --scope pure-lean --timeout 600`
- **Telemetry:** `rc=0`, `280.2s`, `14,847` B (`71` L, `sha256:3c0cdcbc38fb0283bffb7de769f5dae99428069aa9793530f1173f49ab07ba7f`).

~~~text
## VERDICT: CLEAR_FOR_LIVE_SPEND

Conditional only on the single pre-flight in MAJOR-1 (verify `staged_phase2/verified_outputs/*.jsonl` exists before the first paid wave). Nothing I traced can breach $33.50, double-spend, or launder a failed verification; the one MAJOR is an ordering defect that costs a run's exit status, not money or data.

## Delta & State-Machine Audit

Trace basis: `run_meta_wave2_p2b.py:1085-1242` (classify/limits/barrier), `:2734-3353` (orchestrator), `:3471-3629` (`main`), and `run_meta_wave2_slices.py:3506-4971` (`execute_live_chat`), `:2596-2612` (`_remove_stale_canary_files`), `:3106-3342` (`_reconcile_chat_shard_state`).

(a) Full-shard lock is unconditional on every path. `_require_no_verification_failed_shards` filters only on `allow_reverify_shards` (`:1197`), which is empty in all live/offline-partial/canary calls (`:2799`, `:2813`, `:3551`, `:3561`); `allow_partial_shards=True` cannot unblock `full_failed`. The sole unblock is the whole-shard offline verify (`:2826-2831`, `allow_reverify_shards=active_specs`), which is the intended repair door. Consequence worth knowing: `--verify-chat-offline --only-shard X --max-rows 720` on a full-failed shard is refused; you must omit `--max-rows`. Fail-closed, not a defect.

(b) Downgrade-by-editing is closed. `_classify...` requires status ∈ {verification_failed, partial_verification_failed}, `type(comp) is int`, `type(tot) is int`, `0 < comp < tot`, shard ∈ `PHASE2B_SHARD_KEY_SET`, an existing readable ledger whose `completed_rows` is a Mapping, then `eff_comp = max(state_comp, disk_comp)` and re-checks `0 < eff < tot` (`:1117-1138`). Lowering `state.json` can only raise `eff_comp`; missing/corrupt ledger, non-Mapping counts and unknown keys all fall to `full_failed`. Test `test_meta_wave2_p2b.py:3390-3408` asserts exactly this. Extra belt: W2 re-derives completed rows from `results_chat/<s>.jsonl` and back-fills the ledger (`run_meta_wave2_slices.py:3309-3340`), so truncating the ledger alone is also repaired before dispatch.

(c) Partial scoping + invalidation. After execution/dedup, `_classify` runs on post-dedup state, then only shards in `active_shard_keys` whose status is exactly `verification_failed` are rewritten to `partial_verification_failed` (`:3152-3167`); `canary_passed_models[muse-ember-1.0]` is popped, `phase2b_canary_gate` popped, and receipts deleted for the failing shard **plus** `old_rec["shard_name"]` and every `gate["shards_checked"]` entry (`:3173-3194`) — i.e. cross-shard invalidation is real, and `_remove_regular_file_nofollow` is called only with names already filtered by `PHASE2B_SHARD_KEY_SET` (`:3191`). Anti-shrink is enforced in four places (pre-key `:3555`/`:3565`, post-load `:2857-2865`, run-level `:2803`/`:2817`) against `max(state_comp, disk_comp)`; `40→5` and `5→2` are blocked while `--max-rows == completed` re-verify is allowed (tests `:2894`, `:2937`, `:3015`, `:3034`, `:3053`, `:3078`).

W2 interaction results:
- Resume of a `partial_verification_failed` shard in `--wave-mode auto`: with `max_rows=None`, `_slice_chat_rows` selects all 720 rows (`slices:3464-3465`), pending = 720−completed, so `is_partial_slice=False`, `full_shard_complete` becomes true and the **full** verification path (`:4661-4785`) runs on all 720 stored rows → honest `verified_*`. No permanent partial-canary trap.
- HTTP/ambiguous/budget halts produce `halted_http|halted_ambiguous|halted_budget|halted_incomplete` (`:4325-4330`), which are *not* failed statuses and remain resumable; they do not trip the lock.
- A1 floor on full shards: `kept_cnt == 0` or `evaluate_phase2_acceptance_floor` failure deletes the file, sets `verification_failed` and zeroes `verified_jsonl_sha256` (`:2667-2681`) → falls into `full_failed` and blocks everything. On canary slices `kept_c == 0` pops cpm, pops the gate, deletes the receipt and fails the run (`:2697-2704`); `kept_c > 0` syncs `accepted_unique_count` and the slice SHA (`:2705-2720`) consistent with `validate_phase2b_canary_receipt:1614-1639`. `1 <= acc` matches W2's `len(accepted) > 0` canary criterion (`slices:4563-4570`); the 25 % floor is correctly applied only to full shards.
- Receipt immutability: `_remove_stale_canary_files` only unlinks `<shard>_canary_*_verified.jsonl` (`slices:2605-2612`), and the base engine never references `_canary_receipt.jsonl` (grep: zero hits outside p2b). The 5-row proof file *is* deleted by a 40-row slice, which is why the receipt copy exists and is the only artifact checked in that branch (`:1590`, `:1610-1639`).
- 0-HTTP receipt re-mint (`--live --phase2b-canary` over already-stored rows) re-runs the deterministic verifier on the same bytes; it cannot authorize unverified content.

(d) `catalog_complete` (`:3320-3330`) requires full 24-shard scope, `overall_pass`, `wave_verified_all`, no deferral, no full/partial failures, `phase2_a1_outputs_checked is True`, and `canary_rows_per_model is None and max_rows is None`. Re-running a canary on an already-verified shard preserves `status`/`verification_summary` via `already_verified_on_disk` + `preserved_summary` (`slices:4549-4607`), so no corruption of the verified entry.

## Manifest, Budget, Permissions & Base-Engine Cross-Check

- Ceiling: `PHASE2B_HARD_BUDGET_CEILING_USD = 3350/100` ≤ `PHASE2B_REMAINING_CREDIT_USD = 35009188/1000000` (`:74-78`), buffer $1.509188; re-asserted in `validate_phase2b_budget_caps:721-779` (ceiling, credit, `track_a == 0`, `track_b ≤ max ≤ ceiling`, canary ≤ $0.10). `--max-usd 33.51` and `--track-a-cap-usd 0.01` reject (`test_02:252-257`).
- Spend arithmetic recomputes exactly: `4423680·$0.50/1M + 863268·$0.10/1M = 2.2981668 = 5745417/2500000` (group_ring); `2.21184 + 0.0856605 = 2.2975005 = 4595001/2000000` (bezout); `17280 · 14866496/8e9 = 32.11163136 → "32.111631"`. Wave sums close: `18.731785+13.789213=32.520998`, `30.773647+2.298654=33.072301`, max peak 33.072301 ≤ 33.50, final 32.111631 with $1.388369 / $2.897557 headroom.
- The projection is "expected actual + this wave's worst case", not an all-wave worst-case bound; that is honest in the key names and irrelevant to safety because `execute_live_chat` independently reserves each row against `max_budget_usd` before POST (`slices:3866-3908`) and halts on post-reconcile cap or per-row overshoot (`:4151-4189`).
- `$1.00` partial-slice alignment: clamp at `:2959-2977` (live) and pre-checked cap at `:3022-3033` (offline); 40-row slice worst case ≈ $0.128, 313 rows is the practical max under $1.00 — matches the help text at `:3387-3393`.
- Manifest parity: `permissions_audit.files_checked = 30` = 24 `inputs/*.jsonl` + `phase2b_manifest.json` + `chat_dryrun_manifest.json` + `SHA256SUMS` + `state.json` + `meta_wave2_p2b.lock` + `meta_wave2.lock`; `dirs_checked = 4` matches `_ensure_phase2b_tree_0700:601-608`; locks are created inside `output_dir` at `0o600` (`slices:684-722`), so they are counted and pass the 0600 audit. `SHA256SUMS` = 24 inputs + catalog manifest = 25 entries, matching `sha256sums_audit.total_sha256sums_entries = 25` and the mandatory `"phase2b_manifest.json" in sums_map` check (`:1724-1729`). Spot-checked digests agree between `SHA256SUMS` and `phase2b_manifest.json` for group_ring, bezout, coding_const_weight, cauchy_amgm, trace_transp, walsh, dag, catalan, hall, merkle, bitpack. `projected_wave_schedule` keys present as asserted (`test_02:310-325`): `[14,6,2,1,1]`, 24 shards / 17,280 rows, `unscheduled_shards: []`. Sample rows are `muse-ember-1.0` / `low` / `6144`, one per shard, seeds equal to each shard's `seed_start`, and the angle index matches `(g_idx+local_idx) % 13`.
- Permissions: 0700/0600 no-symlink IO (`:335-509`), process-wide `write_lf_file_atomic` mode hook for W2 writes (`:397-426`) plus `finally` repair in both entry points (`:2584-2585`, `:3352-3353`); lock order is always p2b → base (`:2286-2289`, `:2782-2789`), never inverted. `files_tightened_from_w2 == 0` in tests is load-bearing evidence the hook actually fires (a 0644 `verified_outputs/*.jsonl` would otherwise appear at `slices:4776`).
- Test suite: `main()` registers 11 tests (t01…t10 + t11 = `test_repro_m1`) and tallies `"passed" is True` explicitly (`:3707-3734`); every test uses an isolated `tempfile` `output_dir`, and `test_08:1155` asserts zero repaired-from-W2 files. `test_repro_m1` covers canary→40→auto, cross-shard invalidation, 40→5 / 5→2, ledger-tamper full-shard lock, path-traversal `shard_name`, and `acc ≤ vjson`.

## Findings

CRITICAL
None.

MAJOR
MAJOR-1 — Mandatory A1 output-dedup precondition is evaluated only *after* the paid wave.
  `run_meta_wave2_p2b.py:3109-3118` calls `_enforce_phase2a1_verified_output_dedup(..., require_a1_dir=require_prior_disk)` after `W2.execute_live_chat` (`:3082`); that function raises `ERR_PHASE2A1_VERIFIED_OUTPUTS_MISSING` at `:2598-2604` when `phase2a1_dir/verified_outputs/` is absent. The pre-dispatch section (`:2833-2890`) validates staged inputs, SHA256SUMS, generator/manifest parity and `phase2a1_dir/inputs` only (`:2881`), never `verified_outputs/`.
  Trigger: default CLI (`--allow-missing-prior-disk` not passed ⇒ `require_prior_disk=True`, `:3511`) with a `--phase2a1-dir` that contains `inputs/` (so the prior-index load passes) but no `verified_outputs/` (cleaned/rotated/unmounted). A `--live --confirm-live-spend --wave-mode auto` run then dispatches and pays up to $33.50, and only at the end exits `rc=1` with `overall_pass: false`, no `catalog_complete`. Spend is not lost — rows/ledgers/verified outputs are durable and a corrected re-run is $0 HTTP — hence not CRITICAL, but it defeats "fail closed before any HTTP" for a gate the code itself treats as mandatory.
  Fix: add `W2.require((phase2a1_dir / "verified_outputs").is_dir(), "ERR_PHASE2A1_VERIFIED_OUTPUTS_MISSING", ..., StateResumeError)` next to `require_phase2b_dirs_disjoint` at `:2777` (or immediately after `load_prior_wave_prompt_index` at `:2881`), before `load_meta_api_key`.

MINOR
MINOR-1 — `--verify-chat-offline --phase2b-canary` can report `canary_passed` / `rc 0` without establishing a canary gate or receipt.
  Success requires `PHASE2B_ALLOWED_MODEL in cpm_post` and a valid gate (`:3199-3206`); when that fails, `:3241-3248` pops `phase2b_canary_gate` and deletes the receipt but leaves `res["overall_pass"]` untouched, and `:3331-3336` then sets `wave_status = "canary_passed"`.
  Trigger: after an invalidation (e.g. a canary that failed with transient `ERR_LEAN436_MISSING`, cpm popped, shard `partial_verification_failed` with 5 completed rows), run `--verify-chat-offline --phase2b-canary --only-shard <s0> --canary-rows-per-model 5`. W2 re-verifies the stored rows cleanly and returns `overall_pass=*** but `slices:4629` (`if (not offline_verify_only) or (spec.model in cpm)`) refuses to write cpm, so p2b takes the else branch: rc 0, `wave_status: "canary_passed"`, empty `canary_passed_models`, receipt deleted. The following `--live` correctly fails with `ERR_PHASE2B_CANARY_REQUIRED`, so no spend is possible, but the success signal is false.
  Fix: track whether the gate was actually minted (e.g. `gate_minted = isinstance(post_chat.get("phase2b_canary_gate"), dict)`) and, when `canary_rows_per_model is not None and not gate_minted`, set `res["overall_pass"]=False` / `wave_status="failed"`.

MINOR-2 — `_classify_verification_failed_shards` silently skips malformed shard entries.
  Docstring `:1096-1097` promises "malformed counts … fail closed into full_failed", but `:1109-1111` `continue`s on a non-`str` key or non-`Mapping` entry. Such an entry can't carry a failed status, so nothing is laundered, and W2 still raises `ERR_CHAT_STATE_SCHEMA` at `slices:3122-3128` before dispatch — the defect is that the pre-key barrier passes where it claims to fail closed.
  Fix: append such keys to `full_failed` (or raise `StateResumeError`) instead of `continue`.

MINOR-3 — Vacuous `phase2_a1_outputs_checked: True`.
  `:2611-2623` returns `phase2_a1_outputs_checked: True` when the A1 `verified_outputs/` directory exists but yields zero hashes/record-ids (`_load_existing_verified_dedup_state` skips unreadable files at `slices:2644-2648`), and `catalog_complete` trusts that flag (`:3327`). An A1 directory with an empty or unreadable `verified_outputs/` therefore yields `catalog_complete: true` with no output-level dedup ever performed (prompt-level overlap vs A1 *inputs* is still enforced).
  Fix: when `require_a1_dir` and the hash/rid sets are empty, either raise `ERR_PHASE2A1_VERIFIED_OUTPUTS_MISSING` or return `phase2_a1_outputs_checked: False`.

## GAP

1. The suite was not executed: every `"passed": True` in `test_meta_wave2_p2b.py:3707-3734` (11 tests) and in each returned dict is self-reported; a runtime failure, hang, or environment-dependent skip cannot be detected statically.
2. No Lean 4.36.0 / `leanchecker --fresh` execution: the `--run-live-lean` path (`verified_lean_kernel`, `verified_lean_axioms_only`, `run_leanchecker=args.run_live_lean` at `:3527`, `:3583`) is unverified end-to-end; the default (`verified_static_only`) also satisfies `VERIFIED_SHARD_STATUSES` (`slices:224-226`), so `catalog_complete` is reachable without kernel checking — a policy choice, not a code defect, but it is not observable here.
3. Base-runner bodies absent from the excerpt: `validate_phase2_budget_caps` (so whether the `canary_mode` sub-cap accepts exactly `$1.00` for a `--max-rows` slice is inferred, not proven), `verify_and_deduplicate_jsonl`, `evaluate_phase2_acceptance_floor`, `write_lf_file_atomic` / `append_lf_line_sync_nofollow` (the 0600 hook depends on their defaults), `_ensure_dirs_nofollow`, `load_staged_chat_shard_rows`, `MetaBatchHTTPClient` (real retry/`Retry-After`/redirect behavior).
4. The staged `staged_phase2b/` tree is not in the snapshot: on-disk modes for the 30 files, the lock-file presence, and the 25 SHA-256 digests cannot be recomputed (no hashing/execution permitted); `phase2b_manifest.json` = `9518081228933bd7cc942fb1457ae903cefdaf12112f7a0cafa4494796af66b0` is taken from `SHA256SUMS` on trust.
5. `staged_phase2/verified_outputs/` existence and `staged/` (Phase-1) layout are outside `.`; this is precisely the precondition of MAJOR-1 and cannot be confirmed — check it before the first paid wave.
6. Mid-wave crash behavior (partial `0644` window, `finally` repair, fsync ordering under `SIGKILL`) is only asserted by `test_09`; it is not observable statically.
7. Whether the live provider honors `max_completion_tokens=6144`, bills within the conservative prompt estimate, and therefore never trips `ERR_CHAT_WORST_CASE_EXCEEDED` (`slices:4172-4189`) can only be learned from one paid row.

CRITICAL: 0 | MAJOR: 1 | MINOR: 3

session_id: local-558b541580b0cedd11361e8bb38059651af9f1364be0b880e54936a57390675f
