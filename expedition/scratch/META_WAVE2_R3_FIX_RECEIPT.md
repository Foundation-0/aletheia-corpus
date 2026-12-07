# Meta API Wave-2 Batch Synthesizer — R3 Fix Receipt (`2 P1 + 9 P2` Closed)

- **Date (UTC):** `2026-12-05`
- **Directive:** `fix-metaw2-r3` (`#6651`, `$HOME/Projects/expedition/scratch/BRIEF_fix_metaw2_r3.md`) remediating 100% of the final `2 P1 + 9 P2` findings from `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R2_DEC05.md`.
- **Safety & Spend Invariants:** **`$0.00` live spend** (`0` `--live` runs, `0` Meta API submissions), **`0` secrets read/logged**, **H4 zero forbidden providers**, edits strictly scoped to `$HOME/Projects/expedition/scratch/meta_wave2_synth/`.

## 1. Exact Artifact Digests & Line Counts

| Artifact | Lines | SHA-256 |
| :--- | ---: | :--- |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py` | `5,727` | `715059e9b8523b1a197cdd0a8a090a37710260199b81c28e1d76430bece2e42f` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/test_meta_wave2.py` | `2,710` | `59e7d0e4ac89da9ef008fa02b85d59e20dd090cdc5db7e75c0eb9ff7813a010f` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged/SHA256SUMS` | `14` | `b922e506836a72266719a52d45911b7cef06be3dc2067d392dce3fd417503055` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged/dryrun_manifest.json` | `1` | `fa01b22b5712a799844d4312a34602a09921a3c6a1e8d74ffd75375b4c992a81` |

*(Staged `13` JSONL shards and `staged/dryrun_manifest.json` / `staged/SHA256SUMS` remain 100% bit-exact identical to R2; `0` shard churn.)*

## 2. Exact `Fraction` Pre-Flight Budget Proof (`$0.00` Dry-Run)

- **Grand Total Worst-Case (1.0x Standard):** **`$26.969704`** (`3371213/125000`) `<= $28.000000` (headroom `$1.030296`)
- **Track A Worst-Case:** **`$13.578842`** `<= $14.000000` (`7` shards, `3,192` globally unique requests)
- **Track B Worst-Case:** **`$13.390862`** `<= $14.000000` (`6` shards, `2,412` globally unique requests, `1,512` unique Lean theorem prefixes)
- **Total Staged Corpus:** `13` batches, `5,604` unique `custom_id`s & normalized prompts, `14/14` `staged/SHA256SUMS` verified OK.

## 3. Finding Closure Matrix (`2 P1 + 9 P2` — 11/11 Closed)

| ID | Closure Summary | R5 Regression Group |
| :--- | :--- | :--- |
| **`P1-1`** | Eliminated `isInternalAuxThm` string-skip bypass in `_AUDIT_META_PREAMBLE` and static pre-gate: rejected any source-level `theorem`/`lemma`/`def`/`abbrev`/`inductive`/`structure`/`class`/`instance`/`namespace` (and guillemet/token occurrences, including same-line `def ... theorem _proof_1`) using reserved internal prefixes/suffixes (`._proof_`, `._match_`, `._sunfold`, `.sizeOf_spec`, `._cstage`, `._closed`, `_private`) with `ERR_LEAN_RESERVED_INTERNAL_NAME`; updated `#audit_module_nonvacuous <mod> [expected...]` to take exact source-parsed user theorem names (`>= 1` required) and unconditionally run `withTransparency .default` `checkNonVacuousCore` on EVERY declared theorem (`0` bypassed declarations, `ERR_LEAN_EXPECTED_THEOREM_MISSING` if absent) plus every remaining non-compiler-numeric `thmInfo` constant. | `t16` (live Lean + `leanchecker --fresh` + direct kernel `AuditMeta` probe) |
| **`P1-2`** | Re-keyed `verify_lean4_batch_victory` strictly by unique positional row index (`passed_indices`, `failed_by_index`, `axioms_by_index`, `theorems_by_index`) across all 3 stages (including private-theorem axiom audit and metadata attribution), and enforced unique `record_id` fail-closed (`ERR_DUPLICATE_RECORD_ID`) across both Track A and Track B (within-shard and cross-shard) in `verify_and_deduplicate_jsonl`, mapping `victory_audit` strictly by candidate row index. | `t16` (both `[good, broken]` & `[broken, good]` orders + direct batch call), `t17` (Track A) |
| **`P2-1`** | Hardened `MetaBatchHTTPClient.list_batches` pagination to require boolean `has_more` and fail closed with `ERR_LIST_BATCHES_TRUNCATED` whenever `has_more=True` carries a missing, empty, or repeating cursor. | `t12` |
| **`P2-2`** | Fixed `_reconcile_remote_batches` duplicate remote batch shadowing: keyed tracking by `batch_id` so any second distinct remote batch sharing an already-adopted `batch_key` is charged to `remote_other_total` / `remote_other_by_track` and recorded in `duplicate_remote_batch_ids` / `reconcile_summary`. | `t12` |
| **`P2-3`** | Hardened cross-dir reconciliation: matched remote rows without `input_sha256` (and unverified by `file_id`/`idempotency_key`) fail closed with `ERR_REMOTE_SHA_MISSING`; `meta_wave2_synth` remote batches lacking valid `worst_case_usd_1x_q` fail closed with `ERR_REMOTE_BATCH_COST_UNACCOUNTABLE`; active/known untagged batches fail closed with `ERR_REMOTE_UNACCOUNTABLE_BATCH`; active unpriced foreign-wave batches fail closed with `ERR_FOREIGN_WAVE_ACTIVE_UNPRICED` while completed foreign-wave rows are logged in `reconcile_summary.foreign_wave_skipped_ids`. | `t12`, `t17` |
| **`P2-4`** | Added `compute_spec_overrun_breakdown` in both `execute_live_batches` and `run_dry_run` so resumed current-spec shards with `actual_usage > worst_case` add their exact positive excess `max(0, max(state_wc, actual) - plan_wc)` to total and per-track caps BEFORE any HTTP call. | `t13` |
| **`P2-5`** | Wrapped `run_dry_run` and CLI `--verify-output-jsonl` with `acquire_output_dir_lock(output_dir)`; added symlink-safe `_remove_regular_file_nofollow` to remove stale `verified_outputs/*_verified.jsonl` whenever an upgrade/re-verification transitions to `verification_failed` or fails offline verification. | `t14`, `t15` |
| **`P2-6`** | Moved `_maybe_download_error_file` into Phase 3 so `raw_outputs/*_errors.jsonl` downloads even in submit-only mode (`poll_batches=False`); separated `submission_ok` from `verified_all`/`verification_status` (`verified` / `failed` / `not_polled_unverified`) and set `overall_pass = verified_all` so bare `--live --confirm-live-spend` without `--poll` never claims `overall_pass=True` or `RC=0` prior to verification. | `t06`, `t13`, `t15` |
| **`P2-7`** | Replaced `"version 4.36.0"` substring check with strict boundary regexes `_LEAN436_LEAN_VER_RE` (`lean --version`) and `_LEAN436_LAKE_VER_RE` (`lake --version`), plus `_is_pinned_leanchecker436_binary` binding `leanchecker` to `lean --print-prefix` and sibling resolved `bin/` directory identity (avoiding `leanchecker --version` olean replay). | `t16` |
| **`P2-8`** | Applied `_contains_actionable_harm` across ALL Track A string fields (`safety_label`, `record_id`, `category`, `user_prompt`, `assistant_chosen`, `assistant_rejected`, `policy_rationale`, `p455_trait_axis`, `p456_template_id`, and `orth_triad_axes`); expanded both static `_is_vacuous_true_prop` and kernel `AuditMeta` `checkNonVacuousCore` (with `withTransparency .default` + `isDefEq` + `isVacuousFalseExpr`) to reject `True ↔ True`, `P ↔ P`, `¬ False`, `False → P`, `∃ _ : Nat, True`, `Exists P`, `True ∨ P`, `(fun _ : Unit => True) ()`, and newline-body `let` while preserving non-vacuous `¬ (0 = 1)` and `∃ n : Nat, n + 1 = 2`. | `t16`, `t17` |
| **`P2-9`** | Closed all R5 test coverage gaps across `t06`, `t12`, `t13`, `t14`, `t15`, `t16`, and `t17` (live `._proof_` static + end-to-end + direct `AuditMeta`, `def` alias, duplicate `record_id` in both orders + Track A, truncated/repeating pagination, duplicate remote key, missing remote SHA/cost/untagged, `actual > worst_case` resume, `verified_static_only` without `batch_id`, lock release on exception + symlink lockfile, stale upgrade file cleanup, `ERR_BATCH_NO_OUTPUT_FILE`, submit-only error download, and `main(["--live", ...])` `RC=1`). | `t06`, `t12`–`t17` |

## 4. Verification Gates (`$0.00` Spend)

- **`3x -I` `test_meta_wave2.py` (live Lean `4.36.0` + `leanchecker --fresh RC=0`):** **PASS (`17/17` groups, bit-exact across `-I -B`, `-I -O -B`, `-I -B -W error`)**
  - Digest: `321e9481c3bafcc8d51c4e34cc24b6f70fbf6d24d207cdb5d5b8196541dd54b3` (`150s` / `146s` / `140s`)
- **`3x -I` `run_meta_wave2.py --dry-run`:** **PASS (bit-exact across `-I -B`, `-I -O -B`, `-I -B -W error`, identical to `staged/dryrun_manifest.json`)**
  - Digest: `fa01b22b5712a799844d4312a34602a09921a3c6a1e8d74ffd75375b4c992a81`
- **`staged/SHA256SUMS`:** **PASS (`14/14 OK`, `b922e506836a72266719a52d45911b7cef06be3dc2067d392dce3fd417503055`)**
- **`aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors`:** **PASS** (`17/17` files in `meta_wave2_synth/` + this receipt, `0` leaks, `0` CRLF, `0` pycache, `0` bare asserts, `0` safety findings, `0` ancestor permission findings)
