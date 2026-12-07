# Meta API Wave-2 Batch Synthesizer — R2 Fix Receipt (`2 P0 + 7 P1 + 12 P2` Closed)

- **Date (UTC):** `2026-12-05`
- **Directive:** `fix-metaw2-r2` (`#6634`, `$HOME/Projects/expedition/scratch/BRIEF_fix_metaw2_r2.md`) remediating 100% of `2 P0 + 7 P1 + 12 P2` from `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R1_DEC05.md`.
- **Safety & Spend Invariants:** **`$0.00` live spend** (`0` `--live` runs, `0` Meta API submissions), **`0` secrets read/logged**, **H4 zero Claude**, edits strictly scoped to `$HOME/Projects/expedition/scratch/meta_wave2_synth/`.

## 1. Exact Artifact Digests & Line Counts

| Artifact | Lines | SHA-256 |
| :--- | ---: | :--- |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py` | `5,043` | `62a4ed36d9cbbf323c060090ae94d9249cdb39e54cfec504d96bcc33ac8a0215` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/test_meta_wave2.py` | `1,966` | `dec0a7475b5021fa146fa8aa55210e74c5fd6deab0d99eefad3b1da690ef935f` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged/SHA256SUMS` | `14` | `b922e506836a72266719a52d45911b7cef06be3dc2067d392dce3fd417503055` |
| `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged/dryrun_manifest.json` | `1` | `fa01b22b5712a799844d4312a34602a09921a3c6a1e8d74ffd75375b4c992a81` |

## 2. Exact `Fraction` Pre-Flight Budget Proof (`$0.00` Dry-Run)

- **Grand Total Worst-Case (1.0x Standard):** **`$26.969704`** (`3371213/125000`) `<= $28.000000` (headroom `$1.030296`)
- **Track A Worst-Case:** **`$13.578842`** `<= $14.000000` (`7` shards, `3,192` globally unique requests)
- **Track B Worst-Case:** **`$13.390862`** `<= $14.000000` (`6` shards, `2,412` globally unique requests, `1,512` unique Lean theorem prefixes)
- **Total Staged Corpus:** `13` batches, `5,604` unique `custom_id`s & normalized prompts, `14/14` `staged/SHA256SUMS` verified OK.

## 3. Finding Closure Matrix (`2 P0 + 7 P1 + 12 P2` — 21/21 Closed)

| ID | Closure Summary | R5 Regression Group |
| :--- | :--- | :--- |
| **`P0-1`** | Added `os.fsync(fd)` + `os.fsync(dir_fd)` to `write_lf_file_atomic`; persisted fsynced `pending_submit` (`shard_id`, `shard_sha256`, `input_sha256`, `idempotency_key`) BEFORE every `POST /v1/batches` (+ `Idempotency-Key` header); added paginated `GET /v1/batches` startup/resume reconciliation before any shard POST and fail-closed `ERR_PENDING_SUBMIT_UNRESOLVED`. | `t06`, `t12` |
| **`P0-2`** | Expanded `ALREADY_SUBMITTED_STATES` with `pending_submit`, `failed`, `expired`, `cancelling`, `cancelled`, `verified_static_only`, `verified_lean_axioms_only`, `verified_lean_kernel`, `verification_failed`; keyed idempotency on `bool(batch_id)` / committed states; permanently charged all terminal/pending states against `--max-budget-usd` and per-track sub-caps. | `t13` |
| **`P1-1`** | Added symlink-free (`O_NOFOLLOW`) exclusive non-blocking `fcntl.flock` lockfile `meta_wave2.lock` via `acquire_output_dir_lock` around the entire `execute_live_batches` run (`ERR_LOCK_CONTENTION`, `0` HTTP). | `t14` |
| **`P1-2`** | Split Track B verification states (`verified_static_only`, `verified_lean_axioms_only`, `verified_lean_kernel`, `verification_failed`); forbade marking Track B `"verified"` when `run_live_lean=False` or Lean `4.36.0` is missing; enabled local raw-output reuse on upgrade to live Lean verification. | `t15` |
| **`P1-3`** | Downloaded `error_file_id` to `raw_outputs/*_errors.jsonl`; returned `overall_pass=False` and CLI `RC=1` on any `failed`/`expired`/`cancelled`/`cancelling` batch, poll timeout (`ERR_BATCH_POLL_INCOMPLETE`), missing `output_file_id`, `ERR_LEAN436_MISSING`, or `accepted_unique_count == 0` (`ERR_ZERO_ACCEPTED_RECORDS`). | `t13`, `t15` |
| **`P1-4`** | Rebuilt `verify_lean4_batch_victory` with isolated per-candidate modules (`VictoryBatch.Cand_XXXXX`), static balanced `namespace`/`section`/`end` + reserved-ident guard, bounded chunked parallel `lake build` with binary-bisect poison-pill isolation, per-module axiom/meta isolation, and calibrated `leanchecker --fresh` timeout (`max(timeout_sec, 180 + 2 * n)`) + bisect fallback. | `t10`, `t16` |
| **`P1-5`** | Replaced single-line `_VACUOUS_TRUE_RE` with multiline char-by-char signature parser + iterative `_normalize_prop_expr` (peeling parens, type ascriptions, `_root_.`, `show`, `id`/`Function.id`/`Id.run`, `let`/`have`/`suffices`/`open`, `∀`/`→`, `And`), exact-line `lake env lean --json` `#print axioms`, kernel `whnf` `AuditMeta.lean` non-vacuity audit (catching `abbrev MyT := True`), and expanded `FORBIDDEN_LEAN_TOKENS`/`FORBIDDEN_LEAN_COMMANDS`. | `t10`, `t16` |
| **`P1-6`** | Screened `_contains_h4_or_secret` (incl. foreign key prefixes & PEM keys) across `safety_label`, all Track A strings, every `orth_triad_axes` entry, and Track B `target_theorems`; added output-side `_contains_actionable_harm` (`ERR_TRACK_A_HARMFUL_CONTENT`) on Track A text fields and tightened system prompt contrast rules. | `t09`, `t17` |
| **`P1-7`** | Fixed `load_meta_api_key` to strip only explicit env-var prefixes (`META_API_KEY`, `META_LLM_API_KEY`, `LLAMA_API_KEY`, `API_KEY`, optional `export `) via `split("=", 1)` without corrupting base64 `==` or internal `=` tokens. | `t07`, `t17` |
| **`P2-1`** | Wired `compute_actual_usage_usd` into `verify_and_deduplicate_jsonl` & `execute_live_batches` (`actual_usage_summary` + `state.json`) and downloaded `error_file_id`. | `t06`, `t13`, `t15` |
| **`P2-2`** | Strictly validated `state.json` `worst_case_usd_1x_q` against `^[0-9]+/[1-9][0-9]*$` (`ERR_STATE_INVALID_COST_Q`) and enforced cumulative per-track `track_a_cap_usd`/`track_b_cap_usd` across prior committed entries. | `t13` |
| **`P2-3`** | Allowed optional `"victory_audit"` dict in `validate_track_b_record` and unwrapped verified records in `verify_and_deduplicate_jsonl` (always re-auditing, never trusting cached `victory_audit`). | `t16` |
| **`P2-4`** | Supported `@[...]` attributes, `private`/`protected`/`noncomputable`/`nonrec`/`scoped`/`local` modifiers, universe params `.{u}`, dotted names, and `namespace` stacks in theorem extraction + `_private.<Mod>.<n>.<Name>` exact-line `#print axioms` matching. | `t16` |
| **`P2-5`** | Enforced exact `version 4.36.0` check on all Lean toolchain candidates (incl. `shutil.which` fallback) and invoked `lake env lean --json` everywhere instead of bare `lean`. | `t10`, `t16` |
| **`P2-6`** | Made `seed_offset` disjoint across all 13 shards (`5,604` unique prompts, `1,512` unique Lean theorem prefixes), added cross-shard uniqueness check in `build_and_price_plan`, and wired cross-shard dedup via `external_seen_hashes`. | `t01`, `t17` |
| **`P2-7`** | Switched `execute_live_batches` to upfront Phase-1 submit + Phase-2 round-robin polling across shards and bounded `--poll-interval-sec` (`[0, 600]`) and `--max-polls` (`[1, 5760]`). | `t06`, `t17` |
| **`P2-8`** | Documented `prompt_token_estimator_policy` in manifest, tracked live `actual_exceeded_worst_case`, and charged `max(worst_case, actual)` against cumulative caps. | `t06`, `t13` |
| **`P2-9`** | Dropped `"minItems": 1` from wire `TRACK_A_RESPONSE_SCHEMA` while enforcing `len(axes) >= 1` locally in `validate_track_a_record`. | `t17` |
| **`P2-10`** | Passed `active_api_key` into `redact_secrets(str(exc), active_api_key)` in `main()` and recursively redacted `probe_readonly()` response strings. | `t17` |
| **`P2-11`** | Added `urllib.request.ProxyHandler({})` disabling `HTTPS_PROXY`, bounded `resp.read(max_response_bytes + 1)` (`ERR_HTTP_RESPONSE_TOO_LARGE`), wrapped `UnicodeDecodeError` in `SafeIOError`, and added bounded `GET`-only `429`/`5xx` backoff (`0` `POST` retries). | `t17` |
| **`P2-12`** | Scoped subset `--dry-run` outputs to `dryrun_manifest_{track}.json` & `SHA256SUMS.{track}` (no clobber of full manifest/SHA256SUMS) and accounted cross-dir remote `meta_wave2_synth` batches via `GET /v1/batches`. | `t17` |

## 4. Verification Gates (`$0.00` Spend)

- **`3x -I` `test_meta_wave2.py` (live Lean `4.36.0` + `leanchecker --fresh`):** **PASS (`17/17` groups, bit-exact across `-I -B`, `-I -O -B`, `-I -B -W error`)**
  - Digest: `a4debfdedc157acc591396534d908585b509ab1729adde2dd473fdfd584fc1d0` (`92s` / `92s` / `89s`)
- **`3x -I` `run_meta_wave2.py --dry-run`:** **PASS (bit-exact across `-I -B`, `-I -O -B`, `-I -B -W error`)**
  - Digest: `7c15e7c8282573b37d54da8b10e4f971f3b673e28abfec911c5841f56f3d1c14`
- **`staged/SHA256SUMS`:** **PASS (`14/14 OK`)**
- **`aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors`:** **PASS** (`17/17` files in `meta_wave2_synth/`, `0` leaks, `0` CRLF, `0` pycache, `0` bare asserts, `0` safety findings, `0` ancestor permission findings)
