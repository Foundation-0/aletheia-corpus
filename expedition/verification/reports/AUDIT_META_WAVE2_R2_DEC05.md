# Pre-Spend Blinded 2-Arch Tier-P1 Non-Claude Delta Audit R2 (`SOP-11` / `H4`): Meta API Wave-2 Batch Synthesizer (`$26.97 <= $28.00` Cap)

- **Date (UTC):** `2026-12-05 13:14Z`
- **Directive:** `council-metaw2-r2` (`#6644`, `$HOME/Projects/expedition/scratch/BRIEF_council_metaw2_r2.md`) per `SOP-11`, `SOP-17`, and `profiles/council-router.md` (**`H4` STRICT ZERO CLAUDE**, Tier-P1 Pareto non-Claude delta panel via `scripts/select_pareto_model.py`, `$0.00` CPU + Lean `4.36.0` verification only, NEVER executed `--live`, `0` `chabi/*` reads, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/meta_wave2_r2_audit/` deleted post-verdict with `SNAP_GONE=1`).
- **Final Pre-Spend Verdict:** **`BLOCK_SPEND`** — **`P0: 0 | P1: 2 | P2: 9`** *(Divergent panel resolved by live Council `$0.00` Lean `4.36.0` + `leanchecker --fresh` reproduction: External Panel A `hermes` `deepseek/deepseek-v4.1-flash-1017` **`BLOCK_SPEND`** [`P0: 0 | P1: 2 | P2: 9`], External Panel B `vibe` `mistral-large-4-0` **`CLEAR_FOR_LIVE_SPEND`** [`P0: 0 | P1: 0 | P2: 0` + 2 notes], Council Host Cross-Check **`BLOCK_SPEND`** [`P0: 0 | P1: 2 | P2: 9`].)*
- **Bottom Line:** **All `2 P0` live-spend / cap-defeat blockers and `17/19` of `P1`+`P2` findings from R1 (`19/21` total: `P0-1`, `P0-2`, `P1-1`, `P1-2`, `P1-3`, `P1-6`, `P1-7`, and `P2-1..P2-12`) are cleanly CLOSED.** The `$28.00` total / `$14.00` per-track budget rails, crash-safe `os.fsync` + `pending_submit` + `GET /v1/batches` reconciliation, terminal-state cap retention, `flock` concurrency lock, and credential/egress controls are sound (`0 P0`). **However, two `P1` defects in the Track B Lean 4.36.0 Victory Auditor (`R1 P1-4` and `R1 P1-5` remain PARTIAL) were live-reproduced at `$0.00` with `leanchecker --fresh RC=0`:**
  1. **`P1-1` (R1 `P1-5` Partial — Live-Reproduced `54.01s`, `leanchecker --fresh RC=0`):** `AuditMeta` kernel `whnf` non-vacuity check skips any theorem whose name matches `isInternalAuxThm` (`run_meta_wave2.py:2842-2847, 2870-2876`: `._proof_`, `._match_`, `._sunfold`, `.sizeOf_spec`). An attacker-chosen `namespace foo; theorem _proof_bar : (fun _ : Unit => True) () := trivial; end foo` alongside one real theorem passes every static, `#print axioms`, `AuditMeta`, and `leanchecker --fresh` gate as `victory_audit.passed = True` (`stage: "leanchecker_fresh"`). *(Sub-claim refinement: Council live-probed `def Hidden : Prop := True` standalone and verified `AuditMeta` catches it with `ERR_LEAN_VACUOUS_TRUE_META`, because Lean 4 `MetaM` defaults to `.default` transparency; only the `isInternalAuxThm` name skip opens the bypass.)*
  2. **`P1-2` (R1 `P1-4` Partial — Live-Reproduced with Lean `4.36.0` + `leanchecker --fresh RC=0`):** `verify_lean4_batch_victory` keys `passed_ids` (`run_meta_wave2.py:3504`) and metadata (`:3220, :3381`) by model-supplied `record_id`, and `verify_and_deduplicate_jsonl` filters accepted records via `if rid in passed_id_set:` (`:3936-3959`) without enforcing unique `record_id`s. When two distinct records share `record_id` (`"dup_id_0"`): one compiling (`w2_good`) and one failing elaboration (`w2_broken : n = n + 1 := rfl`), `summary.rejected_counts` records `ERR_LEAN_COMPILE_FAIL: 1`, **yet BOTH records (`accepted_unique_count=2`) are emitted stamped `victory_audit: {"passed": True, "stage": "leanchecker_fresh", "lean_rc": 0, "leanchecker_rc": 0}`**, and `w2_good`'s `theorems` list is overwritten with `["w2_broken"]`.

- **Audited R2 Targets (Untouched, `$0.00` Spend, `0` `__pycache__`):**
  1. `$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py` (`5,043` lines, `sha256:62a4ed36d9cbbf323c060090ae94d9249cdb39e54cfec504d96bcc33ac8a0215`)
  2. `$HOME/Projects/expedition/scratch/meta_wave2_synth/test_meta_wave2.py` (`1,966` lines, `sha256:dec0a7475b5021fa146fa8aa55210e74c5fd6deab0d99eefad3b1da690ef935f`)
  3. `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged/SHA256SUMS` (`14` lines, `sha256:b922e506836a72266719a52d45911b7cef06be3dc2067d392dce3fd417503055`)
  4. `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged/dryrun_manifest.json` (`1` line, `sha256:fa01b22b5712a799844d4312a34602a09921a3c6a1e8d74ffd75375b4c992a81`) + `13` `staged/inputs/*.jsonl` shards (`5,604` rows)
  5. `$HOME/Projects/expedition/scratch/META_WAVE2_R2_FIX_RECEIPT.md` (`56` lines, `sha256:a430d17e092038469e6acb5243147fa3c5ee3393cd4a6233b4b2916fb530944a`)

---

## 1. External Cross-Family Tier-P1 Auditor Panel (`H4` Zero-Claude, Pareto DB Selected)

`select_pareto_model.py --task delta_audit --domain rl_ml --private --count 2` selected active off-peak Tier-P1 panel Slot 1 `hermes/deepseek-v4.1-flash-1017` (`eastern`, score `58.75`) and Slot 2 `vibe/mistral-large-4-0` (`western`, score `39.17`). Both blinded prompts (`PROMPT_A.md`, `PROMPT_B.md`) and the redacted snapshot receipt (`snap/META_WAVE2_R2_FIX_RECEIPT.md`) passed zero-hit blindness scanning (`BLINDNESS_HITS=0`), `aletheia audit-check` (`20/20 PASS`), and `ext_worker_run.py --dry-run` (`route=PASS h4=PASS`).

| Reviewer CLI | Model | Isolation & Flags | Runtime / Telemetry | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `hermes` **(Panel A)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 600` (`chmod -R a-w` RO snapshot, `PYTHONDONTWRITEBYTECODE=1`, `route=PASS h4=PASS`, blinded `0` hits) | `272.8s`, `rc=0`, `17,471 B` log | **`BLOCK_SPEND`** (`P0: 0 \| P1: 2 \| P2: 9`) | **Both `P1`s (`P1-1`, `P1-2`) live-reproduced (`leanchecker --fresh RC=0`)**; `8/9` `P2` items verified (`R2-P2-1..7,9`), while `R2-P2-8` (`leanchecker --fresh` on import-only module) was **refuted** directly via Lean `4.36.0` `LeanChecker.lean:41-43,140-142`; `def` alias sub-hypothesis refuted live (`AuditMeta` catches standalone `def`). |
| `vibe` **(Panel B)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, `--max-turns 48`, `chmod -R a-w` RO snapshot, `PYTHONDONTWRITEBYTECODE=1`, `route=PASS h4=PASS`, blinded `0` hits) | `100.4s`, `rc=0`, `391,589 B` log, `5` assistant turns, `19/19` `file_system.read_file` effects (`0` bash/write) | **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 \| P1: 0 \| P2: 0` + 2 notes) | Validated all `$` caps & R1 closures (`0 P0`), missed `P1-1` (`isInternalAuxThm`) and `P1-2` (duplicate `record_id`); its 2 non-blocking notes (`_is_pinned_lean436_binary` substring check; foreign-wave exclusion in `_reconcile_remote_batches`) verified and folded into `P2-3`/`P2-7`. |
| **Council Cross-Check** | Host CPU + Lean `4.36.0` | Isolated `$0.00` dry-run + `3x -I` + `aletheia audit-check` + Lean `4.36.0` / `LeanChecker.lean` + `$0.00` repro probes; `0` `--live` calls, `0` `chabi/*` reads, `SNAP_GONE=1` | Local CPU + Lean `4.36.0` `$0.00` | **`BLOCK_SPEND`** (`P0: 0 \| P1: 2 \| P2: 9`) | Live-reproduced `P1-1` (`54.01s`), `P1-2`, `P2-1`, `P2-2`, `P2-4`; verified `def` alias & `private` alias fail `AuditMeta` (`ERR_LEAN_VACUOUS_TRUE_META`); confirmed `replayFromFresh` replays all imported constants (`LeanChecker.lean:41-43`). |

Full verbatim external critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_META_WAVE2_R2_CRITIQUES.md` (`sha256:02ec02a0e11a9597d5c83c17dc7ee3630f4b23c25b1c49823174186fb9a0b4c8`).

---

## 2. Independent Deterministic Verification Matrix (`$0.00` Spend)

| Check | Command / Scope | Observed Outcome & Digest |
| :--- | :--- | :--- |
| **`staged/SHA256SUMS`** | `cd staged && sha256sum -c SHA256SUMS` | **PASS** (`14/14 OK`: `dryrun_manifest.json` + `13` `inputs/*.jsonl`) |
| **`test_meta_wave2.py` (`3x -I`)** | `python3 {-I -B, -I -O -B, -I -B -W error} test_meta_wave2.py` | **Bit-exact PASS** (`c46b8c50d5b9a7ca8a3fca5cf511cd702127123bc0075c08d8ddd0f9e97b4fdf`; `93.08s` / `94.97s` / `98.75s`; `17/17` groups, live Lean `4.36.0` + `leanchecker --fresh` `RC=0`) |
| **`run_meta_wave2.py --dry-run` (`3x -I`)** | `python3 {-I -B, -I -O -B, -I -B -W error} run_meta_wave2.py --dry-run --output-dir <tmp>` | **Bit-exact PASS** (`fa01b22b5712a799844d4312a34602a09921a3c6a1e8d74ffd75375b4c992a81` == `staged/dryrun_manifest.json`; `$26.969704` = `3371213/125000 <= $28.00`, Track A `$13.578842 <= $14.00`, Track B `$13.390862 <= $14.00`; `cred_meta` `0600` regular symlink-free) |
| **Staged JSONL Full Scan (`5,604` rows)** | Offline Python audit across all `13` `staged/inputs/*.jsonl` | **PASS:** `5,604` rows, `5,604` unique `custom_id`s, `5,604` unique normalized user prompts, `models=['muse-ember-1.0', 'muse-spark-1.3', 'muse-wonder-1.0']`, `efforts=['low', 'medium']`, `max_toks=[1536, 2048, 2560, 3072]`, exact `Fraction` sum == `3371213/125000` |
| **`aletheia audit-check --safety-scan --include-host-hygiene`** | `$HOME/Projects/expedition/scratch/meta_wave2_synth` + `BLIND_AUDIT_META_WAVE2_R2_CRITIQUES.md` + `AUDIT_META_WAVE2_R2_DEC05.md` + `AUDIT_LOG.md` (size-capped) | **PASS** (`17/17` target files, `0` leaks, `0` bare asserts, `0` CRLF, `0` pycache, `passed: True`) |
| **Live `$0.00` Adversarial Probes** | `verify_and_deduplicate_jsonl(..., run_live_lean=True, run_leanchecker=True)` + `AuditMeta` `whnf` + `list_batches` + `compute_committed_worst_case_breakdown` + `_reconcile_remote_batches` | **Reproduced `P1-1`, `P1-2`, `P2-1`, `P2-2`, `P2-4`**; verified `def` & `private` aliases caught by `AuditMeta`; verified `LeanChecker.lean:41-43` replays all imports under `--fresh` |
| **Snapshot Cleanup** | `chmod -R u+w` + directory removal on `$HOME/.cache/aletheia-snaps/meta_wave2_r2_audit/` | **Verified `SNAP_GONE=1`** (`0` pycache in `meta_wave2_synth/`) |

---

## 3. Blocking `P1` Findings (`2`) — MUST FIX Before Live Spend

### `P1-1` — `AuditMeta` Non-Vacuity Audit Is Bypassable via `isInternalAuxThm` Name Substrings (`run_meta_wave2.py:2842-2847, 2870-2876`)
- **Mechanism:**
  1. `_AUDIT_META_PREAMBLE` defines `isInternalAuxThm` (`:2842-2847`) skipping any theorem whose full Lean name contains `._proof_`, `._match_`, `._sunfold`, or ends with `.sizeOf_spec`.
  2. In `AuditMeta` (`:2870-2878`), as long as `checked > 0` (satisfied by any second honest theorem in the same record), any user-declared theorem matching one of those substrings is never passed to `checkNonVacuousCore`.
  3. Meanwhile, static `_normalize_prop_expr` (`:2374-2454`) does not beta-reduce applications like `(fun _ : Unit => True) ()`, and Lean `meta_nonvacuity_audit` was the sole backstop relied upon for non-trivial syntactic `True` aliases.
- **Empirical Live Reproduction (`$0.00`, Lean `4.36.0` + `leanchecker --fresh`):**
  - Input candidate:
    ```lean
    theorem w2_honest (n : Nat) : n + 0 = n := Nat.add_zero n
    namespace foo
    theorem _proof_bar : (fun _ : Unit => True) () := trivial
    end foo
    ```
    with `target_theorems = ["foo._proof_bar"]`.
  - Observed `verify_and_deduplicate_jsonl(..., run_live_lean=True, run_leanchecker=True)` output (`54.01s`): `accepted=1`, `passed=True`, `leanchecker_fresh_rc=0`, `victory_audit={'passed': True, 'stage': 'leanchecker_fresh', 'reason_code': 'OK', 'theorems': ['w2_honest', 'foo._proof_bar'], 'axioms_by_theorem': {'w2_honest': [], 'foo._proof_bar': []}, 'lean_rc': 0, 'leanchecker_rc': 0}`.
  - *Council Refinement:* Standalone `def Hidden : Prop := True\ntheorem w2_def_vac : Hidden := trivial` and `abbrev MyT := True\nprivate theorem w2_priv_vac : MyT := trivial` (without `._proof_` naming) are **caught** by `AuditMeta` (`ERR_LEAN_VACUOUS_TRUE_META`) because default `MetaM` transparency unfolds `def` and `mdata.constNames` includes private constants. The live bypass arises specifically from the user-controllable `isInternalAuxThm` string filter.
- **Required Fix:** Remove string-based user-theorem skipping (reject any candidate declaring identifiers containing `._proof_`, `._match_`, `._sunfold`, or ending with `.sizeOf_spec` statically, OR verify compiler-internal names via `Lean.Name.isInternalDetail` / explicitly verify every theorem listed in `target_theorems` through `checkNonVacuousCore` without skipping); also verify `withTransparency .default (whnf body)` + `isDefEq b (mkConst ``True)` in `checkNonVacuousCore`, and cover `._proof_` + `(fun _ : Unit => True) ()` + `def` alias cases in `test_16`.

### `P1-2` — Duplicate `record_id` Cross-Contaminates `verify_lean4_batch_victory`, Promoting Broken Proofs to `victory_audit.passed = True` (`run_meta_wave2.py:3220, 3504, 3925-3959`)
- **Mechanism:**
  1. `validate_track_b_record` (`:3705-3711`) checks only that `record_id` is a non-empty string, and `_record_dedup_hash` (`:3753-3762`) excludes `record_id`.
  2. `verify_and_deduplicate_jsonl` passes `lean_candidates = [(str(rec["record_id"]), str(rec["lean4_code"])) ...]` (`:3925-3934`) to `verify_lean4_batch_victory`, which tracks failures in `failed_by_id` keyed by `record_id` (`:3215, 3261, ...`), overwrites `theorems_by_id[rid]` (`:3220`), keeps only one `axioms_by_id[rid]` (`:3381`), and returns `passed_ids = [sources[i][0] for i in verified_indices]` (`:3504`).
  3. Back in `verify_and_deduplicate_jsonl`, `passed_id_set = set(batch_res["passed_ids"])` (`:3936`) and `if rid in passed_id_set:` (`:3947`) retain **every** record sharing `rid` — stamping even a failing/malformed duplicate-`record_id` proof as `"victory_audit": {"passed": True, "stage": "leanchecker_fresh"}`!
- **Empirical Live Reproduction (`$0.00`, Lean `4.36.0` + `leanchecker --fresh`):**
  - Two records sharing `"record_id": "dup_id_0"`: `w2_good` (`n + 0 = n := Nat.add_zero n`) and `w2_broken` (`n = n + 1 := rfl`).
  - Observed `verify_and_deduplicate_jsonl(..., run_live_lean=True, run_leanchecker=True)`: `summary.rejected_counts = {"ERR_LEAN_COMPILE_FAIL": 1}`, `verified_lean_count = 1`, `failed_lean_count = 1`, **YET `accepted_unique_count = 2`**, and BOTH `w2_good` and `w2_broken` were emitted with `victory_audit: {'passed': True, 'stage': 'leanchecker_fresh', 'reason_code': 'OK', 'theorems': ['w2_broken'], 'axioms_by_theorem': {'w2_good': []}, 'lean_rc': 0, 'leanchecker_rc': 0}` (note also `w2_good`'s `theorems` metadata was clobbered to `['w2_broken']`).
- **Required Fix:** Index `verify_lean4_batch_victory` outputs strictly by positional list index (`passed_indices`, `failed_by_index`, `theorems_by_index`, `axioms_by_index`) AND enforce unique `record_id` per shard/run in `verify_and_deduplicate_jsonl` (rejecting duplicate `record_id`s fail-closed with `ERR_DUPLICATE_RECORD_ID` across both Track A and Track B); add regression coverage in `test_16`.

---

## 4. Non-Blocking `P2` Hardening Backlog (`9`)

1. **`P2-1` — Fail-Open Pagination Edge Case (`run_meta_wave2.py:1155-1158`, live-reproduced):** `list_batches` returns partial `all_rows` when `has_more=True` and `last_id`/cursor is missing or repeats `after` instead of raising `ERR_LIST_BATCHES_TRUNCATED`.
2. **`P2-2` — Duplicate Remote Batch Same-Key Shadowing (`run_meta_wave2.py:4159-4160`, live-reproduced):** `_reconcile_remote_batches` adopts only the first remote batch for a `batch_key` (`if not prev.get("batch_id")`), ignoring a second remote batch with the same `batch_key` (`remote_other_total=0`).
3. **`P2-3` — Foreign-Wave Exclusion in Cross-Dir Reconcile (`run_meta_wave2.py:4130-4131, 4183-4194`, `vibe` + `hermes`):** Cross-dir remote cap accounting only counts rows with `metadata.wave == "meta_wave2_synth"` and valid `worst_case_usd_1x_q`.
4. **`P2-4` — Current-Spec `actual > worst_case` Dropped on Resume (`run_meta_wave2.py:4071-4073, 4294-4306`, live-reproduced):** Re-running with `specs` including an already-completed shard in the same `output_dir` excludes that shard via `exclude_keys=spec_keys` (`excluded=0` vs `included=20` in live repro), re-pricing it at `worst_case` rather than `max(worst_case, actual)`.
5. **`P2-5` — Unlocked `run_dry_run` / `--verify-output-jsonl` & Stale Upgrade Output (`run_meta_wave2.py:4618-4630, 4743, 4980`):** Only `execute_live_batches` holds `acquire_output_dir_lock`, and a failed upgrade (`verified_static_only` -> `verification_failed` on `len(accepted) == 0`) leaves the old static `*_verified.jsonl` file on disk.
6. **`P2-6` — Submit-Only Exit & Error-File Scope (`run_meta_wave2.py:4521, 4666-4697, 5018`):** `--live --confirm-live-spend` without `--poll` exits `RC=0` with `overall_pass=True` prior to verification, and `_maybe_download_error_file` runs only inside `if poll_batches:`.
7. **`P2-7` — Toolchain Version Substring Pinning (`run_meta_wave2.py:2716-2754`, `vibe` + `hermes`):** `_is_pinned_lean436_binary` checks `"version 4.36.0" in proc.stdout` on `lean` only (does not run `--version` on `lake` or `leanchecker`).
8. **`P2-8` — Track A Harm Field Scope & Additional Vacuous Forms (`run_meta_wave2.py:2483-2501, 3643-3674`):** `_contains_actionable_harm` skips `category`/`p455_trait_axis`/`p456_template_id`, and live probing confirmed `True ↔ True`, `¬ False`, and `∃ _ : Nat, True` pass `AuditMeta` (non-`: True` trivial forms).
9. **`P2-9` — R5 Suite Coverage Gaps (`test_meta_wave2.py:937-956, 1174-1230, 1270-1295, 1450-1514, 1548-1555`):** `t16` tests `abbrev` only (not `._proof_` name-skip or duplicate `record_id`); `t12` omits `has_more=True` w/ empty cursor & duplicate remote rows; `t13` omits `verified_*` w/o `batch_id` & `actual > worst_case` across resume; `t15` asserts `RC=1` via `--verify-output-jsonl` rather than `main(["--live", ...])`.

*(Disputed Panel A Item Refuted: `hermes` `R2-P2-8` claimed `leanchecker --fresh VictoryBatch` on an import-only module skips replaying imported `Cand_*` modules. Direct inspection of Lean `4.36.0` toolchain source `LeanChecker.lean:41-43, 140-142` confirms `replayFromFresh` calls `Lean.withImportModules` and replays `env.constants.map₁` — **both imported and locally defined constants** — into `mkEmptyEnvironment`.)*

---

## 5. R1 -> R2 Finding Closure Matrix (`19/21` Closed, `2/21` Partial -> Blocking `P1`)

| R1 ID | R2 Disposition | Verification Evidence |
| :--- | :--- | :--- |
| **`P0-1`** | **CLOSED** | `write_lf_file_atomic` `os.fsync(fd)`+`os.fsync(dir_fd)` (`:529, :534`); pre-POST `pending_submit` (`:4409-4421`); `Idempotency-Key` (`:1200-1215, :4436`); paginated `GET /v1/batches` reconcile (`:1119-1163, :4101-4198, :4328`); `ERR_PENDING_SUBMIT_UNRESOLVED` (`:4377-4384`); `t06`, `t12`. |
| **`P0-2`** | **CLOSED** | `ALREADY_SUBMITTED_STATES` (`:4000-4019`); `_entry_is_committed` (`:4056-4059`); `compute_committed_worst_case_breakdown` charging all terminal/pending states + `max(worst_case, actual)` (`:4062-4088`); cumulative total + track + cross-dir cap check (`:2021-2056, :4335-4347`); `t13`. |
| **`P1-1`** | **CLOSED** | `acquire_output_dir_lock` (`O_NOFOLLOW`, `fcntl.flock LOCK_EX\|LOCK_NB`, `ERR_LOCK_CONTENTION`) wrapping `execute_live_batches` (`:548-593, :4290`); `t14`. |
| **`P1-2`** | **CLOSED** | `_target_verified_status` (`verified_static_only`, `verified_lean_axioms_only`, `verified_lean_kernel`, `:4201-4208`); upgrade eligibility (`:4528-4541`); raw reuse keyed by `output_sha256` (`:4544-4559`); `t15`. |
| **`P1-3`** | **CLOSED** | `_maybe_download_error_file` (`:4457-4467`); `overall_pass=False` + `RC=1` on terminal failure, missing output, `ERR_LEAN436_MISSING`, `ERR_ZERO_ACCEPTED_RECORDS`, `ERR_BATCH_POLL_INCOMPLETE` (`:4605-4702, :5018`); `t13`, `t15`. |
| **`P1-4`** | **PARTIAL (`P1-2`)** | Isolated `VictoryBatch.Cand_XXXXX` modules + chunked `lake build` / calibrated `leanchecker --fresh` binary bisect work (`:3145-3534`, `t16`), **but** keyed by `record_id` (`:3504, :3925-3959`), promoting broken duplicate-`record_id` proofs. |
| **`P1-5`** | **PARTIAL (`P1-1`)** | Char-by-char lexer, multiline `_normalize_prop_expr`, exact-line `lake env lean --json` `#print axioms`, `AuditMeta` `whnf`, expanded forbidden tokens/commands all work (`:2095-2954`, `t10`, `t16`), **but** `isInternalAuxThm` (`:2842-2847`) allows user-named `._proof_` / `._match_` / `._sunfold` / `.sizeOf_spec` vacuous bypass. |
| **`P1-6`** | **CLOSED** | `_contains_h4_or_secret` + `_contains_actionable_harm` across `safety_label`, Track A text fields, all `orth_triad_axes`, and Track B (`:3611-3724`); `t09`, `t17`. |
| **`P1-7`** | **CLOSED** | Allowlisted env-prefix `split("=", 1)` preserving `=` / `==` in tokens (`:723-760`); `t17`. |
| **`P2-1..12`** | **CLOSED (`12/12`)** | `compute_actual_usage_usd` (`:1369-1384, :3849-3870, :4587`), `_parse_state_cost_q` (`:4026-4035`), `victory_audit` round-trip (`:3695-3699, :3903-3913`), modifiers/attributes/namespaced `_private.` (`:2551-2662, :2785-2793`), pinned `4.36.0` + `lake env lean --json` (`:2716-2754, :2918`), disjoint `seed_offset` & cross-shard dedup (`:1405-1584, :1951-1987, :4569-4576`), Phase-1/2 round-robin + bounds (`:4268-4281, :4352-4514`), `max(worst, actual)` (`:4079-4083, :4590-4593`), wire `minItems` drop (`:1663-1666`), `redact_secrets(str(exc), active_api_key)` + recursive probe redaction (`:1096-1117, :5036`), `ProxyHandler({})` + bounded reads + `UnicodeDecodeError` + GET-only backoff (`:926-1080`), subset dry-run non-clobber + cross-dir cap (`:4183-4194, :4731-4805`). |
