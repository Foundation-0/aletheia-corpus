# Blinded External Audit Report — `Foundation-0/wc-spec` Round 05 (`experiments/round_05_stage4_cispo_bbp/`, R2)

- **Target:** `Foundation-0/wc-spec` `origin/main@b815d13a05b08fdc072fb9857f12bec6892ba3c5` (`experiments/round_05_stage4_cispo_bbp/`, parent R1 commit `b16cec8223d51e5831a23b688dc70f1472bb2a13`, locked plan ancestor `d99bf97d857e9ac6dc6463d62877349b5924d56c`, `isPrivate=true` verified via `gh repo view`; `0` diff lines on `PREREGISTRATION.md` across `d99bf97d857e..b815d13a05b0`; `0` diff lines on `modal_raw.json` across `b16cec8223d5..b815d13a05b0`; `DIFF_R14=0` across `experiments/round_01..04/`, `experiments/convergence_wave_p393_p400/`, `src/`, `tests/`, and pre-existing `scripts/`, with only new `scripts/score_round5_stage4.py` added; `HEAD` at `$HOME/Projects/wc-spec` untouched at `b815d13a05b0`).
- **Audit Round:** `R2` (Cross-Architecture Zero-Trust Blinded External Closure Audit vs R1 `hermes` / `tencent/hy4`, `SOP-11` / `SOP-11b` / strict `H4` non-Claude ML domain, `$0` cloud credits, CPU-only / `0` local GPU usage).
- **Timestamp (UTC):** `2026-12-03T22:45Z`
- **External Auditor Harness / Model Provenance:**
  - **`qwen` / `qwen4-max`** (`$0` subscription credits, `0` Claude per `H4`) invoked via `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope systems --cwd $HOME/.cache/aletheia-snaps/wc_spec_r05_r2_audit/r2 --prompt $HOME/.cache/aletheia-snaps/wc_spec_r05_r2_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/wc_spec_r05_r2_audit/EXT_R2.log --timeout 1000` (dispatches `qwen -m qwen4-max --approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 1000s ... -o stream-json`, with `<=500`-line slice manifest and `chmod -R a-w` RO snapshot isolation).
  - **Outcome:** `ext_worker_run` **`rc=0`**, `elapsed=607.3s` (`duration_ms=606542`), `num_turns=46`, `models={'qwen4-max': 93}`, `session_id=0090084f-9389-4877-8801-fec4cf1b3ee8`, `90` strictly read-only tool calls (`53 read_file`, `34 grep_search`, `3 glob`, `0` errors), `usage={input_tokens: 6686943, output_tokens: 59044, cache_read_input_tokens: 6281409, total_tokens: 6745987}`, `homing=UNCERTAIN p_fail=0.34 score=+0.31 (0.2ms)`; blinded prompt (`50` lines, `7,804` B, `sha256:417b8455b6d645c73300ede93d3861c866c25e534e9b3503dd4e356cf81b9e3c`, `0` model/vendor/tier/CLI/worker names or host paths); raw log (`274,768` B, `sha256:abe0d942b3c3395dd069bb83af6a65c823146b05e60ddd0799c8d58157edbcdf`); verbatim extracted critique archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WC_SPEC_R05_R2_QWEN.md` (`43` lines, `16,505` B, `sha256:9a1be52801856ab0a4fec4f7aeb9c109b559f5859e2ba3592557b2deacf2ad5c`, `aletheia audit-check --safety-scan --include-host-hygiene` `0` findings); snapshot parity `PRE_RO_SNAP_PARITY_RC=0` and `POST_RO_SNAP_PARITY_RC=0`, `PYCACHE=0`, snapshot + `/tmp` clone deleted and `rmdir` run -> **`SNAP_GONE=1`**.
- **Audit Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 14`** — **ALL `9/9` R1 findings CLOSED**: `2/2 P1 + 7/7 P2`, `0` new P0/P1 defects; `[BLINDED PASS]` signpost posted on `Foundation-0/wc-spec#1`).
  - Blinded `qwen` / `qwen4-max` independently returned **`VERDICT: PASS`** (**`COUNTS: P0=0 | P1=0 | P2=12`**), confirming all `9/9` prior-round items closed (`P1-1`, `P1-2`, `P2-1..7`) and identifying `12` valid non-blocking `[P2]` hardening refinements.
  - Independent router deterministic verification confirmed **`0` `P0`/`P1` defects** (`verify.py --live-lean` `198/198` CPU Lean `4.36.0` + `leanchecker --fresh RC=0` + `P385` zero-escape + `32/32` R5 controls, `score_round5_stage4.py --live-lean` `198/198` `parity_100pct=true`, `3x -I -B` bit-identical across all 3 scripts, `6/6` R01–R05 verifiers & `6/6` test suites PASS, `aletheia mutate` `133/133 = 100.0%` on `verify.py`, `aletheia audit-check` `0` findings incl. `r4=2/2` & `--prereg-check PASS`, `SHA256SUMS 3/3 OK`), verified all `12` external `[P2]` findings, and added `2` router `[P2]` findings (`P2-13`: 39-char `preregistration_commit` typo missing digit `5` in `score_round5_stage4.py:45`, `results.json:1870`, `REPORT.md:5`; `P2-14`: `score_round5_stage4.py` `43/144 = 29.86%` mutation kill rate under `test_round5.py`).

---

## 1. Audited Target SHA-256 Manifest (`Foundation-0/wc-spec@b815d13a05b0`)

| File (`Foundation-0/wc-spec@b815d13a05b0`) | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `experiments/round_05_stage4_cispo_bbp/PREREGISTRATION.md` | 60 | 12,797 | `7c8090309e0f2ebd08b186b89511e161129ec31314de000f473024e9384606de` |
| `experiments/round_05_stage4_cispo_bbp/REPORT.md` | 109 | 24,264 | `154fd910e984288ddd23e3bf8faa16efa8b8d923f12ebfc84dc6da6177d48cb7` |
| `experiments/round_05_stage4_cispo_bbp/SHA256SUMS` | 3 | 245 | `21dc69d85df486c09f0a564e2fd1e729684b76f43eb428b495ac37fa84d15dcd` |
| `experiments/round_05_stage4_cispo_bbp/results.json` | 2,038 | 55,053 | `aab2e9265d9ca1234672324a0048a90f9c607b774bbb78312222a000bcf04849` |
| `experiments/round_05_stage4_cispo_bbp/modal_raw.json` | 9,479 | 428,043 | `9c54742cc30f30c379dbfe85aeb42dca4813911af9782fd4bee475fe26908b9e` |
| `experiments/round_05_stage4_cispo_bbp/modal_round5_h200.py` | 3,558 | 175,018 | `0cc35b8a1a3e585cc96ff873927b65c0f5f1cf5493d21d4bb6674c8e8db08e96` |
| `experiments/round_05_stage4_cispo_bbp/verify.py` | 1,071 | 53,550 | `64a3d82e5c3e30d20d15f7a6a1573752e2ff9b7b3b0617bcabe33e9d2e1953ad` |
| `experiments/round_05_stage4_cispo_bbp/test_round5.py` | 995 | 54,614 | `9501cdf35396c1c8c0122077e4d5525f44cef68191c7b49b3c6591e5cdb8ff99` |
| `scripts/score_round5_stage4.py` | 1,004 | 53,168 | `479e9b21824080d6e4e5b892e3e2d152cf816fd0215d4ca15065325d3c2ee725` |
| `simulated_submission/submission_ft_lean.yaml` | 84 | 6,398 | `f23b484e4e87d424a79a5660e1aaf46f35128aff66f6e38a5f203baa213de4e3` |
| `experiments/INDEX.md` | 15 | 8,453 | `4d6cd1532f7795090d9ea9f25622cb019a455cb3f2196df86855be7cce794d73` |
| `README.md` | 110 | 13,071 | `672fb4ade8ccdf78afd19a3a1571cbee7e0d3d7b17301c1d7ffb7145da108340` |
| **Snapshot & Integrity Parity** | — | — | `sha256sum -c SHA256SUMS` **`3/3 OK`**, `DIFF_R14=0`, `WEIGHTS=0`, `PYCACHE=0`, `PRE/POST_RO_SNAP_PARITY_RC=0`, `SNAP_GONE=1` |

---

## 2. R1 Closure Verification Matrix (`2/2 P1 + 7/7 P2 = 9/9 CLOSED`)

| R1 ID | R1 Defect Summary | Verified R2 Remediation Evidence | Status |
|---|---|---|---|
| **R1 P1-1** | Fail-open `verify.py` (unparsed `modal_raw.json`, vacuous `G1/G3`, missing scorer/replay script) | Committed `scripts/score_round5_stage4.py` (`derive_from_modal_raw` + `--live-lean` via `AletheiaPureInitAdapter`/`Lean4Oracle` + `audit_pure_init_zero_escape` + `lake build R5Proofs` + `lake env leanchecker --fresh R5Proofs`, fail-closed on missing tools or errors); `verify.py:416-457` parses `modal_raw.json` via `strict_json_loads` (`:968`), enforces `strict_json_eq` across all `15` `MODAL_RAW_PARITY_KEYS` + `runtime_modal`, enforces `tot_rep > 0` (`:274,295`) & `len(lc_fails) == 0` (`:298`) & `== 198` (`:448`), verifies `SHA256SUMS` (`:620-636`), expands `validate_doc_parity` (`:648-715`) and `32/32` R5 negative controls (`:727-847`, incl. `R5-25..32` for vacuous `G1`/`G3`, forged `leanchecker_failures`, raw parity drift). | **CLOSED** |
| **R1 P1-2** | Undisclosed prereg deviations & Container-1 carry-forward telemetry (`+ 1,214` unbacked BOS claim) | `PREREGISTRATION.md` & `modal_raw.json` unchanged (`0` diff); explicit §4 ledger in `REPORT.md:81-92` & structured `preregistration_deviations` (`DEV-01`..`DEV-03`) + `two_container_provenance` in `results.json:1871-1890,1995-2037`, generated by `score_round5_stage4.py:559-633` and checked by `verify.py:460-475` (`952` stepped vs `960` split, `5` `skipped_long`, `3` tail, `7` C1 + `2` C2 BBP ckpts, `tokens_trained=0` C1, `bos_audit` C2-only `776/776`); unbacked `1,214` claim removed & banned (`verify.py:703`, `test_round5.py:509,829-831`). | **CLOSED** |
| **R1 P2-1** | `build_round5_splits` checked 3-way instead of 4-way split disjointness | `modal_round5_h200.py:452,587-608` accepts `eval_task_ids` and verifies all `6` pairwise intersections across `(SFT, CISPO, Val, Eval)`; offline `score_round5_stage4.py:459-460` checks `val_summary` vs `all_ids` (see New Finding `P2-1` on offline depth); tested at `test_round5.py:981-988`. | **CLOSED** |
| **R1 P2-2** | `G2` scanned 2 of 6 shards & omitted line-count equality | `modal_round5_h200.py:334-420` SHA/byte/content-scans all `6/6` shards, enforces `cnt != expected_lines` & component SFT sum == `stage4_combined_sft.jsonl`; `score_round5_stage4.py:418-424` enforces `comp_sum == comb_lines` & `rows_scanned == comb_lines + train_task_lines` (`3317`); tested at `test_round5.py:968-979`. | **CLOSED** |
| **R1 P2-3** | Non-monotonic CISPO dips smoothed as `"climbed cleanly"` | `REPORT.md:70` explicitly reports `0.51%` (step 4) and `2.63%` (step 7) dips; `verify.py:704` bans `"climbed cleanly"` and `:696-697` requires both dip percentages (`test_round5.py:832-834`). | **CLOSED** |
| **R1 P2-4** | Compressed Riccati `54` sentinel vs `73` `VERIFIED_EARLY_HALT` phrasing | `REPORT.md:74` & `results.json:1955-1968` clarify `54 k=1 early-halt sentinels + 19 Turn-2 solved at k=2 = 73 VERIFIED_EARLY_HALT`; `score_round5_stage4.py:493-497` & `verify.py:698` enforce exact arithmetic & phrasing. | **CLOSED** |
| **R1 P2-5** | `simulated_submission/submission_ft_lean.yaml` remained pinned to Round-03 | `submission_ft_lean.yaml:63,76-84` retains `final_review: false` & `submission_stage: "simulated-round03-stage3"` while `notes`, `limitations`, and `extra.round05_status` honestly explain Round-05 `G5`/`G9` failures (`verify.py:709-715`). | **CLOSED** |
| **R1 P2-6** | Partial `HOST_PATH_RE` scope in `verify.py` | `verify.py:68-75,639-645,882-891,1018-1032` expands `HOST_PATH_RE` to POSIX home/user/root/workspace prefixes and scans all `12` files (`6` bundle + `REPORT`/`INDEX`/`README`/`yaml` + both JSONs; `aletheia audit-check` `0` findings across all `131` repo files; see `P2-8` for Windows backslash nit). | **CLOSED** |
| **R1 P2-7** | `eta_cap * 1.001` slack & unpinned `r5_selfchecks_local` counts | `verify.py:334,348` enforces strict `max_eta_post <= eta_cap` (zero slack, verified by `R5-30` at `:791-795`), and `check_live_r5_summary` (`:894-930`) binds `r5_selfchecks_local` (`14/3/18/6/7`, `fp=0`) to live suites via `strict_json_eq`. | **CLOSED** |

---

## 3. Independent Router Deterministic Verification Receipts (CPU-Only)

All host checks ran against a fresh clone of `Foundation-0/wc-spec@b815d13a05b08fdc072fb9857f12bec6892ba3c5` under `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1` (`0` local GPU usage; `$HOME/Projects/wc-spec` untouched):

- **Live Lean `4.36.0` + `leanchecker --fresh` + `P385` Replay:**
  - `verify.py --live-lean`: **`RC=0`** (`wall_s=74.760s`), `proofs_verified=198`, `modal_raw_verified=true`, `r5_negative_controls: 32/32` (`all_passed=true`), `live_r5_suites: {lean_oracle: 14/14, kernel_tripwires: 3/3, zero_escape: 18/18, goodhart: 6/6, antidoom: 7/7}`, `sha256sums_verified: [PREREGISTRATION.md, modal_raw.json, results.json]`, `kill_gates: 8/10 PASS + honest G5 FAIL + G9 FAIL_SPEND`.
  - `scripts/score_round5_stage4.py --live-lean`: **`RC=0`**, `live_lean_replayed=true`, `total_solved_proofs=198`, `local_lean_passed=198`, `leanchecker_used=true`, `leanchecker_passed=198`, `leanchecker_failures=[]`, `local_zero_escape_passed=198`, `local_forbidden_axioms_total=0`, `local_solved_grind_hits=0`, `observed_axioms_local={propext: 198, Quot.sound: 188}`, `parity_100pct=true`, `results_bytes=55053`, `results_sha256=aab2e9265d9ca1234672324a0048a90f9c607b774bbb78312222a000bcf04849`.
- **`3x -I -B` Bit-Identical Parity (`$HOME/.venvs/aletheia-gpu/bin/python3` across `-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `experiments/round_05_stage4_cispo_bbp/verify.py`: **`RC=0/0/0`**, **BIT-IDENTICAL** (`2,014` B, `sha256:bf405da46e44b40eebb1867d9380b5e36ff3c7c00b0840187131b850b1020e66`).
  - `experiments/round_05_stage4_cispo_bbp/test_round5.py`: **`RC=0/0/0`**, **BIT-IDENTICAL** (`7/7` tests OK, `0` skipped, `0` bare `assert`s, `0` B, `sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`).
  - `scripts/score_round5_stage4.py`: **`RC=0/0/0`**, **BIT-IDENTICAL** (`1,532` B, `sha256:7599069d6a92b3cc104e0d16c8068a71eee6459aa03ff4da6b7ea6392af2c7f2`).
  - `experiments/round_05_stage4_cispo_bbp/modal_round5_h200.py --cpu-selftest`: **`RC=0`**, `status="PASS"`, `svd_qr_max_err=1.705e-13`, `r5_zero_escape=18/18`, `r5_goodhart=6/6`, `r5_antidoom=7/7`.
  - `scripts/check_submission_readiness.py`: **`RC=0`**, `passed=true`, `errors=[]`, `files_checked=131`, `total_bytes=3345984`, `weights_in_git=0`.
  - All `6/6` R01–R05 verifiers (`round_01`, `round_02`, `round_02_scale_ladder`, `round_03_gemma31b_stage3`, `round_04_t2_recovery`, `round_05_stage4_cispo_bbp`) **`RC=0`**; all `6/6` unit suites (`test_spec_v1.py`, `test_spec_synth_v2.py`, `test_spec_converge_v3.py`, `test_spec_portal_harden.py`, `test_round4_t2_recovery.py`, `test_round5.py`) **`RC=0`**.
- **`aletheia mutate` (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia mutate ... --workers 4 --timeout 20 --max-mutants 0 --json`):**
  - `experiments/round_05_stage4_cispo_bbp/verify.py`: **`PASS` (`133/133 = 100.0%` killed, `0` survived, `null_mutant="passed"`, `truncated=false`)**.
  - `scripts/score_round5_stage4.py` (under `test_round5.py`): `43/144 = 29.86%` killed (`101` survived — logged as `P2-14`, non-blocking since `verify.py` carries `133/133` `100%` guard coverage).
- **`aletheia audit-check` & `SHA256SUMS`:**
  - `experiments/round_05_stage4_cispo_bbp` (`--safety-scan --include-host-hygiene --strict-ancestors --prereg-check --plan-commit d99bf97d857e9ac6dc6463d62877349b5924d56c --data-commit b815d13a05b08fdc072fb9857f12bec6892ba3c5 --scripts .../verify.py .../test_round5.py`): **`PASS` (`0` findings, `r4=2/2`, `prereg_check.passed=true`, `ancestor_permissions.passed=true`, `PYCACHE=0`, `bare_assert=0`)**.
  - Full repo (`131` files / `136` safety-scanned) `--safety-scan --include-host-hygiene --strict-ancestors`: **`PASS` (`0` findings)**.
  - `sha256sum -c SHA256SUMS`: **`3/3 OK`**.

---

## 4. Enumerated R2 Findings (`0` P0, `0` P1, `14` P2 Non-Blocking)

### `[P0]` Critical — None
Zero fabricated metrics, zero test leakage, zero Lean kernel/axiom/zero-escape breaches (`198/198` `leanchecker --fresh RC=0`), zero H200 measurement tampering (`modal_raw.json` & `PREREGISTRATION.md` untouched), and zero secret, host-path, or weight leaks.

### `[P1]` Significant — None
All `2/2` R1 `[P1]` findings (`P1-1`, `P1-2`) and all `7/7` R1 `[P2]` findings (`P2-1..7`) verified CLOSED with zero newly introduced P0/P1 defects.

### `[P2]` Minor / Hardening (`14` Non-Blocking Items: `12` External + `2` Router)

1. **`P2-1` (External #1 — Partial offline Eval-disjointness check in `score_round5_stage4.py:459-460` & `REPORT.md:56`):** Offline scorer checks only `set(pb_raw.get("val_summary", {}).get("passed_task_ids", []))` against `all_ids` (using soft `.get` defaults and covering the `9` passed Val IDs rather than all `30` Val / `960` SFT / `28` CISPO IDs, since `modal_raw.json` omits full split ID lists). All `9` committed IDs are verified `s4_*`.
2. **`P2-2` (External #2 — Unbound `phase_b_online_cispo` subcounts in `score_round5_stage4.py:435-438,546`):** `online_rollout_stats` (`28*4=112`, `12+15+1=28`, `31+76+5=112`) and `sft_by_tier` (`sum == sft_count`) are copied without arithmetic cross-checks; committed `modal_raw.json:8743-8758` sums are exact.
3. **`P2-3` (External #3 — Partial field binding in `verify.py:460-476`):** `validate_prereg_deviation_ledger` binds `len(devs)==3`, IDs, and `4` scalar provenance fields without cross-checking `container1_carried_bbp_steps` / `container2_live_reverified_bbp_steps` against `g10_bbp_telemetry.checkpoints[].source` (committed values match `modal_raw.json`).
4. **`P2-4` (External #4 — Missing `source` tag on latent step-80 fallback in `modal_round5_h200.py:1849`):** Fallback dict `{**(live_bbp_80 or {...})}` omits `"source"`, and `score_round5_stage4.py:576-577` filters by exact tag without asserting `len(c1)+len(c2)==num_checkpoints`; committed `modal_raw.json:7838` used live `live_reloaded_saved_adapter`.
5. **`P2-5` (External #5 — Vacuous `sft_diag_exact_match=True` when diag skipped — `score_round5_stage4.py:816`, `results.json:701`):** Hardcodes `True` even though `checkpoint_selection.sft_diag_pass1_post_selection.ran == false` (`sft_fallback` selected); no gate consumes it.
6. **`P2-6` (External #6 — Undisclosed `< 3500.0` vs `< 3,600s` SFT-diag wall gate — `modal_round5_h200.py:2637` vs `PREREGISTRATION.md:39`):** Unexercised because `sft_fallback` was selected.
7. **`P2-7` (External #7 — Stale line citation `modal_round5_h200.py:1582` in `REPORT.md:75,88`, `results.json:1879`, `score_round5_stage4.py:591`):** Line `1582` is now `_generate_tier_bucketed`'s closing signature line after earlier file additions; restored `bs = 8` is at `:1615`.
8. **`P2-8` (External #8 — Double-escaped Windows regex in `verify.py:74`):** Raw string `r"[A-Za-z]:\\\\Users\\\\"` compiles to two literal backslashes (matches JSON-escaped paths, misses single-backslash Markdown/Python text); `0` Windows paths exist in repo.
9. **`P2-9` (External #9 — Symlink & `O_NOFOLLOW` gap in `verify.py:850-868,964-971`):** `scan_repo_hygiene` uses `followlinks=False` for dirs without rejecting file symlinks or using `O_NOFOLLOW` (unlike `check_submission_readiness.py:104-105`); repo has `0` symlinks (`audit-check symlink_count=0`).
10. **`P2-10` (External #10 — Unpinned R03/R04 baseline digests & partial `G10` in-code checks — `verify.py:385-390,870-880,983-984`):** Baseline R03/R04 files lack SHA-256 pinning inside `verify.py`, and external CLI/process checks (`round_01..04/` diff, `mutate`, `audit-check`, `check_submission_readiness.py`) live outside `rederive_kill_gates` (verified independently in §3).
11. **`P2-11` (External #11 — Silent early return if `src/wc_spec` missing in `test_round5.py:888-890`):** Early `return` without `skipTest` when `REPO_ROOT/src/wc_spec` is absent (present in repo, so all assertions ran live; `0` bare `assert`s or skip decorators anywhere).
12. **`P2-12` (External #12 — `KeyError`/`TypeError` escapes & soft `.get` default in `verify.py:235-249,508,905`):** Direct dict indexing in `rederive_kill_gates`/`validate_results_dict` raises raw `KeyError`/`TypeError` instead of `VerifyError`, and `check_live_r5_summary:905` uses `ad.get("false_positives", 0)`.
13. **`P2-13` (Router — 39-char `preregistration_commit` typo missing digit `5` in `scripts/score_round5_stage4.py:45`, `results.json:1870`, `REPORT.md:5`):** Records `"d99bf97d857e9ac6dc6463d62877349b924d56c"` (`39` chars) instead of the actual 40-char git SHA `"d99bf97d857e9ac6dc6463d62877349b5924d56c"` (missing `5` in `...b5924...`), causing `aletheia audit-check --prereg-check --plan-commit` to fail ref resolution if copied verbatim (`PREREGISTRATION.md` SHA-256 `7c809030...`, `REPORT.md:83` `d99bf97d857e`, and true git ancestor `d99bf97d857e9ac6dc6463d62877349b5924d56c < b815d13a05b0` are all verified PASS).
14. **`P2-14` (Router — Low `aletheia mutate` kill rate on `scripts/score_round5_stage4.py` (`43/144 = 29.86%`) under `test_round5.py`):** While `verify.py` kills **`133/133` (`100.0%`)**, `test_round5.py` lacks direct negative-control unit tests targeting `score_round5_stage4.py`'s internal `require` guards, and `score_round5_stage4.py:891-892` copies `local_lean_parity` unvalidated when invoked without `--live-lean`.

---

## 5. Final Verification Matrix

| Dimension | Verdict | Evidence Summary |
|---|---|---|
| R1 Closure (`9/9`) & Blinded R2 Cross-Arch (`qwen4-max`) | **PASS (`0 P0 \| 0 P1 \| 14 P2`)** | `qwen4-max` (`rc=0`, `607.3s`, `46` turns, `90` RO tools) confirmed all `2/2 P1 + 7/7 P2` CLOSED and returned `PASS (0\|0\|12)`; Router added `2` non-blocking `[P2]` items (`P2-13`, `P2-14`). |
| Live Lean `4.36.0`, `leanchecker`, & Zero-Leak (`G1–G3`) | **PASS** | `verify.py --live-lean` & `score_round5_stage4.py --live-lean` independently replayed **`198/198`** proofs (`leanchecker --fresh RC=0`, `198/198` `P385` zero-escape, `0` forbidden axioms, `0` `grind`, `100.0%` exact task-ID parity), `32/32` R5 negative controls, live R5 suites (`18/18 + 14/14 + 6/6 + 7/7 + 3/3`). |
| Determinism, Mutation, & Repo Hygiene | **PASS** | `3x -I -B` bit-identical across `verify.py` (`bf405da4...`), `test_round5.py` (`7/7` OK), and `score_round5_stage4.py` (`7599069d...`); `aletheia mutate` **`133/133` (`100.0%`)** on `verify.py`; `aletheia audit-check` `0` findings (`r4=2/2`, `--prereg-check PASS`, `131`-file repo `0` findings); R01–R05 `6/6` + `6/6` suites & `check_submission_readiness.py` PASS; `SHA256SUMS 3/3 OK`, `DIFF_R14=0`, `WEIGHTS=0`, `PYCACHE=0`, `SNAP_GONE=1`. |
