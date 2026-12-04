# Blinded Cross-Architecture R2 Audit Report — `EXP-UFO-GAUGE-RANK-STEELMAN` (`$HOME/Projects/expedition/studies/ufo_gauge_rank_steelman/`)

- **Study Target:** `EXP-UFO-GAUGE-RANK-STEELMAN` (`$HOME/Projects/expedition/studies/ufo_gauge_rank_steelman/`, `12` manifest-covered files incl. `SHA256SUMS`, `52,864` lines / `1,383,674` bytes total)
- **Canonical Verdict Audited:** `STAGE1_VERDICT.json` (`sha256:fa9b78796faf912c97988b6fcf8e6d579f229caba93461b220e2941fc2eaabc7`, `payload_sha256:31aec160b1912705786859c9c64780af683b06333ce3bf0648456d7911ffb812`, `certificate_sha256:440ec0b2be07793dd588e4cc878ceb8c40ccea05a3c84c2b45bdf451c63bb861`, `SHA256SUMS:bcf7e7fcafca4e51d6188d47ca6eee3f4daebe48a25da812944a4826efb1b1c4`)
- **Audit Round:** `R2` (`SOP-11` Cross-Architecture Blinded External Audit vs R1 `qwen`/`qwen4-max`; strict `H4` zero-Claude enforcement; CPU-only offline replay over immutable H100 `results/sweep_raw.json`, `0` local GPU usage, `0` Modal CLI/GPU launches, `$0.00` marginal cloud credits)
- **Timestamp (UTC):** `2026-12-04T09:53Z`
- **External Auditor Harness / Model Provenance:**
  - **CLI / Model:** `hermes` / `tencent/hy4` (Nous Portal flat-rate Tier-1 subscription; `0` Claude `H4`, cross-architecture vs R1 `qwen`/`qwen4-max`), launched via `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model tencent/hy4 --scope systems --cwd $HOME/.cache/aletheia-snaps/ufo_steelman_audit/r2 --prompt $HOME/.cache/aletheia-snaps/ufo_steelman_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/ufo_steelman_audit/hermes_r2.log --timeout 1200`.
  - **External Outcome:** `rc=0`, `elapsed=1079.3s`, `homing=ORBITING p_fail=0.18 score=+0.64 (0.2ms)`, `session_id=local-b694aa637885ad605d89ff750bde7d3351d1398c589eed6f2ee952641c597daa`, raw log `10,195` B (`71` lines, `sha256:8541e21b5603a8dd4bb286d1d642a2c7f5614191cdde3a57c48ab9d6a81352a6`).
  - **Blinded Prompt Provenance:** `PROMPT_R2.md` (`52` lines, `6,841` B, `sha256:d6faf28ab6d1e7d95e8a51e03ffe74f6868a973d644b90e149c6e8e2f8b1eb5c`; `0` model/vendor/tier/CLI names, `0` mentions of R1 or prior fixes, `0` hints to pass, `aletheia audit-check --safety-scan --include-host-hygiene` `PASS` with `0` findings).
  - **Snapshot Isolation & Cleanup:** `r2/` staged `chmod -R a-w` (`12` files, `0` `__pycache__`, `0` weights/secrets); post-run `sha256sum -c SHA256SUMS` `11/11 OK`, `snap_files=12`, `snap_pycache=0`; temporary snapshot tree deleted and parent directory removed post-verdict.
- **Final Audit Verdict:** **`PASS`** — **`P0: 0 | P1: 0 | P2: 3`**
  - Blinded external `hermes` / `tencent/hy4` returned **`VERDICT: PASS`** (`COUNTS: P0=0 | P1=0 | P2=3`).
  - Independent host verification confirmed all deterministic gates pass (`SHA256SUMS` `11/11 OK`, `--cpu-selftest` `PASS`, `3x -I` bit-identical `PASS` on `verify_ufo_steelman.py --check` & `test_ufo_steelman.py`, `aletheia audit-check` `PASS` on study directory and `UPSTREAM_PR_DRAFT.md`, `aletheia mutate --guards require` `108/108 (100.0%)` killed on `verify_ufo_steelman.py`) and directly confirmed the three external `P2` documentation/notation findings (`P2-1` confirmed at `UPSTREAM_PR_DRAFT.md:68` vs `exact_operators.py:66` and `ufo_steelman_engine.py:880,998`). Zero `P0` or `P1` defects remain.

---

## 1. Audited File Manifest (`$HOME/Projects/expedition/studies/ufo_gauge_rank_steelman/`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `MODAL_SPEND_RECEIPT.json` | 23 | 790 | `7027e9794125ad74fa60c75e8315d425c06c79440bca1604a95419a24f039792` |
| `PREREGISTRATION.json` | 331 | 9,009 | `e636fe24aefe382b639c8d75c665ec6b37929feb3c2aae6ff2c6cbc5136a593f` |
| `STAGE1_REPORT.md` | 47 | 6,128 | `91b10d8bb0d5d1c9b682b231cf938c7b48d8febc61cd7b2f57f4b66dd9210a98` |
| `STAGE1_VERDICT.json` | 769 | 25,428 | `fa9b78796faf912c97988b6fcf8e6d579f229caba93461b220e2941fc2eaabc7` |
| `UPSTREAM_PR_DRAFT.md` | 112 | 15,594 | `2c018dd010a1e82357dec2937abfa520413f6925c78992a786d69e7b57120a7c` |
| `exact_operators.py` | 740 | 35,274 | `1eeb048d9506ec02eb8421dcdad9ff8ce8663cca588657589e08c70749ecaec4` |
| `modal_sweep.py` | 295 | 11,608 | `50f3b80ee706c437f9d76b9ec8fccc614a69d934865d66d587795342c401caeb` |
| `test_ufo_steelman.py` | 580 | 29,124 | `ff2b90f671f104baaca98a20eb8d54a19d8b0d3d03b95a390064ed50f2ee6d1b` |
| `ufo_steelman_engine.py` | 1,656 | 76,846 | `386ba3fb8aaaf536d4a60789c87d4e64d86bb99111d291082dd316d374fbc26c` |
| `verify_ufo_steelman.py` | 1,049 | 56,068 | `c3473f51f60c31904e76fffaf25ba65bc2ed9497d1e9c84423517041165b9887` |
| `results/sweep_raw.json` | 47,251 | 1,116,851 | `891310028cc637024275a89c95665cca1e3b44a3459ee70a1869d41343b0bbec` |
| `SHA256SUMS` | 11 | 954 | `bcf7e7fcafca4e51d6188d47ca6eee3f4daebe48a25da812944a4826efb1b1c4` |

---

## 2. Independent Deterministic Host Verification Receipts (`0` GPU, `0` Modal Calls)

All deterministic gates executed offline on CPU (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) via `$HOME/.venvs/aletheia-gpu/bin/python3`:

1. **`SHA256SUMS` & Receipt Check:**
   - `sha256sum -c SHA256SUMS`: **`11/11 OK`**; `sha256sum SHA256SUMS` = `bcf7e7fcafca4e51d6188d47ca6eee3f4daebe48a25da812944a4826efb1b1c4`.
   - `MODAL_SPEND_RECEIPT.json`: `active_containers_post_teardown = 0`, `teardown_verified_zero = true`, `within_hard_cap = true` (`estimated_usd = 4.3623`, `conservative_usd = 4.9698` <= `hard_cap_usd = 5.0`), `prereg_sha256` and `raw_results_sha256` match disk artifacts. (`0` live Modal CLI calls executed per R2 constraints.)
2. **`ufo_steelman_engine.py --cpu-selftest`:**
   - `PYTHONPATH=. $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ufo_steelman_engine.py --cpu-selftest`: **`PASS`** (`cpu_selftest_passed: true`, `elapsed_s: 5.27`, `intra_sparse_vs_dense_fwd_max_abs_diff: 4.470348358154297e-08`, `intra_sparse_vs_dense_diff: 0.0`, `max_logit_diff: 9.5367431640625e-07`, `max_sdpa_diff: 7.748603820800781e-07`, `adamw_3step_diff: 5.820766091346741e-07`, `svd_vs_exact_diff: 1.4901161193847656e-08`, `updates0_frozen_exact: true`, `gl_logit_max_drift_fp64: 0.0`, `o2_proj_drift: 0.0`, `o2_raw_axis_cos: 0.6`).
3. **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONPATH=.`):**
   - `verify_ufo_steelman.py --check`: **`3/3` BIT-IDENTICAL PASS** (`rc=0/0/0`, stdout `sha256:fb4bea0c9285fca75269401242b90097edc294df94ff4f22a29ef84aa61c36aa`, `valid=true`, `integrity_pass=true`, `offline_r5_passed=19`, `payload_sha256=31aec160b1912705786859c9c64780af683b06333ce3bf0648456d7911ffb812`, `certificate_sha256=440ec0b2be07793dd588e4cc878ceb8c40ccea05a3c84c2b45bdf451c63bb861`).
   - `test_ufo_steelman.py`: **`3/3` PASS** (`Ran 5 tests in 0.282s–0.284s`, `OK`, `rc=0/0/0`, `0` warnings under `-W error`).
4. **`aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors`:**
   - Study directory (`--scripts test_ufo_steelman.py`): **`PASS` (`rc=0`)** — `files_scanned=12`, `py_files_scanned=5`, `json_files_scanned=4`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `syntax_error_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`, `json_error_count=0`, `ancestor_permission_findings_count=0`, `safety_findings_count=0`, `path_findings_count=0`, `r4_scripts_passed=1/1`. *(Note: passing bare `verify_ufo_steelman.py` without `--check` to `--scripts` exits `rc=2` because CLI requires `--check` or `--write`; `verify_ufo_steelman.py --check` was verified `3/3` bit-identical across all 3 `-I` modes above.)*
   - `UPSTREAM_PR_DRAFT.md` (`--safety-scan --include-host-hygiene`): **`PASS` (`rc=0`, `0` findings)**.
5. **`aletheia mutate` (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia mutate ...`):**
   - `verify_ufo_steelman.py --work-root ... --add-cwd --guards require --max-mutants 0 --workers 4 --test-cmd "$HOME/.venvs/aletheia-gpu/bin/python3 -B test_ufo_steelman.py"`: **`PASS` — `108/108 (100.0%)` killed, `0` survivors** (`null_mutant="passed"`, `truncated=false`).
   - Additional exploratory check on `exact_operators.py --guards require_ok`: `33/102 (32.35%)` killed against `test_ufo_steelman.py` (`69` internal exact-Q proof-invariant `require_ok` checks inside `verify_xt04..xt06` / numeric domain helpers not exercised with failing inputs by `test_ufo_steelman.py`).

---

## 3. Host Cross-Check of External Findings (`P2=3`, `P0=0`, `P1=0`)

1. **`P2-1` (`UPSTREAM_PR_DRAFT.md:68` missing `0.5` factor in $S_{\text{epi}}(C)$ prose formula) — CONFIRMED (Genuine Minor Documentation Typo):**
   - `UPSTREAM_PR_DRAFT.md:68` writes `$S_{\text{epi}}(C) = \log_2 \det(I + \eta C / \operatorname{tr}(C))$`, omitting the `1/2` coding-rate prefactor.
   - Confirmed directly against `exact_operators.py:63-66` (`0.5 * rf * math.log2(1.0 + e / rf)`), `ufo_steelman_engine.py:879-880` (`sum(log(diag(chol))) / log(2) = 0.5 * log2 det(gram + I)`), `ufo_steelman_engine.py:998` (`0.5 * torch.log2(1.0 + EPIJEPA_ETA * evals).sum(dim=-1)`), and `STAGE1_VERDICT.json:356` (`r5_wrong_sign_hinge` `mean_final_mlp_s_epi = 1.7785 >= 0.5 * log2(11) = 1.7297`). Non-blocking (`UPSTREAM_PR_DRAFT.md:3` is a local draft, and all committed code/tables consistently use the `0.5` factor).
2. **`P2-2` (`STAGE1_REPORT.md:4` / `STAGE1_VERDICT.json:459` XT-05 headline verdict word & subset exploratory note) — CONFIRMED (Minor Clarity/Labeling):**
   - `STAGE1_REPORT.md:3-4` discloses `KG3_XT05=False` and `XT-05 AUROC=0.8262 (pre-80%=0.7649)`, and `STAGE1_VERDICT.json:452,718-721` discloses that the lead-time cutoffs (`C_GS>=0.45`, `BBP>=15.0`) are exploratory, while omitting an explicit `FALSIFIED`/`PARTIAL` keyword and subset exploratory tag on line 4. Non-blocking.
3. **`P2-3` (`UPSTREAM_PR_DRAFT.md:10,58,110` FP32 selftest metrics not persisted in static artifacts) — CONFIRMED & LIVE-VERIFIED ON HOST:**
   - The external auditor correctly noted `max_abs_diff = 4.47e-8` and `0.0` scalar loss diff are runtime outputs of `run_cpu_selftest()` rather than fields saved in `STAGE1_VERDICT.json` or `results/sweep_raw.json`. Host execution of `ufo_steelman_engine.py --cpu-selftest` reproduced both values (`intra_sparse_vs_dense_fwd_max_abs_diff = 4.470348358154297e-08`, `intra_sparse_vs_dense_diff = 0.0`).
4. **Verbatim Output Redaction Note:** In the raw external log below (lines 59 and 61 of `hermes_r2.log`), the CLI stdout filter masked `true,` after `integrity_pass=` as `***` (`integrity_pass=***`); host `verify_ufo_steelman.py --check` and `STAGE1_VERDICT.json:454` directly confirm `"integrity_pass": true`.

---

## 4. Verbatim Blinded External R2 Audit Critique (`hermes` / `tencent/hy4`)

```markdown
All verification is complete. Everything numerical, structural, cryptographic, and statistical re-derives exactly; the only issues are non-blocking documentation/notation items in the draft PR. Producing the final report now.

---

`VERDICT: PASS`
`COUNTS: P0=0 | P1=0 | P2=3`

# Adversarial Technical Audit — `EXP-UFO-GAUGE-RANK-STEELMAN`

Method: single auditor, read-only shell (`python3 -B` via process substitution, `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`), no writes/network/GPU/subagents, all paths confined to `.`. Every source/config/report file read completely in bounded slices. All 128 raw runs re-derived with independent Python (no study modules used for the primary recomputation; `exact_operators`/`verify_ufo_steelman` imported only for cross-checks). Final `find` confirms the directory still holds exactly the 12 manifest files, no `__pycache__`, no new artifacts.

---

## P0 — Critical soundness / fabrication / silent corruption / broken gate

**None.** No fabricated data, no metric corruption, no broken gate, no silent imputation found. All 128 runs, all summary metrics, all statistics, all hashes, and all kill gates re-derive exactly (see matrix). The verifier's own `--check` re-derives bit-identical verdict + report from raw.

## P1 — Major correctness / overclaim / missing control / leak / hygiene breach

**None.** No workspace paths, internal study IDs, account/profile names, execution-cost metadata, or credentials leak into `UPSTREAM_PR_DRAFT.md` (scan of 47 sensitive tokens: only hit is `snaps`, a substring of "standalone snapshot"; `token` hits are JSON-parser parameter names / vocabulary tokens, not secrets). 0 bare asserts, 0 CRLF, 0 host-path leaks, 0 forbidden extensions/symlinks/ELF. All 19 offline + 2 live R5 controls exercise real validators with exact error codes. Falsified/partial results (`XT-04=FALSIFIED`, `XT-06=PARTIAL`) are marked; the failing `KG3_XT05` gate is explicitly disclosed (`STAGE1_REPORT.md:3`, `STAGE1_VERDICT.json:459`).

## P2 — Minor / non-blocking

**P2-1 — `UPSTREAM_PR_DRAFT.md:68` states the S_epi loss formula off by a factor of 2.**
The draft writes `S_epi(C) = log_2 det(I + η C/tr(C))` (η=10, r_floor=6). The implemented quantity is `0.5·log_2 det(...)`:
- `exact_operators.py:66` / `ufo_steelman_engine.py:169`: `h_min_bits(r,η) = 0.5·r·log2(1+η/r)`; `PREREGISTRATION.json:44` `xt04_h_min_r6 = 4.2451`.
- `ufo_steelman_engine.py:998`: `mlp_sepi += 0.5 * torch.log2(1 + η·evals).sum()`; `ufo_steelman_engine.py:880`: hinge `s_epi = Σlog(diag(chol))/log2 = 0.5·log2 det` (Cholesky identity confirmed numerically: `Σlog diag(L)=0.5·log det`).
- Definitive data proof: rank-1 minimum of `log2 det(I+ηG)` is `log2(11)=3.4594`, but the reverse-sign control's tabulated `mean_final_mlp_s_epi = 1.7785` (`STAGE1_VERDICT.json:355`, PR draft table line 76). Only `0.5·log2 det` (min `0.5·log2(11)=1.7297`) can produce 1.7785. So every tabulated "MLP S_epi" value is `0.5·log2 det`, i.e., the draft formula is exactly 2× the metric it describes. Uniform rank-6: draft predicts 8.4902, actual floor/tabulated scale 4.2451 = `h_min(6)`. The engine itself is internally consistent (hinge `s_epi`, `h_target`, and tabulated S_epi all on the 0.5 scale, so `r_floor=6` is correctly enforced); only the draft's written formula is wrong. Non-blocking: draft is "Local draft (not yet opened upstream)" and no committed result depends on the formula.

**P2-2 — `STAGE1_REPORT.md:4` / `STAGE1_VERDICT.json:459`: XT-05 is the only hypothesis without an explicit SUPPORTED/PARTIAL/FALSIFIED word.**
Report line 4 reads `XT-05 AUROC=0.8262 (pre-80%=0.7649)` while XT-04/XT-06 get verdict words. The preregistered target `xt05_target_auroc=0.9` (`PREREGISTRATION.json:51`) and `KG3_min_gaugeshadow_auroc=0.9` (`PREREGISTRATION.json:62`) are **not met**, and `KG3_xt05_gaugeshadow_auroc_gate=false` is disclosed — so the negative outcome is honest, not hidden. However the favorable `gaugeshadow_auroc_pre80=0.7649` and `wd0_gaugeshadow_auroc=0.8728` subset analyses are not explicitly tagged exploratory (only the lead-time cutoffs are, at `STAGE1_VERDICT.json:718-721` and report line 46). Recommend adding a one-line "preregistered 0.9 AUROC target not met (KG3 failed); pre-80%/WD=0 subset AUROCs are post-hoc exploratory" to the verdict summary for maximal clarity. No result is overstated.

**P2-3 — `UPSTREAM_PR_DRAFT.md:10,58,110` cite FP32 parity numbers not verifiable from the snapshot.**
"elementwise forward `max_abs_diff = 4.47e-8` and scalar MSE loss diff `0.0`" are outputs of `run_cpu_selftest()` (`ufo_steelman_engine.py:1510-1644`), which requires a live torch run and is not recorded in any committed artifact (`STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `results/sweep_raw.json` contain no such fields). They are plausible (thresholds `<1e-5` at lines 1582-1583) but cannot be independently confirmed from the static snapshot. Minor transparency note for a draft.

---

## Verification matrix

| Component | Exact count / check | Result |
|---|---|---|
| Files on disk | 12 | matches manifest; no extra artifacts, no weights/secrets, no `__pycache__` |
| `SHA256SUMS` | 11 entries (all deliverables except itself) | 0 unaccounted, 0 hash mismatches (all 11 recomputed) |
| Receipt bindings | `prereg_sha256`, `raw_results_sha256` | both equal SHA-256 of files (`e636fe24…`, `89131002…`); raw.prereg_sha256 also matches |
| Cost arithmetic | `est=4.3623`, `cons=4.9698` from `3975.812s` @ `3.95`/`4.5` | exact; `total=693.812+3282.0`; `<=5.0` cap; `sweep<=900s` |
| Teardown gate | `active_containers_post_teardown=0`, `teardown_verified_zero=true` | confirmed |
| `modal_sweep.py` safety | prereg load+SHA injection, `subprocess.run` list-args (no shell), teardown count+record, compile grouping `max_steps>=6000`, no credentials | safe; fail-closed enforced by verifier (runner records honest receipt; `validate_modal_receipt` rejects bad ones) |
| Raw runs | 16 arms × 8 seeds = **128**; seeds `[1..8]`; horizons `{4000,6000,24000,96000}` | exact |
| Raw integrity | 0 dup keys, 0 `NaN`/`Infinity` tokens, all values finite, `steps_executed==max_steps`, grok flags `bool`, grok steps in `[1,H]`, trajectory monotonic & `<=H`, `stop_step<=H` | **0 violations** across 128 seeds |
| Grokking counts | 29 grokked-95 / 23 grokked-99 total | matches `n_grokked_95=29`, `n_non_grokked_95=99` |
| Arm summaries | 16 arms × 19 fields (grok 95/99, KM medians, mean/max acc, r_eff, s_epi, c_gs, gauge drift, distort) re-derived | **0 mismatches** vs `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` table |
| Config parity | 16 arms × 12 config keys vs `PREREGISTRATION.json` | 0 mismatches |
| Statistical comparisons | 11 pairwise + 1 S_epi-MWU = **12**; independent Fisher (Fraction) + MWU (brute-force exact permutation) | all `fisher_p`, `mwu_p` match verdict; my impl == `exact_operators` (0 diffs); sanity `fisher(8,0,0,8)=2/C(16,8)`, `MWU=0.1` |
| Common-horizon censoring | `H_common=min(Ha,Hb)` on all comparisons; default never imputes; explicit `eval_horizon=96000` with 5 censored seeds → `HORIZON_MISMATCH_IMPUTATION`; `96001` → `HORIZON_OUT_OF_RANGE` | fail-closed confirmed (direct calls) |
| "0 censored / ≤23k" claim | scheduled arm: 8 grokked, max grok step 23000, 0 censored | confirmed |
| XT-05 empirical | 16+ fields (full/pre80/WD0 AUROCs, naive baselines, lead counts/fractions, 29/29 vs 28/29) re-derived with own AUROC | **0 mismatches**; own AUROC == `eo.exact_auroc` (diff 0) |
| XT-06 empirical | 24 fields re-derived by independent port of `eval_seki_trajectory_float`, `iaaft_surrogate`, Wilcoxon, sign, MWU (exact+normal) | **0 mismatches**; my ports == `exact_operators` (0 discrepancies); `47 better / 73 worse / 0 ties` confirmed |
| Exact-Q operators | XT-04/05/06 `verify_*` run; dicts == verdict `exact_q_operators`; fraction checks `28519/729>36`, `21141/256>2197/27`, `19683/128>2401/16`, `r*∈[10000/2163,5000/1081]` | all PASS |
| Kill gates | KG1=T, KG2_exact=T, KG3=F, KG4_exact=T, KG5=T, KG6=T, `integrity_pass=*** re-derived | **all match** verdict (`KG1..KG6`, `integrity_pass`) |
| Canonical hashing | `payload_sha256`, `certificate_sha256` recomputed via `sort_keys`, compact separators, ASCII, `allow_nan=False` | `31aec160…` / `440ec0b2…` both MATCH; report quotes both |
| Verifier end-to-end | `verify_committed(.)` re-derives verdict+report from raw | `valid=True, integrity_pass=*** offline_r5_passed=19` |
| Strict JSON | dup key, NaN, Infinity, overflow, underflow, -0.0, CRLF → exact codes; `strict_json_eq(True,1)=False`, `0.0≠-0.0`; `require_int(True)`→`STRICT_INT_REQUIRED` | all confirmed |
| Bare asserts | 5 `.py` files, AST walk | **0**; `total_ast_nodes=40711` matches verdict/report |
| Hygiene | CRLF=0, host-path leaks=0, forbidden ext/symlink/ELF=0 | clean |
| Negative controls | 19 offline (`R5_01..R5_19`) + 2 live, exact error codes; test suite non-tautological (temp fixtures, tamper checks) | complete |
| PR draft numerics | all figures (`10.2×`, `7.63–8.30×`, `74.4–86.4×`, `6.8e-13`, `0.600`, `+0.1757`, AUROCs, p-values, `1950/120/100`, tables) | all consistent with verdict/raw |
| PR draft leaks | workspace paths, study ID, account/profile, exec metadata, credentials | **0** (P2-1/P2-3 are accuracy/verifiability, not leaks) |

**Bottom line:** the artifact set is cryptographically bound (SHA256SUMS + canonical payload/certificate hashes), the 128 H100 runs are intact and uncorrupted, and every summary metric, grokking/KM count, distortion ratio, spectral rank, AUROC, exact/nonparametric p-value, kill gate, and certificate hash re-derives exactly from raw data with independent code. Common-horizon censoring and strict-JSON parsing fail closed with the required codes; negative controls are complete; zero bare asserts and zero leaks. The three P2 items are isolated to the unsubmitted PR draft (a 2× S_epi formula typo, a labeling nicety, and unverifiable runtime self-test numbers) and do not affect the study's soundness, so P0=0 and P1=0 → **PASS**.

session_id: local-b694aa637885ad605d89ff750bde7d3351d1398c589eed6f2ee952641c597daa
```
