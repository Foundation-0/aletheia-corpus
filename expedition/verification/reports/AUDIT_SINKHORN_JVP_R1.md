# Blinded External Audit Report (R1): `EXP-SINKHORN-JVP-EXACT`

- **Target Study:** `$HOME/Projects/expedition/studies/sinkhorn_jvp_exact/` (`13` files, `6,503` total lines [`6,498` across the `12` code/Lean/doc/config files + `5` in `.gitignore`]; `HEAD` `f83c589f0d245450e84431c50e943d9474665084`; plan commit `a019aeb2460ae4f55692754f9acc4ceb075e660f`; `PREREGISTRATION.md` diff `a019aeb..f83c589` = `0` lines; `Law 4: N1`)
- **Audit Round:** `R1` (Independent Blinded Cross-Architecture External Audit, `SOP-11` / strict `H4` non-Claude ML/quantization/formal-verification lane, CPU-only / `0` local GPU calls / `0` edits to target study)
- **Timestamp (UTC):** `2026-12-03T21:34Z`
- **Audit Verdict:** **`PASS`** (**`P0 = 0 | P1 = 0 | P2 = 6`** — `5` confirmed external study `P2` items + `1` router AST-hardening `P2`; external `EXT P2-1` was an audit-prompt manifest line-count typo rather than a study defect)

---

## 1. External Reviewer Provenance & Snapshot Isolation

- **External CLI / Model:** **`hermes`** (`v0.23.4`, Nous Portal flat-rate `Hermes Plus` subscription lane, `$0.00` cloud credits, `0` Claude anywhere per `H4`) running **`tencent/hy4`** (`HERMES_IGNORE_RULES=1`). Note: `ext_worker_run.py --cli hermes` invokes classic `hermes chat --query-file ... --oneshot -Q --max-turns 48 --run-budget 900 --in ... -m tencent/hy4` rather than `--safe-mode` (per `HERMES_HY4_RECIPE.md` §2, `--safe-mode` rejects `--run-budget` under `v0.23.4` gateway dispatch); isolation is enforced via `HERMES_IGNORE_RULES=1`, `PYTHONDONTWRITEBYTECODE=1`, and a `chmod -R a-w` snapshot.
- **Invocation & Telemetry:**
  `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 HERMES_IGNORE_RULES=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model tencent/hy4 --read-only --scope pure-lean --cwd $HOME/.cache/aletheia-snaps/sinkhorn_jvp_audit/r1 --prompt $HOME/.cache/aletheia-snaps/sinkhorn_jvp_audit/PROMPT_R1.md --log $HOME/.cache/aletheia-snaps/sinkhorn_jvp_audit/EXT_R1.log --timeout 900`
  - **Outcome:** `rc=0`, `elapsed=936.9s`, `10,372 B` output (`49` lines), `session_id=local-b861ad92afbe66d12be4347437f22ef7bf486c2c4a34097a0248478bce48ce07`, `homing=ORBITING p_fail=0.81 score=-0.63 (0.9ms)`.
  - **External Verdict:** **`VERDICT: PASS`**, **`COUNTS: P0=0 | P1=0 | P2=6`**.
- **Prompt Blindness:** `PROMPT_R1.md` (`64` lines, `8,116 B`, `sha256:baa25667f228976706f7190e28b6df9e104f7770b55c9b69b00a68f6824c8cd2`) verified `BLINDNESS_CLEAN=1` (`0` model/vendor/tier/CLI names, `0` host paths, `0` internal IDs) and `aletheia audit-check --safety-scan --include-host-hygiene` **`PASS` (`0` findings)**.
- **Snapshot Isolation & Cleanup:** Executed over isolated read-only snapshot `$HOME/.cache/aletheia-snaps/sinkhorn_jvp_audit/r1/` (`.lake/`, `.git/`, `__pycache__/` excluded, `chmod -R a-w`, `PRE_SNAP_PARITY=0`, `POST_RUN_SNAP_PARITY=0`). Raw critique archived verbatim to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SINKHORN_JVP_R1.md` (`sha256:bfd09253e1f73d6d8b9086b9c89b06567b4a48ecf3036142e1202bfc2cfd6134`, `audit-check --safety-scan --include-host-hygiene` **`PASS` `0` findings**), and snapshot tree completely removed (**`SNAP_GONE=1`**, target `PYCACHE=0`, working tree clean).

---

## 2. Audited Target SHA-256 Manifest

| File (`studies/sinkhorn_jvp_exact/`) | Lines | SHA-256 |
|---|---:|---|
| `.gitignore` | 5 | — (unlisted in verdict manifest; tracked) |
| `PREREGISTRATION.md` | 93 | `4ed5b11113057de17d149052838b60fd2fd56dc653fc8d551af18f5113a1c982` |
| `STAGE1_VERDICT.json` | 188 | `a8e0de7502e224ec483cc80c14de5f1d6fe9492e303e2b45641dac5a47cfc390` |
| `STUDY_REPORT.md` | 146 | `705793c4d2539739801de743671b250ae0c161203c697fcd8dedd7ea2a14f2f2` |
| `verification/AUDIT_LOG.md` | 92 | `45e9bbcf3d225c283ed7b4b13caa76873fc6921950701790b53d2805d22daa68` |
| `lean-toolchain` | 1 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | 10 | `3fb7ea616c71846cab72ae15da677b43dc8b26618e46344a0cc6c9855141bc62` |
| `lake-manifest.json` | 4 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lean/SinkhornJvpExact.lean` | 4,145 | `9074a36b390a4da7d8e4040dce09a48972356ffa6c2fe83590c733b0e21b7581` |
| `lean/VerifyAxioms.lean` | 153 | `5c52b6d9314a7a196e120d63616982c35583bec76c4c92bd7a7cb71b55b328ce` |
| `src/exact_q_sinkhorn_jvp.py` | 586 | `ae6c7a47e8091be7242e6d464507f4d58e4ac5b8ece453da03b35e0387c27252` |
| `src/sinkhorn_jvp_scale.py` | 768 | `f23ceb73fa6d934814933e32bb557f1361ade165faa69bb0f9143ea067f44615` |
| `tests/test_sinkhorn_jvp_exact.py` | 312 | `ddedf12593b60120b01e8bd47e037cd601999373c399e77869fff45f55cbcb88` |

All `9` artifact SHA-256 digests in `STAGE1_VERDICT.json:178-186` and `verification/AUDIT_LOG.md:84-92` match disk bytes identically.

---

## 3. Independent Deterministic Verification Receipts (CPU-Only)

All checks ran under `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, single-thread BLAS (`OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`, `NUMEXPR_NUM_THREADS=1`, `PYTHONHASHSEED=0`), with Lean compiled from cold isolated copy in `/tmp` (deleted after verification) so the target directory stayed untouched:

| Check | Scope / Command | Observed Result |
|---|---|---|
| **Lean 4.36.0 Toolchain** | `lean --version` | `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` |
| **Cold `lake build -R`** | Isolated cold temp copy (`lake-manifest.json` `"packages": []`) | **`LAKE_BUILD_RC=0`** (`Build completed successfully (7 jobs)`) |
| **Strict `-DwarningAsError=true`** | `lean/SinkhornJvpExact.lean` & `lean/VerifyAxioms.lean` | **`WARN_AS_ERR_SPEC_RC=0`**, **`WARN_AS_ERR_VAX_RC=0`** |
| **All-Theorem `#print axioms`** | Programmatic diff of `SinkhornJvpExact.lean` vs `VerifyAxioms.lean` | **`144` public `theorem`s + `63` `private theorem`s** (`0` `lemma`); `144/144` exact ordered match; **`5` axiom-free + `139` `[propext]`/`[propext, Quot.sound]`**; `0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`, `0` `trustCompiler`, `0` `grind`/`simp`/`dsimp` |
| **Kernel Replay (`--fresh`)** | `lake env leanchecker --fresh SinkhornJvpExact` & `VerifyAxioms` | **`LC_FRESH_SPEC_RC=0`**, **`LC_FRESH_VAX_RC=0`** |
| **`3x -I -B` Parity (`$HOME/.venvs/aletheia-gpu/bin/python3`)** | `-I -B`, `-I -O -B`, `-I -B -W error` across all 3 `.py` files (+ `/usr/bin/python3 -I -B` on `exact_q_sinkhorn_jvp.py`) | **`3/3` BIT-IDENTICAL**: `exact_q_sinkhorn_jvp.py` (`1,899 B`, `7a8c5258...`, stdlib match); `sinkhorn_jvp_scale.py` (`27,912 B`, `d695f253...`); `test_sinkhorn_jvp_exact.py` (`3,135 B`, `828ccf62...`) |
| **Mutation Testing (`aletheia mutate --max-mutants 0`)** | `src/exact_q_sinkhorn_jvp.py` & `src/sinkhorn_jvp_scale.py` (`test-cmd`: `python3 -I -B tests/test_sinkhorn_jvp_exact.py`) | **`58/58` (`100.0%`) + `29/29` (`100.0%`) = `87/87` (`100.0%`, `0` survived, `null_mutant="passed"`, `truncated=false`)** |
| **Hygiene & Prereg Lock (`aletheia audit-check`)** | `--safety-scan --include-host-hygiene --lean-audit --allow-project-import SinkhornJvpExact --prereg-check --plan-commit a019aeb2460ae4f55692754f9acc4ceb075e660f --data-commit f83c589 --scripts ...` | **`PASS` (`0` findings across `13` files)**: `crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`, `r4_scripts=3/3`, `lean_findings=0`, `prereg_check.passed=true`, `PREREGISTRATION.md` diff `0` lines |
| **Live Oracle & Benchmark Parity** | Live `run_exact_q_oracle()` + `run_locked_benchmark()` vs `STAGE1_VERDICT.json` & `STUDY_REPORT.md` | **`PARITY_MISMATCHES: []`**: `3267 < 4680 < 4761`, `1/9` Cayley (`-1/9 -> -1/531441`), `16x` `U_64`, `1/3` / `1/6` / `27/10` SiLU, `1/275` Taylor, `138589603/911250` Frob, `C5` `+1.72/+3.87/+5.58 dB` (`pre_err <= 6.39e-14`), `C3` `+1.40/+0.94 dB`, `C2` `+1.09 dB` (`Sinkhorn_JVP_U64`, `-74.22%` `Phi_2`), `C4_had <= 1.17e-14`, `C4_rad` `0.9998 / 0.8522`, honest `FALSIFIED` on `C1`/`C2`/`C4_rad`, `18/18` R5 |

---

## 4. Verified Findings (`P0 = 0 | P1 = 0 | P2 = 6`)

### `[P0]` Critical — `none`

Zero fabricated metrics, zero evaluation leakage (`x_cal` vs `x_test` strictly disjoint across `generate_l2_dipole_swiglu` and `run_locked_benchmark`), zero mathematical/Lean soundness defects, zero disallowed axioms (`<= {propext, Quot.sound}`), zero silent preregistration waivers (`C1`, `C2`, and `C4_rademacher` remain honestly `FALSIFIED`), and zero secret/path/weight leaks.

### `[P1]` Significant — `none`

Zero active misleading claims, zero material numerical or cross-document discrepancies across preregistered arms, zero vacuous core theorems (`power_sinkhorn_global_optimality`, `monotone_gate_homogeneity_obstruction`, `dipole_g16_U64_exact_16x_inflation`, `dipole_rank2_beats_all_right_only_scalings`, `power_sinkhorn_full_step_hilbert_quarter_contraction`, `rademacher_*`, `hadamard4_zero_variance_jvp_recovery`), and zero broken R5 negative controls (`18/18` verified).

### `[P2]` Minor / Non-Blocking Hardening (`6` Verified Observations)

*(Note: External `EXT P2-1` flagged an off-by-one `"6,497 lines total"` typo in the audit prompt manifest vs `6,498`/`6,503` actual file lines; since that came from the audit prompt rather than the study files, it is excluded from the study `P2` count below, while a router-verified AST hardening observation is added as `P2-6`.)*

1. **`P2-1` (External `P2-2` — `strict_json_loads` Float-Edge Hardening — `src/exact_q_sinkhorn_jvp.py:60-72`, `src/sinkhorn_jvp_scale.py:62-74`):**
   - **Evidence & Mechanism:** `strict_json_loads` sets `object_pairs_hook` and `parse_constant` (rejecting duplicate keys and `NaN`/`Infinity`/`-Infinity`), but leaves default `parse_float=float`, which silently parses `1e999 -> inf`, `1e-999 -> 0.0`, and `-0.0 -> -0.0`.
   - **Impact:** Non-blocking — neither script ingests untrusted JSON files during gate evaluation (`strict_json_loads` is unit-tested under `R5-18` whose preregistered scope is duplicate keys + `NaN`/`Infinity`), and downstream `as_exact_q`/`strict_int` reject floats and booleans. Hardening: add a finite `parse_float` guard rejecting overflow, underflow-to-zero, and `-0.0`.

2. **`P2-2` (External `P2-3` — `verify_oracle_report` Type Coercion & Unchecked String Fields — `src/exact_q_sinkhorn_jvp.py:488-559`):**
   - **Evidence & Mechanism:** `verify_oracle_report` checks booleans with `bool(dr[...])` (which coerces truthy strings such as `"False"` to `True`), uses `dr["det_W"] == 7` (accepting `7.0`), and omits explicit value checks on `cayley_2x2_step1`, `cayley_2x2_step6`, `err_3x3_step1`, `err_3x3_step6`, `taylor_remainder_exact`, `hutchinson_frob_sq`, and `exact_col_sensitivities_sq`.
   - **Impact:** Non-blocking — `run_exact_q_oracle()` (`:575`) validates only its own freshly constructed exact-`Fraction` report and `tests/test_sinkhorn_jvp_exact.py:145-160` injects real `False`/wrong strings. Hardening: check `type(x) is bool and x is True`, `type(x) is int`, and pin all emitted string fields.

3. **`P2-3` (External `P2-4` — Uncommitted Post-Prereg Massive-Sink Diagnostic Script — `STAGE1_VERDICT.json:121-132`, `STUDY_REPORT.md:113`):**
   - **Evidence & Mechanism:** Both reports document a post-prereg diagnostic (`sigma[0] = sigma[64] = 3600`, `p = 3600/3663 = 0.9828009828009828`, `Id = 25.02 -> U_64 = 14.62 dB`, `-10.40 dB`, `D_star = 30.45`, `Sinkhorn_JVP_U64 = 33.13`), while `src/` and `tests/` contain no committed function/CLI flag implementing that exact diagnostic configuration.
   - **Impact:** Non-blocking/reproducibility — clearly labeled `"preregistered": false` (`STAGE1_VERDICT.json:122`), alters no preregistered gate (`C1` remains `FALSIFIED (1/5)`, `C2` remains `FALSIFIED`), and arithmetic is internally consistent (`3600/3663 = 0.9828009828009828`, `14.62 - 25.02 = -10.40`, `33.13 - 30.45 = +2.68`). Recommend committing a standalone `--diagnostic-massive-sink` helper for exact replay.

4. **`P2-4` (External `P2-5` — Minor Preregistration vs Formalization Scope Drift — `PREREGISTRATION.md:23,35` vs `lean/SinkhornJvpExact.lean:1614,4089-4101`):**
   - **Evidence & Mechanism:** (a) `PREREGISTRATION.md:23` (`H1`) states Power-Sinkhorn equilibrium is `"unique up to independent positive global scalars (c_1 u^*, c_2 v^*) on positive matrices"`, whereas `SinkhornJvpExact.lean` proves global optimality (`power_sinkhorn_global_optimality:1614`) and gauge invariance (`phi2_scale_gauge_invariance:1304`) without a general uniqueness theorem (`exact_q_sinkhorn_jvp.py` checks uniqueness on a 49-point rank-2 grid); (b) `PREREGISTRATION.md:35` (`H5`) states split-probe identity `4^m ||J_{.,i}||_2^2`, whereas `tangent_only_split_probe_sensitivity_unbiased:4089-4101` proves the 1D scalar coordinate-0 case `4^n a_0^2` while `exact_q_sinkhorn_jvp.py:449-458` verifies the full `3 x 4` Jacobian matrix case (`256 * ||J_{.,i}||_2^2`).
   - **Impact:** Non-blocking — `STUDY_REPORT.md` accurately describes what is proved in Lean vs verified in the exact-`Q` oracle without overclaiming.

5. **`P2-5` (External `P2-6` — Lean Private Declaration Terminology — `STUDY_REPORT.md:36`, `verification/AUDIT_LOG.md:14`):**
   - **Evidence & Mechanism:** Both docs refer to the `63` private declarations as `"private helper lemmas"`; in `lean/SinkhornJvpExact.lean` all `63` use `private theorem` (`0` uses of the `lemma` keyword). Count (`63`) and `144` public theorem count are exact; wording only.

6. **`P2-6` (Router AST Hardening — `audit_zero_float_source` Operator/Division Coverage — `src/exact_q_sinkhorn_jvp.py:75-110`):**
   - **Evidence & Mechanism:** `audit_zero_float_source` checks `ast.Constant(float)`, `ast.Assert`, `Import`/`ImportFrom`, and `float`/`sqrt` calls, without explicitly banning `ast.Div` (`/`), `ast.Pow` with negative exponents (`2 ** -1` -> `float`), `ast.AugAssign` (`/=`/`**=`), `pow()`, `importlib`, or `Fraction.__new__`.
   - **Impact:** Non-blocking — independent AST inspection confirmed `src/exact_q_sinkhorn_jvp.py` itself has `0` `/`, `0` `/=`, `0` `**=`, `0` negative/non-int `**`, `0` `pow`/`importlib`/`eval`/`exec`, and passes `3x -I` cleanly under stdlib `/usr/bin/python3`.

---

## 5. Final Sign-Off Decision

- **Verdict:** **`PASS`** (**`P0 = 0 | P1 = 0 | P2 = 6`**)
- **Summary:** All `KG-A` (`144` Pure-`Init` Lean 4.36.0 theorems, `lake build -R` & `leanchecker --fresh RC=0`), `KG-B` (exact-`Q` zero-float oracle), `KG-R5` (`18/18` R5 controls + `87/87` `100.0%` `aletheia mutate`), `KG-HYGIENE` (`3x -I` bit-identical + `audit-check` `0`), and `KG-C` passing/falsified gates (`C3` & `C5` & `C4_hadamard` PASS; `C1`, `C2`, `C4_rademacher` honestly `FALSIFIED`) are independently verified under blinded `hermes` (`tencent/hy4`) + deterministic local replay.
