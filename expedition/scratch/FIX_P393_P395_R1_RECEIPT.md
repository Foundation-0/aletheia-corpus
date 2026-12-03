# Closure Receipt: `fix-p393-p395-r1` (`EXP-P393-P395-CGLS-GRIND-EXACT` R1 Audit Remediation)

- **Target Study:** `$HOME/Projects/expedition/studies/p393_p395_cgls_grind/`
- **Audit Report Addressed:** `$HOME/Projects/expedition/verification/reports/AUDIT_P393_P395_CGLS_GRIND_R1.md` (`P0: 0 | P1: 3 | P2: 6`)
- **Commit:** `432637dd0c3b9c2f3315442866e02ef6bd95e038` (strict descendant of locked plan commit `a6210e238ccae526fec778a29200f73a58c9bd3d`)
- **Preregistration Anchor:** `PREREGISTRATION.md` untouched (`sha256: f5f1085db4091938085b1cb1ef64722411671b1dd68f9967cc57f62d1e87c3f1`, `0` diff)
- **Execution Envelope:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` local GPU launches, `nice -n 10`, single-thread BLAS)

---

## 1. Complete Finding Closure Map (`3/3 P1` + `6/6 P2`)

### `[P1]` Significant (`3/3` Closed)

| ID | Remediation Summary | Files Changed | Verification |
|---|---|---|---|
| **P1-1** | Added explicit `KG-4_r4_determinism_in_script_hygiene` & `KG-5_static_hygiene_and_lean_audit_in_script` entries into `results.json["kill_gates"]` (genuinely computed via `verify_kg4_in_script_hygiene` [AST `0` bare `assert`s, `0` float literals, live `3x -I` bit-identical `test_p393_p395.py`] and `verify_kg5_in_script_hygiene` [recursive `followlinks=False` walk: `0` `.lake`, `0` `__pycache__`/`.pyc`, `0` ELF, `0` symlinks, `0` CRLF, `0` host-path leaks, `0` forbidden Lean keywords]), plus top-level `gate_verification_scope` separating `in_script_verified` from `external_cli_gates_required`. Updated `REPORT.md` to explicitly distinguish in-script vs external CLI gates and include self-contained CLI commands with `--max-mutants 0` on `aletheia mutate` and `--plan-commit a6210e238ccae526fec778a29200f73a58c9bd3d --data-commit HEAD` on `aletheia audit-check --prereg-check`. | `verify_p393_p395.py`, `results.json`, `REPORT.md`, `test_p393_p395.py` | Live `verify_p393_p395.py --live-lean --check`, `test_kg4_kg5_and_cli`, `aletheia mutate --max-mutants 0`, `aletheia audit-check --prereg-check` (`PASS`) |
| **P1-2** | Added live Lean `4.36.0` `DiagMechanism.lean` probe and fail-closed `verify_tactic_mechanism_diagnostics()` in `verify_p393_p395.py`, persisting structured proof-term evidence in `results.json["part_a_lean436_tomography"]["tactic_mechanism_diagnostics"]` (gated in `KG-2`): `True := by grind` (`[propext, Classical.choice, Quot.sound]`, `@Classical.byContradiction`, `pp_explicit_sha256: 8adf00af...`), `1 + 1 = 2 := by grind` (`[propext, Classical.choice, Quot.sound]`, `@Classical.byContradiction`, `pp_explicit_sha256: 4b2c4852...`), `#print axioms Lean.Grind.CommRing.Stepwise.imp_1eq` (`[propext, Classical.choice, Quot.sound]`), `#print axioms Lean.Omega.Decidable.or_not_not_of_not_and` (`[]`), clean `omega` `diag_omega_clean` (`[propext, Quot.sound]`, `@Decidable.byContradiction`, `0` `Classical.propDecidable`), and leaking `omega` `diag_omega_conj_leak` (`[propext, Classical.choice, Quot.sound]`, `@Decidable.byContradiction`, `@Lean.Omega.Decidable.or_not_not_of_not_and`, `2x Classical.propDecidable`). Updated `REPORT.md:20,24-25` to cite these captured fields directly. | `verify_p393_p395.py`, `results.json`, `REPORT.md`, `test_p393_p395.py` | Live Lean `4.36.0` execution + `14` diagnostic failure-branch unit tests in `test_p393_p395.py` |
| **P1-3** | Restored `"--fresh"` in `[lake_exe, "env", "leanchecker", "--fresh", "Spec"]` inside `verify_p393_p395.py` matching `PREREGISTRATION.md:82` verbatim (with `180s` timeout headroom for `--fresh` `Init`+`Spec` re-elaboration and `"leanchecker_spec_fresh": true` gated in `KG-1`). Tightened `_make_mock_runner` in `test_p393_p395.py` to enforce exact `argv` lists including `"--fresh"`. Updated `REPORT.md:30,127`. | `verify_p393_p395.py`, `results.json`, `REPORT.md`, `test_p393_p395.py` | Live `leanchecker --fresh Spec` (`RC=0`), strict `argv` mock assertions |

### `[P2]` Minor / Hygiene / Hardening (`6/6` Closed)

| ID | Remediation Summary | Files Changed | Verification |
|---|---|---|---|
| **P2-1** | Replaced tautological `check_self_check_ratio(Fraction(1, 1))` with measured co-timed null check (`cotimed_mult_mean_ratio = 1/1`) AND explicit `expect_rejection(lambda: check_self_check_ratio(seq_null_q), "SELF_CHECK_DRIFT_EXCEEDED")` on measured `seq_null_q = 57/73` (persisted in `results.json["part_b_thermal_16x_benchmark"]["seq_null_self_check_rejected"]` and gated in `KG-3`). Updated `R5-06_THERMAL_SEQ_NULL_DRIFT` from `115/155` to measured `57/73`. | `verify_p393_p395.py`, `results.json`, `REPORT.md`, `test_p393_p395.py` | `test_thermal_and_tau`, `test_lean_runner_and_r5`, live run |
| **P2-2** | Fixed stale counts & labels: `verify_p393_p395.py` docstring (`20` R5 controls `>= 18` preregistered) and comment (`all 6 omega conjunction leaks`); removed `"Riccati / "` from `Spec.lean:757`; updated `REPORT.md` to describe `nice -n 10` as CPU scheduling priority, cite exact measured binary MiB RSS (`~33.6–33.8 MiB` [`34,360–34,624 KiB`]), align `"0 skipped, 0 truncated"`, note `--include-host-hygiene` as an additive superset check, and confirm `PREREGISTRATION.md` stays untouched. | `Spec.lean`, `verify_p393_p395.py`, `REPORT.md` | `Spec.lean` rebuilt + `leanchecker --fresh`, `audit-check` `PASS` |
| **P2-3** | Initialized `leanchecker_pass_rc: int \| None = None` so empty passing subsets report `null` instead of `0` without invoking `leanchecker`; enforced in `test_p393_p395.py` (`empty_decide=True` asserts `is None`; happy path asserts `== 0`). | `verify_p393_p395.py`, `test_p393_p395.py` | `test_lean_runner_and_r5` + `mutate` `100%` |
| **P2-4** | Added character-by-character nested-comment & string-literal-aware `strip_lean_comments()`; enforced comment-aware `30/30` Part-A statement parity, `6/6` mitigation statement parity, `10/10` prelude block parity, `lakefile.toml` key whitelist, and exact 1-to-1 ordered `VerifyAxioms.lean` match inside `verify_manifest_and_toolchain()`. Upgraded `_make_mock_runner` in `test_p393_p395.py` to enforce exact `argv` lists and on-disk probe contents. | `verify_p393_p395.py`, `test_p393_p395.py`, `results.json` | `test_primitives_and_json`, `test_io_and_manifest_guards`, `test_lean_runner_and_r5` |
| **P2-5** | Hardened IO/JSON/subprocess boundaries: segment-by-segment `O_DIRECTORY\|O_NOFOLLOW` ancestor walk (`_open_nofollow_dir`) + pre/post-read `fstat` identity verification; `write_atomic_utf8` write-all loop + `fsync(fd)` + temp `unlink` on failure + `os.replace(..., dir_fd)` + `fsync(dir_fd)`; encoder-side `_reject_floats_in_obj()` in `canonical_json()`; anchored Lean version regex `^Lean \(version 4\.36\.0(?:,\|\))`; `_invoke_cmd()` wrapping `TimeoutExpired` (`SUBPROCESS_TIMEOUT`) and `(SubprocessError, OSError)` (`SUBPROCESS_OS_ERROR`). | `verify_p393_p395.py`, `test_p393_p395.py` | Ancestor/leaf symlink, short-write, zero-write cleanup, post-read `fstat` drift, encoder float, suffixed version, timeout & OS-error unit tests |
| **P2-6** | Gated `abab_lin_est - true_diff == -slope_m` (`THERMAL_ABAB_LINEAR_RESIDUAL_MISMATCH`) inside `certify_thermal_cancellation()` and `KG-3`; added POSIX FIFO (`os.mkfifo`) non-blocking read rejection test and `main()` CLI (`--live-lean`, `--write`, `--check`, default, `stdout`/`stderr` separation, tamper detection) unit tests in `test_p393_p395.py`. | `verify_p393_p395.py`, `test_p393_p395.py`, `results.json` | `test_io_and_manifest_guards`, `test_thermal_and_tau`, `test_kg4_kg5_and_cli` |

---

## 2. Deterministic Verification Receipts (Committed `HEAD` `432637dd0c3b9c2f3315442866e02ef6bd95e038`)

1. **Isolated Lean `4.36.0` Kernel & Checker:**
   - `lake build` (`7` jobs): **PASS (`RC=0`)**
   - `lake env lean -DwarningAsError=true Spec.lean`: **PASS (`RC=0`, `0` warnings)**
   - `lake env lean VerifyAxioms.lean`: **PASS (`RC=0`, `84/84` exact 1-to-1 ordered match: `9 []` + `75 [propext]`, `0` `Classical.choice` / `Quot.sound` / `sorryAx` / `ofReduceBool` / `ofReduceNat` / `trustCompiler`)**
   - `lake env leanchecker --fresh Spec`: **PASS (`RC=0`)**
   - `lake env leanchecker --fresh VerifyAxioms`: **PASS (`RC=0`)**
2. **Zero-Env `3x -I` Bit-Identical Parity (`verify_p393_p395.py` `--live-lean --check` & default `--check` + `test_p393_p395.py`):**
   - `verify_p393_p395.py` (`-I -B --live-lean --check`, `-I -O -B --live-lean --check`, `-I -B -W error --live-lean --check`, `-I -B --check`, and on-disk `results.json`): **ALL 5 BIT-IDENTICAL** (`41,403` B, `sha256: 619c39c817e2b9d5dc6ee1fb8453698e814ff9ee8a6ad6b43cc8d3b8f8be83e4`, `wall_ms=103,046–128,612`, `peak_rss_kib=34,360–34,624` [`33.6–33.8 MiB`], `overall_pass=True`).
   - `test_p393_p395.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **ALL 3 BIT-IDENTICAL** (`sha256: 18ae45cb38c7a1eaf1eaee465a30dcb0a087b76a373939dde519cb33eab9fbca`, `test_p393_p395: ALL_TESTS_PASSED`).
3. **Full Untruncated Mutation Testing (`aletheia mutate --max-mutants 0 --workers 4 --json`):**
   - **`verdict=PASS` (`189/189` killed = `100.0%`, `0` survived, `0` skipped, `truncated=False`, `null_mutant="passed"`)**.
4. **Full Static, Safety, Host-Hygiene, Lean 4, R4 Script & Preregistration Audit (`aletheia audit-check`):**
   - Command: `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p393_p395_cgls_grind" --safety-scan --include-host-hygiene --prereg-check --plan-commit a6210e238ccae526fec778a29200f73a58c9bd3d --data-commit 432637dd0c3b9c2f3315442866e02ef6bd95e038 --lean-audit --allow-project-import Spec --strict-ancestors --scripts "$HOME/Projects/expedition/studies/p393_p395_cgls_grind/verify_p393_p395.py" --timeout 300 --json`
   - Result: **`status=PASS` (`0` findings)**: `files_scanned=10`, `py_files_scanned=2`, `json_files_scanned=2`, `r4_scripts_checked=1`, `r4_scripts_passed=1` (`stdout_bit_identical=True`, `619c39c817e2...`), `lean_files_checked=2`, `lean_findings_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `bare_assert_count=0`, `crlf_count=0`, `leak_count=0`, `pycache_count=0`, `symlink_count=0`, `LAKE_DIRS=0`, `ELF=0`, `PYCACHE=0`.

---

## 3. Final 10-File Study SHA-256 Manifest (`432637dd0c3b`)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `PREREGISTRATION.md` *(untouched)* | 86 | 9,826 | `f5f1085db4091938085b1cb1ef64722411671b1dd68f9967cc57f62d1e87c3f1` |
| `REPORT.md` | 137 | 19,361 | `021d7e3e8ba655d73437c2d3865a3522fea879d6a2fcd15223e9c2e0b568d022` |
| `Spec.lean` | 1,140 | 52,860 | `39796be516de7dc2d393010f7b69d13bf3caf74163ae8278bfdeb1e0bdad6a52` |
| `VerifyAxioms.lean` | 86 | 3,297 | `04a20f0ff9325262642d373711300b7e2c621afd55113522199dfc2593cdbd71` |
| `lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lakefile.toml` | 8 | 136 | `cb099be1538064c736ff762eecfbbea3efb8e301e600d5bb031938b86ff7199b` |
| `lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `results.json` | 1,480 | 41,403 | `619c39c817e2b9d5dc6ee1fb8453698e814ff9ee8a6ad6b43cc8d3b8f8be83e4` |
| `test_p393_p395.py` | 821 | 47,862 | `bd9e6b0dea2c921514d712492822844fc122bc8f85f08d5e74edb895d412a3ca` |
| `verify_p393_p395.py` | 1,559 | 75,085 | `bc402b900f4b869eb8507c06031e976353db184cef69aefa4559c22e21e99a97` |

- **GPU Re-Check Needed:** None (strictly CPU-only Lean `4.36.0` + exact-$\mathbb{Q}$ study; `0` GPU code or artifacts).
