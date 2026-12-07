# Blinded External Audit Report — `EXP-P393-P395-CGLS-GRIND-EXACT` (Round 2)

- **Target:** `$HOME/Projects/expedition/studies/p393_p395_cgls_grind/` (`10` files, `5,322` lines, `249,948` B; `HEAD` `432637dd0c3b9c2f3315442866e02ef6bd95e038`, plan commit `a6210e238ccae526fec778a29200f73a58c9bd3d`, `PREREGISTRATION.md` untouched `sha256:f5f1085db4091938085b1cb1ef64722411671b1dd68f9967cc57f62d1e87c3f1`, `84/84` Pure-`Init` Lean `4.36.0` theorems in `Spec.lean` & `VerifyAxioms.lean`, `30×4=120` live `omega`/`decide`/`grind`/`constructive` tomography + live `DiagMechanism.lean` `pp.explicit` proof-term capture + exact-$\mathbb{Q}$ CGLS / `1.6x` thermal cancellation verifier `verify_p393_p395.py`, `test_p393_p395.py`, `results.json`, `REPORT.md`; `Law 4: N0`, strict clean-room `0` reuse from Portal 395 `license:null`/`AGPL-3.0`)
- **Audit Round:** `R2` (Independent Blinded Cross-Family External Verification + R1 Closure Audit, `SOP-11` / `H4` strictly non-Claude domain, CPU-only / `0` GPU / `0` edits to target study files)
- **Timestamp (UTC):** `2026-12-03T19:10Z`
- **Auditor Harness / Model:** `commandcode` / `deepseek-v4-pro` (cross-family switch from R1 `qwen`/`qwen4-max`, invoked via `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli commandcode --model deepseek-v4-pro --scope pure-lean --read-only --cwd $HOME/.cache/aletheia-snaps/p393_p395_audit/r2 --prompt $HOME/.cache/aletheia-snaps/p393_p395_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/p393_p395_audit/EXT_R2.log --timeout 1200`, `rc=0`, `elapsed=375.6s`, `durationMs=374962`, `sessionId=83a75c8f-5c43-48cc-861b-69379cb44650`, `15` turns, `21` strictly read-only tool calls [`19 read_file + 2 grep`, `0` write/edit/bash/subagent calls], `subtype=success`, `stopReason=end_turn`, `usage={inputTokens: 1178609, outputTokens: 49282, cacheReadTokens: 1075456, cacheWriteTokens: 0}`; `prompt_bytes=6196`, `prompt_sha256=4c07c88b40fa6296270803bde7847274cc328e132ad8e1707f9daec63a91c045`, `raw_log_bytes=234173266`, `raw_log_sha256=2d94ad6eec0e79d29b9d387ee305582448339d8ce5144da910d152968b46443b`; extracted critique saved at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P393_P395_R2.md` [`43` lines, `5,587` B, `sha256=17a2464070d4f488c4991c2fc3b71257c7d190cb556d73063c05d6b31d8e0722`, `aletheia audit-check --safety-scan --include-host-hygiene` `PASS` `0` findings]; isolated read-only snapshot `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt `0` model/vendor/tier/CLI/R1 names, `SNAP_PARITY_RC=0`, cleaned + `rmdir` -> `SNAP_GONE=1`)
- **Audit Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 6`**; **R1 `3/3 P1 + 6/6 P2` (`9/9`) CLOSED**)
  - Blinded `commandcode`/`deepseek-v4-pro` independently returned **`VERDICT: PASS` (`P0=0 | P1=0 | P2=6`)** across all `84/84` Lean theorems, `DiagMechanism.lean` + `30×4` tomography, exact-$\mathbb{Q}$ CGLS / `1.6x` thermal cancellation engines, strict JSON / I/O guards, `PREREGISTRATION.md`, `results.json`, `REPORT.md`, and `test_p393_p395.py`, flagging `6` minor non-blocking `P2` hardening/polish items (`P2-1..P2-6`) all confirmed by router inspection.

---

## 1. Audited Target SHA-256 Manifest (`10` Files, `5,322` Lines, `249,948` Bytes)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `p393_p395_cgls_grind/PREREGISTRATION.md` | 86 | 9,826 | `f5f1085db4091938085b1cb1ef64722411671b1dd68f9967cc57f62d1e87c3f1` |
| `p393_p395_cgls_grind/REPORT.md` | 137 | 19,361 | `021d7e3e8ba655d73437c2d3865a3522fea879d6a2fcd15223e9c2e0b568d022` |
| `p393_p395_cgls_grind/Spec.lean` | 1,140 | 52,860 | `39796be516de7dc2d393010f7b69d13bf3caf74163ae8278bfdeb1e0bdad6a52` |
| `p393_p395_cgls_grind/VerifyAxioms.lean` | 86 | 3,297 | `04a20f0ff9325262642d373711300b7e2c621afd55113522199dfc2593cdbd71` |
| `p393_p395_cgls_grind/lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `p393_p395_cgls_grind/lakefile.toml` | 8 | 136 | `cb099be1538064c736ff762eecfbbea3efb8e301e600d5bb031938b86ff7199b` |
| `p393_p395_cgls_grind/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `p393_p395_cgls_grind/results.json` | 1,480 | 41,403 | `619c39c817e2b9d5dc6ee1fb8453698e814ff9ee8a6ad6b43cc8d3b8f8be83e4` |
| `p393_p395_cgls_grind/test_p393_p395.py` | 821 | 47,862 | `bd9e6b0dea2c921514d712492822844fc122bc8f85f08d5e74edb895d412a3ca` |
| `p393_p395_cgls_grind/verify_p393_p395.py` | 1,559 | 75,085 | `bc402b900f4b869eb8507c06031e976353db184cef69aefa4559c22e21e99a97` |
| **Snapshot Parity (`diff -rq`)** | 5,322 | 249,948 | `SNAP_PARITY_RC=0` (`0` `.lake`, `0` `__pycache__`, `SNAP_GONE=1`) |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **Preregistration Lock Integrity (`PREREGISTRATION.md`):**
  - `sha256sum`: `f5f1085db4091938085b1cb1ef64722411671b1dd68f9967cc57f62d1e87c3f1` (unchanged vs plan lock; `git -C studies/p393_p395_cgls_grind diff a6210e238cca 432637dd0c3b -- PREREGISTRATION.md` = `0` lines).
- **Isolated Lean `4.36.0` Kernel, Checker, & Full-Environment Audit (temp dir cleaned post-replay):**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`.
  - `lake build` (`7` jobs): **PASS (`BUILD_RC=0`)**; `lakefile.toml` has `0` external deps and `lake-manifest.json` has `"packages": []`.
  - `lake env lean -DwarningAsError=true Spec.lean`: **PASS (`STRICT_SPEC_RC=0`)**.
  - `lake env lean VerifyAxioms.lean`: **PASS (`VERIFY_AXIOMS_RC=0`, `84` lines)** — exact 1-to-1 ordered match with all `84` theorems in `Spec.lean` (`EXACT_ORDER_MATCH=True`): `9` zero-axiom (`[]`) + `75` `[propext]`, **`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`**.
  - `lake env leanchecker --fresh Spec`: **PASS (`LC_SPEC_RC=0`)**.
  - `lake env leanchecker --fresh VerifyAxioms`: **PASS (`LC_VA_RC=0`)**.
  - `FullEnvAudit.lean` (`Lean.collectAxioms` over all `Spec.*` / `_private.Spec.*` constants): **`FULL_ENV_TOTAL=228 PRIV_COUNT=0 BAD_AXIOMS=0` (`FULL_ENV_RC=0`)**.
  - Forbidden-keyword hygiene grep (`sorry|admit|axiom |opaque |native_decide|implemented_by|unsafe |ofReduceBool|trustCompiler|Classical\.choice`): `0` code occurrences (`Spec.lean:4,612` comments only).
- **Zero-Env `3x -I` Python Determinism & Exact Disk Parity (`env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS -u MKL_NUM_THREADS -u NUMEXPR_NUM_THREADS CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, `nice -n 10`):**
  - `verify_p393_p395.py --live-lean --check` (`-I -B`, `-I -O -B`, `-I -B -W error`) + default `verify_p393_p395.py` (`-I -B`): **PASS (`RC=0/0/0/0`), BIT-IDENTICAL** `stdout` (`sha256: 619c39c817e2b9d5dc6ee1fb8453698e814ff9ee8a6ad6b43cc8d3b8f8be83e4`, `41,403` B, **identical byte-for-byte to disk `results.json`**; `wall_ms=98511..103418`, `peak_rss_kib=34224..34440` [`~33.4–33.6 MiB`], `overall_pass=True` strictly to `stderr`).
  - `test_p393_p395.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0/0/0`), BIT-IDENTICAL** `stdout` (`sha256: 18ae45cb38c7a1eaf1eaee465a30dcb0a087b76a373939dde519cb33eab9fbca`, `test_p393_p395: ALL_TESTS_PASSED`).
  - Independent programmatic parity & exact-$\mathbb{Q}$ math checks: `30/30` Part-A `REPORT.md` rows (`120/120` matrix cells) match `results.json`; all `tactic_mechanism_diagnostics` SHA-256 prefixes in `REPORT.md:20,24-25` (`8adf00af...`, `4b2c4852...`, `1f2bab3d...`, `7c8c1606...`, `f542f64a...`) match `results.json:1197-1240`; exact `Fraction` thermal protocol computations (`null_regime_1x` & `speedup_regime_1_25x`, `DIFFS: {}`) and `5×3` Vandermonde CGLS trajectory (`3482/1 -> 1579254911/185693258 -> 19905230419811/7287806546417 -> 32/35`, `||A^T r||^2 = 0/1`) match `results.json` & `REPORT.md`.
- **Mutation Testing (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine nice -n 10 python3 -B -m aletheia mutate .../verify_p393_p395.py --work-root .../p393_p395_cgls_grind --test-cmd "python3 -I -B test_p393_p395.py" --workers 4 --max-mutants 0 --json`):**
  - **PASS (`189/189` killed, `100.0%`)**, `0` survived, `0` skipped, `truncated=false`, `null_mutant="passed"`.
- **Aletheia Static, Lean 4, R4, & Preregistration Audit (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check .../p393_p395_cgls_grind --safety-scan --include-host-hygiene --prereg-check --plan-commit a6210e238cca --data-commit 432637dd0c3b --lean-audit --allow-project-import Spec --strict-ancestors`, both default and `--scripts .../verify_p393_p395.py --timeout 400 --json`):**
  - **PASS (`status=PASS`, `0` findings)**: `files_scanned=10`, `py_files_scanned=2`, `json_files_scanned=2`, `r4_scripts_checked=1`, `r4_scripts_passed=1` (`stdout_bit_identical=True`, `sha256: 619c39c817e2b9d5dc6ee1fb8453698e814ff9ee8a6ad6b43cc8d3b8f8be83e4`, `wall_ms=98411..106677`, `peak_rss_kib=34524..34636`), `lean_files_checked=2`, `lean_findings_count=0`, `lean_notices_count=0`, `prereg_check.passed=True` (`a6210e238ccae526fec778a29200f73a58c9bd3d < 432637dd0c3b9c2f3315442866e02ef6bd95e038`), `ancestor_permissions.passed=True`, `safety_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `symlink_count=0`.

---

## 3. R1 Closure Verification (`3/3 P1 + 6/6 P2` — 100% CLOSED)

| R1 ID | Verification Evidence on `432637dd0c3b` | Status |
|---|---|---|
| **R1 `P1-1`** | `verify_p393_p395.py:1422-1488` and `results.json:2-55` populate all `5/5` in-script `kill_gates` (`True`) alongside explicit `gate_verification_scope` (`in_script_verified` vs `external_cli_gates_required` for `KG-4`, `KG-5a`, `KG-5b`), and `REPORT.md:8, 131-136` documents exact reproducible flags (`--max-mutants 0` on `mutate`; `--plan-commit` & `--data-commit HEAD` on `audit-check --prereg-check`), live-verified `PASS` with `0` findings. | **CLOSED** |
| **R1 `P1-2`** | `verify_p393_p395.py:74-111, 867-972, 1161-1168` compiles/runs live `DiagMechanism.lean` on Lean `4.36.0`, fail-closes on all `6` tactic-mechanism witnesses (`diag_grind_true`, `diag_grind_one_plus_one`, `Lean.Grind.CommRing.Stepwise.imp_1eq`, `Lean.Omega.Decidable.or_not_not_of_not_and`, `diag_omega_clean`, `diag_omega_conj_leak` + `pp.explicit` hashes), gates `KG-2` (`:1435`), and persists `tactic_mechanism_diagnostics` in `results.json:1178-1241`. | **CLOSED** |
| **R1 `P1-3`** | `verify_p393_p395.py:1052, 1190-1193, 1426` executes `[lake_exe, "env", "leanchecker", "--fresh", "Spec"]`, records `leanchecker_spec_fresh: True` into `KG-1`, and `test_p393_p395.py:121-125` asserts exact `--fresh` `argv`. | **CLOSED** |
| **R1 `P2-1`** | `verify_p393_p395.py:1232, 1407-1413, 1447, 1502` tests measured `seq_null_q` (`57/73`) directly in `R5-06` and `seq_null_self_check_rejected` (`test_p393_p395.py:553, 699`). | **CLOSED** |
| **R1 `P2-2`** | `verify_p393_p395.py:13, 1153` updates counts to `20` R5 controls & `6` omega conjunction leaks; `Spec.lean:757` drops stale `"Riccati"` label; `REPORT.md:6` clarifies `nice -n 10` CPU niceness & observed RSS (`~33.6–33.8 MiB`, matching `34,224–34,636 KiB` observed) while keeping `PREREGISTRATION.md` untouched (`f5f1085db409...`). | **CLOSED** |
| **R1 `P2-3`** | `verify_p393_p395.py:1091, 1125` initializes `leanchecker_pass_rc: int | None = None` for empty passing subsets (`test_p393_p395.py:708-715` asserts `leanchecker_rc is None` on `empty_decide`). | **CLOSED** |
| **R1 `P2-4`** | `verify_p393_p395.py:386-438, 463-490, 1463-1464` enforces `strip_lean_comments` + `THM_STMT_RE` statement parity (`30/30` Part A + `6/6` mitigation + `10/10` prelude blocks) and `test_p393_p395.py:101-220` enforces exact `argv` lists. | **CLOSED** |
| **R1 `P2-5`** | `verify_p393_p395.py:61, 236-335, 376-384, 856-864, 1522-1524` implements `_open_nofollow_dir` full-ancestor walk, `read_regular_bytes` `O_NONBLOCK` + pre/post `fstat`, `write_atomic_utf8` write-all + `fsync(dir_fd)` + `.tmp` unlink, strict `LEAN_4360_VER_RE`, `_invoke_cmd` timeout/OS wrapping, and `canonical_json` float guard (`test_p393_p395.py:251-350, 718-736`). | **CLOSED** |
| **R1 `P2-6`** | `verify_p393_p395.py:703, 1440, 1444` gates `abab_lin_est - true_diff == -slope_m` (`-3/2`), and `test_p393_p395.py:316-318, 529, 645-688` tests FIFO rejection, `abab_lin_bias`, and CLI `main()` (`--write`, `--check`, `stderr` telemetry separation). | **CLOSED** |

---

## 4. Enumerated R2 Findings (`P0: 0 | P1: 0 | P2: 6`)

### `[P0]` Critical — None

Zero Lean soundness defects, zero vacuity or hidden contradictions, zero forbidden axioms, zero floating-point leaks in the exact trust path, zero R5 control escapes, and zero mismatches across `PREREGISTRATION.md`, `Spec.lean`, `VerifyAxioms.lean`, `verify_p393_p395.py`, `results.json`, and `REPORT.md`.

### `[P1]` Major — None

All three R1 P1s are closed and verified; blinded external `deepseek-v4-pro` confirmed `0` P0 and `0` P1 defects.

### `[P2]` Minor / Hardening / Polish (`6` Items, External `P2-1..P2-6` Confirmed by Router)

| ID | File:Lines | Observation & Mechanism | Impact | Suggested Hardening |
|---|---|---|---|---|
| **P2-1** | `verify_p393_p395.py:1538-1542` | `--live-lean` CLI flag is parsed into `args.live_lean` (`:1538`) and never read (`run_full_verification` always runs live Lean). | Cosmetic no-op flag (`--live-lean --check` and `--check` behave identically). | Either document explicitly in `--help` as an intentional compatibility no-op or assert/reference `args.live_lean`. |
| **P2-2** | `verify_p393_p395.py:1430-1436` | `KG-2_live_tomography_120_cells` checks total cell count (`120`), `constructive` (`30`, `0` choice), mitigation, and mechanism diagnostics, leaving `omega` (`12`/`6` leaks), `decide` (`2`), and `grind` (`25`/`25` leaks) empirical counts and subset `leanchecker_rc == 0` verified by `run_live_lean_certification` + `--check` byte parity rather than inside the `KG-2` boolean dict. | Benign under `--check` + `run_live_lean_certification` (`require(r_cchk.returncode == 0)`), slightly looser standalone `KG-2` summary predicate. | Add explicit `strategy_summary["omega"/"decide"/"grind"]` `leanchecker_rc == 0` and non-vacuous status assertions inside `KG-2`. |
| **P2-3** | `verify_p393_p395.py:531` | `check_pure_init_axioms` returns `"choice_free": True` as a literal after checking `FORBIDDEN_AXIOMS` / `ALLOWED_SPEC_AXIOMS` at `:518-520`. | Semantically accurate (unreachable if any choice axiom exists), minor readability nit. | Compute `"choice_free": "Classical.choice" not in union_axioms` (with explicit check) for self-documentation. |
| **P2-4** | `verify_p393_p395.py:64-65, 386-438` | `strip_lean_comments` handles `--`, nested `/- -/`, and `"..."` string escapes but does not model Lean char literals (`'a'`) or raw `r#"..."#` strings; `THM_DECL_RE`/`THM_STMT_RE` require column-0 `^theorem`. | Latent robustness only; `Spec.lean` uses column-0 `theorem` declarations without pathological char/raw literals. | Track char literals in `strip_lean_comments` if arbitrary Lean inputs are added in future studies. |
| **P2-5** | `verify_p393_p395.py:1317` | `verify_kg5_in_script_hygiene` checks `ELF` magic and `\r` bytes before calling `raw.decode("utf-8")` without catching `UnicodeDecodeError`. | Untriggered on valid UTF-8 study files; a stray non-UTF-8 non-ELF binary would raise `UnicodeDecodeError` instead of `VerifyError`. | Wrap `raw.decode("utf-8")` in `try/except UnicodeDecodeError` raising `VerifyError("KG5_NON_UTF8", ...)`. |
| **P2-6** | `verify_p393_p395.py:1363-1365` | `_parse_frac_str` splits on `"/"` without guarding missing/extra `"/"` or non-int components into `VerifyError`. | Untriggered since only fed by `frac_str()` output at `:1407-1408`. | Validate `parts = text.split("/")` (`len == 2`) and raise `VerifyError` on malformed strings. |
