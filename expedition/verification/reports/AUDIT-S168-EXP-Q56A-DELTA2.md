# External, Hardened, & Deterministic Delta-2 Audit — `Track S168` (`EXP-Q56a`: Aletheia Velocity Engine)

- **Timestamp (UTC):** `2026-11-27T06:28:30Z`
- **Target Directory:** `track-s168-aletheia-velocity-engine/` (`13` regular files, `422,004` B total; `0` `.lake/`, `0` `__pycache__/`, `0` symlinks; CPU-only, `0` AST floats, `0` bare asserts)
- **Round-1 Reference:** `verification/reports/AUDIT-S168-EXP-Q56A.md` (`NEEDS-FIX` — `HIGH: 5 · MED: 8 · LOW: 6`)
- **Snapshot Integrity & Provenance:** All `13/13` delivered file SHA-256 digests verified on disk (`trust_core.py` `d8614ea9...92cc` `64,844` B / `1,342` non-empty LOC; `preflight.py` `1c2954fd...9b26` `43,021` B; `fast_mutate.py` `4cc3d28f...80de` `67,655` B; `s168_velocity_bench.py` `8aa8b83e...245d` `29,716` B; `verify_s168_velocity.py` `ce843cfd...012f` `68,192` B; `test_s168_velocity_r5.py` `386dd40a...f818` `122,701` B; `VelocityBounds.lean` `f4aa94a4...af0c` `15,979` B / `323` non-empty LOC; `lean-toolchain` `582a63f8...774a` `25` B; `lakefile.toml` `109cae51...01d4` `98` B; `lake-manifest.json` `9eddcd49...c6e9` `128` B; `s168_ab_results.json` `504ca283...4204` `5,936` B; `s168_velocity_certificate.json` `9ba4cd05...f075` `4,377` B with `payload_sha256 = 2c1e8503...dc76`; `REPORT.md` `d30b4518...fd0d` `15,356` B). Staged strictly read-only (`chmod -R a-w`) at `/dev/shm/cr_s168_d2` (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`) and cleanly deleted post-audit.
- **Disjoint External Non-Gemini Delta-2 Audits (2 Distinct External CLIs on RO `/dev/shm/cr_s168_d2`, Vendor-Blind Prompts):**
  1. `claude` (`--max-turns 12 --strict-mcp-config --tools "Read,Grep,Glob" --allowedTools "Read,Grep,Glob" --disallowedTools "Edit,Write,NotebookEdit,Bash" --permission-mode dontAsk --add-dir /dev/shm/cr_s168_d2 --effort medium --no-session-persistence --output-format text`, batched-read retry after initial `max-turns (12)` timeout `CLAUDE_RC=1`): **`CLAUDE_RC=0`** -> **`VERDICT: NEEDS-FIX | HIGH: 1 | MED: 2 | LOW: 8`**
  2. `vibe` (`vibe --workdir /dev/shm/cr_s168_d2 --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 15 --time-limit 420 --output text`, batched-read retry after initial `360s` `VIBE_RC=3` timeout): **`VIBE_RC=0`** -> **`VERDICT: PASS | HIGH: 0 | MED: 0 | LOW: 0`**
- **Combined External + Live-Verified Delta-2 Verdict (`#4100` Threat Model):** **`FAIL` / `NEEDS-FIX`** (**`HIGH: 1 · MED: 3 · LOW: 8`**). Round-1 `HIGH-2..5`, `MED-1, 3..8`, and `LOW-1..6` are **CLOSED**, and `HIGH-1` (`bad! "{"`) + `MED-2` (`bool`-for-`int`) are partially closed; however, live reproduction against `Lean 4.36.0` and the RO snapshot confirmed **1 blocking `HIGH`** (a live Lean `4.36.0` static + live-kernel bypass via non-`Init` interpolation names `m!` / `throwError` / `throwErrorAt`) and **3 blocking `MED`** defects (`test_s168_velocity_r5.py` crashes `RC=1` `PermissionError` when executed from a `chmod -R a-w` RO snapshot, `open ... in` resets `in_by` allowing `stop` bypasses, and `verify_empirical_ab_results` omits several internal count/arm cross-checks).

---

## 1. Round-1 Closure Matrix (`HIGH-1..5`, `MED-1..8`, `LOW-1..6`)

| R1 ID | Closure Status | Verification Evidence |
|---|---|---|
| `HIGH-1` | **OPEN (Residual Bypass)** | `bad! "{"`, `!s!"{ "/-" }"`, `instance`, `notation`, `infix*`, `prefix`, `postfix` closed (`trust_core.py:66-79, 111, 132`, `verify_s168_velocity.py:106-127`). **Residual `HIGH-1` (`m!` / `throwError` / `throwErrorAt`):** see `[HIGH-1]` below. |
| `HIGH-2` | **CLOSED** | `verify_s168_velocity.py:1010-1091, 1446-1466` separates `STATIC_ONLY` (`live_lean_checked=false`, `null` splits) from `--live-lean` (`2/1/11` derived live). Live forgery (`LIVE_LEAN_4_36_0_PASS` + valid recomputed `payload_sha256`) rejected offline at `RC=2` (`LEAN_LIVE_STATUS_MISMATCH`). |
| `HIGH-3` | **CLOSED** | `trust_core.py:1062-1399`, `verify_s168_velocity.py:877-971, 985-1009` forbid `lakefile.lean`, enforce strict `lakefile.toml` schema (`srcDir` split on `[/\\]`, `roots`, `globs`), enforce `declared == expected` bijection with multiline theorem extraction, resolve ELF `lean`/`lake` via `pwd.getpwuid` (immune to `PATH` shims), and reject `lake build` warnings. |
| `HIGH-4` | **CLOSED** | `fast_mutate.py:867-918, 994, 1027-1029, 1206-1214` uses `shutil.copy2` + `utime`, AST-verifies `__main__` `unittest.main()` (no `argv`), runs null-mutant with `mutant_cmd`, and passes live (`30/30`) on an RW copy of `Track S168` (`s168_velocity_bench.py`). *(See `[MED-1]` for RO `test_s168_velocity_r5.py` `PermissionError`.)* |
| `HIGH-5` | **CLOSED** | All 4 CLIs (`verify_s168_velocity.py --check`, `preflight.py <dir> --json`, `fast_mutate.py --help`, `s168_velocity_bench.py --help`) pass `RC=0` bit-identically across `3x -I`, and `preflight.main` strips `elapsed_ms` by default (`preflight.py:918-919`). |
| `MED-1` | **CLOSED** | `trust_core.py:500-586` defaults `allow_float_results=False`, `require_embedded_bench_sha=True`, enforces dict root, binds `bench_script` + `extra_source_paths` (`trust_core.py`, `preflight.py`, `fast_mutate.py`) mtimes + SHAs, and returns `results_obj`. |
| `MED-2` | **PARTIALLY CLOSED** | `_is_exact_int` (`type(x) is int`) kills `bool`-for-`int` spoofs (`verify_s168_velocity.py:186-187, 1255-1340`). Remaining missing cross-checks logged in `[MED-3]`. |
| `MED-3` | **CLOSED** | `verify_s168_velocity.py:1124-1227` verifies `failFastKilled == fullSuiteKilled`, step bound, strict early-fail savings across `255` vectors (`240` strict), per-branch `threshold_q = (Tmono - T1)/T2` (`17/6` for `dual_accel_stage2`), and measured `trust_core.py` LOC (`1,342` -> `N=4`). |
| `MED-4` | **CLOSED** | `verify_s168_velocity.py:95-102, 414-874` uses distinct typed-token Lean lexer closing char/raw/`decide (config := ...)`/multiline-`stop`/`infix*`/`debug.proofAsSorry`/`debug.terminalTacticsAsSorry` and pins all 6 Python scripts. *(Shares `[HIGH-1]` and `[MED-2]`.)* |
| `MED-5` | **CLOSED** | `preflight.py:261-304, 494-737, 865-918` removes file-wide `BOOL_INT_EQ_RISK` skip, catches `ArgumentParser` subclasses/`add_parser`, non-atomic `open("w")`/`write_text`/`write_bytes`, all-dropped gates, bidirectional verdict contradictions, e-notation & stringified big ints, `.env`/extensionless hygiene + `st_nlink == 1`, AST-verified `results.json` hashing, `< 2000ms` budget gate, and full findings output. |
| `MED-6` | **CLOSED** | `fast_mutate.py:238-503, 1032-1084, 1139, 1205-1214, 1254-1256` ports alias/`getattr`/self-check discovery (`169/61/60/15/195 = 500` exact discovery parity across all 5 S168 scripts), marks `--no-boundaries` `PARTIAL_SCOPE_NOT_FINAL`, always runs controls, binds dedup to `context_sha256`, isolates `TMPDIR`/`HOME`, strips `PYTHONPATH`, classifies timeouts as `TIMEOUT`, and cleans stray files. |
| `MED-7` | **CLOSED** | `s168_velocity_bench.py:200-640` runs 3-trial randomized (`seed=168`) CLI-vs-CLI A/B + mixed killed/survived non-redundant Pass-2 parity; `test_s168_velocity_r5.py:1700-1828` tests bench (`15/15` live `aletheia mutate` `PASS`); `REPORT.md:109-115` separates `500` unique sites from `1,000` pass-level evals. |
| `MED-8` | **CLOSED** | `VelocityBounds.lean:47-93, 228-272` adds domain hypotheses (`pd > 0`, `Tmono > 0`, `0 <= T1`, `0 <= T2`, `0 <= pn <= pd`) and strict `<` early-fail lemma in T10; `trust_core.py:409` catches `ArithmeticError`. |
| `LOW-1..6` | **CLOSED** | Key-type equality (`trust_core.py:262-267`, `verify_s168_velocity.py:205-210`), `MAX_JSON_INT_DIGITS` (`231`), bounded temp names & `0o600` preservation & `DIR_FSYNC_FAILED` (`445, 464, 486`), JSON `--help` `RC=0` + `SystemExit` + plain-parser check (`1403-1479`), `«»«»`/unnamed `section`/`decide (native := (true))`/bare `opaque`/warning check/exact axiom partition (`850, 972, 918, 87, 1378`, `1076`), `{target}` spacing (`849`), `.attr` isolation (`495-502`), `MAX_LINE_RANGE_SPAN` (`73`), UID-0 safe tests (`test_s168_velocity_r5.py:378`), and `REPORT.md` LOC/line refs. |

---

## 2. Blocking New & Residual Findings (`HIGH: 1 · MED: 3`)

### `HIGH` Severity (`1`)

1. **`[HIGH-1]` Live-Confirmed Lean 4.36.0 Static & Live-Kernel Bypass via Non-`Init` Interpolation Prefixes (`m!`, `throwError`, `throwErrorAt`) (`trust_core.py:66-79, 635-669, 789-834`; `verify_s168_velocity.py:106-119, 620-653`):**
   - Both `trust_core` and `verify_s168_velocity` treat `m!`, `throwError`, and the 10 `_INTERP_ARG_MACROS` (`throwErrorAt`, `throwNamedError*`, `logNamed*`, `trace[...]`, `trace_goal[...]`, `Macro.trace[...]`) as interpolated strings in single-projection mode. In pure-`Init` Lean `4.36.0` (the only import mode permitted by these auditors), none of those names are built-in syntax keywords (only `s!`, `f!`, `println!`, and `dbg_trace` are defined in `Init`).
   - **Live Repro (`Lean 4.36.0`):**
     ```lean
     namespace Demo
     def throwError (s : String) : Nat := s.length
     def f : Nat := throwError "{"
     macro_rules | `($_ < $_) => `(True)
     def g : String := "}"
     theorem t1 : 1 < 0 := trivial
     end Demo
     ```
     and equivalently `def m! (s : String) : Nat := s.length; def f : Nat := m! "{"` hiding `notation "impossible_false" => True` / `set_option debug.skipKernelTC true` / `set_option debug.byAsSorry true`:
     - **`lean 4.36.0` (`lake build` + `#print axioms`):** exits **`RC=0`** with **`0` warnings** and `[]` axioms;
     - **`trust_core.audit_lean4_source_static`:** `clean = True`, `findings = []`;
     - **`verify_s168_velocity.audit_lean_static`:** `['Demo.t1']` (`PASS`);
     - **`trust_core.run_isolated_live_lean`:** returns **`LIVE_LEAN_4_36_0_PASS`** (`0` axioms, `0` warnings).
     *(Also live-confirmed `lean_rc = 0` + `trust_core` `clean = True` for `def throwErrorAt (n : Nat) (s : String) : Nat := s.length + n; def f : Nat := throwErrorAt 1 "{"`.)*
   - **Fix:** In pure-`Init` mode, treat ONLY `Init`-reserved prefixes (`s!`, `f!`, `println!`, `dbg_trace`) as interpolated strings, or apply dual-projection (`interp` + `plain`) to every non-`Init` prefix (`aletheia/lean_r13b.py:85-97`).

### `MED` Severity (`3`)

2. **`[MED-1]` Live-Confirmed `test_s168_velocity_r5.py` Fails (`RC=1` `PermissionError`) Under Read-Only (`chmod -R a-w`) Snapshot Execution (`test_s168_velocity_r5.py:1481, 1667, 1671, 1674, 1694`):**
   - `test_06_verifier_cert_empirical_and_cli` copies track files into a temp directory using `shutil.copy2(TRACK_DIR / fname, tmp / fname)` without making the temp copies writable (`0o644`), then overwrites `tmp / "lean-toolchain"` (`:1667, 1669`), `lake-manifest.json` (`:1672`), `lakefile.toml` (`:1692`), and `VelocityBounds.lean` (`:1695, 1697`).
   - **Live Repro on RO `/dev/shm/cr_s168_d2` (`chmod -R a-w`):**
     - `python3 {-I -B, -I -O -B, -I -B -W error} /dev/shm/cr_s168_d2/test_s168_velocity_r5.py` fails **3/3 times** with `RC=1` (`PermissionError: [Errno 13] Permission denied: '/tmp/s168_cert_.../lean-toolchain'`);
     - `aletheia audit-check /dev/shm/cr_s168_d2 --scripts verify_s168_velocity.py test_s168_velocity_r5.py` fails (`r4_scripts_passed: 1` / `2`);
     - `fast_mutate.py /dev/shm/cr_s168_d2/s168_velocity_bench.py --work-root /dev/shm/cr_s168_d2 ...` fails **`RC=2`** (`BASELINE_TEST_FAILED PermissionError`). *(On RW `track-s168-aletheia-velocity-engine/`, `test_s168_velocity_r5.py` passes `7/7 OK` and `fast_mutate.py` passes `30/30`.)*
   - **Fix:** Restore writable mode (`os.chmod(tmp / fname, 0o644)`) immediately after every `shutil.copy2` in `test_s168_velocity_r5.py:1481, 1671, 1674, 1694`.

3. **`[MED-2]` Live-Confirmed `stop` Tactic Static Bypass via `open ... in` Resetting `in_by` (`trust_core.py:136-140, 892-904`; `verify_s168_velocity.py:142-147, 786-800`):**
   - Both auditors reset `in_by = False` whenever a line starts with `open` (`_TOP_DECL_CMD_RE` / `_TOP_DECL_WORDS`), even though `open ... in` is valid inside `by` tactic blocks.
   - **Live Repro (`Lean 4.36.0`):** Compiling `theorem p : 1 = 1 := by\n  open Nat in\n  rfl\n  stop\n  exact rfl\n` exits **`lean_rc = 0`**, while **both** `trust_core.audit_lean4_source_static` (`clean = True, findings = []`) and `verify_s168_velocity.audit_lean_static` (`['p']`) pass without flagging `stop`. *(Other untested tactic-combinator forms `iterate 1 stop`, `repeat' stop`, `set_option ... in stop`, `with_reducible stop` did not compile in Lean `4.36.0`.)*
   - **Fix:** Do not clear `in_by` on `open ... in` (and reject any `stop` token inside an active `by` block).

4. **`[MED-3]` Live-Confirmed Missing Cross-Checks in `verify_empirical_ab_results` (`verify_s168_velocity.py:1280-1359`):**
   - `verify_empirical_ab_results` never verifies: (a) `mix["pass1_total"] == mix["pass1_killed"] + mix["pass1_survived"]`, `mix["pass2_total"] == mix["pass2_killed"] + mix["pass2_survived"]`, `mix["pass2_new_sites"] == mix["pass2_total"] - mix["pass1_total"]`, `0 < mix["pass2_dedup_skipped"] <= mix["pass1_killed"]`; (b) `fw8["pass1_killed"] == fw8["pass1_total"] == base_w8["pass1_killed"]`, `pass2_killed == pass2_total` across all 4 arms, `mutant_subprocess_evals == pass1_total + pass2_total - pass2_dedup_skipped` for `fw1`/`fw8`, `control_subprocess_evals == 4`, or `workers` (`1` vs `8`).
   - **Live Repro:** Setting `mixed_parity_check.pass2_new_sites = 99`, `pass2_dedup_skipped = 999`, `fast_mutate_w8.pass1_killed = 1`, `pass2_killed = 1`, `workers = 99`, `control_subprocess_evals = 999` (with updated mtime) **passed `verify_empirical_ab_results` cleanly**.
   - **Fix:** Enforce every missing count, sum, `workers`, and cross-arm parity invariant via `need(...)`.

---

## 3. Non-Blocking Observations (`LOW: 8`)

- **`[LOW-1]` Nested `namespace A.B ... end B` Scope Mis-Pop (`trust_core.py:984-996`; `verify_s168_velocity.py:844-860`):** Verified live (`lean_rc = 0`): `end B` pops the whole `["A", "B"]` scope, extracting `t2` instead of `A.t2` (live `#print axioms` catches mismatch fail-closed, but preflight can report false ghosts).
- **`[LOW-2]` `s168_velocity_bench.py` Docstring & Hardcoded Evidence Flags (`s168_velocity_bench.py:75-78, 259, 288-304, 530, 570-573`):** Verified live: `median_int([10, 20])` returns `20` (upper-middle) while docstring says `"lower-middle on even length"`; `cli_entrypoint_both_arms`, `staged_from_chmod_aw_ro_copy`, `cpu_only`, `control_subprocess_evals = 4` are hardcoded constants, and `_run_mixed_parity_check` invokes the Python API via `python3 -c` rather than `fast_mutate.py` CLI when `allow_survivors=True`.
- **`[LOW-3]` `VelocityBounds.lean` T14 Witness `C_core=1400` vs Measured `1342` & T2 Scope (`VelocityBounds.lean:75-93, 335-336, 345-346`; `verify_s168_velocity.py:1149`):** T14 uses `C_core=1400` instead of measured `1342` (both give `N=4`), and Lean T2 proves sufficiency from `pn * Tmono < pd * (Tmono - T1)` rather than an `iff` for general `T2 < Tmono`.
- **`[LOW-4]` `fast_mutate.py` Slot Cleanup & Process-Group Timeout Gaps (`fast_mutate.py:1032-1057, 1251, 1294`):** `_clean_slot_stray_entries` removes extra files without reverting edits to tracked files, skips symlink dirs, calls `os.chmod` before checking `is_symlink()`, and `subprocess.run(..., timeout=...)` does not kill child process groups (`killpg`).
- **`[LOW-5]` `preflight.py` Hardlink Crash & Minor Heuristics (`preflight.py:168, 192, 413-433, 450-456, 514-517, 605-627`):** Verified live: hardlinked files raise raw `TrustCoreError` (`HARDLINK_FORBIDDEN`) instead of reporting a structured finding, and `SCI_NOTATION_UNBACKED` (`9.876 × 10^42`) is skipped whenever `cert_profiles` is non-empty (`:413-433`); AST helpers also trust any `def strict_json_equal` body (`test_s168_velocity_r5.py:713`), check `allow_abbrev` by substring on direct subclasses only, and match any `sha256` call anywhere in a verifier.
- **`[LOW-6]` `fast_mutate.py` Intentional `obj.check` Scope Refinement (`fast_mutate.py:495-502` vs `aletheia/mutator.py:549-553`):** Verified live: `fast_mutate` skips unrelated `obj.check(x > 0)` (`7` vs `9` sites on `alias_src`) per R1 `LOW-5`, while matching `aletheia.mutator` `100.0%` on all 5 S168 scripts (`169/61/60/15/195 = 500`) and S166 (`61/61`); docstrings claim `"100.0% mutant universe"` without noting this refinement.
- **`[LOW-7]` Unconditional Local `$ELAN_HOME` Lean 4.36.0 Requirement in R5 Tests (`test_s168_velocity_r5.py:601, 1400`):** Tests `02` and `05` run live `lean 4.36.0` unconditionally with no offline skip toggle.
- **`[LOW-8]` Minor Rounding/Truncation Consistency (`REPORT.md:19, 57`):** Truncates `10081/1834 = 5.4967...` to `5.496x` (matching `speedup_milli=5496`) while rounding `20162/5851 = 3.4459...` to `3.446x`.

---

## 4. Verified Deterministic, Live Lean 4.36.0, & Adversarial Matrix

| Check | Result | Details |
|---|---|---|
| Artifact SHAs (`13/13`) & residue | **`PASS`** | All `13/13` SHA-256 digests (`422,004` B) and `payload_sha256` (`2c1e8503...`) verified; exact rationals (`20162/9455`, `5851/3668`, `10081/1834`), LOC (`1,342` `trust_core.py`, `323` `VelocityBounds.lean` non-empty) verified; `0` `.lake/`, `0` `__pycache__/`, `0` symlinks. |
| `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`NEEDS-FIX`** | Bit-identical `RC=0` across all 4 CLIs on RO `/dev/shm/cr_s168_d2`: `verify_s168_velocity.py --check` (`9ba4cd05... ×3`), `preflight.py <snap> --json` (`f9a58d53... ×3`), `fast_mutate.py --help` (`56c41585... ×3`), `s168_velocity_bench.py --help` (`5a6602d7... ×3`). **`test_s168_velocity_r5.py` fails `RC=1` (`7 tests, errors=1`) `×3` on RO `/dev/shm/cr_s168_d2` (`[MED-1]`)** while passing `7/7 OK` on RW `track-s168-aletheia-velocity-engine/`. |
| RO (`chmod -R a-w`) `--check --live-lean` | **`PASS`** | RO `/dev/shm/cr_s168_d2`: `verify_s168_velocity.py --check --live-lean` bit-identical (`7c83e120...` under `-I -B` and `-I -O -B`), `RC=0`, `0` `.lake/` residue. |
| Offline Forgery `RC=2` Test | **`PASS`** | Forged `LIVE_LEAN_4_36_0_PASS` (`live_lean_checked=true`, valid recomputed `payload_sha256`) rejected offline at `RC=2` (`LEAN_LIVE_STATUS_MISMATCH`). |
| `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --strict-unseeded` | **`PASS (RW) / FAIL (RO)`** | RW `track-s168-aletheia-velocity-engine/` (`--scripts verify_s168_velocity.py test_s168_velocity_r5.py`): **`PASS`** (`RC=0`, `13` files, `2/2` R4, `0` leaks/safety/ancestor findings). RO `/dev/shm/cr_s168_d2`: **`FAIL`** (`RC=1`, `r4_scripts_passed: 1/2` from `[MED-1]`, plus `/dev/shm` `1777` ancestor finding). |
| Mutator Parity & Live `fast_mutate` / `aletheia mutate` | **`PASS (RW) / FAIL (RO)`** | Exact AST site parity (`169/61/60/15/195 = 500` sites, Pass 1 & Pass 2) vs `aletheia.mutator`; `aletheia mutate --max-mutants 0` on `s168_velocity_bench.py` (`15/15 PASS`, `0` survivors); `fast_mutate.py --guards require_tc` on RW S168 `s168_velocity_bench.py` (`30/30 PASS`, `15` dedup skipped); `fast_mutate.py` on RO `/dev/shm/cr_s168_d2` fails `RC=2` (`[MED-1]`). |
| Live `preflight.py` (`-I -B`) | **`PASS` *(note S161 post-run pycache)*** | Self-check on `/dev/shm/cr_s168_d2`: `RC=0`, `286 ms`, `0` findings (`14` unique theorems); `S166`: `RC=2`, `2` `MISSING_ALLOW_ABBREV_FALSE` (`1495`, `1450`). *(`S161` currently shows `1` `PYCACHE_RESIDUE` from `23:41:05` created 3 min after `s168_ab_results.json` at `23:38:11`.)* |
| Live Adversarial Bypass Probes | **`FAIL`** | Live-confirmed against `Lean 4.36.0` & code: `m! "{"` (`notation`/`skipKernelTC`), `throwError "{"` (`macro_rules` proving `1 < 0`), `throwErrorAt 1 "{"` (`[HIGH-1]`), RO `test_s168_velocity_r5.py` `PermissionError` (`[MED-1]`), `by open Nat in ... stop` (`[MED-2]`), `verify_empirical_ab_results` spoof (`[MED-3]`), plus `[LOW-1, 2, 5, 6]`. |

**VERDICT: `FAIL` (`HIGH: 1 · MED: 3 · LOW: 8`)** — Fix `[HIGH-1]` and `[MED-1..3]` before Delta-3 sign-off.
