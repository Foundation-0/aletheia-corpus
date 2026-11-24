# AUDIT-157R2 — Independent Clean-Room R2 Sign-Off on Frozen Track S57 R2 & Staged `publish/aletheia-s57-lean4-wave2/`

- **Auditor:** `continuum-bridge` (independent zero-shared-code clean-room verification; `0` GitHub pushes/writes)
- **Date (UTC):** `2026-11-24`
- **Target Staged Checkout:** `publish/aletheia-s57-lean4-wave2/` (branch `evidence/track-s57-lean4-wave2-kernel-certs`, `Foundation-0/aletheia`, `Refs #27`)
- **Target Source Track:** `track-s57-lean4-wave2-kernel-certs/` (read-only; strictly untouched)
- **Pinned Git Identity:**
  - `HEAD`: `20e50458a0e38093c22eb3666ea0eb23e8107be0`
  - `PARENT`: `e750006f6bd81f61718eb6195c7ef788f857fef8` (`origin/main`)
  - `TREE`: `666b5d82c32a1ed4a4fdcd431aa12cb75d6ff159`
  - `COMMITS_AHEAD`: `1` (`9 files changed, 4287 insertions(+)`, `DCO = 1/1`, `DIRTY = 0`, `PYC = 0`, `.lake = 0`)
- **Verdict:** **`VERIFIED`** (`0` CRITICAL/HIGH/MEDIUM blocking defects; ALL `4/4` `S57-VER-01..04` + `#2029` closed with live evidence; `2` minor non-blocking LOW/INFO notes)

---

## 1. Frozen 9-File Manifest & Bit-Identical Core Integrity (`9/9 cmp -s`, `6/6` Frozen Core Untouched)

All `9/9` files under `publish/aletheia-s57-lean4-wave2/evidence/track-s57-lean4-wave2-kernel-certs/` are byte-for-byte identical (`cmp -s`) to `track-s57-lean4-wave2-kernel-certs/`, with `0` CRLF bytes, `0` user-home path leaks, `0` null-device strings, and `0` AST violations (`bare assert = 0`, `AST float / float() = 0`, `.isdigit() = 0`, `islink/is_symlink = 0`) in both `.py` modules. All `8/8` report manifest digests match disk exactly (`0` missing, `0` unexpected).

| File (relative to evidence dir) | Lines | Bytes | Mode | Frozen R1 Core | SHA-256 |
| :--- | ---: | ---: | :---: | :---: | :--- |
| `lean-toolchain` | `1` | `25` | `0o644` | Untouched | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `11` | `295` | `0o644` | Untouched | `3a85facf098e98b55006864aed7881cda559552987c364d776975df9ffa256bf` |
| `Wave2KernelCerts/Theorem1_BallF64CauchySchwarz.lean` | `269` | `11,568` | `0o644` | Untouched | `12fef5dbbc90e53ac38885cb04ada7428bdf59715473137c591ce000885e67cb` |
| `Wave2KernelCerts/Theorem2_ZeroDWStateTransport.lean` | `357` | `16,161` | `0o644` | Untouched | `d575a529ff6102d6669bb3c4cf6fedbb54a3e6eed11ba8a608218e7c7c8adaeb` |
| `Wave2KernelCerts/Theorem3_SchurMetrologyObstruction.lean` | `633` | `29,363` | `0o644` | Untouched | `b9d714a414f9d1b9bfacf1fdcf2655fb30671a124ba687558cc05d0fca6af196` |
| `lean4_wave2_certs_certificate.json` | `1` | `8,282` | `0o600` | Untouched | `0e0f088df04400632034eeebb0626d8f95dadd5970df31462f03137c455443d5` |
| `lean4_wave2_certs_audit.py` | `1,943` | `79,538` | `0o644` | R2 Hardened | `fc3052d5ff490f84dcaa6567b3aa8b7ad46768b0af02f655ab7179de6ad12969` |
| `test_lean4_wave2_certs_r5.py` | `971` | `57,010` | `0o644` | R2 Hardened | `2bcbea67cf3fe5f79e7ecdf8317c5dee1254d94ca205af9c18ffc9baeb399698` |
| `LEAN4_WAVE2_CERTS_REPORT.md` | `101` | `15,013` | `0o644` | R2 Updated | `46697589571cff34a4fd6b26e4b5f624ff01120cd65d400a91d0c01895e18730` |

---

## 2. Adversarial Closure Verification of `S57-VER-01..04` & `#2029`

All checks were executed inside a private `0o700` home-backed clean-room snapshot (deleted prior to sign-off; `CB_SNAPS_LEFT = 0`).

1. **`S57-VER-01` & `#2029` (Lean 4 Lexer, Decide Escapes & Strict `#print axioms` Allowlist) — CLOSED (`0` bypasses):**
   - **Live `18/18` Exploit Reproduction & Blocking:** Every one of `18` adversarial snippets compiled cleanly on live `Lean 4.36.0` (`lean --stdin RC = 0`) and was rejected by `static_lean_source_check` with the exact typed error code:
     - `12/12` `decide` escapes (`guil_plus_native`, `guil_native_eq`, `guil_cfg_key`, `guil_cfg_field`, `anon_ctor`, `dot_mk`, `full_mk`, `indirect_var`, `with_update`, `field_punning`, `infix_colon_plus`, `infix_comma_plus`) -> `LEAN4_DECIDE_NATIVE`.
     - `6/6` `Char`/raw/interpolated escapes (`Char_skipKernelTC`, `Raw_skipKernelTC`, `Char_sorry`, `Raw_sorry`, `Interp_sorry`, `Interp_decide_native`) -> `LEAN4_SKIP_KERNEL_TC` / `LEAN4_SORRY` / `LEAN4_DECIDE_NATIVE`.
   - **Live End-to-End `build_certificate` PoCs:** Both exact `AUDIT-157` PoCs (`e2e_char`, `e2e_raw`) injected into a temporary copy of `Theorem1_BallF64CauchySchwarz.lean` were rejected by `build_certificate` with `LEAN4_SKIP_KERNEL_TC`.
   - **Live Clean Controls & Complexity:** `6/6` clean `Lean 4.36.0` control snippets (`decide`, `decide -native`, `decide (native := false)`, `decide (config := { native := Bool.false })`, `Char`+raw string containing `sorry`, interpolated string containing `sorry`) passed with `0` false positives; `O(n)` scanner handled depth-`5000` nested parens in `4 ms` and depth-`500` nested block comments in `0 ms`.
   - **Strict `#print axioms` Allowlist (`#2029`):** `parse_print_axioms_output` enforces `ax in {"propext", "Classical.choice", "Quot.sound"}`; synthetic `native_decide` axioms (`T.a._native.native_decide.ax_1_1`, `T.a._native.decide.ax_1_1`) and custom `axiom` names (`custom_ax`) are all rejected with `FORBIDDEN_LEAN_AXIOM`.
2. **`S57-VER-02` (v2.1 `guard_except_reject` Mutation Closure) — CLOSED (`200/200`, `100.0%`):**
   - Live `publish/aletheia-fast-mutate --workers 4 --max-mutants 0` on `lean4_wave2_certs_audit.py` (`--test-cmd "python3 -B test_lean4_wave2_certs_r5.py -f"`) killed **`200/200` (`100.0%`, `survived = 0`, `truncated = False`, `verdict = PASS`)**:
     - `boundary_cmp`: `5/5` | `boundary_cmp_require`: `51/51` | `guard_else_reject`: `2/2` | `guard_except_reject`: **`23/23`** | `guard_if_reject`: `20/20` | `guard_require_call`: `99/99`.
3. **`S57-VER-03` (Wrapped UTF-8 & Re-`lstat` Failure Modes) — CLOSED (`3/3` typed):**
   - Non-UTF-8 `lean-toolchain` in `build_certificate` -> `INVALID_UTF8_TOOLCHAIN`.
   - Non-UTF-8 `.lean` file matching forged `source_sha256` & `line_count` in `validate_certificate_payload` / `secondary_audit_payload` -> `INVALID_UTF8_LEAN`.
   - Second `os.lstat` `PermissionError` race in `write_regular_bytes_safe` -> `FILE_WRITE_ERROR`.
4. **`S57-VER-04` (Strict `verify_live_lean` Boolean & Hardlink Read/Write Rejection) — CLOSED:**
   - `verify_live_lean` in `{0, 1, "false", None}` rejected with `INVALID_BOOL_TYPE` across all `3` entrypoints (`secondary_audit_payload`, `validate_certificate_payload`, `check_certificate_file`).
   - `st_nlink = 2` hardlinked file rejected with `HARDLINK_FORBIDDEN` on BOTH `read_regular_bytes_capped` and `write_regular_bytes_safe`.
   - Additional hostile filesystem & CLI probes: unattached `os.mkfifo` non-blocking read & write (`NOT_A_REGULAR_FILE`, `0` hangs), `chmod 500` directory write (`FILE_WRITE_ERROR`), and `main(123)`, `main(["--write", "--json"])`, `main(["--check", "-x"])`, `main(["--check", _StrSub("x")])` all exited `rc = 2` with typed errors and `0` stray files.

---

## 3. Clean-Room Mathematical, Kernel & Official Gate Receipts (`100.0%` PASS)

| Gate | Command / Scope (Private `0o700` Snap) | Measured Result |
| :--- | :--- | :--- |
| Live `lake build` | Clean scratch copy (`8` jobs, `.lake` deleted immediately) | **`PASS`** (`8/8` jobs `RC = 0`, `24/24` theorems printed with standard-only axioms, `0` warnings) |
| Independent Pure-$\mathbb{Z}/\mathbb{Q}$ Recompute | Zero-shared-code check of T1 (`72B`/`18B` Cauchy-Schwarz `1048576/104397`, `4194304/100303`), T2 (GDN2 `212/5`), T3 (plant `37525000000 <= 198947^2`, venturi `2311/3003`, `4622/3003`) | **`EXACT`** (`0` discrepancies vs disk `0o600` cert `0e0f088d...`) |
| Exhaustive Leaf Tamper Sweep | All `223` payload leaves × `3` tamper variants × `2` entrypoints (`validate_certificate_payload` + direct `secondary_audit_payload`, re-signed) | **`1,338/1,338` rejected** (`bypasses = 0`, `crashes = 0`) |
| Track 4-Mode Parity + `umask 077` | `-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B` + `umask 077` | **`--standalone --json` = `0e0f088d...` ×4** (matches disk), **`--check` = `87c87bb5...` ×4**, **`13/13 OK` ×5** (`35.96s`, `60.17s`, `40.43s`, `32.37s`, `34.28s`) |
| Repo-Wide `tests/run_all.py` | All `4` modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`, incl. `test_28`) | **`168/168 OK` ×4** (`64.40s`, `56.80s`, `55.58s`, `51.70s`) |
| 4-Surface v2.1 ZBF | `CLI` (`25`) + `VAL_LIVE` (`19`) + `VAL_OFF` (`19`) + `SEC` (`19`) | **`82/82 PASS`** (`bypasses = 0`, `crashes = 0`) |
| Live `aletheia-fast-mutate` | `--workers 4 --max-mutants 0` (`lean4_wave2_certs_audit.py`) | **`200/200` (`100.0%`, `survived = 0`, `truncated = False`, `23/23` `guard_except_reject`)** |
| Whole-File DFS AST `BoolOp` | `OP_SWAP + SUBCOND_DEL` (`36` nodes, `lean4_wave2_certs_audit.py`) | **`117/117` (`100.0%`, `timeouts = 2`, `surv = []`)** |
| Isolated `audit-check` (`9` files) | `--lean-audit --strict-ancestors --safety-scan --scripts lean4_wave2_certs_audit.py test_lean4_wave2_certs_r5.py` (`aletheia-v2` & `3b0ff8ea`) | **`PASS` ×2** (`failures = 0`, `lean_findings = 0`, `safety_findings = 0`) |
| Repo-Wide `audit-check` | `--lean-audit --strict-ancestors --scripts examples/worked_resonance_cycle/run_demo.py` (`aletheia-v2` & `3b0ff8ea`) | **`PASS` ×2** (`failures = 0`, `lean_findings = 0`, `ancestor_findings = 0`) |
| `git merge-tree --write-tree` | `origin/main` (`e750006`) + `11` open PRs (`#31,#32,#34,#35,#53..#59`) + `5` local staged branches (`al-s48`, `al-s55`, `al-s56`, `al-s50`, `al-s54`) | **`17/17 RC = 0`** (zero merge conflicts) |
| Source Integrity & Cleanup | Snap deleted; post-audit checks on `publish/` and `track-s57/` | **`CB_SNAPS_LEFT = 0`**, `POST_PUB_HEAD = 20e50458...`, `DIRTY = 0`, `PYC = 0`, `.lake = 0` |

---

## 4. Non-Blocking Observations (`0` CRITICAL/HIGH/MEDIUM)

1. **`S57R2-NOTE-01` [LOW — Defense-in-Depth]:** `write_regular_bytes_safe` (`lean4_wave2_certs_audit.py:752-753`) loops `while written < len(view): written += os.write(fd, view[written:])` without checking `if n <= 0: raise Lean4Wave2CertsError("FILE_WRITE_ERROR", ...)`. On real POSIX regular files `os.write` returns `> 0` or raises `OSError`, so this is only reachable under a synthetic mock returning `0`; non-blocking.
2. **`S57R2-NOTE-02` [INFO — Public Prose / Ecosystem Parity]:** `LEAN4_WAVE2_CERTS_REPORT.md` (`L32`, `L77`) retains the term `"Zone-B"` (passing `test_28` and dual `audit-check` with `0` findings). Consistent with upstream `aletheia#34 @ 3b0ff8ea`, post-declaration `attribute [extern ...]` without leading `@` is not matched by `_LEAN_FORBIDDEN_RULES`, cannot falsify proofs under the enforced strict `#print axioms` allowlist (`<= {propext, Classical.choice, Quot.sound}`), and has `0` occurrences across all `3` frozen `.lean` files.

---

## 5. Final Sign-Off

**`AUDIT-157R2` Verdict: `VERIFIED`.** Frozen staged branch `evidence/track-s57-lean4-wave2-kernel-certs @ 20e50458a0e38093c22eb3666ea0eb23e8107be0` in `publish/aletheia-s57-lean4-wave2/` cleanly closes all `4/4` `S57-VER-01..04` findings and `#2029` while preserving all `6/6` frozen core kernel files and the `0o600` certificate bit-identically, passing every kernel, adversarial, parity, fuzzing, mutation, `BoolOp`, `audit-check`, and `merge-tree` gate at `100.0%`. Ready for live push to `Foundation-0/aletheia` (`Refs #27`) upon coordinator/user authorization.
