# External & Deterministic Delta-5 Audit — `optifab` `S153` Biomimetic × Historical Mechanics (`#4162`)

- **Timestamp (UTC):** `2026-11-26T20:55:30Z`
- **Target Repo & Branch / Commit:** `publish/optifab-biomimetic-historical-mechanics` (`feat/biomimetic-historical-exact-mechanics @ 23efea1425d4b58a742ac77f54b9472abe5aabd5`, parent `origin/main @ 9cb16c701d349a9b4ac58b3465aa15c9b68279e0`, `TREE = 0d5d42ce6b66d5ccf04bdd5aff36b490fdd6e6e6`, `git merge-tree --write-tree origin/main HEAD -> RC=0`, `5` study files)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator (from Delta-3 `claude 2.1.332`/`hermes v0.23.4` and Delta-4 `muse 1.4.25`/`muse-wonder-full-1.0`): **`commandcode 1.93.4`** (`-t --permission-mode plan --no-session --skip-onboarding`, read-only archive snapshot `/dev/shm/cr_optifab_d5`, `7,140 B` / `57` lines, `RC=0`)
  - Independent Local Deterministic & Adversarial Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`): `5/5` repo-vs-archive SHA-256 match, `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`, `3× -I` `--standalone` & `--check --expected-source-sha256` parity, `4/4` R5 suite ×3, `11/11` `test_optifab_v04_p0_q_core.py`, `test_nan_and_zoneb_hardening.py` + `optifab v0.3.3` suite (`30/30` controls), live `10B`-chunked `os.write` short-write completion probe, live closed stdout pipe `EPIPE -> RC=2`, `162/162` dual `aletheia mutate`, and `50/50` whole-file AST `BoolOp` sweep
- **Overall Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 4` non-blocking observations)

---

## 1. Audited Artifact SHA-256 Manifest (`5` Files, Repo == Archive)

| File | SHA-256 |
|---|---|
| `studies/biomimetic-historical-exact-mechanics/README.md` | `591da793243ef6873ddb1b6d3e5db6b3faac7c6d1a434ff64c2b66f3683035a2` |
| `studies/biomimetic-historical-exact-mechanics/REPORT.md` | `f5e93131335e24bc753818fdf69d8d847ecf34fcd1a6be195387b4f1847903f6` |
| `studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_audit.py` | `f2b965ffb885835c8f0b4459c32ab3bbecb4ec76939df7c8e7ace540b99b6947` |
| `studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_certificate.json` | `6c62691a8bc3fa5f0c67630febc4461f3c1ced4e36cc3d47df3ce6d32e8640e4` |
| `studies/biomimetic-historical-exact-mechanics/test_biomimetic_historical_mechanics_r5.py` | `26a96c4d8398d07c8e72a6e346065d6accc42864bbe2de3bdbe81e377aa2a56d` |

---

## 2. Deterministic, Mutation, & Live Closure Matrix (`100% PASS`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| Mergeability vs `origin/main` | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** (clean) |
| `aletheia audit-check` | `studies/biomimetic-historical-exact-mechanics --strict-ancestors --safety-scan --strict-unseeded --scripts biomimetic_historical_mechanics_audit.py test_biomimetic_historical_mechanics_r5.py` (`5` files, `2/2` R4) | **`PASS`** (`passed: True`, `0` CRLF / pycache / leaks / bare asserts / safety / path findings) |
| `3× -I` CLI & R5 Parity | `python3 {-I -B, -I -O -B, -I -B -W error}` (`--standalone`, `--check --expected-source-sha256 f2b965ff...`, `test_biomimetic_historical_mechanics_r5.py`) | Bit-identical stdout SHA-256 `6c62691a8bc3fa5f0c67630febc4461f3c1ced4e36cc3d47df3ce6d32e8640e4` (`--standalone`) & `96e4011758e66c8f422830fa8da71029f6c52dfcd61eadac00baf644f4e7ac0c` (`--check`) ×3; **`4/4 OK ×3`** (`15.356s`, `18.975s`, `23.867s`) |
| Core & Repo Regression Suites | `tests/test_optifab_v04_p0_q_core.py`, `tests/test_nan_and_zoneb_hardening.py` | **`11/11 OK`** (`1.997s`), **`OK`** (`optifab v0.3.3` `30/30` controls, `100000` differential cases, `3072` Lean replay) |
| Dual `aletheia mutate` | `mutate studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_audit.py --max-mutants 0 --timeout 30 --workers 2` (`default` & `--guards require_ok`) | **`162/162 = 100.0%` KILLED** (`default`) & **`162/162 = 100.0%` KILLED** (`require_ok`), `0` survived |
| Whole-File AST `BoolOp` Sweep | Direct `and <-> or` sweep across `biomimetic_historical_mechanics_audit.py` | **`50/50 = 100.0%` KILLED** (`0` survived) |
| Live MED-1 & MED-2 Probes | Monkeypatched `10B`-short `os.write` on `write_certificate_file` + closed-pipe `EPIPE` on `--standalone` | Short-write loop completed **`7,695 B` cleanly across `770` chunks** (`sha = f2b965ff...`); closed stdout `EPIPE` exited **`RC=2`** (`traceback = False`) |

---

## 3. Closure of Prior Delta-4 Findings (`commandcode 1.93.4`, `PASS`)

1. **Prior MED-1 (`write_certificate_file` Partial/Short-Write Loop, `NONE`):**
   - `studies/biomimetic-historical-exact-mechanics/biomimetic_historical_mechanics_audit.py:2103-2108` loops `while offset < total:` advancing by `n = os.write(fd, raw_bytes[offset:])`, calling `require_ok(n > 0, "IO_SHORT_WRITE", ...)`.
   - `test_biomimetic_historical_mechanics_r5.py` `test_01` proves both `10B`/call chunked completion (`770` chunks = `7,695 B`, `:232-244`) AND zero (`1`-call & `10`-then-`0` `:248-267`) and `-1` (`:274-275`) `os.write` failures raise `IO_SHORT_WRITE`, using pure `q_div`/`int`/`Fraction` (`0` bare AST bans triggered).
2. **Prior MED-2 (`EPIPE` / Broken Stdout & Stderr Handling, `NONE`):**
   - `_write_stdout_and_flush` (`audit.py:2116-2122`) flushes `sys.stdout` inside `try`, catches `(OSError, AttributeError)` (including `BrokenPipeError`), sets `sys.stdout = None`, and raises `STDOUT_WRITE_ERR`.
   - `main()` (`audit.py:2125-2166`) catches `MechanicsAuditError` / `(ValueError, TypeError, RecursionError, OSError)` with a nested `try/except` guarding `sys.stderr` writes (`:2161-2165`), returning structured **`RC=2`** (`0` `RC=120` tracebacks across `--standalone`, `--check`, and `--write`, proved by unit & closed-pipe subprocess R5 tests at `:295-414`).
3. **Zone-B / AST / Energy & `4 LOW` Non-Blocking Notes (`NONE` + `4 LOW`):**
   - Counter-derived closed-allowlist AST guard (`:630-851`), `_reject_symlink_components` ancestor traversal + `O_NOFOLLOW | O_NONBLOCK` + `S_ISREG` (`:580-616,:2086-2113`), `MAX_JSON_DEPTH=24` / `MAX_INT_DIGITS=400` / `MAX_STRING_CHARS=16384` (`:495-511`), and `89/89` bad / `56/56` good energy guard with `<0.10s` ReDoS bound remain completely intact.
   - Non-blocking `4 LOW` carried cleanly: (`1`) `REPORT.md:76-77` `\omega_e < 0` wording vs `w_sp = +1` (`w_in=-10, w_out=-9` at `audit.py:1701`); (`2`) `REPORT.md:72,80` U1 `2x2` Schur comparand citation un-pinned directly in cert JSON; (`3`) `machin_pi_bracket_q` (`:447-451`) verified externally in `test_04:793` rather than internal `require_ok(lo < hi)`; (`4`) `parser.parse_args` (`:2139`) outside main `try` (`OverflowError` absent from `:2160`).

---

## 4. Verdict

**`PASS`** — Both Delta-4 blocking MED findings (`write_certificate_file` short-write loop & broken-pipe `EPIPE` `RC=2`) are closed and live-verified across `commandcode` disjoint external review (`HIGH 0 · MED 0 · LOW 4`), `162/162` dual `mutate`, `50/50 BoolOp`, `audit-check PASS`, and `3× -I` parity (`merge-tree RC=0`). Cleared to push/ship PR.
