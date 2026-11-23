## Summary

Follow-up hardening PR (R2) on top of merged PR `#3` (`86c82b62`, which replaced all `28` bare `assert` statements with `CheckFailure`/`require()` and recorded the `1e-9` numerical bound + `7` controls in `results/certificate.json`).

Leaves `results/certificate.json` (`0c76a97aa423c852c48dceb29811caa59db2c2d33ae727bd4c95aad9a1ebda7a`), `data/carbon_fibers.json` (`6f9f815d0d437f1fdaafb06a10b282853ee8c778e4aea93855020a20a8da4961`), `README.md`, `HANDOFF.md`, `PROOF.md`, `.github/` workflows, and `run_symbolic_checks()` untouched while closing all `NaN`-swallowing, partial-matrix, atomic-I/O, path-hygiene, and bounded-JSON Zone-B exposures in `verify.py` (Track S21c AST exposure `(0, 0, 4, 1, 3) -> (0, 0, 0, 0, 0)`):

1. **`verify.py`** (`0` bare `assert`s, `0` built-in `max/min`, `0` cert dict-equality, `0` unguarded `json.loads`, `0` `os.path.islink`, `0` `.isdigit()`):
   - **Full stiffness-matrix & `NaN`-swallowing closure (`D1`):**
     - Adds `strict_finite()` (rejects `bool`, non-numeric types, `OverflowError` on huge ints such as `10**400`, `NaN`, `±Inf`, and domain violations) and `strict_finite_max()` (replaces all `4` Python built-in `max()` calls so a `NaN` stiffness entry or metal benchmark fails closed with `CheckFailure`).
     - Adds `require_finite_stiffness_matrix()` and `_cubic_stiffness_template()`, validating **every entry** of the unbraced, braced, and isotropic stiffness matrices in `run_numerical_truss_checks()` (catching non-finite or tampered `C_mat[0, 2]`, `C_mat[0, 3]`, `C_mat[3, 4]`, `C_mat[4, 4]`, not just `[0, 0]`/`[0, 1]`/`[n:, :]`).
   - **Full shear & normal-shear closure (`D2`):**
     - Upgrades `shear_within_bound()` to validate full `6x6` finiteness and every shear and normal-shear coupling entry (`[3:, :]` and `[:, 3:]`, catching `C_eq[4, 4]`, `C_eq[5, 5]`, `C_eq[3, 4]`, `C_eq[0, 3]`, `C_eq[3, 0]`).
   - **Atomic `dir_fd` I/O & hardlink/race closure (`D3`):**
     - Upgrades `read_regular_bytes()` and `write_canonical_cert_bytes()` to step-by-step `O_RDONLY | O_DIRECTORY | O_NOFOLLOW` `dir_fd` traversal (catching deep symlinks, `..`-collapsed symlinks, and symlinked `PWD` without `os.path.islink`), `64 KiB` streaming reads capped at `<= 64 MiB`, `0o600` CSPRNG temp files (`threading.Lock()` + monotonic counter + `secrets.token_hex(8)` + 32-attempt `EEXIST` retry), `os.fsync(tmp_fd)`, pre-replace `os.fstat(tmp_fd).st_nlink == 1`, target `st_nlink <= 1` hardlink refusal, `os.replace(..., src_dir_fd=dfd, dst_dir_fd=dfd)`, and `os.fsync(dfd)`.
   - **Path NUL/surrogate & bounded-JSON closure (`D4`, `D5`):**
     - Rejects embedded NUL bytes and lone UTF-16 surrogates in `_require_concrete_path()` with `CheckFailure` (zero raw `ValueError`).
     - Adds ASCII-only `parse_int=_strict_parse_int` (`MAX_INT_DIGITS = 1000`) in `load_strict_json_file()` and enforces symmetric `MAX_INT_BITS = 3322` plus depth (`<= 64`), cycle, key-type, and lone-surrogate checks across `_validate_json_tree()`, `sanitize()`, `canonical_data_sha256()`, and `render_canonical_cert_bytes()`.
   - **Full public-API & CLI fail-closed hardening (`D6`, `D7`):**
     - Enforces full input/domain validation across `build_fn_bars()`, `homogenize_periodic_truss()`, `hashin_shtrikman_upper_bounds()`, `run_cfrp_benchmark_checks()`, `run_must_fail_controls()`, `verify_canonical_cert_bytes()` (constant-time `hmac.compare_digest` on canonical LF bytes), and `main(argv)` (exact-`str` `argv`, lone-surrogate argv, deleted CWD -> `[FAIL] CheckFailure: ...`, exit `1`, zero raw tracebacks).
2. **`tests/test_verify_nan_zoneb.py`** (`0` bare `assert`s):
   - Persistent `5`-mode (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -B`) R5 regression suite locking AST `(0, 0, 0, 0, 0)` exposure, full-matrix `D1`/`D2` tamper rejection (including `-O` planted shear across `(3,3),(4,4),(5,5),(3,4)`), `D3` `0o600`/hardlink/`EEXIST`/pre-replace `st_nlink`/16T concurrency, `D4` NUL/surrogate paths, `D5` 1001-digit & `10**4300` integer caps, `D6`/`D7` API/CLI/deleted-CWD checks, and byte-exact `main()`/`--write` parity against committed `results/certificate.json`.
   - Uses real `sympy` automatically whenever installed; on zero-`sympy` hosts, injects a test-only module stub strictly inside the test harness while running 100% of NumPy homogenization, CFRP, controls, and Zone-B checks live (`run_symbolic_checks()` and `import sympy as sp` in `verify.py` are untouched from `86c82b62`).

## Verification (Commit `2cc045008a1f3dbe1a88a9cb664f7050f763fe63`)

- **`5`-Mode Regression Suite (`tests/test_verify_nan_zoneb.py`):**
  - `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, and `PYTHONHASHSEED=42 -B`: **`4/4 OK` ×5** (`0` warnings, `0` bare `assert`s).
- **Diff-Line Mutation & Boolean-Operator Coverage on `verify.py` (under `-I -O -B -W error`):**
  - Live `aletheia v2.0.0 mutate --guards require --max-mutants 0 --work-root . --add-cwd`: **`96/96` (`100.0%`, `diff_survivors=0`)** on all diff lines vs `origin/main` (`98/144` file-wide; all remaining sites are in untouched `origin/main` lines).
  - Exhaustive `AND<->OR SWAP + SUBCOND_DEL` AST `BoolOp` on all `25` diff-line `BoolOp` sites: **`77/77` (`100.0%`, `survived=0`)**.
- **Live Concurrency & Kernel Race Stress:**
  - `16T × 25` distinct (`400/400`), `16T × 25` same-target (`400/400`), `80T` burst (`80/80`): `0` errors, `0o600`, `0` leftover temp files.
  - `renameat2(RENAME_EXCHANGE)` (`189,226` swaps): `0` unexpected errors, `0` leaks, `0` clobbers (`victim` intact), `0` temp leftovers.
  - `os.link`/`os.unlink` hardlink race (`96,702` flips): `0` unexpected errors, `0` temp leftovers.
- **Static Hygiene & Compatibility (`3/3` clean `git merge-tree --write-tree RC=0`):**
  - `aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan`: **`PASS`** (`0` findings across `7` files, `PYC=0`, `0` leaks).
  - Single DCO commit (`0 1`) off live `origin/main` (`86c82b62`), clean `RC=0` against `origin/main` (`86c82b62`), PR `#5` (`4753275`), and PR `#7` (`287a97d`).

## Disclosure

Prepared by an autonomous agentic research & verification team (`aletheia v2.0.0`) with human oversight (`@abu-aska`).
