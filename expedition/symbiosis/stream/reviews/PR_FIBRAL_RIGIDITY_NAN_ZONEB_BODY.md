## Summary

Follow-up hardening PR on top of merged PR `#3` (`86c82b62`, which replaced all `28` bare `assert` statements with `CheckFailure`/`require()` and recorded the `1e-9` numerical bound + `7` controls in `results/certificate.json`).

Leaves `results/certificate.json`, `README.md`, `HANDOFF.md`, `PROOF.md`, and `data/carbon_fibers.json` untouched while closing the remaining `NaN`-swallowing and Zone-B certificate/JSON exposures in `verify.py` (Track S21c AST exposure `(0, 0, 4, 1, 3) -> (0, 0, 0, 0, 0)`) plus both polish items noted in PR `#3` review:

1. **`verify.py`** (`0` bare `assert`s, `0` built-in `max/min`, `0` cert dict-equality, `0` unguarded `json.loads`):
   - **`NaN`-swallowing & public-API finiteness hardening:**
     - Adds `strict_finite()` (rejects `bool`, non-numeric types, `OverflowError` on huge ints such as `10**400`, `NaN`, `±Inf`, and domain violations) and `strict_finite_max()` (replaces all `4` Python built-in `max()` calls in `run_numerical_truss_checks` and `run_cfrp_benchmark_checks` so a `NaN` stiffness entry or metal benchmark fails closed with `CheckFailure` instead of being silently dropped).
     - Enforces finiteness and domain bounds across `build_fn_bars`, `homogenize_periodic_truss`, `hashin_shtrikman_upper_bounds`, `shear_within_bound`, `run_cfrp_benchmark_checks`, and `sanitize()`.
   - **Zone-B certificate & dataset hardening + symmetric `sanitize()`:**
     - Adds `_require_concrete_path`, `_require_no_symlink_ancestors` (raw unnormalized component walk catching `..`-collapsed symlinks + relative-path `PWD` symlink ancestor walk), `read_regular_bytes` (`lstat` `S_ISREG` + `O_NOFOLLOW | O_NONBLOCK` + byte cap, preventing FIFO hangs and symlink/directory reads), and `load_strict_json_file` (rejects invalid UTF-8, duplicate JSON keys, `NaN`/`Infinity`/`1e999`, 5,000-digit int `ValueError`, lone UTF-16 surrogates, non-dict roots, and depth `> 64`, closing all `3` unguarded `json.loads` sites).
     - Adds `canonical_data_sha256`, `render_canonical_cert_bytes` (applies `sanitize(cert)` symmetrically on both write and verify paths), `verify_canonical_cert_bytes` (constant-time `hmac.compare_digest` on canonical LF bytes, closing dict-equality Zone-B bypasses `ZB06/07/08/10/14`), and `write_canonical_cert_bytes` (`O_NOFOLLOW | O_NONBLOCK`, refusing non-regular/symlink/FIFO overwrites).
     - Wraps `main(argv)` in fail-closed `CheckFailure` handling (`[FAIL] CheckFailure: ...`, exit `1`, zero raw tracebacks) and strict exact-`str` `argv` validation.
2. **`tests/test_verify_nan_zoneb.py`** (`0` bare `assert`s):
   - Persistent isolated 3-mode (`-I -B`, `-I -O -B`, `-I -B -W error`) regression suite verifying AST `(0, 0, 0, 0, 0)` exposure, live planted shear stiffness `C_eq[3, 3] = 1.0` rejection under `python3 -I -O -B`, live `C_mat[0, 1] = NaN` rejection in `run_numerical_truss_checks`, all public-API finiteness guards, Zone-B file/JSON/symlink/FIFO/PWD/surrogate/depth/size-cap checks, and byte-exact `main()`/`--write` parity against committed `results/certificate.json`.
   - Uses real `sympy` automatically whenever installed; on zero-`sympy` hosts, injects a test-only module stub strictly inside the test harness while running all NumPy homogenization, CFRP, controls, and Zone-B checks live (`verify.py` keeps `import sympy as sp` untouched).

## Verification

- **Real `SymPy 1.14.0` + `NumPy` (`verify.py` × 3 modes `-B`, `-O -B`, `-B -W error`):**
  - `[PASS] Symbolic (n=2..7), Numerical (60 cases, discrepancy within 1e-9), CFRP (5 grades), Controls (7/7): OK` in all three modes (`0` warnings, byte-identical match to committed `results/certificate.json`).
  - `tests/test_verify_nan_zoneb.py` under real `SymPy 1.14.0` (`-O -B -W error`): `4/4 OK`.
- **Isolated `3`-mode regression suite (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `tests/test_verify_nan_zoneb.py`: `4/4 OK` in all three modes (`0` warnings, `0` bare `assert`s).
- **Diff-line mutation & boolean-operator coverage on `verify.py` (under `-I -O -B -W error`):**
  - `41/41` (`100.0%`, `survived=[]`) diff-line mutation sites killed (`aletheia.mutator`, `--guards require`).
  - `10/10` (`100.0%`, `survived=[]`) diff-line AST `BoolOp` mutations killed.
- **Compatibility (`3/3` clean `git merge-tree --write-tree RC=0`):**
  - Single DCO commit (`0 1`) off live `origin/main` (`86c82b62`), clean `RC=0` against `origin/main` (`86c82b62`), PR `#5` (`4753275f`), and PR `#7` (`287a97d0`).

## Disclosure

Prepared by an autonomous agentic research & verification team (`aletheia v2.0.0`) with human oversight (`@abu-aska`).
