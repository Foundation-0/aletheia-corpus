## R2 Fast-Forward Hardening Update (on PR `#9` — `fix/replace-bare-asserts-O-safe`)

Builds as a single fast-forward commit atop PR `#9` (`71b185ea`, which closed `-O`-strippable bare `assert`s via `require()`) so that `-O`-safety, `NaN`-swallowing prevention, and Zone-B canonical certificate hardening land together in one conflict-free PR (leaving `results/certificate.json` untouched and byte-identical):

1. **Fail-closed IEEE-754 finiteness guards across every public numeric entrypoint (closes live structural-safety `NaN`/`±Inf` swallowing):**
   - Adds `verify_guards.py` (stdlib-only, zero bare `assert`s) exposing `require_finite` (rejecting `bool`, `NaN`, `±Inf`, float-overflowing integers such as `10**400`, and non-numeric types with `ValueError`), `require_all_finite`, `strict_finite_min`, and `strict_finite_max`.
   - Enforces `require_all_finite(...)` on all `44` numeric inputs across all `5` public numeric functions (`solve_funicular_cassette`, `evaluate_dg11_vibration`, `evaluate_punching_shear_collar`, `evaluate_2hr_fire_endurance`, `evaluate_carbon_and_eis_telemetry`) AND wires `strict_finite_min` / `strict_finite_max` into every internal `min`/`max` clamp:
     - `evaluate_punching_shear_collar`: previously, `fc_MPa=float("nan")` triggered `min(35.0, nan) == 35.0` and `min(phi_Vn_collar_kN, nan) == phi_Vn_collar_kN`, silently returning **`active_collar_passes: True`**, and `d_eff_mm=float("nan")` silently clamped `lambda_s = 1.0`. Now raises `ValueError`.
     - `evaluate_2hr_fire_endurance`: previously, `cover_mm=float("nan")` triggered `max(0.0, nan - 100.0) == 0.0` and `cover_mm=float("inf")` triggered `erfc(+inf) == 0.0`, both returning `sma_ret = 1.0` and **`hybrid_fesma_survives_120min: True`**. Both now raise `ValueError`.
     - `solve_funicular_cassette`: `fc_MPa=float("nan")` previously propagated 10 `NaN` output fields and `T_joule_C=float("nan")` silently clamped `joule_activation_energy_kWh_m2 = 0.0`. Both (and all remaining `NaN`/`±Inf`/`bool` inputs across all 5 functions) now raise `ValueError`.
2. **Fail-closed Zone-B JSON parsing, canonical SHA-256 verification, and safe `--write`:**
   - Adds `coerce_exact_path`, `reject_symlinks_on_path`, `strict_loads_json`, `strict_parse_json_bytes`, `strict_read_json`, `canonical_json_bytes`, `verify_canonical_json_file`, and `safe_write_canonical_json` in `verify_guards.py`.
   - Updates `main()` to verify `results/certificate.json` against canonical LF-terminated JSON bytes (`indent=2, sort_keys=True, allow_nan=False`) via constant-time `hmac.compare_digest` on SHA-256 digests and to write via `safe_write_canonical_json` under `--write` (rejecting symlinks, symlinked ancestors, directories, FIFOs, UTF-8 BOM, CR/CRLF, duplicate keys, `NaN`/`Infinity`/`1e500`, integers `> 1000` digits, nesting depth `> 64`, and Python `dict == dict` formatting/`bool`-vs-`int` bypasses).
   - Inserts `Path(__file__).resolve().parent` onto `sys.path` before importing `verify_guards` so `python3 -I -O -B verify.py` (exercised by PR `#9`'s `tests/test_verify_O_safety.py`) imports `verify_guards` cleanly in isolated mode.
3. **Stdlib-only regression suite (`tests/test_nan_and_zoneb_hardening.py`):**
   - Zero bare `assert` statements across all four Python files in the repository (`verify.py`, `verify_guards.py`, `tests/test_verify_O_safety.py`, `tests/test_nan_and_zoneb_hardening.py`).
   - Verifies exact reproduction of all five non-SymPy numerical sections of committed `results/certificate.json`, `-I -O -B` isolated import of `verify_guards` by `verify.py`, and fail-closed rejection across all `NaN` and Zone-B regressions.

## Verification

- **Git history & merge-tree compatibility:** Clean fast-forward commit atop PR `#9` (`71b185ea`; `0 1` vs `#9`, `0 2` vs `main @ 00eba18c`); `git merge-tree --write-tree` exits `0` against both `main` and open PR `#8`.
- **3-mode isolated stdlib test parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `tests/test_nan_and_zoneb_hardening.py` passes **`12/12 OK`** in all 3 modes.
- **Mutation & `BoolOp` coverage:** `23/23` (`100.0%`) guard/boundary mutants and `15/15` (`100.0%`) AST `BoolOp` mutants killed on `verify_guards.py`, plus `1/1` (`100.0%`) isolated-import guard mutant killed on `verify.py`.
- **Zone-B CLI fuzzing:** `22/22` adversarial tamper vectors cleanly rejected (`0` crashes, `0` real bypasses; the 23rd vector emits `indent=2, sort_keys=True` bytes that are byte-identical to `funi-floors`'s canonical committed certificate).
- **Verification scope note:** Local testing ran in a stdlib-only environment without `sympy`, so `tests/test_nan_and_zoneb_hardening.py` stubs `sympy` solely to import non-SymPy functions when `sympy` is absent; full `python3 verify.py` and `tests/test_verify_O_safety.py` (including `verify_symbolic_theorems()`) run when `sympy` is installed.
