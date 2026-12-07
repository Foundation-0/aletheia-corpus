# Ready-to-Post PR Descriptions: `aska-physical/funi-floors` & `aska-physical/cfrp-truss` (`python3 -O` Bare-Assert Hardening, `dock#8` P3)

---

## PR 1: `aska-physical/funi-floors`

**Branch:** `fix/replace-bare-asserts-O-safe` (based on `origin/main @ 00eba18ceea0adf69f7dc12ca47d151622faa32a`)
**Title:** `fix(verify): replace bare asserts with -O-safe require() guards and add R5 regression tests`

### Summary

Replaces all `5` bare `assert` statements in `verify.py` (`L24, L29, L34, L37, L317`) with an explicit fail-closed `require(condition, message)` guard raising `ValueError` so `python3 -O` can no longer strip verification checks and certify a failing design.

#### Reproduced Failure Before Patch (`sympy 1.14.0`)
- Tampering `Asma_per_rib_mm2` from `980.0` to `50.0` fails under `python3 verify.py --write` (`rc=1`), but under `python3 -O verify.py --write` it exited **`0`**, printed `[PASS] ... (10/10 controls): OK`, and overwrote `results/certificate.json` with two failing controls (`lightweight_cracked_shell_passes_dg11_walking_vibration_without_active_tie: false` and `crown_service_compression_exceeds_aci_0.45fc_sustained_limit: false`).

#### Changes (`2 files`, `0` changes to `results/certificate.json`, `0` `.github/` changes)
- **`verify.py`:**
  - Added `require(condition: bool, message: str) -> None` raising `ValueError`.
  - Replaced all `4` symbolic theorem `assert`s in `verify_symbolic_theorems()` and the `must_fail_controls` `assert` in `run_verification()` with explicit `require(...)` calls carrying per-guard diagnostic messages.
  - Computed the `[PASS]` control count dynamically from `len(cert["must_fail_controls"])` instead of a hardcoded `(10/10 controls)` literal.
  - Preserved exact baseline physics and byte-identical `results/certificate.json`.
- **`tests/test_verify_O_safety.py`** (`0` bare `assert`s):
  - AST check confirming `0` bare `assert`s in `verify.py` and `tests/test_verify_O_safety.py`.
  - Baseline exact certificate equality and `main()` exit `0`.
  - Independent negative controls sabotaging each of the `4` SymPy theorem checks individually.
  - In-process and live `python3 -I -O -B verify.py --write` tampered-SMA (`980.0 -> 50.0`) test proving non-zero exit (`ValueError`) and unchanged `results/certificate.json`.
  - `dock#8` P3 receipt controls: empty `{}` certificate, perturbed scalar, missing certificate (all exit `1`), and clean `--write` idempotency.

#### Verification (`sympy 1.14.0`, Python 3.14)
- `verify.py`: `PASS` across all 6 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `-B`, `-O -B`, `-B -W error`, using an interpreter environment with `sympy` installed).
- `tests/test_verify_O_safety.py`: `6/6 OK` across `-I -B`, `-I -O -B`, and `-I -B -W error`.
- `aletheia v2.0.0 mutate verify.py --max-mutants 0` (under `-I -O -B`): **`10/10` (`100.0%`) KILLED**, `0` survived (`truncated=False`).
- `aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan`: **`PASS`** (`6` files, `0` bare `assert`s, `0` leaks, `0` CRLF, `0` safety findings).

---

## PR 2: `aska-physical/cfrp-truss`

**Branch:** `fix/replace-bare-asserts-O-safe` (based on `origin/main @ 3c11631e223b71227531d10286abd71bc04d67b7`)
**Title:** `fix(verify): replace bare asserts with -O-safe require() guards and add R5 regression tests`

### Summary

Replaces all `7` bare `assert` statements in `verify.py` (`L67, L100, L104, L109, L346, L356, L398`) with explicit fail-closed `require(condition, message)` guards raising `ValueError` so `python3 -O` cannot strip the equilibrium convergence guard, symbolic identity proofs, flexural utilization checks, or must-fail controls.

#### Reproduced Failure Before Patch (`sympy 1.14.0`)
- Tampering the truss strain cap from `0.70 * eps_fu` to `0.10 * eps_fu` fails under `python3 verify.py --write` (`rc=1`), but under `python3 -O verify.py --write` it exited **`0`**, printed `[PASS] ... (12/12 controls): OK`, and overwrote `results/certificate.json` with `half_mass_truss_kit_underperforms_double_mass_flat_ebr: false`.

#### Changes (`2 files`, `0` changes to `results/certificate.json`, `0` `.github/` changes)
- **`verify.py`:**
  - Added `require(condition: bool, message: str) -> None` raising `ValueError`.
  - Replaced `L67` (`abs(f_res) < 1.0` cracked-section equilibrium convergence guard), all `3` SymPy identity `assert`s (`L100, L104, L109`), `verify_symbolic_identities()` check (`L346`), both beam utilization/capacity checks (`L356`), and both serviceability gates + `must_fail_controls` check (`L398`) with explicit `require(...)` calls.
  - Computed the `[PASS]` control count dynamically from `len(cert["must_fail_controls"])` instead of a hardcoded `(12/12 controls)` literal.
  - Preserved exact baseline physics and byte-identical `results/certificate.json`.
- **`tests/test_verify_O_safety.py`** (`0` bare `assert`s):
  - AST check confirming `0` bare `assert`s in `verify.py` and `tests/test_verify_O_safety.py`.
  - Baseline exact certificate equality and `main()` exit `0`.
  - Independent negative controls sabotaging each of the `3` SymPy identities and the `verify_symbolic_identities()` return check.
  - Non-convergent section equilibrium test (`b_mm=1.0`, `|f_res| >> 1.0`) proving the solver residual guard raises `ValueError` under `-O`.
  - Independent negative controls for every `run_verification()` gate (`tr_u > 2.5 * ebr_u`, `truss_120 > ebr_240`, `s_des`, `s_ov_pr`, and `must_fail_controls`).
  - Live `python3 -I -O -B verify.py --write` tampered strain-cap (`0.70 -> 0.10`) test proving non-zero exit (`ValueError`) and unchanged `results/certificate.json`.
  - `dock#8` P3 receipt controls: empty `{}` certificate, perturbed scalar, missing certificate (all exit `1`), and clean `--write` idempotency.

#### Verification (`sympy 1.14.0`, Python 3.14)
- `verify.py`: `PASS` across all 6 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `-B`, `-O -B`, `-B -W error`, using an interpreter environment with `sympy` installed).
- `tests/test_verify_O_safety.py`: `8/8 OK` across `-I -B`, `-I -O -B`, and `-I -B -W error`.
- `aletheia v2.0.0 mutate verify.py --max-mutants 0` (under `-I -O -B`): **`17/17` (`100.0%`) KILLED**, `0` survived (`truncated=False`).
- `aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan`: **`PASS`** (`6` files, `0` bare `assert`s, `0` leaks, `0` CRLF, `0` safety findings).
