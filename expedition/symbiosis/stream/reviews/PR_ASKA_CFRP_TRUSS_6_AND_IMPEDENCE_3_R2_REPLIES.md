# Fast-Forward R2 Replies: `aska-physical/cfrp-truss#6` & `aska-physical/impedence-analyzers#3`

---

## 1. Reply for `aska-physical/cfrp-truss#6`

**Target PR:** `aska-physical/cfrp-truss#6` (`fix/replace-bare-asserts-O-safe`)  
**Fast-Forward Commit:** `b75be511db70cde4fdb1cadeaf60fa3610297bc7` (strictly `0 1` fast-forward on `45092bc7`, `0 2` off `main @ 3c11631e`)

### Comment Body

Pushed a clean fast-forward follow-up commit (`b75be511` on top of `45092bc7`) hardening `verify.py` against silent `NaN`/`Inf` suppression, invalid integer counts / floating-point overflows, and Zone-B certificate I/O edge cases while keeping `results/certificate.json` bit-identical (`3054d00ec6f69e2d...`) and all existing PR `#6` tests (`tests/test_verify_O_safety.py`) untouched:

- **Eliminated silent `NaN` suppression (`0` builtin `max`/`min` remaining across `verify.py`):**
  - Replaced all `36` builtin `max`/`min` call sites with finite-checked helpers (`require_finite`, `require_positive_int`, `finite_min`, `finite_max`, `finite_clamp`, `finite_max_seq`).
  - Closed the `max(0.0, V_pry)` -> `0.0` (`interaction_5_3 == 0.0` under `NaN` shear demand) and `max(0.65, min(0.85, ...))` (`beta1(fc=nan) == 0.85`) silent-masking paths.
  - Added finiteness (`bool`, `NaN`, `Inf`, `OverflowError` on oversized integers like `10**400`), positive-int (`n_plies`, `n_steps`, `n_grooves`, `n_anchors`, `n_rows_across_width` with `n_anchors >= n_rows_across_width`, `n_nozzles`), physical domain (`0 < alpha <= 1`, finite positive `omega_tau`), and finite-output / overflow guards (`1e308`) across all public calculators (`solve_rc_cfrp_beam`, `solve_chord_shear_flow_fd`, `evaluate_aci318_ch17_anchor_group`, `size_dual_cartridge_epoxy`, `shear_stitch_contribution_kN`, `cole_bondline_eis`).
- **Hardened Zone-B certificate verification & write paths (`verify_canonical_cert_bytes` / `write_canonical_cert_bytes`):**
  - Replaced `json.loads(...) == cert_dict` with strict canonical-byte verification (`hmac.compare_digest`), closing type/key/formatting bypasses (`bool`-as-`int`, duplicate keys, `int`-as-`float`, CRLF line endings) and raw traceback crashes (5,000-digit ints, invalid UTF-8, truncated JSON, directories).
  - Enforced non-blocking, symlink-safe I/O (`O_NOFOLLOW | O_NONBLOCK`, `os.fstat` `S_ISREG` checks on both read and write, symlink target/ancestor/relative-`PWD`/exact-`Path`/NUL-byte refusal) so FIFOs, symlinks, and directories fail closed cleanly with exit code `1` and zero tracebacks.
- **Verification & Regression Coverage (`tests/test_nan_and_zone_b_hardening.py`, zero bare `assert`s):**
  - Verified bit-identical `results/certificate.json` (`3054d00ec6f69e2d...`) and clean execution of `verify.py`, `tests/test_verify_O_safety.py`, and `tests/test_nan_and_zone_b_hardening.py` across all three Python isolation modes (`python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` using an isolated offline `sympy 1.14.0` environment).
  - Achieved `100%` diff-line mutation kill rate (`37/37` sites) and `100%` diff-line AST `BoolOp` kill rate (`9/9` sites), plus clean `git merge-tree --write-tree` (`RC=0`) against `main` and open sibling PR `#5`.

---

## 2. Reply for `aska-physical/impedence-analyzers#3`

**Target PR:** `aska-physical/impedence-analyzers#3` (`fix/replace-bare-asserts-and-control1-in-verify`)  
**Fast-Forward Commit:** `c4deed64cd494cb2a3cd4cf41faf479b603c37cb` (strictly `0 1` fast-forward on `8876f1de`, `0 2` off `main @ ed0a5e10`)

### Comment Body

Pushed a clean fast-forward follow-up commit (`c4deed64` on top of `8876f1de`) hardening `verify.py` against `NaN`/`Inf` crashes, non-numeric array coercions, parameter/overflow edge cases, and Zone-B certificate I/O edge cases while keeping `results/certificate.json` bit-identical (`0fc25ed8ef22bc42...`) and all existing PR `#3` tests (`tests/test_verify_O_safety.py`) untouched:

- **Closed `NaN` -> `TypeError` crash and eliminated all `7` builtin `max`/`min` + `np.clip` sites in `verify.py`:**
  - Replaced all `7` builtin `max`/`min` and `np.clip` sites with finite-checked helpers (`require_finite`, `finite_max`, `finite_clamp`), rejecting `bool`, `NaN`, `Inf`, and `OverflowError` (`10**400`) fail-closed via `CheckFailure`.
  - Added strict 1D numeric array validation (`_require_1d_numeric_array`) rejecting `str`/`bytes`/`bytearray`/`bool` elements and `OverflowError` (`[10**400]`) before NumPy conversion; enforced `0 < alpha <= 1`, finite positive frequencies, finite complex spectrum outputs (under `np.errstate` so extreme inputs like `fc=1e-308` or `alpha=1e308` fail closed with `CheckFailure` even under `-W error`), non-zero finite impedances in `fit_cole_with_artifact_gate`, 4-element positive `params` + non-singular Fisher Jacobian in `fisher_condition_number`, and positive finite geometry in `square_tetrapolar_cell_constant`.
- **Hardened Zone-B certificate verification & write paths (`verify_canonical_cert_bytes` / `write_canonical_cert_bytes`):**
  - Replaced `json.loads(...) == cert_dict` with strict canonical-byte verification (`hmac.compare_digest`), closing type/key/formatting bypasses (`bool`-as-`int`, duplicate keys, `int`-as-`float`, CRLF line endings) and raw traceback crashes (5,000-digit ints, invalid UTF-8, truncated JSON, directories).
  - Enforced non-blocking, symlink-safe I/O (`O_NOFOLLOW | O_NONBLOCK`, `os.fstat` `S_ISREG` checks on both read and write, symlink target/ancestor/relative-`PWD`/exact-`Path`/NUL-byte refusal) so FIFOs, symlinks, and directories fail closed cleanly with exit code `1` and zero tracebacks.
- **Verification & Regression Coverage (`tests/test_nan_and_zone_b_hardening.py`, zero bare `assert`s):**
  - Verified bit-identical `results/certificate.json` (`0fc25ed8ef22bc42...`) and clean execution of `verify.py`, `tests/test_verify_O_safety.py`, and `tests/test_nan_and_zone_b_hardening.py` across all three Python isolation modes (`python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`).
  - Achieved `100%` diff-line mutation kill rate (`39/39` sites) and `100%` diff-line AST `BoolOp` kill rate (`6/6` sites), plus clean `git merge-tree --write-tree` (`RC=0`) against `main` and open sibling PR `#5`.
