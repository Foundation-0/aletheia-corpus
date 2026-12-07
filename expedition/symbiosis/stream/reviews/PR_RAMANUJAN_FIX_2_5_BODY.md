## Summary

Closes #2
Closes #3
Closes #4
Closes #5

Hardens `Foundation-0/ramanujan` across packaging/runtime zero-dependency honesty, fail-closed verification gating, accurate float/oracle accounting, and non-tautological exact-$\mathbb{Q}$ Mellin scale-equivariance certification (all pure Python 3 stdlib, zero bare `assert`s, bit-identical across isolated `-I` modes).

### Changes by Issue

- **Closes #2 (Zero-dependency runtime & optional `numpy` extra):**
  - Removed the hard top-level `import numpy as np` in `ramanujan/btz_graphs.py` and switched `ramanujan/cli.py` to lazy `importlib.import_module` loading so `ramanujan list`, `ramanujan verify`, and all pure-stdlib modules run cleanly when `numpy` is absent (`sys.modules['numpy'] = None`).
  - Added lazy `_require_numpy()` strictly inside `btz_graphs` Part C2 sampled quantization (`_decode_dn_batch`, `decode_dn_plus_batch`, `decode_d16p_e8_batch`, `run_part_c_niemeier_24_and_quantization`). When `numpy` is unavailable or `--exact-only` is passed, Part C1 (all 24 Niemeier lattices, 5 isospectral pairs, $\tau(1..214)$, universal $m_{\mathrm{cap}}$) still runs 100% in exact Python `int` (`0` floats) and explicitly reports `sampled_benchmark_executed: false` and `sampled_benchmark_status`.
  - Kept `dependencies = []` in `pyproject.toml` and declared `[project.optional-dependencies] sampled = ["numpy>=1.24"]`.

- **Closes #3 (Fail-closed `all_passed` & CLI exit status):**
  - Added explicit computed top-level `"all_passed"` booleans to `ramanujan/btz_graphs.py:run_all`, `ramanujan/mock_shadows.py:run_all_probes`, and `ramanujan/pgl2_mellin.py:run_all` (with `pgl2_mellin` computing `_pillars_all_passed` and setting `"epistemic_status": "VERIFIED" if all_passed else "FAILED"` and returning exit code `0`/`1` from `main()`).
  - Hardened `ramanujan/cli.py:run_verify` to fail closed: requires `payload.get("all_passed") is True` (rejecting `False`, missing keys, and truthy non-bools such as `1`) and checks `payload["zero_floats_certified"] is True` whenever present; tracks `"modules_verified"`, `"modules_selected"`, and `"all_verified"`, and exits `0 if bundle["all_verified"] else 1`.

- **Closes #4 (Honest float & sampled accounting + `--exact-only`):**
  - Hardened `ramanujan/cli.py:_count_floats` (`type(obj) is float`, traversing dict keys/values and lists/tuples) and computed `"exact_math_zero_floats": (float_count == 0)` dynamically instead of hardcoding `True`.
  - Added `--exact-only` to `ramanujan verify` (and `btz_graphs.main()`); when `btz_graphs` skips Part C2 (`--exact-only` or `numpy` absent), `cli.py` dynamically reports `oracle_class: "exact+anchor"`, `diagnostic_float_fields: 0`, and `exact_math_zero_floats: true`.
  - Updated `README.md`, `pyproject.toml`, and `btz_graphs.py` module framing to explicitly distinguish pure-stdlib zero-float exact paths (`mock_shadows`, `pgl2_mellin`, `btz_graphs` Parts A/B/C1/D) from optional `numpy` float64 Part C2 (`30` floats) and `sums_mixers` diagnostic float64 contrasts (`11` floats).

- **Closes #5 (Replace tautological RMT / Mellin checks in `ramanujan/pgl2_mellin.py`):**
  - Replaced the duplicated `taylor_fn` self-comparison in `audit_ramanujan_master_and_summation()` with independent series constructions (`_exp_neg_series`, `_ps_inv_sqrt_cube_1_plus_x` solving $f(x)^2 (1+x)^3 = 1$ in $\mathbb{Q}[[x]]$ without Pochhammer, ODE recurrence, and index shift).
  - Replaced the field-axiom tautologies (`a*b == b*a`, `a*(1/c) == a/c`) with `verify_mellin_scale_equivariance`, a 3-way exact-$\mathbb{Q}$ cross-check comparing:
    1. direct integration-by-parts moment recurrences (`_mellin_exp_moment_by_parts`, `_mellin_beta_moment_by_parts`),
    2. series-extracted RMT evaluation (`_rmt_mellin_from_dilated_exp_series`, `_rmt_mellin_from_dilated_beta_series`) from dilated series $D_\lambda(\mathrm{Taylor}(f))$, and
    3. scale-law scaling $\lambda^{\mathrm{sign}\cdot s + \mathrm{shift}} M_{\mathrm{ibp}}\{f\}(s)$
    across $\lambda \in \{7/3, 2/5, 5/1\}$ and $s = 1..5$ for both $e^{-\lambda x}$ and $(1+\lambda x)^{-6}$, accompanied by 3 built-in must-fail negative controls (`scale_exponent_sign=1`, `scale_exponent_shift=1`, `corrupt_series_c1=1`) tracked in `mellin_negative_controls_all_rejected`.

- **Regression & Mutation-Killing Tests:**
  - Added `tests/test_cli_and_issues_2_5_r5.py` (8 tests across `TestCliUnitGuards` and `TestIssues2Through5`, wired into `tests/run_all.py`) and extended `tests/test_pgl2_mellin_r5.py` to cover all new Mellin/RMT guards, boundary conditions, and must-fail perturbations (`0` bare `assert`s).

### Verification

- **Full isolated 3-mode `-I` test suite** (`python3 -I -B tests/run_all.py`, `-I -O -B`, `-I -B -W error`):
  - Bit-identical stdout across all 3 modes (`sha256: f8eb0067bc5fafffebcd3bc1dc1a42c4ca42cc1af8d3159a61e20e42a4616591`); all 4 modules + 4 R5 test suites (`7/7` + `3/3` + `6/6` + `8/8`) PASS.
- **3-mode `-I` CLI receipt parity across all 3 runtime regimes:**
  - `ramanujan verify --json` (with `numpy`): bit-identical `e24d252e12a5cc8258b25629961d5706b4f579f226b367eeba61d71b9ee245a6` (`bundle_sha256: cef4a5fb3c2bac8f...`, `4/4` verified; `btz_graphs` `30` floats `exact_math_zero_floats: false`, `sums_mixers` `11` floats `exact_math_zero_floats: false`, `mock_shadows`/`pgl2_mellin` `0` floats `true`).
  - `ramanujan verify --json` (with `sys.modules["numpy"] = None`): bit-identical `5f68434712ac8c0d4469ed2cd6707983c6f4dc45e9893c59e55094ce3091d2b6` (`bundle_sha256: 95bb4586d6ed6e27...`, `4/4` verified; `btz_graphs` `oracle_class: "exact+anchor"`, `0` floats, `exact_math_zero_floats: true`).
  - `ramanujan verify --exact-only --json`: bit-identical `68def828cdbc3fe8fca22d071fd1ab7542c8bb52fe1bf13f29e126e003c3ede6` (`bundle_sha256: cb364026a2018aa5...`, `4/4` verified; `btz_graphs` `oracle_class: "exact+anchor"`, `0` floats, `exact_math_zero_floats: true`).
- **Mutation probing (`aletheia mutate --max-mutants 0 --add-cwd`):**
  - `ramanujan/pgl2_mellin.py` (`tests/test_pgl2_mellin_r5.py`): **`37/37` (`100.0%` killed, `0` survived)**.
  - `ramanujan/cli.py` (`tests/test_cli_and_issues_2_5_r5.py TestCliUnitGuards`): **`2/2` (`100.0%` killed, `0` survived)**.
- **Static & safety audit (`aletheia audit-check . --strict-ancestors --safety-scan`):** **`PASS`** (`24` files, `12` `.py`, `3` `.json`, `0` bare `assert`s, `0` leaks, `0` CRLF, `0` `__pycache__`, `0` safety findings).
