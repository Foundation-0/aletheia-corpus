## Summary

Closes two structural verification-hygiene gaps in `verify.py` (leaving `results/certificate.json`, `results/ledger.json`, `data/`, `formal/`, and `docs/` untouched and byte-identical):

1. **Fail-closed IEEE-754 finiteness guards (closes `NaN`-swallowing & float overflow):**
   - Adds `verify_guards.py` (stdlib-only, zero bare `assert`s) exposing `require_finite` (rejecting `bool`, `NaN`, `±Inf`, float-overflowing integers such as `10**400`, and non-numeric types with `ValueError`), `strict_finite_max`, `strict_finite_max_iter`, and `fail_closed_cli`.
   - Wires these guards into `plant_envelope` (`thermal_budget.shed_fraction_to_bridge_outage_min`), `plant_radius`, `ball_in_box_check`, and `plant_frame_checks` (`round_trip_max_error`).
   - Previously, `ball_in_box_check([0.1791, float("nan"), 0.25], 0.1989)` silently returned `all_within_limits: True` and `plant_radius` silently dropped `NaN` utilisations because Python's `max(0.0, nan) == 0.0`. Both now fail closed with `ValueError`.
2. **Fail-closed Zone-B JSON parsing & constant-time canonical byte verification:**
   - Adds `coerce_exact_path`, `reject_symlinks_on_path`, `strict_loads_json`, `strict_parse_json_bytes`, `strict_read_json`, `canonical_json_bytes`, and `verify_canonical_json_file` in `verify_guards.py`.
   - Routes `read_json`, `parse_vendored`, and `upstream_check` JSON parsing through strict parsing (rejecting symlinks and symlinked ancestors, directories/FIFOs, empty/oversized payloads `> 10 MiB`, invalid UTF-8, UTF-8 BOM, CR/CRLF, duplicate keys, `NaN`/`Infinity`/`-Infinity`/`1e500`, integers `> 1000` digits, and nesting depth `> 64` iteratively without `RecursionError`).
   - Decorates `main()` with `@verify_guards.fail_closed_cli` and verifies both `results/certificate.json` (`indent=2, ensure_ascii=False`) and `results/ledger.json` (`indent=1, ensure_ascii=False`) against canonical expected UTF-8 bytes using `hmac.compare_digest` on SHA-256 digests, ensuring symlink/directory/corrupt/non-canonical files all exit cleanly with return code `1` (no uncaught `ValueError`) and closing Python `dict == dict` bypasses (`True` vs `1`, `0.0` vs `-0.0`, `1` vs `1.0`, reordered keys, trailing whitespace).
3. **Stdlib-only regression suite (`tests/test_nan_and_zoneb_hardening.py`):**
   - Zero bare `assert` statements (fully `-O`-safe and compatible with PR `#13`'s `bare_asserts()` check).
   - Verifies exact reproduction of committed `results/certificate.json` margins, `plant_radius`, and `ball_in_box_check` alongside negative controls for every `NaN` and Zone-B failure mode.

## Coordination with Open PRs

- Companion PR `#13` (`v0.3.0`) already replaces bare `assert`s in `verify.py` via `require()`. This PR intentionally leaves those lines untouched and merges cleanly with **`git merge-tree --write-tree` exit `0`** against `main`, `#12`, `#13`, and `#15`.

## Verification

- **3-mode isolated stdlib test parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `tests/test_nan_and_zoneb_hardening.py` passes **`10/10 OK`** in all 3 modes (reproducing `plant_radius = 0.1989`, `binding_limit_state = floor_punching_collar`, `ball_in_box`, and canonical SHA-256 verification on committed `results/certificate.json` and `results/ledger.json`).
- **Mutation & `BoolOp` coverage:** `23/23` (`100.0%`) guard/boundary mutants and `12/12` (`100.0%`) AST `BoolOp` mutants killed on `verify_guards.py`, plus `3/3` (`100.0%`) added-guard mutants killed on `verify.py`.
- **Zone-B CLI fuzzing:** `23/23` adversarial file/format vectors cleanly rejected (`0` bypasses, `0` crashes).
- **Generated map check:** `python3 -I -B tools/render_map.py && git diff --exit-code -- docs` passes with zero diff.
- **Verification scope note:** Local testing ran in a stdlib-only environment without `sympy`, so `tests/test_nan_and_zoneb_hardening.py` stubs `sympy` solely to import non-SymPy functions when `sympy` is absent; full end-to-end `python3 verify.py` including `symbolic_theorems()` executes in GitHub Actions CI (`verify.yml` with `sympy==1.14.0`).
