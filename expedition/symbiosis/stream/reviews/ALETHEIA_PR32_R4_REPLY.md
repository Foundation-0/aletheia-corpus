Thanks `@orda-aska` for the thorough, reproducible review. All 4 **Must-Fix** items and all 5 **Optional Nits** are now closed in FF commit `799d1a5` (`799d1a575fa0ba5e9f9e12f13283dd3300ee1fd8`, DCO signed-off onto `8b1e49c`, still strictly additive across the same 7 files with zero modifications to existing core modules).

### Must-Fix Closures (`4/4`)

1. **`ZB10` `crlf` and `pretty_noncanon` probes equal to baseline (`aletheia/zone_b_fuzzer.py`):**
   - `build_cli_attack_cases` now appends `b"\r\n"` whenever `valid_cert_bytes` has no `\n` (and replaces `\n` with `\r\n` when present), guaranteeing the `crlf` probe always differs from a no-trailing-LF baseline.
   - `pretty_noncanon` switches to `indent=4` whenever `indent=2 + "\n"` matches `valid_cert_bytes`.
   - Verified directly against `cw_nonl.json` (no trailing LF): `PASS 25/25 clean, 0 bypasses, 0 crashes`, plus regression tests in `tests/test_v21_zone_b_fuzzer.py`.

2. **`ZB07`/`ZB08` (and `ZB03`) valid-cert re-signed probes (`aletheia/zone_b_fuzzer.py`):**
   - Added `_make_float_resigned_cert` (zero AST floats or `float()` calls, turning the first exact `int` leaf `N` into `N.0` via `json.loads(f"{N}.0")` and re-signing `payload_sha256` & `certificate_sha256`) on **both** CLI (`float_resigned`) and in-memory (`float_resigned`) surfaces.
   - Added `_make_dup_unicode_key_resigned_text` splicing a preceding `\u`-escaped duplicate key into the canonical valid cert (so stdlib `json.loads` last-value-wins yields the exact valid certificate) on the CLI surface (`dup_unicode_key_resigned`), and embedded `ZB03`'s 5,000-digit integer inside a valid-cert copy (`25` CLI cases / `19` memory cases total).
   - Added `_foil_float_tolerant` (matching the exact bool-safe, SHA-verifying float-tolerant foil from your reproduction) into `build_self_certification_payload()` (`8` foils total), proving `ZB08` catches it as `BYPASS`, plus a live CLI foil test in `tests/test_v21_zone_b_fuzzer.py` catching both `ZB08` and `ZB07` as `BYPASS`.

3. **`--self-test` exit codes (`aletheia/magnetic_field_v21.py` & `aletheia/claim_witness.py`):**
   - `magnetic_field_v21.main()` now prints `FAIL ... all_passed=False` (or emits JSON) and returns exit code `2` whenever `res["all_passed"]` is `False` (reproduced with `check_openblas_pin = lambda t: True` -> `rc = 2`).
   - `claim_witness.build_certificate()` now raises `ClaimWitnessError("SELF_TEST_FAILED", ...)` if `negative_escapes_caught != negative_escapes_total`, `false_positives != 0`, or `positive_controls_passed != positive_controls_total`, and `claim_witness.main()` exits `1` with stderr diagnostics (reproduced by patching `_check_delivery_scope`).

4. **Universal operator-identity check in `claim_witness` (`aletheia/claim_witness.py:624`):**
   - `_check_operator_equivalence` now enforces `c_op == w_op` for **all** `operator_equivalence` claims (both `exact_operator` and `surrogate_operator`), keeping the `SURROGATE_OVERCLAIMED_AS_EXACT` provenance check separate.
   - Verified both reproductions (`rational_silu_rmslike`/`surrogate_operator` vs `piecewise_linear_relu`/`surrogate_operator` and vs `GELU`/`exact_operator`) now fail with `['OPERATOR_IDENTITY_MISMATCH']`, covered in `tests/test_v21_claim_witness.py`.

### Optional Nit Closures (`5/5`)

5. **Python 3.11–3.14 self-cert digest invariance (`aletheia/zone_b_fuzzer.py`):** `_foil_raw_int_digit_limit` now uses an iterative stack walk calling `str(item)` on strict `int` leaves instead of recursive `json.dumps(cert)`, eliminating the 3.11 vs 3.12+ `RecursionError` divergence on `ZB04_deep_nesting` (`raw_int_digit_limit_crash_vectors == ["ZB03_huge_int_5000_digits"]` across Python 3.11–3.14).
6. **Symlinked `TMPDIR` support (`aletheia/zone_b_fuzzer.py`):** `fuzz_cli_checker` and `build_self_certification_payload` now create ephemeral probe tempdirs under `_resolved_temp_root() = os.path.realpath(tempfile.gettempdir())`, allowing macOS `/var -> /private/var` and symlinked HPC `TMPDIR` paths to pass while preserving strict `O_NOFOLLOW` symlink checks on target inputs.
7. **Noisy baseline tracebacks (`aletheia/zone_b_fuzzer.py` & `spec/proposals/MAGNETIC_FIELD_V21.md`):** `fuzz_cli_checker` now checks `detect_python_traceback(base.stderr, base.stdout)` on the baseline run and returns `status="NOISY_BASELINE"`, `baseline_ok=False`, `passed=False` instead of attributing baseline tracebacks to `ZB01–ZB16`; forced `python3 -I -O -B -W error` flags are documented in the docstring and spec.
8. **Strict pre-push bundle key-set validation (`aletheia/magnetic_field_v21.py`):** `evaluate_pre_push_bundle` now rejects unknown/renamed keys (`UNKNOWN_BUNDLE_KEYS`) and missing required keys including `staged_text` (`MISSING_BUNDLE_KEYS`), failing closed (`rc = 2`) on typo bundles like `{"staged_diff": ..., "manifest": ...}`.
9. **Non-tautological `zero_sink_conserved` check (`aletheia/magnetic_field_v21.py` & `spec/proposals/MAGNETIC_FIELD_V21.md`):** `compute_field_coupling_dispatch` now accepts optional `dispatched_veins` to audit actual dispatched veins against `active_veins - already_hardened_veins` (reporting `uncovered_veins`, `zero_sink_conserved=False`, and exact rational `post_coupling_coverage_q` when a vein is missed), exercised in both `run_self_test()` and `tests/test_v21_magnetic_field.py`.

### Post-Edit Verification Receipts (`799d1a5`)

- **4-Mode Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - `tests/test_v21_claim_witness.py` (`10/10 OK` ×4), `tests/test_v21_magnetic_field.py` (`6/6 OK` ×4), `tests/test_v21_zone_b_fuzzer.py` (`16/16 OK` ×4), and full `tests/run_all.py` (`107/107 OK` ×4, R5 fixture `13/13`, self-audit `PASS`, `0` bare `assert`s).
  - Updated 4-mode bit-identical `--self-test --json` SHA-256 digests:
    - `aletheia/zone_b_fuzzer.py`: `0ade961f8390cc78b5768c85fe505c7924902fa6e9a474fc3dca827aa239af26`
    - `aletheia/claim_witness.py`: `6b1bd173f5230f1c17ce926a9d13e3d173565d65434e8cdaa60b41bd411e340b`
    - `aletheia/magnetic_field_v21.py`: `bd5ed4fd39b9b1bc7fbab07f49a0caced4beda40c319c7123db9d3a8ece2d046`
- **Live Mutation & Diff AST (`--max-mutants 0 --work-root . --add-cwd`):**
  - `aletheia/claim_witness.py`: `99/99` (`0` survivors, `truncated=False`)
  - `aletheia/magnetic_field_v21.py`: `94/94` (`0` survivors, `truncated=False`)
  - `aletheia/zone_b_fuzzer.py`: `100/100` (`0` survivors, `truncated=False`)
  - Combined: **`293/293` (`100.0%`, `0` survivors)**; diff-line AST `BoolOp` `19/19` + `Compare` `34/34` = **`53/53` (`100.0%`, `0` survivors)**.
- **Hygiene & Mergeability:**
  - `aletheia audit-check .` (`110` files) and isolated 7-file `audit-check --strict-ancestors --safety-scan`: **`PASS` (`0` findings)**.
  - Zero bare `assert`s, zero AST floats/`float()` calls, zero `.isdigit()`, zero `/dev/null` writes, zero `secret*` variable names, zero CRLF, zero personal paths, zero uncited audit tokens in `spec/`.
  - Read-only `git merge-tree --write-tree`: **`11/11 RC=0`** against fresh `origin/main` (`e750006f`), `#31`, `#34`, `#35`, `#38`, `#45`, `#47`, `#48`, and `continual-toroid-flow` (`73d4cef4`).
