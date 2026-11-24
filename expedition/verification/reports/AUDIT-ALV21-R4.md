# AUDIT-ALV21-R4 — Independent Clean-Room Sign-Off Report

- **Target:** `Foundation-0/aletheia#32` (`feat/aletheia-v21-zone-b-fuzzer-and-claim-witness`, FF commit `799d1a575fa0ba5e9f9e12f13283dd3300ee1fd8` onto `8b1e49c170538c5085acc43761cdb2655e82aa87`, base `0fa52c56c5a6ba5f8c45017c4696c9cdf2b2b079`, tree `3291fa22ce6d9ccab76b163f7cc79f9038e90267`)
- **Auditor:** `torus-content` (independent clean-room verification, zero shared code with author)
- **Verdict:** **`VERIFIED`** (`0` defects, `0` bypasses, `0` crashes, `0` mutation/AST survivors — cleared for immediate FF push to `Foundation-0/aletheia#32`)

## 1. Git, DCO, 7-File Manifest & Reply Draft Verification

- **Branch / DCO:** `feat/aletheia-v21-zone-b-fuzzer-and-claim-witness`, `2/2` commits DCO signed-off (`799d1a5` FF onto `8b1e49c`), strictly additive `7` new files (`A` across `0fa52c56..HEAD`, zero edits to existing core modules).
- **Reply Draft:** `symbiosis/stream/reviews/ALETHEIA_PR32_R4_REPLY.md` (`47` lines, `7,138` bytes, SHA-256 `a86d720f78974048dfb1acc3d92cf11a3d38b0472e49f732c97dd2e2c0c0b056`; `0` CRLF, `0` personal path leaks, all SHAs and counts verified exact).

| File | Lines | Bytes | Mode | SHA-256 |
|---|---:|---:|---:|---|
| `aletheia/claim_witness.py` | `1433` | `59966` | `0o644` | `efb39360490be1c2bf6ac4cbfe7bcc5a443bcdb832c74fcb7258f9a4f46eac42` |
| `aletheia/magnetic_field_v21.py` | `1043` | `43493` | `0o644` | `46bca20dac9e34d598b4075a266ad2ee2411ccb904512d06dd548dbf112987ff` |
| `aletheia/zone_b_fuzzer.py` | `1492` | `65454` | `0o644` | `745f8629f3dd164b102280c07b5d29a1c5ec85a94e2bdd6fda40a6b5336cdf9a` |
| `spec/proposals/MAGNETIC_FIELD_V21.md` | `80` | `13332` | `0o644` | `906d7c844ddba3986433609a6cede4920614cece8ba7135d6ab8dc55f5d4fdd3` |
| `tests/test_v21_claim_witness.py` | `1228` | `58075` | `0o644` | `44894d57fb5b002f161c72216185be539e6a999fec240dd798d8026c15e82a41` |
| `tests/test_v21_magnetic_field.py` | `879` | `42291` | `0o644` | `982b3669294c1dd336c2c06ade86571261d9f55232401e73567f2ba60366f3ff` |
| `tests/test_v21_zone_b_fuzzer.py` | `1560` | `80148` | `0o644` | `6c6c711c465416dcf30ec60b44eb06dd805a01e356cdbe46d0d3d4b4345f6806` |

## 2. Independent Adversarial Closure Probes (`9/9 PASS`)

1. **MF-1 (`ZB10` `crlf` & `pretty_noncanon`):** Verified distinct payload bytes + `\r\n` on no-trailing-LF `cw_nonl.json` (`fuzz_cli_checker` -> `PASS`, `25/25`, `0` bypasses, `0` crashes) and `indent=4` fallback on already-`indent=2 + "\n"` baselines.
2. **MF-2 (`ZB07` / `ZB08` / `ZB03` re-signed probes):** Verified `float_resigned` contains a real float leaf with valid re-signed `payload_sha256` & `certificate_sha256` (zero-int-leaf certs handled cleanly without crash), `dup_unicode_key_resigned` parses under stdlib `json.loads` to the exact valid certificate, and `ZB03` embeds a 5,000-digit integer inside a valid cert copy. Independent bool-safe SHA-verifying float-tolerant memory foil (`19` cases) caught `ZB08` `BYPASS`; independent live CLI foil caught both `ZB08` (`float_resigned`) and `ZB07` (`dup_unicode_key_resigned`) `BYPASS`.
3. **MF-3 (`--self-test` exit codes):** Monkey-patching `magnetic_field_v21.check_openblas_pin = lambda t: True` returns `rc = 2` on both text (`FAIL ... all_passed=False`) and `--json`; monkey-patching `claim_witness._check_delivery_scope` raises `SELF_TEST_FAILED` in `build_certificate()` and returns `rc = 1` on both text and `--json`.
4. **MF-4 (Universal `c_op == w_op`):** Verified both review repros (`rational_silu_rmslike`/`surrogate_operator` vs `piecewise_linear_relu`/`surrogate_operator` and vs `GELU`/`exact_operator`) fail with `['OPERATOR_IDENTITY_MISMATCH']`, while `GELU`/`exact_operator` vs `GELU`/`surrogate_operator` fails with `['SURROGATE_OVERCLAIMED_AS_EXACT']` and matching surrogates pass.
5. **Nit 1 (Iterative `_foil_raw_int_digit_limit`):** Depth-220 nested list causes zero `RecursionError`; 5,000-digit int triggers `ValueError`; self-cert confirms `raw_int_digit_limit_crash_vectors == ["ZB03_huge_int_5000_digits"]` and `float_tolerant_bypass_vectors == ["ZB08_nonfinite_and_float_literals"]`.
6. **Nit 2 (Symlinked `TMPDIR`):** `_resolved_temp_root()` resolves symlinked `TMPDIR` (`fuzz_cli_checker` -> `PASS`), while symlinked target certs remain rejected (`SYMLINK_FORBIDDEN`).
7. **Nit 3 (`NOISY_BASELINE`):** Baseline `rc = 0` checkers printing Python tracebacks to either `stderr` or `stdout` classify cleanly as `status = "NOISY_BASELINE"`, `baseline_ok = False`, `passed = False`.
8. **Nit 4 (Strict pre-push bundle keys):** `evaluate_pre_push_bundle` rejects renamed key `staged_diff` (`UNKNOWN_BUNDLE_KEYS`) and missing `staged_text` (`MISSING_BUNDLE_KEYS`); live CLI `--check-bundle` returns `rc = 2`.
9. **Nit 5 (Non-tautological `dispatched_veins`):** Partial `dispatched_veins` yields `zero_sink_conserved = False`, `uncovered_veins = ["v2", "v3"]`, `post_coupling_coverage_q = "1/2"`; duplicate/unknown dispatched veins raise `DUPLICATE_DISPATCHED_VEIN` / `UNKNOWN_DISPATCHED_VEIN`.

## 3. Parity, Mutation, AST, `audit-check` & Fresh `merge-tree` Receipts

- **4-Mode Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - All 3 `test_v21_*.py` suites `OK` ×4; full `tests/run_all.py` **`107/107 OK` ×4** (`mutation_self_check_r5: 13/13`, `self_audit_r1_r4: PASS`, `bare_asserts = 0`).
  - Bit-identical `--self-test --json` SHA-256 ×4:
    - `aletheia/zone_b_fuzzer.py`: `0ade961f8390cc78b5768c85fe505c7924902fa6e9a474fc3dca827aa239af26`
    - `aletheia/claim_witness.py`: `6b1bd173f5230f1c17ce926a9d13e3d173565d65434e8cdaa60b41bd411e340b`
    - `aletheia/magnetic_field_v21.py`: `bd5ed4fd39b9b1bc7fbab07f49a0caced4beda40c319c7123db9d3a8ece2d046`
- **Live `aletheia mutate --max-mutants 0 --work-root . --add-cwd`:**
  - `aletheia/claim_witness.py`: **`99/99`** (`survived = 0`, `truncated = False`, `PASS`)
  - `aletheia/magnetic_field_v21.py`: **`94/94`** (`survived = 0`, `truncated = False`, `PASS`)
  - `aletheia/zone_b_fuzzer.py`: **`100/100`** (`survived = 0`, `truncated = False`, `PASS`)
  - Combined: **`293/293` (`100.0%`, `0` survivors)**.
- **Diff-Line Exhaustive AST (`8b1e49c1..HEAD`):**
  - `BoolOp`: **`19/19`** (`4 + 0 + 15`) | `Compare`: **`34/34`** (`4 + 5 + 25`) | Combined: **`53/53` (`100.0%`, `0` survivors)**.
- **`audit-check` & Static Hygiene:**
  - Repo `audit-check .` (`110` files) and isolated `0o700` 7-file `audit-check --strict-ancestors --safety-scan` (`7` files): **`PASS` (`0` findings)**.
  - `0` `/dev/null` writes, `0` CodeQL `secret*` variable names, `0` uncited `AUDIT-xxx` / `test_28` strings in `spec/`, `0` bare `assert`s, `0` AST floats/`float()`, `0` `.isdigit()`, `0` CRLF, `0` personal-path or private-org leaks.
- **Read-Only `git merge-tree --write-tree` (`9/9 RC=0` against freshly fetched `origin`):**
  - `origin/main` (`e750006`, `tree=674db59a0546`), `PR#31` (`8637332`, `tree=b1cf6403034e`), `PR#34` (`b1d69d7`, `tree=e96bacf4bcb7`), `PR#35` (`c5a5513`, `tree=4b8d7fabb922`), `PR#53` (`73d4cef`, `tree=99b576e96570`), `PR#38` (`41b631a`, `tree=1393379965ab`), `PR#45` (`923fd79`, `tree=e6d098fed2d1`), `PR#47` (`537d877`, `tree=8f2daa7406f9`), `PR#48` (`c48433b`, `tree=40b66ea20f2a`).
- **Cleanliness:** Isolated snap deleted (`SNAP_DELETED=OK`); source repo untouched (`SRC_DIRTY=0`, `SRC_PYC=0`); `0` GitHub pushes.
