# Track S19c — Reusable Zero-Dependency Zone-B Adversarial Fuzzer (`zone_b_fuzzer.py`)

**Track ID:** `TRACK-S19C-ZONE-B-FUZZER`  
**Oracle Class:** `exact+adversarial-corpus`  
**Novelty:** `N1` (deterministic, reusable 16-vector Zone-B adversarial harness covering both CLI `--check` and in-memory Python validator surfaces, self-certified against a hardened reference checker and 7 deliberately vulnerable foils)  
**Dependencies:** Python 3 standard library only (`0` external dependencies, `0` floats on trust/certificate paths, `0` bare `assert` statements, `0` RNG calls, `0` untrusted-integer f-string interpolation)

---

## 1. Purpose & Motivation

Multi-family adversarial audits across structural mechanics, pure math/rigidity, lattice quantization, runtime safety gates, and formal/empirical verifiers repeatedly surfaced the same 16 parser, type, container, digest, and filesystem edge cases ("Zone-B" failures). Historically, each audit had to rediscover and manually replay these edge cases one track at a time.

`zone_b_fuzzer.py` codifies all **16 recurring Zone-B corpus classes (`ZB01`..`ZB16`)** into a single deterministic, zero-dependency module that:

1. **Fuzzes any external CLI certificate checker** (`python3 -I -O -B -W error zone_b_fuzzer.py --target-cli <script.py> --cert <cert.json> [--check-flag --check] [--json]`), materializing **23 hostile CLI probes** inside an ephemeral `TemporaryDirectory` without modifying the target repository, catching `subprocess.TimeoutExpired` as `CRASH` (`returncode=-1`, `traceback_tail="TIMEOUT"`) and decoding subprocess output with `errors="replace"` so non-UTF-8 crash output never aborts the harness.
2. **Fuzzes any in-memory Python certificate validator** (`fuzz_python_validator(validator_fn, valid_cert, expected_exc_types=(...))`), executing **18 hostile Python-object probes** including lying `Sequence`/`Mapping` containers, `dict`/`list`/`int`/`str` subclasses, mixed non-`str` dictionary keys, lone UTF-16 surrogate keys & digests, `10**5000`, `1,500`-deep lists, non-ASCII 64-character digests, and `1 == True` re-signed SHA forgeries.
3. **Separates four distinct verdicts** so no crash or broken baseline can masquerade as a clean rejection:
   - `BASELINE_FAILED`: positive control (valid baseline certificate) failed or timed out.
   - `REJECTED_CLEAN`: hostile vector rejected with non-zero exit & zero Python traceback (CLI) or expected typed exception excluding masked `ValueError` crash subclasses (in-memory).
   - `BYPASS`: hostile vector silently accepted (`rc == 0` or no exception raised).
   - `CRASH`: hostile vector triggered an uncaught Python traceback / timeout / unexpected exception, or any masked `ValueError` crash subclass (`UnicodeError` / `UnicodeEncodeError` / `UnicodeDecodeError`, `json.JSONDecodeError` unless explicitly listed in `expected_exc_types`, or Python's raw `Exceeds the limit (4300 digits)` `ValueError`) even when `ValueError` is in `expected_exc_types`. All exception strings pass through `_safe_exc_text()` (catching broken `__str__` / huge-int args, scrubbing surrogates, truncating cleanly).
4. **Self-certifies deterministically** (`--standalone --json`, `--write`, `--check <cert.json>`) against a built-in hardened reference checker (`23/23` CLI + `18/18` in-memory `REJECTED_CLEAN`) and **7 deliberately vulnerable foils** proving the fuzzer catches every target failure class.

---

## 2. Complete 16-Vector Zone-B Corpus (`ZB01`..`ZB16`)

| Vector ID | Surface | Concrete Probes (`23` CLI / `18` Memory) | Target Bug Class & Historical Provenance |
|---|---|---|---|
| `ZB01_non_ascii_digest` | Both | `"\u00e9" * 64` injected into `*_sha256` fields | Uncaught `TypeError` in `hmac.compare_digest` (`S15D-BUG-01`, `IA-NDT-01`) |
| `ZB02_lone_surrogate_digest` | Both | `"\\ud800" * 64` (JSON escape), `"\ud800" * 64` digest, & `{"\ud800": 1}` surrogate dict key | `UnicodeEncodeError` / lone UTF-16 surrogate in values or dict keys (`mcproof#17` Blocker #4, `S19C-BUG-01`, `S19C-BUG-02`) |
| `ZB03_huge_int_5000_digits` | Both | `9 * 5000` JSON literal & in-memory `10**5000` | Python 4,300-digit `ValueError` in `json.loads`, `json.dumps`, `str(val)`, or untrusted-int f-strings (`AUDIT-115` D1, `S15D-BUG-02`, `S17-BUG-07`) |
| `ZB04_deep_nesting` | Both | `100`-deep & `1,500`-deep JSON arrays; `1,500`-deep Python list | `RecursionError` in recursive JSON/tree validators (`AUDIT-115` D2, `mcproof#17` Blocker #3) |
| `ZB05_bool_resigned_sha_forgery` | Both | Flips strict `int` `0`/`1` to `False`/`True` and recomputes valid `payload_sha256` & `certificate_sha256` | Python `1 == True` / `0 == False` equality forgery (`AUDIT-113`, `AUDIT-115`) |
| `ZB06_bool_as_int_injection` | Both | Raw `0`/`1` -> `False`/`True` swap without re-signing | `isinstance(True, int)` confusion (`weft#225`, `quotient-lp-bounds#7`) |
| `ZB07_duplicate_keys_unicode_escape` | CLI | `{"schema":"a","\u0073chema":"b"}` | Duplicate JSON keys via Unicode escape (`WD-LEDGER-01`, R1) |
| `ZB08_nonfinite_and_float_literals` | Both | `1.5`, `NaN`, `Infinity`, `-Infinity` (JSON & Python `float`) | Non-finite constants and float injection on integer/rational trust paths (R1) |
| `ZB09_non_dict_root` | Both | `[]`, `null` / `None` | Non-object JSON/dict root (`quotient-lp-bounds#7`, `EXO8-BUG-03`) |
| `ZB10_crlf_and_noncanonical_bytes` | CLI | CRLF `\r\n` certificate copy & `indent=2` pretty-printed JSON | Non-canonical byte serialization & CRLF line endings (R3, `AUDIT-113R`) |
| `ZB11_lying_sequence_container` | Memory | `LyingSequence((1..9), fake_len=8)` | `Sequence` subclass whose `__len__` disagrees with yielded items (`AUDIT-115` D3) |
| `ZB12_hostile_mapping_and_subclasses` | Memory | `LyingMapping` root, `EvilDict` root, `EvilInt`/`EvilStr`/`EvilList` leaves, `{1: "int_key", "schema": "x"}` mixed non-`str` dict key | `isinstance(..., Mapping/dict/int/str/list)` bypasses & `TypeError` in `sorted(cert.keys())` (`AUDIT-115` D3, `exo#7` D1) |
| `ZB13_hollow_resigned_payload` | Both | Empties `payload` (or hollows flat field) and recomputes valid self-consistent SHA-256 digests | Hash-only checker lacking canonical oracle recomputation (`AUDIT-113`) |
| `ZB14_symlink_target_and_ancestor` | CLI | Symlink file & symlink ancestor dir pointing to valid cert | Symlink target and symlink ancestor path traversal (`AUDIT-117`) |
| `ZB15_missing_and_directory_paths` | CLI | Non-existent file path & existing directory path | Unhandled `FileNotFoundError` / `IsADirectoryError` (`AUDIT-113R`) |
| `ZB16_invalid_utf8_and_truncated_json` | CLI | `b"\xff\xfe\x00\x80"` & `b'{"schema":'` | Unhandled `UnicodeDecodeError` / `JSONDecodeError` (R3, `EXO8-BUG-04`) |

---

## 3. Built-In Self-Certification (`zone_b_fuzzer_certificate.json`)

Running `zone_b_fuzzer.py --standalone --json` verifies both positive resistance and negative detection:

| Self-Certification Target | Surface | Expected Verdict | Certified Result |
|---|---|---|---|
| `reference_check_file` (`--ref-check`) | CLI | `PASS` (`23/23` clean) | `PASS` (`23/23` `REJECTED_CLEAN`, `0` bypasses, `0` crashes) |
| `reference_verify_dict` | Memory | `PASS` (`18/18` clean) | `PASS` (`18/18` `REJECTED_CLEAN`, `0` bypasses, `0` crashes) |
| Foil 1: `_foil_naive_compare_digest` | Memory | Catch `ZB01` `CRASH` | Caught `CRASH` on `ZB01_non_ascii_digest`, `ZB02_lone_surrogate_digest` |
| Foil 2: `_foil_recursive_walker` | Memory | Catch `ZB04` `CRASH` | Caught `CRASH` on `ZB04_deep_nesting` |
| Foil 3: `_foil_bool_eq_and_isinstance` | Memory | Catch `ZB05` & `ZB12` `BYPASS` | Caught `BYPASS` on `ZB01`, `ZB02`, `ZB05`, `ZB06`, `ZB12` |
| Foil 4: `_foil_hash_only_no_recompute` | Memory | Catch `ZB13` `BYPASS` | Caught `BYPASS` on `ZB05`, `ZB13` |
| Foil 5: `_foil_broken_baseline` | Memory | Catch `BASELINE_FAILED` | Caught `BASELINE_FAILED` |
| Foil 6: `_foil_raw_int_digit_limit` (`expected_exc_types=(ValueError,)`) | Memory | Catch `ZB03` `CRASH` | Caught `CRASH` (`raw_int_digit_limit`) on `ZB03_huge_int_5000_digits` (+ `ZB11`, `ZB12`) |
| Foil 7: `_foil_unhandled_surrogate_utf8` (`expected_exc_types=(ValueError,)`) | Memory | Catch `ZB02` `CRASH` | Caught `CRASH` (`masked_unicode_error:UnicodeEncodeError`) on `ZB02_lone_surrogate_digest` |

- **Certified `payload_sha256`:** `9bc234ba91283ee064a40070bb014f2880887497ab985a6367d6fb2777b3b6b6`
- **Certified `certificate_sha256`:** `d129b3a6bdc213e32a895f11371bcfd1612a9c116fbd9ff126ae80038148dd91`

---

## 4. R2 Hardening Closures (`S19C-BUG-01..03`, `S19C-MUSE-01..02`)

1. **`S19C-BUG-01` (Surrogate dict keys):** `validate_json_tree_iterative` validates `k.encode("utf-8")` on every `dict` key `k` -> `ZoneBFuzzError("INVALID_UNICODE_STR")`, closing lone-surrogate key bypasses across `validate_json_tree_iterative`, `parse_strict_json`, and `canonical_json_bytes`, plus adding `lone_surrogate_key` (`{"\ud800": 1}`) to `ZB02` in-memory probes.
2. **`S19C-BUG-02` (Masked `ValueError` crash subclasses):** `_masked_valueerror_crash_detail` flags `UnicodeError` (`UnicodeEncodeError`/`UnicodeDecodeError`) and `json.JSONDecodeError` as `CRASH` even when `ValueError` is in `expected_exc_types` (unless explicitly opted in via `expected_exc_types`), proven live by Foil 7 (`_foil_unhandled_surrogate_utf8`).
3. **`S19C-BUG-03` (CLI timeouts & non-UTF-8 stderr):** `fuzz_cli_checker` runs `subprocess.run(..., text=True, errors="replace")` and catches `subprocess.TimeoutExpired` on both baseline (`BASELINE_FAILED`, `baseline_rc=-1`) and hostile vectors (`CRASH`, `returncode=-1`, `traceback_tail="TIMEOUT"`).
4. **`S19C-MUSE-01` (Safe exception stringification):** `_safe_exc_text()` guards `str(exc)` against huge-int `ValueError` / broken `__str__`, scrubs lone surrogates so fuzzer JSON reports remain strictly UTF-8-encodable, and truncates safely at `256` chars.
5. **`S19C-MUSE-02` (Safe attack serialization & baseline decoding):** `_safe_dumps()` and `build_cli_attack_cases` wrap `json.dumps`/`json.loads` against `ValueError`/`TypeError`/`RecursionError`/`UnicodeDecodeError` -> `ZoneBFuzzError("SERIALIZE_ERROR" | "BASELINE_CERT_INVALID")`.

---

## 5. Live Read-Only Empirical Self-Test Against 6 Real Verified Tracks

To validate real-world utility with zero modification to existing tracks, `zone_b_fuzzer.py --target-cli <audit.py> --cert <cert.json> --json` was executed read-only against 6 independently verified standalone certificate checkers across 4 domains:

| Target Track / Study | Exit | Cases | Clean | Crashes | Bypasses | Findings Observed Live |
|---|---:|---:|---:|---:|---:|---|
| `track-s18-biomimetic-structural-operators` (`biomimetic_operators_audit.py`) | `0` | `23` | `23` | `0` | `0` | None (`PASS` — full strict canonical + symlink hardened) |
| `venturi-collars/studies/cascaded-choke-and-cycle-ventilation-audit` (`cascaded_cycle_ventilation_audit.py`) | `0` | `23` | `23` | `0` | `0` | None (`PASS` — full strict canonical + symlink hardened) |
| `optifab/studies/cycle-thermal-contraction-audit` (`optifab_bio_thermal_audit.py`) | `0` | `23` | `23` | `0` | `0` | None (`PASS` — full strict canonical + symlink hardened) |
| `track-s15c-e8had-simd-ballpack` (`e8had_isometry_audit.py`) | `1` | `23` | `19` | `0` | `4` | `ZB10` (`crlf`, `pretty_noncanon`), `ZB14` (`symlink_file`, `symlink_ancestor`) |
| `track-s15d-e8-leaf-stage1-attack` (`e8_stage1_audit.py`, post-R2) | `1` | `23` | `19` | `0` | `4` | `ZB10` (`crlf`, `pretty_noncanon`), `ZB14` (`symlink_file`, `symlink_ancestor`); confirms `ZB01` & `ZB03` closed (`0` crashes) |
| `impedence-analyzers/studies/ndt-rank1-identifiability-audit` (`ndt_rank1_identifiability_audit.py`, post-R2) | `1` | `23` | `19` | `0` | `4` | `ZB10` (`crlf`, `pretty_noncanon`), `ZB14` (`symlink_file`, `symlink_ancestor`); confirms `ZB01` closed (`0` crashes) |

---

## 6. Drop-In Integration (`aletheia v2.1`, `aletheia-corpus`, & Cross-Domain Reuse)

`zone_b_fuzzer.py` is designed as an omni-directional reusable gate across all domains (structural/hardware verifiers, pure math/rigidity oracles, lattice/SIMD certifiers, runtime/safety gates, and formal/empirical suites):

- **`aletheia v2.1` CLI subcommand (`aletheia zone-b-fuzz`):** Wire `fuzz_cli_checker(Path(args.target_cli), Path(args.cert), check_flag=args.check_flag)` directly into `aletheia/cli.py`, returning exit `0` on `PASS`, `1` on `FAIL`/`BASELINE_FAILED`, and `2` on invalid arguments/paths, with `--json` emitting canonical zero-float JSON.
- **In-process Python R5 gate:** Import `fuzz_python_validator` inside any track's R5 test suite (`rep = fuzz_python_validator(verify_fn, valid_cert, expected_exc_types=(DomainError,))`) to enforce all `18` in-memory Zone-B vectors automatically before freeze.
- **`Foundation-0/aletheia-corpus` compilation:** All 4 artifacts in `track-s19c-zone-b-fuzzer/` are self-contained, leak-free, CRLF-free, and deterministically verifiable under `python3 -I -O -B -W error`.

---

## 7. Verification Receipts & Artifact Checksums

- **4-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`):**
  - `zone_b_fuzzer.py --standalone --json`: bit-identical (`cmp -s` exact) to `zone_b_fuzzer_certificate.json` (`d9e6aaf3...`) across all 4 modes.
  - `zone_b_fuzzer.py --check zone_b_fuzzer_certificate.json`: `OK` across all 4 modes.
  - `test_zone_b_fuzzer_r5.py`: **`13/13 OK`** (`0` skipped) across all 4 modes.
- **Live `aletheia v2.0.0 mutate zone_b_fuzzer.py --work-root . --max-mutants 0 --timeout 120 --add-cwd --test-cmd "python3 -I -O -B -W error test_zone_b_fuzzer_r5.py"`:**
  - **`69/69` (`100.0%`) KILLED**, `0` survived, `truncated=False`, `non-1 kills: []`.
- **Exhaustive AST `BoolOp` (`and` <-> `or`) Sweep on `zone_b_fuzzer.py`:**
  - **`30/30` (`100.0%`) KILLED**, `0` survived.
- **`aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan --scripts zone_b_fuzzer.py test_zone_b_fuzzer_r5.py`:**
  - **`PASS`** (`4` files, `2/2` R4, `0` bare asserts, `0` CRLF, `0` `__pycache__`, `0` path leaks, `0` safety findings).

### Committed File Manifest (excluding self-hash of this report)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `zone_b_fuzzer.py` | `1,127` | `49,621` | `5486b4a7e3606db512bc0eeed2c5d46eb338023d48fd657451f601d9c3f589c9` |
| `test_zone_b_fuzzer_r5.py` | `908` | `46,333` | `9f72ae572372438a8b0474f2875a059ffe0327e24df9c10b602ab967097a1094` |
| `zone_b_fuzzer_certificate.json` | `1` | `2,223` | `d9e6aaf3b53e21834dac2b81d31e0f8b0ddf4084b98b300d18769edb3bec768d` |
| `ZONE_B_FUZZER_REPORT.md` | — | — | Verified in handoff receipt |
