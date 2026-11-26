# External & Deterministic Verification Audit — `Foundation-0/continuum` Periodic Table of Invariants (`#11`)

- **Repository / Commit:** `Foundation-0/continuum` (`isPrivate == false`, `1c0303d2f215270de10a2259564dffca473f37ca`, branch targeting `origin/main`)
- **Upstream Merge Readiness:** `git merge-tree --write-tree HEAD origin/main` exits `RC=0` (clean merge)
- **External Review Provenance:** Cross-family read-only audits conducted via `claude 2.1.332` (`sonnet`) and `hermes v0.23.4` (`grok 1.0.92` `grok-4.7-build-fast` attempted with `--max-turns 3`, hit turn limit before emitting structured findings); all candidate claims were independently tested and re-verified directly against the source files in an isolated clone.
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Audited Artifact SHA-256 Manifest (`6` Files)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `periodic-table-invariants/periodic_table_certificate.json` | 221 | 5,787 | `77d86a818f5e59cd3d98bcb5c653759c569e9bd85193f885d8b0b4b949aecadf` |
| `periodic-table-invariants/periodic_table_of_invariants.json` | 448 | 17,259 | `37a20ca47d0d7d8b02aa03dbf661ea409866225ed7849167427374e2153fe451` |
| `periodic-table-invariants/README.md` | 59 | 11,401 | `faa3ae8eaf24e2a2e43b5b2ee7055537d2795769571d352069d777c80223bb35` |
| `periodic-table-invariants/test_periodic_table_invariants.py` | 713 | 49,412 | `14c2f4c472a54ccbf689db4cc618fd346e8522fc8c731f4bc81772b7b76b391c` |
| `periodic-table-invariants/verify_periodic_table_invariants.py` | 2,877 | 126,211 | `8a4b951c32d410110cd5ac66cdd62c81e261579c38a9fe2a53b73398fc97dd97` |
| `.github/workflows/verify-periodic-table.yml` | 65 | 2,333 | `100e80a1677f56665d4ca29af2e2dc399b74199fb760296dae70cb9755a8d4cb` |

---

## 2. Deterministic & Mutation Verification Summary

- **`3× -I` Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify_periodic_table_invariants.py --check`: bit-identical output across all three modes:
    `PASS CONTINUUM_PERIODIC_TABLE_INVARIANTS result_sha256=6e6222fc26c926df85e43e5b7c657792345a5412477712fababf366d9b5fca05 cert_file_sha256=77d86a818f5e59cd3d98bcb5c653759c569e9bd85193f885d8b0b4b949aecadf table_file_sha256=37a20ca47d0d7d8b02aa03dbf661ea409866225ed7849167427374e2153fe451`
  - `test_periodic_table_invariants.py`: `RC=0` with `0` stdout bytes across all three modes.
- **Static & Hygiene Gate (`aletheia audit-check . --safety-scan --strict-unseeded`):** **`PASS`** (`7` files scanned, `clean=True`, `finding_count=0`, zero leaks/CRLF/pycache/bare-asserts).
- **Mutation Coverage (`aletheia mutate verify_periodic_table_invariants.py --max-mutants 0 --timeout 25 --workers 4`):** **`321 / 321` (`100.0%`) KILLED**, `survived=0`, `truncated=False`, `null_mutant="passed"`.
- **AST `BoolOp` Mutation Sweep:** **`3 / 3` (`100.0%`) KILLED**, `survivors=[]`.
- **Directly Verified Mathematical Components (Clearing Review Scope Questions):**
  - `certify_stereo_cayley_polynomial_bijections` (`verify_periodic_table_invariants.py:516-620`) performs genuine symbolic sparse multivariate integer-polynomial identity reductions (`poly_add`, `poly_mul`, `poly_sub`, zero-dict equality over `Z[u,v]`, `Z[x,y,z]`, `Z[w1,w2,w3]`, `Z[q0,q1,q2,q3]`), not random point sampling.
  - `bamana_a16_exact` (`verify_periodic_table_invariants.py:1513-1538`) exhaustively checks all `65,536` `4x4` binary tableaux bit-for-bit against all `5` parity rows `p0..p4` of `A16_H_ROWS`.
  - Strict JSON tampering checks (`cert_nan`, `tbl_nan`, float literal `16.0`, duplicate `schema_version` key, and UTF-8 BOM) all fail with `RC=1`.

---

## 3. Confirmed Findings (`NEEDS-FIX`)

### Finding 1 — `[HIGH]` Unwrapped `4400`-Digit Integer JSON & Malformed-Input Crashes (`RC=1` Traceback)
- **Locations:** `verify_periodic_table_invariants.py:265-272` (`loads_strict_no_float_json`), `verify_periodic_table_invariants.py:2804-2805` (`verify_committed_artifacts`), `verify_periodic_table_invariants.py:2863-2865` (`main`).
- **Details:** `loads_strict_no_float_json` invokes `json.loads` directly with no exception boundary around `ValueError` (including CPython's `4300`-digit integer string limit), `json.JSONDecodeError`, or `UnicodeDecodeError`, and `main()` does not catch malformed artifact/JSON errors into a clean structured exit-2 error.
- **Live Reproducer Result:** Replacing an integer in `periodic_table_certificate.json` with a `4400`-digit integer and running `python3 -I -B verify_periodic_table_invariants.py --check` crashes with an unhandled traceback: `RC=1 Traceback ... ValueError: Exceeds the limit (4300 digits) for integer string conversion`. Similarly, `NaN`, `16.0`, duplicate JSON keys, and UTF-8 BOM all terminate via unhandled `ValueError` / `JSONDecodeError` tracebacks (`RC=1`).

### Finding 2 — `[MED]` Symlink Acceptance on Committed JSON Artifacts (`--check`)
- **Locations:** `verify_periodic_table_invariants.py:2797-2798` (`verify_committed_artifacts`).
- **Details:** `verify_committed_artifacts` checks only `cert_path.is_file()` and `pt_path.is_file()`, which dereference symlinks, without rejecting `is_symlink()` or opening with `os.O_NOFOLLOW`.
- **Live Reproducer Result:** Replacing `periodic_table_certificate.json` inside an isolated temp copy with a symlink (`periodic_table_certificate.json -> ...`) passes `--check` cleanly: `RC=0 OUT=PASS CONTINUUM_PERIODIC_TABLE_INVARIANTS ...`.

### Finding 3 — `[MED]` AST Purity Guard Bypasses vs Absolute Claims in `README.md`
- **Locations:** `verify_periodic_table_invariants.py:2505-2616` (`check_source_zero_floats_and_logs`, `:2517-2540, 2580-2615`), `README.md:5`.
- **Details & Live Reproducers:**
  1. `F = Fraction; F('0.5')` (`F_assign`), `1 // 2` (`floordiv`), and `f'{1:.3f}'` (`fstring`) all return `0` violations from `check_source_zero_floats_and_logs`.
  2. External code inspection confirmed additional syntactic bypasses in `:2513-2616`: bare `Name` loads of `float`/`getattr`/`pow` (`f = float; f(3)`, `map(float, xs)`), `object.__getattribute__(...)`, `type(x).__dict__[...]`, `vars(...)`, `sys.modules["math"].pi`, `m = math; m.pi` / `m.exp(...)`, non-denylisted float-producing stdlib (`struct.unpack("d", ...)`, `array.array("d")`, `random.random()`, `time.time()`, `memoryview(b).cast("d")`), `"%f" % x`, `compile(...)`, and passing malformed source (`def (\n`) raises raw `SyntaxError`.
  3. The AST scan inspects only `verify_periodic_table_invariants.py`, not `test_periodic_table_invariants.py`.
- **Doc Claim Tension:** `README.md:5` asserts unqualified guarantees ("zero floating-point or complex operations", "zero `pow()`/`getattr()`/`builtins` escapes", "zero bare `assert` statements") stronger than a syntactic deny-list enforces.

### Finding 4 — `[LOW]` Mathematical Comma Misnomer & Documentation / CI Workflow Hygiene
- **Comma Naming (`verify_periodic_table_invariants.py:1284,1695,2263`, `README.md:15`, `PT-01` JSON):** Labels `Fraction(3**53, 1 << 84)` (`3^53 / 2^84`) as `Holder comma` / `holder_comma`, whereas `3^53 / 2^84` is **Mercator's comma** (Holder's comma is `2^(1/53)`).
- **Duplicate `h` Rule Undocumented (`verify_periodic_table_invariants.py:682-697`, `README.md:17,32`):** `decode_pratyahara_interval` disambiguates repeated `'h'` (*hayavaraṭ* vs *hal*) by breaking on first occurrence (`:692-695`); `README.md` should document this explicit first-occurrence rule.
- **GitHub Actions Workflow (`.github/workflows/verify-periodic-table.yml`):**
  - Line `22`: `actions/checkout` omits `persist-credentials: false`.
  - Lines `60-65`: CRLF check uses non-recursive `Path("periodic-table-invariants").iterdir()` (misses subdirectories and `.github/workflows/verify-periodic-table.yml`).
  - Lines `35-40` vs `README.md:45`: `$()` command substitution strips trailing newlines before string equality comparison.
  - Line `50`: echoes hardcoded `rc=0` instead of capturing the actual exit status; no job `timeout-minutes`.
