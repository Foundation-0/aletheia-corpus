# External & Deterministic Delta-2 Audit — `aletheia#124` `S151` Multimodal Interposition (`#4089`)

- **Timestamp (UTC):** `2026-11-26T19:08:00Z`
- **Target Repo / Branch / Commit:** `publish/aletheia-s151-multimodal-interposition` (`feat/study-multimodal-historical-interposition @ e57d66b545099cd843309dfc0b9b70dd52a54d1e`, `git merge-tree --write-tree origin/main HEAD` -> `RC=0`, `4` changed files; `ANALYSIS_PLAN.md` & `open_room_interposition_results.json` untouched)
- **External Auditor Provenance:** `claude 2.1.332` (`Read,Grep,Glob` read-only audit; zero prompt leakage of model/harness identity), cross-checked under the Law-3/Law-4 threat-model boundary (`#4100`) with independent deterministic gates, `178/178` mutation testing, and live crash/JSON/AST/energy execution under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`.
- **Verdict:** **`NEEDS-FIX`** (`0 HIGH`, `1 MED` uncaught `OverflowError` traceback on malformed `--check` JSON inputs; all scientific/math/receipt parity & R1–R5 gates pass, and self-linter CTF/unit/TOCTOU items below are non-blocking notes)

---

## 1. Audited Artifact Manifest (`6` Bundle/Changed Files at `e57d66b545099cd843309dfc0b9b70dd52a54d1e`)

| File | SHA-256 |
|---|---|
| `studies/multimodal_historical_interposition/ANALYSIS_PLAN.md` *(unchanged)* | `b42768b8ddb0fdb3835e35c7eb739e2474a7e3b7d715fabda23b7140b8bd6f81` |
| `studies/multimodal_historical_interposition/open_room_interposition_results.json` *(unchanged)* | `d6da84ff911d063c4559b449dea31c58fd75a6c5cd30fd7032124de88de0b4f0` |
| `studies/multimodal_historical_interposition/README.md` | `17501aec0566114796c28e36f61269744e256d42008995c3cd6563f7ec60f5f1` |
| `studies/multimodal_historical_interposition/REPORT.md` | `1195762976660b74c6a0e8a559f90b9fe629185510968f1c2efd798db72265db` |
| `studies/multimodal_historical_interposition/verify_multimodal_interposition.py` | `7771c2669cdb0a2d4c30f4835067d5eeee6ee54aaf6d4062c8d0f9809d6b2643` |
| `tests/test_study_multimodal_historical_interposition.py` | `303f7ef163ef16841e4e2cb07d7ddd086d16d613bfebde59766872097f1376e6` |

## 2. Deterministic & Mutation Gates

| Gate | Command / Scope | Observed Result |
|---|---|---|
| `aletheia audit-check` | `audit-check studies/multimodal_historical_interposition --strict-ancestors --safety-scan --strict-unseeded --scripts verify_multimodal_interposition.py` | **`PASS`** (`passed: True`) |
| `3× -I --check-bundle` | `-I -B`, `-I -O -B`, `-I -B -W error` on `--check-bundle` | **Bit-identical** (`302b6e16097de9562043b75f888762ebcc2c460e2534191f326e396e0727ddde` ×3) |
| `3× -I --selftest` | `-I -B`, `-I -O -B`, `-I -B -W error` on `--selftest` | **Bit-identical** (`5fd52b2f60c3fd0e437a2eb05b0c93657d08ad3ffec1fba259a67289667573ad` ×3) |
| R5 Test Suite | `python3 -I -B tests/test_study_multimodal_historical_interposition.py` | **`11/11 OK`** (`7.494s`) |
| `aletheia mutate` | `mutate verify_multimodal_interposition.py --max-mutants 0 --timeout 25 --workers 4` | **`178/178` KILLED**, `0` survived (`passed: True`) |
| Git Mergeability | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** |

## 3. Verified Scientific, Numerical & Digest Parity (`PASS`)

- External static cross-check + runtime `--check-bundle` confirm exact agreement across `ANALYSIS_PLAN.md` (`b42768b8...`), `open_room_interposition_results.json` (raw `d6da84ff...`, canonical `results_sha256 = 2e56087c...`, `payload_sha256 = fb9378d4...`), `README.md`, and `REPORT.md`: `89` unique RPM pairs (`8` witnesses), `5/21` H20-C1 Holm survivors, `35/35` non-zero Čech $H^1$ triples (`mean |h| = 18.9143`), default ladder `261/58 = 4.5` (`PARTIAL`), Pāṇini `64 × 4 -> 256/48 = 16/3` (`28`/`26` gaps), Holm `0.00039984 × 6 = 0.00239904`, and honest scorecard `2 CONFIRMED, 4 PARTIAL, 1 FALSIFIED`.
- No uncontrolled energy claim is present in shipped docs or receipts.
- Binary Stein `_int_gcd` (`:234-255`), `ast.Mod` ban (`:384`), direct `Fraction` 2-arg call checks, pre-NFKC `has_non_ascii_letter` (`:306-312`), `MAX_JSON_INT_DIGITS = 1024` under `PYTHONINTMAXSTRDIGITS=0`, `O_NOFOLLOW | O_NONBLOCK` + `S_ISREG` + streaming byte cap (`:1186-1208`), and zero false positives on `'j = 3'`, `'3 w/o pinning'`, `'w/ tokens'`, `'3 w/5 reps'`, `'empowerment_score'`, `'0.9 V'` all verified clean.

## 4. Blocking Finding (`1 MED`, Live-Reproduced)

### F1 (`MED`) — Uncaught `OverflowError` (`RC=1` Traceback) on Valid `<= 1024`-Digit Integer JSON Inputs (`verify_multimodal_interposition.py:282-285, 1063, 1498-1500`)
- **Mechanism:** `check_results_file` accepts integers up to `MAX_JSON_INT_DIGITS = 1024` (`:1235`), while `main()` (`:1498-1500`) catches only `StudyVerifyError` (subclass of `ValueError`). Numeric fields validated later for `[0, 1]` bounds or comparison pass through `_require_real` (`:284`, `return float(val)`) or `_expected_verdicts` (`:1063`, `float(default_red_q)`), raising `OverflowError` on any integer `>= 309` and `<= 1024` digits before range checks run.
- **Live Repro (2/2 unhandled `RC=1` tracebacks):**
  1. Malformed `--check` JSON with `"p_raw": 10**400` (`401` digits) crashed at `:284` with `RC=1` and `OverflowError: int too large to convert to float`.
  2. Malformed `--check` JSON with `"bangbang_switches": 10**400` (`401` digits) crashed at `:1063` with `RC=1` and `OverflowError: integer division result too large for a float`.
- *(Adjacent minor hardening note at `:1257`: self-read `self_bytes.decode("utf-8")` sits outside a `try` block in `check_study_bundle`, unlike JSON reads at `:1239`.)*

## 5. Non-Blocking Notes (Under Threat-Model Boundary)

1. **Committed AST Self-Linter (`audit_exact_operators_ast`, `:344-470`):** The six audited in-repo functions contain zero floats/transcendentals (`hardcoded zero_transcendental_calls: True` reflects those six functions rather than a universal sandbox). Live synthetic probes confirmed exotic Python metaprogramming forms (`F = Fraction if 1 else 0`, default-arg alias `F=Fraction`, `HOLM_TOL`, `math.tan`, `json.loads('0.5')`, `unicodedata.numeric`, `sys.float_info`, lambda decorator, post-def global rebind) pass `audit_exact_operators_ast`; left as non-blocking per threat-model calibration.
2. **Energy Regex Slash-Unit Nits (`:159, 165-166`):** `(?!/[a-z0-9\s])` causes `is_forbidden_energy_value` to return `False` on `'0.5 kWh/day'`, `'45 watts/hour'`, `'5 J/s'`, `'1.2J/tok'`, `'45W/token'`, `'3.2mJ/tok'` (`is_forbidden_energy_key` still catches `'45 watts/hour'`, `'1.2J/tok'`, `'45W/token'`, `'3.2mJ/tok'`); `README.md:23` mentions `J/token` / `W/token`. Zero real energy claims exist in shipped files.
3. **Other Minor Nits:** Closed stdout `EPIPE` exits `RC=120` on Python exit flush; `_read_regular_file_bytes` checks ancestors with `lstat` before `os.open` and skips depth-1 directory (`idx >= 1`, `:1180`), and self-read error uses `READ_PLAN_ERR` (`:1256`); `_parse_frac_str` omits digit cap under disabled `int_max_str_digits`; `test_…py:192` comment says `70/70` / `52/52` vs asserted `78` / `55`; `test_…py:5-6` & `README.md:50` mention `100.0%` mutate before persisted evidence (`178/178` measured in this audit).
