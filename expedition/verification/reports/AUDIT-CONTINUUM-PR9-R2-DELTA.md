# Cross-Architecture External Delta Audit Report — `AUDIT-CONTINUUM-PR9-R2-DELTA` (`Foundation-0/continuum @ e63a39e3`)

- **Audit ID / Queue Item:** `AUDIT-CONTINUUM-PR9-R2-DELTA` (`#3796`, `#3814`, `#3824`)
- **Repository / Commit:** `Foundation-0/continuum` (`isPrivate == false`), branch `feat/cross-civilizational-periodic-table-of-invariants` @ `e63a39e3947bd6f6dc3c48c58fb0f86f0f630b01` (`+1` DCO commit amending PR `#9` off `73ebf5bfc209`, `5 files`, `+2,906 / -660`)
- **Timestamp (UTC):** `2026-11-26T14:17:00Z`
- **External Collaborators & Verification Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`) on `p1` (`diff`) -> **`NEEDS-FIX`**
  2. `claude 2.1.332` (`-p --model sonnet`) across all `4` code/test/artifact slices (`p2`: tests; `p3a`, `p3b`, `p3c`: `verify_periodic_table_invariants.py`) -> **`NEEDS-FIX`**
  3. `grok 1.0.92` (`-m grok-4.7-build-fast`) on `p3c` (`verify_periodic_table_invariants.py` tail + certificate/table validation + `--check`) -> **`NEEDS-FIX`**
  4. **Direct Router Verification + Live Reproductions (`/dev/shm/cr_continuum9_delta`):**
     - Verified `HEAD == e63a39e3947bd6f6dc3c48c58fb0f86f0f630b01`, `PARENT == 73ebf5bfc209`, and all `5/5` SHA-256 digests (`#3824`), `3× -I` parity (`verify_periodic_table_invariants.py --check`: `146debd942d809a11e9fb00b62267696186cd989cc60d7a9e6cce88cc0601793`, `result_sha256 = 0826bc22ff652028e5cfd5d06e3183391d04e6b39dbc20b635b01818fc31dab0`, `cert_file_sha256 = 632eef84c8bd386f2aa7d9a5d57718dbd597b9891255f32453963e29d7e63f1c`, `table_file_sha256 = 1a29e132f0140c5f9bdd61774a83e9746ba34f1f6503c4dc342b3e9c4d0d2e5d`), `test_periodic_table_invariants.py` (`RC=0`), `aletheia mutate` (`292/292 = 100.0%` KILLED, `0` survived), scoped `aletheia audit-check` (`PASS`, `0` findings, `r4_scripts_passed = 1`), and `6/6` `git merge-tree --write-tree` (`RC=0`).
     - Verified directly on disk that earlier candidate claims against `pont_beta_sq_h12_q` (`903-935`, full $L$ Walsh-Rademacher ensemble) and `certify_a16_secded_matrix` (`963-995`, full $5\times 16$ GF(2) computation) hold cleanly, while `validate_certificate == build_certificate()` (`:2420`) and `validate_periodic_table == build_periodic_table()` (`:2454`) enforce live recomputation equivalence on `--check`.
     - **Reproduced Live:** Confirmed `verify_committed_artifacts` (`:2468-2469`) accepts CRLF-tampered JSON on disk (`BYPASSED`), `check_source_zero_floats_and_logs` returns `0` (`BYPASSED`) on `pow(2, -1, None)` (`0.5` float!), `import math; getattr(math, 'sqrt')(2)`, `getattr(__builtins__, 'float')(1)`, and `import builtins; builtins.pow(2, -1)`, and `loads_strict_no_float_json` (`:252-254`) accepts duplicate keys (`{"a": 1, "a": 2}`).

---

## 1. Overall Verdict: **NEEDS-FIX** — Core in-module $\mathbb{Z}/\mathbb{Q}$ computations, `PT-01..PT-16` evidence binding, `292/292` mutate, and deterministic `3× -I` parity are strong, but 3 live-reproduced verifier hardening gaps should be fixed before pushing R2

### Actionable Findings Requiring Repair

1. **HIGH / MEDIUM (`H1` — Live Reproduced): `verify_committed_artifacts` uses `read_text()` instead of `read_bytes()`, accepting CRLF disk tampering (`verify_periodic_table_invariants.py:2468-2469`):**
   - `cert_path.read_text(encoding="utf-8")` and `pt_path.read_text(encoding="utf-8")` perform Python universal-newline translation (`\r\n` -> `\n`), so replacing `\n` with `\r\n` in `periodic_table_certificate.json` **passes `--check`** (`PROBE CRLF_CERT: BYPASSED (ACCEPTED!)`) and reports the LF digest `632eef84...` instead of the actual disk bytes' SHA-256. Switch to `.read_bytes()`, verify `.decode("utf-8")`, compare raw bytes directly against canonical UTF-8 bytes, and hash raw bytes.

2. **MEDIUM (`M1` — Live Reproduced): Pure-$\mathbb{Q}$ AST guard bypasses on 3-arg `pow(2, -1, None)` & `getattr`/`builtins` (`verify_periodic_table_invariants.py:2202-2291`):**
   - `elif len(node.args) == 3: pass` (`:2273`) accepts `pow(2, -1, None)` with **`bad_nodes = 0`**, whereas Python evaluates `pow(2, -1, None) == 0.5` (`<class 'float'>`)! Only integer-literal 3rd arg (`mod is not None` and strict integer/non-bool) avoids float return.
   - `check_source_zero_floats_and_logs` also returns **`bad_nodes = 0`** on `getattr(__builtins__, 'float')(1)`, `import math; x = getattr(math, 'sqrt')(2)`, and `import builtins; x = builtins.pow(2, -1)`. Ban `builtins` module access and `getattr` float/`math` escapes in the AST walker + add negative tests in `test_ast_and_runtime_float_guards`.

3. **MEDIUM (`M2` — Live Reproduced): `loads_strict_no_float_json` accepts duplicate JSON keys (`verify_periodic_table_invariants.py:252-254`):**
   - Invoking `loads_strict_no_float_json('{"a": 1, "a": 2}')` returns `{'a': 2}` cleanly (`C9 dup_key: {'a': 2}` — mitigated on committed files only via `cert_raw == expected_cert_text`, not in the helper itself). Add `object_pairs_hook=_reject_duplicate_keys` and unit-test duplicate-key refusal directly.

4. **LOW (`L1`): Embedded $\pi$ bracket constants in `find_first_pi_beater` (`verify_periodic_table_invariants.py:277-296`):**
   - `find_first_pi_beater` embeds literal `pi_lo_n=314159265358979323`, `pi_den=10**17` rather than deriving an explicit bracket inside the helper (e.g., Machin/Madhava rational interval) cleanly separated from decimal literals.

---

## 2. Deterministic Gates & Verified Manifest

| Gate | Result |
|---|---|
| `verify_periodic_table_invariants.py --check` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** ×3 bit-identical (`146debd942d809a11e9fb00b62267696186cd989cc60d7a9e6cce88cc0601793`, `result_sha256 = 0826bc22...`) |
| `python3 -I -B periodic-table-invariants/test_periodic_table_invariants.py` | **`PASS`** (`RC=0`) |
| `aletheia mutate ...` (prior clean run on identical `@ e63a39e3` tree) | **`292 / 292 = 100.0%` KILLED** (`0` survived) |
| `aletheia audit-check periodic-table-invariants --safety-scan --strict-unseeded --scripts verify_periodic_table_invariants.py` | **`PASS`** (`passed: True`, `r4_scripts_passed: 1`, `0` findings) |
| Live `git merge-tree --write-tree` (`6` branches vs `e63a39e3`) | **`6 / 6 RC=0`** |

- **Reviewed File SHA-256s (`e63a39e3947bd6f6dc3c48c58fb0f86f0f630b01`):**
  - `periodic-table-invariants/README.md`: `86c280e587ed74e1f164e019dd613f804325d48701c23c8daa1563a95cdfbe1f`
  - `periodic-table-invariants/periodic_table_certificate.json`: `632eef84c8bd386f2aa7d9a5d57718dbd597b9891255f32453963e29d7e63f1c`
  - `periodic-table-invariants/periodic_table_of_invariants.json`: `1a29e132f0140c5f9bdd61774a83e9746ba34f1f6503c4dc342b3e9c4d0d2e5d`
  - `periodic-table-invariants/test_periodic_table_invariants.py`: `72ffd97908506e1bd1c049056648e7545d61e7496943887c4bce369e30c94d69`
  - `periodic-table-invariants/verify_periodic_table_invariants.py`: `c9fa72ac3830ff344af5e86552d81325edc2c8524d900daef99727917f5861ec`
