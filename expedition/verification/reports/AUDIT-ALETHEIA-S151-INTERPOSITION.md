# External & Deterministic R3 Audit Report — `AUDIT-ALETHEIA-S151-INTERPOSITION`

- **Audit ID / Queue Item:** `AUDIT-ALETHEIA-S151-INTERPOSITION` (`#4040`)
- **Repository / Branch / Commit:** `publish/aletheia-s151-multimodal-interposition` (`HEAD = 54bd29613b5cbfb86967fc0d543f6063d33d1df96`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T18:18:30Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via **`hermes v0.23.4` (`-t file --max-turns 20`)** (`5,919 B`), independently verified and cross-checked via `3× -I` `--check-bundle` & `--selftest`, `tests/test_study_multimodal_historical_interposition.py`, `aletheia audit-check` (scoped to `studies/multimodal_historical_interposition`), and live AST/energy/symlink repro probes (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`6` Changed Files)

| File | SHA-256 |
|---|---|
| `studies/multimodal_historical_interposition/ANALYSIS_PLAN.md` | `b42768b8ddb0fdb3835e35c7eb739e2474a7e3b7d715fabda23b7140b8bd6f81` |
| `studies/multimodal_historical_interposition/README.md` | `17501aec0566114796c28e36f61269744e256d42008995c3cd6563f7ec60f5f1` |
| `studies/multimodal_historical_interposition/REPORT.md` | `1195762976660b74c6a0e8a559f90b9fe629185510968f1c2efd798db72265db` |
| `studies/multimodal_historical_interposition/open_room_interposition_results.json` | `d6da84ff911d063c4559b449dea31c58fd75a6c5cd30fd7032124de88de0b4f0` |
| `studies/multimodal_historical_interposition/verify_multimodal_interposition.py` | `0319a7b6520cb7b5d86696081ddf944f8b6e6080615b09d9ddf8ed9ba3bcc9c3` |
| `tests/test_study_multimodal_historical_interposition.py` | `2d95a8777dd7b24aa429870d43e6d4e1c1dd8b15d39497e502d2de00e74b9b7c` |

---

## 2. Deterministic Verification & External False-Positive Correction

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `--check-bundle` bit-identical (`SHA-256 = 302b6e16...`);
  - `--selftest` bit-identical (`SHA-256 = 5fd52b2f...`).
- **Tests & Scoped Audit-Check:** `tests/test_study_multimodal_historical_interposition.py` passed **`Ran 11 tests in 2.534s — OK`** (plus earlier `6/6` sub-run); scoped `aletheia audit-check` on `studies/multimodal_historical_interposition` returned **`PASS`**.
- **Correction of External Reviewer Claim:** The external review reported a `HIGH` bug claiming `"\uff11\uff12\uff37"` (`tests:181`) NFKC-folds to `"127"` and fails `test_02`. Direct execution refuted that claim: `U+FF37` is fullwidth `'W'`, so `normalize_text("\uff11\uff12\uff37") == '12w'`, which matches `ENERGY_VALUE_RE`, and `is_forbidden_energy_value("\uff11\uff12\uff37") == True` (all `11/11` tests pass).
- **Verified Sound Controls:** `_read_regular_file_bytes` (`:1126-1159`) enforces `O_NOFOLLOW | O_NONBLOCK`, `S_ISREG`, `st_size` + streaming byte cap, duplicate-key / `NaN` / `MAX_JSON_INT_DIGITS = 1024` / `MAX_JSON_DEPTH = 24`, linear-time ReDoS-safe energy matching, and exact Haynsworth / Hermitian PSD / Panini C1P / Holm / Cech $H^1$ parity.

---

## 3. Genuine Findings Requiring Follow-Up (`MED` / `LOW`)

### Finding 1 (MED): `audit_exact_operators_ast` Omits `type(...)`, `ast.Mod` (`%`-fmt), `.format`, & `divmod`
- **Locations:** `studies/multimodal_historical_interposition/verify_multimodal_interposition.py:105-134, :316-425, :696`
- **Live Reproduction:** While `audit_exact_operators_ast` catches `from _operator import`, `import struct`, `import _decimal`, and `.__class__`, evaluating `audit_exact_operators_ast(code, func_names=None)` accepted **`type(Fraction(1,1))('1.5')`**, **`'%.3f' % Fraction(1,2)`**, **`'{:.3f}'.format(Fraction(1,2))`**, and **`divmod(5, 2)`** without error (`:696` itself invokes `divmod` inside `verify_exact_operators`).

### Finding 2 (MED): Energy Free-Text Regex Bypasses & Post-NFKC Homoglyph Scan
- **Locations:** `studies/multimodal_historical_interposition/verify_multimodal_interposition.py:148-162, :287-291`
- **Live Reproduction:** `is_forbidden_energy_value` returned **`False`** on `'power 45'`, `'energy 12'`, `'wattage: 45'`, `'2.25 A at 20 V'`, and `'fortyfive watts'`. Additionally, `has_non_ascii_letter(n)` (`:291`) inspects normalized `n` rather than pre-NFKC text, so fullwidth/styled Unicode letters that NFKC-fold to benign ASCII slip past the homoglyph gate unless caught by `ENERGY_VALUE_RE`.

### Finding 3 (LOW/MED): Grandparent-or-Higher Symlink Traversal & Raw `os.read` `OSError` Exit
- **Locations:** `studies/multimodal_historical_interposition/verify_multimodal_interposition.py:1132-1136, :1150-1155, :1421`
- **Live Reproduction:** `_read_regular_file_bytes` checks only `path.is_symlink()` and `path.parent.is_symlink()` (`:1133`), so placing a symlink at a grandparent directory succeeded live (`AL124_GRANDPARENT_SYMLINK_FOLLOWED: b'{}'`). Also, an `OSError` from `os.read` (`:1151`) after `os.open` escapes `main()` uncaught.
