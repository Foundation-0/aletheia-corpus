# External, Deterministic, & Live Probe Delta-4 Audit — `Foundation-0/bayt-al-hikma` Socratic Seminar

- **Target Repo:** `publish/bayt-al-hikma-socratic-seminar`
- **Branch / Commit:** `feat/trans-historical-socratic-seminar-and-lean4 @ 1d41c81ce757dc95746f80a11705302713b8af2e` (`+1` DCO ahead of `origin/main @ 066228b65c20673b541ecc4defa334bc16b2ead0`, `0` pushes, `DIRTY=0`, `PYC=0`)
- **Upstream Mergeability:** `git merge-tree --write-tree origin/main HEAD -> RC=0` (`3db7e918a0d93bcba36df57c1e42648b69900b46`)
- **Snapshot Integrity:** `50/50` clean archived files matched manifest SHA-256 digests (`scratch/bayt_socratic_seminar_delta4_manifest.txt`, `46,062` lines / `2,263,807 B`) in read-only `/dev/shm` staging prior to external dispatch (`9` files modified vs Delta-3; all `.lean`, dossiers, transcripts, and `.github/workflows/verify-socratic-seminar.yml` untouched).
- **Disjoint External Provenance:** `qwen` (`qwen4-max`, disjoint from Delta-1 Hermes, Delta-2 Claude, and Delta-3 Mistral Vibe; strict read-only `--approval-mode plan`, session-resumed `RC=0`).
- **Final Verdict:** **`NEEDS-FIX`** (`HIGH 0` · **`MED 1` live-confirmed** · `LOW 3`)

---

## 1. Status of Prior Delta-3 Findings (`M-1`..`M-3` — `3/3 CLOSED`)

1. **`M-1` (`socratic-operator-seminar/socratic_operator_seminar.py:1694-1701, 1814-1858`) — `CLOSED`:** `build_self_test_certificate()` wraps `.decode("utf-8")` in `SeminarError("BAD_UTF8", ...)` and `main()` catches `SeminarError` and `(OSError, UnicodeDecodeError) -> RC=2` JSON. Live repro mocking `read_regular_file_bytes -> b"\xff\xfe"` exited `RC=2` with single-line JSON `{"error_code": "BAD_UTF8", ..., "status": "FAIL"}` and zero tracebacks; R5 tests (`test_socratic_operator_seminar_r5.py:629,636-641`) pass.
2. **`M-2` (`socratic-operator-seminar/socratic_operator_seminar.py:745, 1127-1130`) — `CLOSED`:** `evaluate_seminar_session()` validates every turn via `validate_seminar_turn()` (requiring `type(round_num) is int`) BEFORE sorting. Live repros with `round_num="bad"` and `round_num=True` raised `SeminarError("THEATER_BAD_ROUND", ...)` cleanly; R5 tests (`:295-298, 437-438`) pass.
3. **`M-3` (`verify_all_standalone.py:50, 379-390, 774, 872-888`) — `CLOSED`:** Uses `REPO_ROOT = Path(os.path.abspath(__file__)).parent`, invokes `_check_no_symlink_ancestors(Path(__file__))` inside `main()`, and maps `(OSError, UnicodeDecodeError, RecursionError, ValueError) -> RC=2` JSON (`IO_ERROR` / `BAD_UTF8` / `JSON_DEPTH_EXCEEDED` / `SYMLINK_FORBIDDEN`). Live symlinked invocation exited `RC=2` (`SYMLINK_FORBIDDEN`), and live mocked `OSError`/`UnicodeDecodeError`/`RecursionError`/`ValueError` calls to `main(["--json"])` all exited `RC=2` with single-line JSON and zero tracebacks.

---

## 2. Remaining Blocking `MED` Finding (`1`) & Non-Blocking `LOW` Notes (`3`)

1. **`MED-1` (`README.md:185`, Doc-vs-Code Digest Parity):**
   - **Defect:** In root `README.md:185` (§3 table row for `socratic-operator-seminar/`), the `Committed Cert SHA-256 (File / Inner)` column still lists stale Delta-3 digests **`81278f4e... / d307c202...`**.
   - **Live Verified Actuals:** The committed `socratic-operator-seminar/certificates/seminar_unified_certificate.json` file SHA-256 is **`c7b1484b...`** (`c7b1484b500cb10d918593097ab7a034f65be892f359ee6c8ccfad0db4447efc`, pinned in `verify_all_standalone.py:331,351`) and its inner `summary_sha256` is **`9e7d08c5...`** (`9e7d08c5c66d18aa4bc62175861a08c7754e6fbf9c56ada61ca08b6e7a6b8a9d`, `seminar_unified_certificate.json:55`, correctly stated at `README.md:84`).
   - **Required Fix:** Update `README.md:185` from `81278f4e... / d307c202...` to `c7b1484b... / 9e7d08c5...` and cascade the updated `README.md` SHA-256 into `verify_all_standalone.py`.

### Non-Blocking Notes (`LOW 3`)
- **`LOW-1` (`socratic_operator_seminar.py:757,766`):** `mode in ALLOWED_MODES` / `conj.get("kind") in ALLOWED_CONJECTURE_KINDS` raises `TypeError` on unhashable dict/list inputs (library API only; CLI path hashes pinned files first).
- **`LOW-2` (`socratic_operator_seminar.py:629`):** `ast.parse` on conjecture code containing NUL (`"\u0000"`) raises `ValueError` outside `SyntaxError` catch (library API only on pinned transcripts).
- **`LOW-3` (`verify_all_standalone.py:533,567`):** `int(obj.get("count", 0))` raises `TypeError` (outside `ValueError` catch) only if `fetch_corpora.py` outputs non-numeric/null `count` (already SHA-pinned).

---

## 3. Deterministic, Lean 4.36.0, & Mutation Matrix (`6/6` Modules `100.0%`)

| Check | Result | Details |
|---|---|---|
| `aletheia audit-check` (root & seminar) | **`PASS` ×2** | Root: `157` files (`45` `.py`, `34` `.json`), `0` findings; Seminar (`--lean-audit --allow-project-import S150Pilot1Theorems --strict-ancestors --safety-scan --strict-unseeded`): `46` files (`10` `.py`, `26` `.json`, `6` `.lean`), `0` findings |
| `3× -I` CLI Replay Parity | **`PASS` ×3** | `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical: `verify_all_standalone.py --json` (`4847665b780a8016338cced4d64102a44423c48e1dbb87cf06f8c637550df894`), text (`1ec1de21b6bb13a71e349d583871083032b00ab14118f2e97cce0e264acba1b5`), `verify_all_seminar.py --json` (`c7b1484b500cb10d918593097ab7a034f65be892f359ee6c8ccfad0db4447efc`) |
| `3× -I` R5 & Standalone Suites | **`PASS` ×3** | `test_verify_all_standalone.py` (`OK`), `test_ablation_scorecard_r5.py` (`5/5 OK`), `test_pilot1_theorems_r5.py` (`5/5 OK`), `test_socratic_operator_seminar_r5.py` (`5/5 OK`), `test_verify_all_seminar_r5.py` (`4/4 OK`), `test_verify_s150_lean_theorems_r5.py` (`5/5 OK`); `0` skips |
| Cold `--live-lean` (`Lean 4.36.0` + `leanchecker`) | **`RC=0` ×2** | `verify_s150_lean_theorems.py --live-lean --check` & `--json` (`72f6d673...`, payload `2fc4a0de...`, `36` thms); `verify_all_seminar.py --live-lean --json` (`4/4` pillars, `42` files, `summary_sha256 = 437b473a...`, `0` `.lake` left) |
| Dual `aletheia mutate` (`default` & `--guards require_ok`) | **`519/519 (100.0%)`** | `verify_all_standalone.py`: `66/66 ×2`; `socratic_operator_seminar.py`: `127/127 ×2`; `verify_pilot1_theorems.py`: `55/55 ×2`; `verify_ablation_scorecard.py`: `83/83 ×2`; `verify_all_seminar.py`: `33/33 ×2`; `verify_s150_lean_theorems.py`: `155/155 ×2` (`0` survivors across all `6/6` modules) |
| Live `M-1`/`M-2`/`M-3` Repros | **`PASS`** | Mock `UnicodeDecodeError -> RC=2 BAD_UTF8`; `round_num="bad"` / `True -> THEATER_BAD_ROUND`; symlinked `verify_all_standalone.py -> RC=2 SYMLINK_FORBIDDEN`; mocked `OSError`/`UnicodeDecodeError`/`RecursionError`/`ValueError` in `main(["--json"]) -> RC=2` |
