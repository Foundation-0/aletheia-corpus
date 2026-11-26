# External & Deterministic Verification Report — `AUDIT-BAYT-SOCRATIC-SEMINAR`

- **Audit ID / Queue Item:** `AUDIT-BAYT-SOCRATIC-SEMINAR` (`#4010`)
- **Repository / Branch / Commit:** `publish/bayt-al-hikma-socratic-seminar` (`feat/trans-historical-socratic-seminar-and-lean4`, `HEAD = bdf622d0286d95a7a94e245cb99b069f11c226f3`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T18:23:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via **`hermes v0.23.4` (`-t file --max-turns 20`)** (`10,279 B`), independently verified via `3× -I` `verify_all_seminar.py`, `verify_all_standalone.py`, all `4` seminar R5 suites + root `test_verify_all_standalone.py`, `verify_s150_lean_theorems.py --check`, `aletheia audit-check --allow-project-import S150Pilot1Theorems`, and live AST/parity/error-handling repro probes (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`9` Key CI / Root / Seminar Scripts Inspected)

| File | SHA-256 |
|---|---|
| `.github/workflows/verify.yml` | `865e936810c3f9d75aa257fa0ae07bcbb9b6b7d225899ec5d162185af8dac4fd` |
| `verify_all_standalone.py` | `3cca95519f4431963331d036e2c18d742412f759e93ab44e1422568eada8da1f` |
| `test_verify_all_standalone.py` | `f73dee57784f7ac2f0c56aeaa7e4ceab72ac9c4ed52bd543e847d02db2d38c85` |
| `socratic-operator-seminar/README.md` | `8112bbbc3b1534298c1b3051d7383a9bdfc70de31c93bacba9bd80115f7c1f57` |
| `socratic-operator-seminar/verify_all_seminar.py` | `3c73efbc98a4d4489e9001a432aa4c82172cd266e2bc0153b93babf4842a6a13` |
| `socratic-operator-seminar/socratic_operator_seminar.py` | `540a2c0918efc66f6c53cf22555d0e13d3f0142baad145b88139087439d18f1f` |
| `socratic-operator-seminar/verify_pilot1_theorems.py` | `a24a2eb6fe9322852519c87b5a6405cf9aacdac4052a7ef1c0e20a5f689fa229` |
| `socratic-operator-seminar/verify_ablation_scorecard.py` | `62452dc16ddd5f8bcb0e078de896fc1024c59520f11e1e9325c42ecd469d2645` |
| `socratic-operator-seminar/lean_pilot1_theorems/verify_s150_lean_theorems.py` | `c834add59957473bc97dfac7b3886ea89a1bb535e0df153a9a33dbc79102e3fc` |

---

## 2. Deterministic Verification

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **Standalone & Seminar Runners:**
  - `verify_all_standalone.py --json` (`SHA-256 = 72719ba8...`), `test_verify_all_standalone.py` (`RC=0`);
  - `socratic-operator-seminar/verify_all_seminar.py` (`3× -I` `4a6c9186...`; standalone run `summary_sha256 = 1cbacdcf6c641954d0ed714f6d42daf96594369d32dbe7c7f1a0c87e9777f52a`, `ALL_PASSED=True`);
  - All `4` seminar R5 suites passed: `tests/test_socratic_operator_seminar_r5.py` (`5/5 OK`, `0.918s`), `tests/test_pilot1_theorems_r5.py` (`RC=0`), `tests/test_ablation_scorecard_r5.py` (`RC=0`), and `lean_pilot1_theorems/test_verify_s150_lean_theorems_r5.py` (`5/5 OK`, `2.572s`);
  - `verify_s150_lean_theorems.py --check`: `"status": "PASS", "public_theorems_verified": 36, "verification_mode": "offline_static_and_pure_q"`;
  - `aletheia audit-check --allow-project-import S150Pilot1Theorems`: `PASS` (`0` Lean findings).

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (HIGH): Zero Root-Verifier / CI / Manifest Parity for `socratic-operator-seminar`
- **Locations:** `verify_all_standalone.py:48-314`; `.github/workflows/verify.yml`
- **Live Verification:** `verify_all_standalone.py` pins only `3` root files and `7` `heritage-*`/`arabic-*` studies (`VAS_MENTIONS_SEMINAR: False`), `.github/workflows/verify.yml` executes only `verify_all_standalone.py`, and no `MANIFEST.json` / `seminar_manifest.json` exists in the repository (only `socratic-operator-seminar/README.md` prose and `lake-manifest.json`). Replacing, breaking, or deleting `socratic-operator-seminar` leaves CI green.

### Finding 2 (HIGH): Zero External SHA-256 Pinning in `verify_all_seminar.py`
- **Location:** `socratic-operator-seminar/verify_all_seminar.py:17-68`
- **Details:** `verify_all_seminar.py` executes the `4` sub-verifiers by relative filename and accepts committed certificate JSON paths without checking any pinned SHA-256 digests against the scripts or certificates (`pure_q_ast_clean: true` is attested solely by each unpinned script itself).

### Finding 3 (HIGH): Pure-`Q` AST Self-Audit Bypassable Across Seminar & Lean Verifiers
- **Locations:** `socratic-operator-seminar/socratic_operator_seminar.py:285-360`; `socratic-operator-seminar/lean_pilot1_theorems/verify_s150_lean_theorems.py`
- **Live Reproduction (`verify_pure_q_ast(src)` & `vlean.verify_pure_q_ast(src)`):**
  1. `_is_safe_fraction_arg` (`:288-291`) unconditionally allows any `ast.Name` or `ast.Subscript`, so `s = "0.5"; Fraction(s)` passed `verify_pure_q_ast` live (`BAYT_AST_BYPASSED: fraction_name_str`);
  2. `fractions.__dict__["Fraction"]("0.5")`, `'%.2f' % Fraction(1, 3)` (`ast.Mod`), and `'{:.2f}'.format(Fraction(1, 3))` passed both `socratic_operator_seminar.verify_pure_q_ast` and `verify_s150_lean_theorems.verify_pure_q_ast` live (`BAYT_AST_BYPASSED` & `VLEAN_AST_BYPASSED`).

### Finding 4 (MED): Missing `O_NOFOLLOW | O_NONBLOCK` / Size Caps, Depth Limits, Isolated Flag Parity, & Live-Lean Parity
- **Locations:** `verify_all_standalone.py:334-363, :476-483, :727`; `socratic_operator_seminar.py:1550-1553`; `verify_all_seminar.py:19`; `verify_s150_lean_theorems.py:927-940`
- **Details & Nuance:**
  1. File readers use `is_file()` + `read_bytes()` instead of `O_RDONLY | O_NOFOLLOW | O_NONBLOCK` + `S_ISREG` + size cap; `verify_all_standalone.py:334-344` lacks a JSON depth counter and catches only `ValueError`; `:727` exits `0/1` while `verify_all_seminar.py:87` uses `0/2`.
  2. `socratic_operator_seminar.py:1553` calls `path.read_bytes()` outside `try` (missing cert exits cleanly `RC=2 [MISSING_CERT]`, leaving only unreadable/invalid-UTF-8 existing files unhandled at `:1553`).
  3. `verify_all_seminar.py:19` runs children with `-I -B` only (`-O` / `-W error` are never forwarded to sub-verifiers), and `verify_s150_lean_theorems.py:927-940` synthesizes `live_lean_verified: True` in default offline mode (`--live-lean` is opt-in).
