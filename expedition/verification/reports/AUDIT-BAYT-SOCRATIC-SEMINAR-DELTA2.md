# External & Deterministic Delta-2 Audit — `bayt-al-hikma` Socratic Seminar (`#4074` / `#4169`)

- **Audit ID / Queue Item:** `AUDIT-BAYT-SOCRATIC-SEMINAR-DELTA2` (`#4169`, re-auditing `#4074` / `#4010`)
- **Timestamp (UTC):** `2026-11-26T21:12:00Z`
- **Target Repo / Branch / Commit:** `publish/bayt-al-hikma-socratic-seminar` (`feat/trans-historical-socratic-seminar-and-lean4 @ a582a38ad7b695a353c24e55788548b1ca1aeaa1`, `+1` DCO commit over `origin/main @ 066228b65c20673b541ecc4defa334bc16b2ead0`, `49/49` snapshot SHAs verified)
- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` -> `RC=0` (`0` dirty, `0` `.pyc`)
- **External Auditor Provenance:** `claude 2.1.332` (disjoint from Delta-1 `hermes v0.23.4`; zero model/harness identity inside external prompts), paired with `3× -I` verification, cold `--live-lean`, `aletheia audit-check --lean-audit`, `gh api` Action SHA/tag verification, and live end-to-end AST/sandbox/traceback repros (`CUDA_VISIBLE_DEVICES=""` `PYTHONDONTWRITEBYTECODE=1`).
- **Verdict:** **`NEEDS-FIX`** (All `4` Delta-1 blockers [`3 HIGH`, `1 MED`] are closed, **1 new live-reproduced `MED` sandbox escape + 2 `LOW`/UX parity items** found outside the prior findings.)

---

## 1. Key Artifact Digests Verified at `a582a38ad7b695a353c24e55788548b1ca1aeaa1` (`49/49` Snapshot SHAs Matched)

| File | SHA-256 |
|---|---|
| `.github/workflows/verify-socratic-seminar.yml` | `c519a89a10e9aba516f571d1e399589ad2c4fb9aeaa1ce15ea076095dc52df75` |
| `verify_all_standalone.py` | `c40607635f169fc42d9122354db05d2a470950d10abe1d7fc3c824dfccf394f8` |
| `test_verify_all_standalone.py` | `bbcaa0846c41163684d90e3b7089d5d939b5807c7ebe76492a6aed2dd96f02c8` |
| `socratic-operator-seminar/README.md` | `0d82953c8012989a68e8329e7da74cbb8469a1b3f3477cc9697d2fa23c46ca06` |
| `socratic-operator-seminar/SEMINAR_MANIFEST.json` | `03fc75c409888d464801a15c4a3fcb8366c4df9822fec6059bf52f707524fa02` |
| `socratic-operator-seminar/certificates/seminar_unified_certificate.json` | `6ce766bd3b2a58de29c600c39ba8aa074241592d573cfc9ec2b04bd848371274` |
| `socratic-operator-seminar/verify_all_seminar.py` | `577d9700343cf57e21ed58021289f096d4011d7bb0f9d363a3bc44f0cbc6fbb9` |
| `socratic-operator-seminar/socratic_operator_seminar.py` | `e82621d385f29eda420fb2c1e21a77d08ea06eef9d0ec5b82efc117caaa3f6b7` |
| `socratic-operator-seminar/verify_pilot1_theorems.py` | `c28070dc43c721819ea15f42972364c251e1bda4f94bacf690b4b4e85521a7db` |
| `socratic-operator-seminar/verify_ablation_scorecard.py` | `94785146d288b2cec1d23b5b3215596e9e07502e7a6daf6c2d949ca865b67fdb` |
| `socratic-operator-seminar/lean_pilot1_theorems/verify_s150_lean_theorems.py` | `d3981b74cace96dd2845d2b33da3be4e01661a50667d1e5864176070b5c0e23f` |
| `socratic-operator-seminar/tests/test_verify_all_seminar_r5.py` | `13bf335f8932c08e9b82cc08832f5b62763da89629a8394c6ab6187847efae75` |

---

## 2. Deterministic & Upstream CI Gates Executed (`PASS`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| `audit-check` (Seminar) | `audit-check socratic-operator-seminar --lean-audit --allow-project-import S150Pilot1Theorems --strict-ancestors --safety-scan --strict-unseeded --scripts ...` | **`PASS`** (`46` files, `5/5` R4, `6` Lean files, `0` findings) |
| `audit-check` (Root) | `audit-check . --lean-audit --allow-project-import S150Pilot1Theorems --strict-ancestors --safety-scan --strict-unseeded --scripts verify_all_standalone.py test_verify_all_standalone.py` | **`PASS`** (`157` files, `2/2` R4, `9` Lean files, `0` findings) |
| `3× -I` Standalone Root | `-I -B`, `-I -O -B`, `-I -B -W error` `verify_all_standalone.py --json` | **Bit-identical** (`80e48f96370d9bb9f8796b28567627b452e16881a0a9038f3031826feac82936` ×3, `8` studies) |
| `3× -I` Seminar Runner | `-I -B`, `-I -O -B`, `-I -B -W error` `verify_all_seminar.py --json` | **Bit-identical** (`all_passed=True`, exact match `6ce766bd...` of committed `seminar_unified_certificate.json`) |
| Root + Seminar R5 Suites | `test_verify_all_standalone.py` + all `5` suites in `socratic-operator-seminar/` (`test_verify_all_seminar_r5.py` `4` tests `8.985s OK`, `seminar`, `pilot1`, `ablation`, `lean`) | **`6/6` R5 suites `OK`** |
| Cold Live Lean 4.36.0 | Clean `<TEMP_DIR>` copy: `verify_s150_lean_theorems.py --live-lean --json` | **`RC=0`** (`live_lean_verified=true`, `public_theorems_audited=36`, `1867` LoC, `4` zero-axiom / `11` propext / `21` propext+quot) |
| Upstream Action SHA Pins | `gh api` on `.github/workflows/verify-socratic-seminar.yml` | `actions/checkout@11d5960a326750d5838078e36cf38b85af677262` = **`v4.4.0`** (`backport fixes to releases-v4 (#2524)`); `actions/setup-python@a26af69be951a213d495a4c3e4e4022e16d87065` = **`v5.6.0`** |

---

## 3. Closure of Prior Delta-1 Findings (`4/4` Closed)

- **`HIGH-1` Root / CI / Manifest Parity:** `SOCRATIC-SEMINAR` wired as study `8/8` in `verify_all_standalone.py:321-375`; `SEMINAR_MANIFEST.json` pins `42` files + self-hash (`file_count=42`), non-circularly excluding the runner/unified certificate pinned in root; SHA-pinned `.github/workflows/verify-socratic-seminar.yml` (`contents: read`, `persist-credentials: false`) verified upstream (`v4.4.0` / `v5.6.0`).
- **`HIGH-2` External Pinning in `verify_all_seminar.py`:** `PINNED_MANIFEST_SHA256` + `PINNED_PILLAR_FILES` enforced before child invocation; `O_NOFOLLOW | O_NONBLOCK`, `S_ISREG`, `16 MiB` cap, flag forwarding (`-O`/`-OO`/`-W`), and `tests/test_verify_all_seminar_r5.py` (`4/4 OK`) verified; symlink `--seminar-dir` fails closed `RC=2`.
- **`HIGH-3` Pure-Q AST Closures:** Zero `ast.Mod` in verifiers, `AST_MOD_FORBIDDEN`, dunder blocking outside `__init__`/`__name__`, indirect calls, format specs, `Fraction` arity/integer enforcement closed.
- **`MED-4` Fail-Closed I/O, `live_lean_verified`, Lean Timeouts:** Hardened reads across all scripts, `MAX_JSON_INT_DIGITS=1024`, honest offline `"lean_live_replayed": false` vs live `live_lean_verified: true`, Lean timeouts -> `RC=2 LEAN_TIMEOUT`.

---

## 4. New Blocking & Non-Blocking Findings (Live-Reproduced)

### F1 (`MED`, Blocking) — Generator-Frame Introspection Escapes `_ISOLATED_RUNNER_SOURCE` Sandbox (`socratic_operator_seminar.py:618-629, 800-835`)
- **Mechanism:** `audit_conjecture_ast` (`:618-629`) blocks only attribute names starting with `"__"` (`node.attr.startswith("__")`), permitting frame-introspection attributes `gi_frame`, `f_back`, and `f_globals`. Inside `_ISOLATED_RUNNER_SOURCE` (`:835`), `list` (`SAFE_BUILTINS` `:813`) executes a generator expression whose active `gi_frame.f_back.f_back.f_globals` exposes module-level `sys` and `sys.modules["os"]`.
- **Live End-to-End Reproduction (`run_isolated_referee`):** Running:
  ```python
  def check_case(case):
      box = []
      gen = (box[0].gi_frame.f_back.f_back.f_globals for _ in [1])
      box.append(gen)
      globs = list(gen)[0]
      os_mod = globs["sys"].modules["os"]
      return case["x"] == len(os_mod.uname().sysname)
  ```
  through `sos.run_isolated_referee` succeeded cleanly against host `os.uname().sysname` (`"Linux"`, length `5`), returning `status='MINIMAL_COUNTEREXAMPLE', failure_reason='PREDICATE_RETURNED_FALSE'` for `{"x": 0}` and `status='PASS_WITNESS'` for `{"x": 5}`.
- **Spec Conflict:** `socratic-operator-seminar/README.md:13,:75` describes the referee as `"isolated"` and `"locked-down"` (note: committed transcripts are hash-pinned today, so current exploitability requires unreviewed model-generated conjecture input, or doc parity correction alongside frame/yield attribute closure).
- **Required Fix:** Reject `ast.Yield`/`ast.YieldFrom` and `gi_*`/`f_*`/`cr_*`/`ag_*`/`tb_*` attribute names (or use a strict safe-attribute allowlist + delete helper globals before `exec`) in `audit_conjecture_ast` + R5 negative regression test.

### F2 (`MED` / UX Fail-Closed Contract) — Uncaught `SeminarError` Tracebacks (`RC=1`) in `verify_pilot1_theorems.py:946` & `verify_ablation_scorecard.py:563`
- **Mechanism:** `Pilot1Error` (`verify_pilot1_theorems.py:113`) and `AblationScorecardError` inherit from `ValueError`, NOT `sos.SeminarError` (`issubclass == False` in both directions!). Both `build_certificate` (`verify_pilot1_theorems.py:946`) and `build_scorecard_certificate` (`verify_ablation_scorecard.py:563`) call `sos.read_regular_file_bytes(...)` / `sos.verify_pure_q_ast(...)`, whose `SeminarError` escapes `except Pilot1Error` (`:1013`) / `except AblationScorecardError` (`:670`).
- **Live Reproduction:** Running either verifier via a symlinked script path raised an unhandled `socratic_operator_seminar.SeminarError: [SYMLINK_FORBIDDEN]` Python traceback with **`RC=1`** (`BSEM_P1_SYMFILE_RC=1`, `BSEM_ABL_SYMFILE_RC=1`).
- **Required Fix:** Catch `(Pilot1Error, sos.SeminarError)` and `(AblationScorecardError, sos.SeminarError)` (plus `OSError`/`UnicodeDecodeError` in `verify_s150_lean_theorems.py` `--live-lean` when `lake` is absent or output is non-UTF8) -> structured JSON error & `RC=2` without tracebacks, plus R5 regression test.

### F3 (`LOW`, Doc/Manifest Parity) — Stale Root `README.md` & Inconsistent Depth-Cap Claims
- Root `README.md:7,:96,:103-104,:122-124` still claims `"7 ... packages"`, `"all 7 studies"`, `"five offline"`, `"7/7 ... 47/47 pinned files"`, and omits `socratic-operator-seminar/` from the tree at `:21-76` (actual is `8/8` studies, `60` pinned files).
- `socratic-operator-seminar/README.md:76` states every verifier rejects JSON depth `> 32` pre-parse, whereas `socratic_operator_seminar.py:181,:550` uses post-parse depth `14` and `verify_all_seminar.py`/`verify_s150_lean_theorems.py` rely on `RecursionError` catch without an explicit `32` limit.
- Older `.github/workflows/verify.yml:18,:20` still uses tag-pinned actions without `persist-credentials: false`; `test_verify_all_standalone.py:640` does not assert exact `len(STUDY_SPECS) == 8`; `import json; json.loads('0.5')` is permitted statically in `verify_pure_q_source_ast` (hash-pinned code only).

---

## 5. Final Verdict

**`NEEDS-FIX`** — Prior Delta-1 findings (`HIGH-1..3`, `MED-4`) are verified closed across CI, pinning, pure-$\mathbb{Q}$, and live Lean 4.36.0 (`36` theorems, `RC=0`), but **F1 (`MED` live-reproduced generator-frame referee sandbox escape)**, **F2 (live-reproduced `RC=1` unhandled `SeminarError` traceback on symlinked invocations of `verify_pilot1_theorems.py` / `verify_ablation_scorecard.py`)**, and **F3 (root `README.md` `7 -> 8` / `47 -> 60` + depth-cap doc parity)** require a focused Delta-3 patch before ship approval.
