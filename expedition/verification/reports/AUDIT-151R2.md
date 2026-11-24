# AUDIT-151R2: Clean-Room R2 Sign-Off on Track S51 (`S51-VER-01..03`) & Staged `aska-physical/optifab` Ready PR (`publish/optifab-s51-schur/ @ a42f5af4`)

- **Audit ID:** `AUDIT-151R2` (Independent Zero-Shared-Code Clean-Room R2 Sign-Off)
- **Targets:**
  - `publish/optifab-s51-schur/` (branch `studies/schur-metrology-closure`, **`HEAD = a42f5af47f3de4c1d2bf2f831078b1e4442735ca`**, `TREE = 059eaa221b5b11bebd6a5206bc61102158ea090b`)
  - `track-s51-optifab-schur-metrology-closure/` (`5/5 cmp -s` bit-identical to staged `studies/schur-metrology-closure/`)
- **Auditor:** `torus-telemetry` (executed strictly inside private `0o700` snapshot; both sources strictly read-only, zero GitHub writes)
- **Overall Verdict:** **`VERIFIED`** (`0` blocking defects; all `3/3` `AUDIT-151` findings `S51-VER-01..03` **CLOSED `100.0%`**, upstream `optifab` `verify.py` + `render_map.py` **`PASS`**, `0o600` certificate `412a6ff6...` bit-identical to R1 — **cleared for immediate `aska-physical/optifab` Ready PR push!**)

---

## 1. Git Provenance, `5/5 cmp -s` Bit-Identity & Scope Verification

- **Commit & Hygiene:** `HEAD = a42f5af47f3de4c1d2bf2f831078b1e4442735ca`, `PARENT = 4f8c8a44aa5975436167b6747251c7e261694654` (`origin/main`), `TREE = 059eaa221b5b11bebd6a5206bc61102158ea090b`, `DCO = 1/1`, `DIRTY = 0`, `PYC_REPO = 0`, `PYC_TRK = 0`.
- **Strict 6-File Diff (`+3,036 / -1`):**
  - `results/certificate.json`: strictly `1`-line diff (`"python_files_scanned": 7` -> `10`, `+1 / -1`, zero other edits).
  - `studies/schur-metrology-closure/`: `5` additive files, all **`5/5 cmp -s` BIT-IDENTICAL** to `track-s51-optifab-schur-metrology-closure/`:

| File | Mode | SHA-256 | `cmp -s` vs. Track Dir | Report Manifest |
| :--- | :---: | :--- | :---: | :---: |
| `optifab_schur_metrology_oracle.py` | `0o644` | `e73d061dd44331e165db7dfe0e59451fc724ecd922e9e56d9218056d52d70161` | BIT_IDENTICAL | EXACT |
| `optifab_schur_metrology_audit.py` | `0o644` | `1ac33d231f12e5fe55744f07b050752663ed41b75d5c09a1b7d1cfb93e277d5e` | BIT_IDENTICAL | EXACT |
| `test_optifab_schur_metrology_r5.py` | `0o644` | `ba9116adfebf0805719e5cc0312533c3d9fcd238f7aa74a93e45fe66cb9d44e6` | BIT_IDENTICAL | EXACT |
| `optifab_schur_metrology_certificate.json` | `0o600` | `412a6ff68d687536288718970e9cabbfc2defc4476a5c2faa4fed3623a3d033e` | BIT_IDENTICAL *(unchanged vs. R1)* | EXACT |
| `OPTIFAB_SCHUR_METROLOGY_REPORT.md` | `0o644` | `56f534b0bd72b188b61e2d422a80fc22a67d01953518c4c0ecf23fa3ae86cc59` | BIT_IDENTICAL | *(report)* |

- **Read-Only `git merge-tree --write-tree`:**
  - `origin/main` (`4f8c8a44`): **`RC=0`**
  - `origin/pr-15`: **`RC=0`**
  - `origin/pr-17`: **`RC=0`**
  - `origin/pr-16`: expected `1`-line overlap in `results/certificate.json` (`python_files_scanned` `7->9` vs. `7->10`; trivial `verify.py --write` refresh to `12` once `#16` merges).

---

## 2. Adversarial Verification of All `3/3` `S51-VER-01..03` Closures

| Finding | Severity | Independent Live Clean-Room Verification Result | Status |
| :--- | :---: | :--- | :---: |
| **`S51-VER-01`** | MED | Exhaustive **`5,098`-mutation adversarial tamper walk** across BOTH `verify_certificate_dict(..., full_replay=False)` AND direct `secondary_audit_payload(payload)` — injecting same-value runtime `float`s (`json.loads(f"{val}.0")`), `IntSub`/`StrSub`/`DictSub`/`ListSub` subclasses, `True`/`False` for `1`/`0`, flipped bools, `bool`-to-`int`, extra dict keys, container collapses, and non-canonical rationals (`1/0`, `1/-2`, `2/4`, `3/1`): **`5,098/5,098` cleanly rejected (`bypasses=0`, `raw_crashes=0`)**. | **CLOSED** |
| **`S51-VER-02`** | MED | `oracle.assemble_block_matrix_q(A, b_mat, C)` tested against all `8` adversarial inputs (`not_list`, `wrong_rows`, `ragged_short`, `ragged_long`, `row_not_list`, `int_entry`, `float_entry`, `bool_entry`): **`8/8` cleanly rejected** with typed `INVALID_BLOCK_B` / `INVALID_FRACTION_TYPE` (`0` `IndexError`, `0` `TypeError`, `0` silent column truncation). | **CLOSED** |
| **`S51-VER-03`** | LOW | Under **`umask 077`**: `test_optifab_schur_metrology_r5.py` **`8/8 OK`** AND `aletheia audit-check . --strict-ancestors --safety-scan --scripts optifab_schur_metrology_audit.py test_optifab_schur_metrology_r5.py` **`PASS`** (`5` files, `2/2` R4, `0` findings). Stale `PWD=/nonexistent_s51_stale_pwd` on relative `--check` exits **`rc=0`** (`(st_dev, st_ino)` parity confirmed); CLI `--write --json` rejected cleanly (`rc=2`, `INVALID_PATH_ARG`, `created_--json=False`). | **CLOSED** |

---

## 3. Upstream `optifab` CI Exact Parity, 5-Mode Parity, Fuzzing, `BoolOp` & Mutation Receipts

- **Upstream `optifab` CI (`verify.yml` exact commands):**
  - `uv run --with sympy==1.14.0 python3 -B verify.py`: **`[PASS] optifab v0.3.0: 29/29 controls, Weft vectors 15/15, plant radius 0.1989 (floor_punching_collar), differential test 100000 cases, ..., Lean replay 3071 decisions 0 mismatches`** (`python_files_scanned: 10`, `assert_statements: 0`).
  - `python3 -B tools/render_map.py && git diff --exit-code -- docs`: **`RC=0`** (`RENDER_MAP_DOCS_DIFF=0`).
- **5-Mode `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - `--standalone --json`: `412a6ff68d68...` ×5 (bit-identical to `0o600` disk certificate).
  - `--check --json`: `80d7997239d3...` ×5.
  - `test_optifab_schur_metrology_r5.py`: **`8/8 OK` ×5** (`2.39s–2.69s`) + **`umask 077` `8/8 OK`**.
- **4-Surface Zone-B Fuzzer (`zone_b_fuzzer.py`):** **`77/77 PASS`** (`CLI 23/23 + FR1 18/18 + FR0 18/18 + SEC 18/18`, `bypasses=0`, `crashes=0`).
- **Whole-File DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`):**
  - `optifab_schur_metrology_oracle.py`: **`37/37`** (`11` nodes, `survived=0`).
  - `optifab_schur_metrology_audit.py`: **`33/33`** (`11` nodes, `survived=0`).
  - **Combined:** **`70/70` (`100.0%`, `survived=0`)**.
- **Live Mutation Testing (`--guards require_ok --max-mutants 0 --work-root . --add-cwd --workers 4`):**
  - `optifab_schur_metrology_oracle.py`: **`36/36` (`100.0%`, `survived=0`, `null_mutant=passed`, `truncated=False`, `PASS`)**.
  - `optifab_schur_metrology_audit.py`: **`74/74` (`100.0%`, `survived=0`)** across all `aletheia v2.0.0` refusal & boundary sites (`87/96` under newly expanded `aletheia v2.1` `guard_except_reject`, where `13/22` new `except` handlers are already killed and the `9` remaining lines — `L336, L376, L390, L396, L446, L465, L491, L508, L519` — are exclusively defensive `except OSError:` handlers; `SHM_LEAKS=0`).
- **`aletheia audit-check . --strict-ancestors --safety-scan --scripts optifab_schur_metrology_audit.py test_optifab_schur_metrology_r5.py`:** **`PASS`** under both `umask 022` and `umask 077` (`5` files, `2/2` R4, `0` findings).
- **Static AST & Hygiene:** `0` bare `assert`s, `0` AST floats / `float()`, `0` `.isdigit()`, `0` `islink`/`is_symlink`, `0` `/dev/null`, `0` CRLF, `0` personal path leaks, `0` off-PR tags in `OPTIFAB_SCHUR_METROLOGY_REPORT.md` and `optifab_schur_metrology_audit.py` *(frozen schema metadata string `"Portal 56"` retained in `oracle.py`/`certificate.json` strictly to preserve `412a6ff6...` bit-identity)*.

---

## 4. Non-Blocking Observations (Zero Security or CI Blockers)
1. **Newly Added `aletheia v2.1` `guard_except_reject` Coverage (`audit.py` `L336, L376, L390, L396, L446, L465, L491, L508, L519`):** All `110/110` (`36+74`) `aletheia v2.0.0` refusal/boundary mutants are killed `100.0%`; optional future hardening can add `mock.patch` `OSError` fault-injection tests for those `9` `except OSError:` wrappers to reach `96/96` under `aletheia v2.1` as well.
