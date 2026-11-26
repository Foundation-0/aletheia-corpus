# External & Deterministic Delta-5 Audit — `silikernels` `S156b` Monarch-2 + FWHT Head (`#4163`)

- **Timestamp (UTC):** `2026-11-26T20:51:30Z`
- **Target Repo & Branch / Commit:** `publish/silikernels-s156b-monarch2-fwht-head` (`feat/monarch2-fwht-head @ 95b7f4e66f8cd2768052a3f81a449001555c4ecc`, parent Delta-4 `7ee64c57062678d698a1307a39e05b4f65777e2e`, `git rev-list --left-right --count 7ee64c5...HEAD = 0 1`, `git merge-tree --write-tree origin/main HEAD -> RC=0`, `2` changed files `verify/verify_monarch2_fwht_head.py` & `verify/test_monarch2_fwht_head_r5.py`; all `8` CUDA/Makefile/study/workflow/receipt PR files unchanged from Delta-4)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator (from Delta-2 `grok 1.0.92`, Delta-3 `muse-wonder-full-1.0`, Delta-4 `claude 2.1.332`): **`hermes v0.23.4`** (`-t file --ignore-rules`, read-only archive snapshot `/dev/shm/cr_s156b_d5`, `5,439 B` / `25` lines, `RC=0`)
  - Independent Local Deterministic & Adversarial Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`): `10/10` repo-vs-archive SHA-256 match, `aletheia audit-check . --strict-ancestors --safety-scan --strict-unseeded --scripts verify/verify_monarch2_fwht_head.py verify/test_monarch2_fwht_head_r5.py`, `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `5/5` R5 suite ×3, `213/213` dual `aletheia mutate`, `86/86` whole-file AST `BoolOp` sweep, and direct `sys.setrecursionlimit(150)` depth-2000 + string-escaped-quote probes
- **Overall Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 1` non-blocking test-strength nuance)

---

## 1. Audited PR File SHA-256 Manifest (`10` Files, Repo == Archive)

| File | Delta-5 Status | SHA-256 |
|---|---|---|
| `.github/workflows/verify-monarch2-fwht-head.yml` | Unchanged from D4 | `20fb7e30cde6b964f5b343bef91c7d95f6368b636cc5f59dc5c0bba486933b32` |
| `cuda/sm86/README_MONARCH2_FWHT_HEAD.md` | Unchanged from D4 | `7b558f270badee9bfb33d12d783ae282f66b692a613e98b479a1c1f8706da710` |
| `cuda/sm86/holosphere_monarch2_fwht_head.mk` | Unchanged from D4 | `f256a3115478e94a21ce51a2b0ad24818d1ed36ddbc8b10ce682ce9b704c7861` |
| `cuda/sm86/holosphere_monarch2_fwht_head_bench.cu` | Unchanged from D4 | `80a0bcdc0f43106282cff33ce77af9feb84470d93805277100c40645ec0c8d8e` |
| `cuda/sm86/holosphere_monarch2_fwht_head_sm86.cu` | Unchanged from D4 | `eb8a6e5a7ca5f4e5974b27a094a296b894ffc4718084a1d62bb9766a0a10ebc6` |
| `cuda/sm86/monarch2_fwht_head_bpb_study.py` | Unchanged from D4 | `1d1d662099a0cc48229c21d6d532c7fbfe62a28b96ff1e508cda20cb3e921341` |
| `receipts/monarch2_fwht_head_ptxas_receipt.json` | Unchanged from D4 | `1311ffcfacd97ab6b0d06a0a8ff2691a8d099afff8bc1054f811177d3eaaa3e7` |
| `receipts/monarch2_fwht_head_results.json` | Unchanged from D4 | `20c77e8ef8502818e2eb0cab099890c887a9bc667ff1a9d64f019d08ad892fea` |
| `verify/verify_monarch2_fwht_head.py` | Updated (+30/-1 L) | `0428f852fbf4e04123a77ae82dede3c77233d8ce5a462cb9e9289bfaff480984` |
| `verify/test_monarch2_fwht_head_r5.py` | Updated (+72/-5 L) | `9f1cc459bdb6ea7f4c976757fee8fa08455a76b57f6feaaee28489e64bff0491` |

---

## 2. Deterministic, Mutation, & Live Python 3.11 Compat Matrix (`100% PASS`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| Git Topology & Mergeability | `0 1` ahead of pushed `7ee64c57`; `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** (clean) |
| `aletheia audit-check` | `--strict-ancestors --safety-scan --strict-unseeded --scripts verify/verify_monarch2_fwht_head.py verify/test_monarch2_fwht_head_r5.py` (`64` files, `7` py, `23` json, `2/2` R4) | **`PASS`** (`passed: True`, `0` leaks, `0` bare asserts, `0` safety/path findings) |
| `3× -I` CLI & R5 Parity | `python3 {-I -B, -I -O -B, -I -B -W error}` (`--check --require-verdict CONFIRMED --json`, `test_monarch2_fwht_head_r5.py`) | Bit-identical stdout SHA-256 `fa03c4be284d07ac3272ce97713f80c526a1450a441d7e2f89b5945b21f689f6` ×3; **`5/5 OK ×3`** (`10.284s`, `9.314s`, `8.523s`) |
| Dual `aletheia mutate` | `mutate verify/verify_monarch2_fwht_head.py --max-mutants 0 --timeout 30 --workers 2` (`default` & `--guards require_ok`) | **`213/213 = 100.0%` KILLED** (`default`) & **`213/213 = 100.0%` KILLED** (`require_ok`), `0` survived |
| Whole-File AST `BoolOp` | Direct `and <-> or` sweep across `verify/verify_monarch2_fwht_head.py` | **`86/86 = 100.0%` KILLED** (`0` survived) |
| Live Depth-2000 + String Probe | `parse_strict_canonical_json_bytes` under `sys.setrecursionlimit(150)` (`"["*2000` & `200`-bracket string literal) | Raises **`Monarch2HeadVerifyError: [JSON_DEPTH_LIMIT] depth=33`** prior to `json.loads`; `200`-bracket string literal accepted |

---

## 3. Verification of Python 3.11 Depth Fix & Zero-Regression Check (`hermes v0.23.4`, `PASS`)

1. **Pre-Parse Raw JSON Nesting Depth Guard & `RecursionError` Mapping (`NONE`):**
   - `verify/verify_monarch2_fwht_head.py:445-465` (`_check_raw_json_nesting_depth`) runs an iterative, string- and backslash-escape-aware bracket/brace scanner called at `:484` strictly before `json.loads(...)` (`:485`), rejecting `depth > MAX_JSON_DEPTH` (`32`, `:75`) at `:462` with `JSON_DEPTH_LIMIT` (`depth=33`, mapped to `RC=2` JSON at `:1492-1498`, zero tracebacks).
   - Valid JSON forms a balanced Dyck bracket stream so `if depth > 0: depth -= 1` (`:464-465`) never undercounts true depth, while unbalanced/mismatched shallow payloads fail `json.loads` (`ValueError -> READ_OR_PARSE_ERROR`, `:500-501`). `except RecursionError` (`:498-499`) precedes `ValueError` so Python 3.11 C stack limits (`sys.getrecursionlimit() == 1000`) map deterministically to `JSON_DEPTH_LIMIT`.
2. **Non-Vacuous R5 Coverage (`1 LOW` Non-Blocking Test Nuance):**
   - `verify/test_monarch2_fwht_head_r5.py:991-1063` verifies depth `32` vs `33` (`[]`/`{}`), sibling containers, `]`*40 prefix poisoning, embedded quotes & escaped backslashes (`"x\\"` + `33` brackets), `mock.patch.object(vm.json, "loads", side_effect=RuntimeError(...))` proving `json.loads` never runs on depth `2000` or `33`, `sys.setrecursionlimit(150)` boundary (`:1049-1060`), and `side_effect=RecursionError` (`:1062-1063`).
   - **LOW-1 (non-blocking nuance):** Under `sys.setrecursionlimit(150)` alone (`:1053-1058`), omitting the pre-parse check would still hit `RecursionError -> JSON_DEPTH_LIMIT`; non-vacuity of pre-parse ordering is independently proven by the adjacent `side_effect=RuntimeError` mocks (`:1031-1047`).
3. **Zero Regressions Across Zone-B & Pure-Q/Z Guards (`NONE`):**
   - Closed-allowlist `verify_pure_q_ast` (`:527-690`, self-audited at `:1404`), `O_NOFOLLOW | O_NONBLOCK` + `S_ISREG` (`:388-400`), `1024`-digit integer cap (`:74,:380-383`), `_write_stream_or_epipe` (`:1458-1472`), and receipt/corpus SHA pinning (`:1111-1237,:1413-1434`) remain completely intact.

---

## 4. Verdict

**`PASS`** — Python 3.11 pre-parse JSON depth & `RecursionError` compatibility fix on `95b7f4e6` is cleanly verified (`hermes v0.23.4 PASS`, `HIGH 0 · MED 0 · LOW 1`), with `0` regressions, `213/213` dual `mutate`, `86/86 BoolOp`, `audit-check PASS`, and `3× -I` parity (`5/5 OK ×3`) — cleared for live `Moissanite-Labs/silikernels#15` force-with-lease push by `@sk15-py311-fix`.
