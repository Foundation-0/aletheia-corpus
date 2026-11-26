# External & Deterministic Delta-3 Audit Report — `AUDIT-ALETHEIA-S132-STUDY-DELTA3`

- **Audit ID / Queue Item:** `AUDIT-ALETHEIA-S132-STUDY-DELTA3` (Queue `#7`, `#3980`)
- **Repository / Branch / Commit:** `publish/aletheia-s132-geodesic-retraction` (`HEAD = e28b5196da3a08d04d321966d55e9d263f2ab0db`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T17:41:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via `claude 2.1.332` (`--strict-mcp-config --tools "" --permission-mode dontAsk --permission-prompts none --effort low --max-turns 1`, compact excerpt of `verify_so_d_geodesic_retraction.py` -> `NEEDS-FIX`: `3` HIGH, `3` MED, `3` LOW) paired with direct code inspection, `3× -I` isolated verifier parity, R5 unit suites, `aletheia audit-check`, `aletheia mutate`, symlink tamper, large-int JSON tamper, ReDoS timing, and AST escape probes in an isolated `--shared` `/dev/shm` clone (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`12` Study & Root Test Files)

| File | SHA-256 |
|---|---|
| `studies/so_d_geodesic_retraction/README.md` | `c7f8359132cec1e8feb73e0132548969bf1768c6d52f178f9cd378faa9dabb3b` |
| `studies/so_d_geodesic_retraction/REPORT.md` | `b8a52cd2780b742d3aa4ede0215980d61b04170f147698b161051ede84812e12` |
| `studies/so_d_geodesic_retraction/phase1_binary_gate_results.json` | `9b6ae98da15ee62324ac5b98a4b57cd5c6730b9ffd21e182473b8964e5465ec8` |
| `studies/so_d_geodesic_retraction/phase1_hardware_determinism.json` | `591abc9a8a5f38d1590f409fb33e767a47ed1074ccf696ee909b578a87a4b815` |
| `studies/so_d_geodesic_retraction/phase2_geodesic_retraction_results.json` | `278bbeb7959d1995b90aad65707893137a73b71d2f621c7c0cc03eb040e2e19d` |
| `studies/so_d_geodesic_retraction/phase2_hardware_determinism.json` | `e3e1cc0054e5a3284f43659ae3e3977dc1737e37bb78df99299b95c41afc83c7` |
| `studies/so_d_geodesic_retraction/preregistration_phase1_binary_gate.md` | `441867f0a81cf4323542ec1bf5a915140fedc3bc3e0e0aae72f2f677291c4d40` |
| `studies/so_d_geodesic_retraction/preregistration_phase2_geodesic_retraction.md` | `41df4e46669f17a42da33351ea3e6180d44499e99255955006d76e197091ced9` |
| `studies/so_d_geodesic_retraction/so_d_geodesic_retraction_certificate.json` | `92ca3e64f49d6bc852c6fe6a5057f3a3883ab3d7c47eb328a270fd3942e786d0` |
| `studies/so_d_geodesic_retraction/test_so_d_geodesic_retraction_r5.py` | `355c7c3a7fec00f20e071e2a2a276ace486c7d1cef7f82dbe229bc1d28377bb8` |
| `studies/so_d_geodesic_retraction/verify_so_d_geodesic_retraction.py` | `69a7aef371805ebc80286b6fe2aa0b08d466dd8b13f2398938601442d148bd22` |
| `tests/test_so_d_geodesic_retraction.py` | `f5721dc1ed89313bfc06668b0418d8ab9252edeccb573798f3ff8077fb9d0b5b` |

---

## 2. Deterministic & Mutation Gate Results

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `verify_so_d_geodesic_retraction.py --check studies/so_d_geodesic_retraction/so_d_geodesic_retraction_certificate.json --require-pinned` produced bit-identical stdout across all 3 runs (`SHA-256 = 312698acc51b3f749ee56172886ce216de0c95b19ad5f2d5421992aad085527a`).
- **Tests:**
  - `python3 -I -B studies/so_d_geodesic_retraction/test_so_d_geodesic_retraction_r5.py`: `Ran 6 tests in 7.206s — OK`.
  - `python3 -I -B tests/test_so_d_geodesic_retraction.py`: `Ran 2 tests in 18.070s — OK`.
- **Hygiene & Safety Scan (`aletheia audit-check`):** `PASS` (`leak_count = 0`, `safety_findings_count = 0`).
- **Mutation Testing (`aletheia mutate`):** `165 / 165` killed (`survived = 0`, `truncated = false`, `null_mutant = passed`).
- **Large-Int JSON Tamper (`4400`-digit integer):** `verify_so_d_geodesic_retraction.py --check ... --require-pinned` exited `RC=2` with structured JSON `{"code": "JSON_PARSE_FAIL", ...}`.

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (HIGH): `verify_oracle_ast_purity` Module-Scope, Decorator, Rebinding, & `Fraction`-Alias Escapes
- **Location:** `studies/so_d_geodesic_retraction/verify_so_d_geodesic_retraction.py:287-331`
- **Details:**
  1. Aside from the whole-file `ast.Assert` loop (`:293-294`), purity checks (`:296-322`) inspect ONLY top-level `ast.FunctionDef` bodies named in `ORACLE_FUNC_NAMES` (`:295-298`). Module-level globals (e.g., `_HALF = 0.5`), top-level `import operator` + `operator.truediv(1, 2)` inside an oracle, decorators rewriting an oracle function, post-`def` rebinding, and `MonkeyPatch`/`Fraction.__truediv__` mutations pass cleanly.
  2. Alias rejection (`:311-313`) checks only `isinstance(node, (ast.Assign, ast.AnnAssign))` with a bare `ast.Name` RHS `Fraction`, and `Fraction(...)` checks (`:316-322`) require `node.func.id == "Fraction"`.
- **Live Reproduction (`verify_oracle_ast_purity(src + "\n" + snippet)`):** All 5 probes passed with zero violations (`oracle_functions_checked: 7`):
  - `import operator\nx = operator.truediv(1, 2)` -> `ALLOWED`
  - `(f_,) = (Fraction,)\nx = f_('0.5')` -> `ALLOWED`
  - `def g():\n    return (f_ := Fraction)('0.5')` -> `ALLOWED`
  - `x = 1 // 2` (`ast.FloorDiv`) -> `ALLOWED`
  - `x = f'{1:.3f}'` (`format_spec`) -> `ALLOWED`

### Finding 2 (HIGH): Symlinked Certificate & Artifact Files Accepted (`RC=0`)
- **Location:** `studies/so_d_geodesic_retraction/verify_so_d_geodesic_retraction.py:153-155, :243-254`
- **Details:** Both `file_sha256` (`:153-155`) and `load_strict_json` (`:243-254`) check `path.is_file()` and call `path.read_bytes()` / `path.read_text()` with no `not path.is_symlink()`, `os.O_NOFOLLOW`, or `stat.S_ISREG` refusal.
- **Live Reproduction:** Replacing `so_d_geodesic_retraction_certificate.json` with a symlink to a regular file in an isolated clone and running `verify_so_d_geodesic_retraction.py --check <cert> --require-pinned` exited **`RC=0`** with `certificate_sha256 = ef1cda74445458021f148cafc1a9f618eac909122da876143d73a9316ed56146`.

### Finding 3 (HIGH): `_ENERGY_VALUE_RE` Bypasses on `energy: 12` / `power = 45`
- **Location:** `studies/so_d_geodesic_retraction/verify_so_d_geodesic_retraction.py:106-120`
- **Details:** Branch 2 (`:109`) checks `_UNIT (?:\s*[:=]\s*|\s+) _NUM`, where `_UNIT` (`:102`) excludes `energy` and `power`; branch 11 (`:118`) requires `energy`/`power` to be followed by a usage noun rather than a number.
- **Live Reproduction:** `is_forbidden_energy_value('energy: 12')` returned **`False`**.

### Finding 4 (MED): Quadratic Regex Backtracking (ReDoS) & False Positives (`3 w/o pinning`, `j = 3`)
- **Location:** `studies/so_d_geodesic_retraction/verify_so_d_geodesic_retraction.py:104-109, :172-233`
- **Details:**
  1. `_SEP = r"[^a-z0-9]*"` (`:104`) and `_NUM = r"\d[\d.,]*(?:e[+-]?\d+)?"` (`:105`) both consume `.` and `,` inside `_ENERGY_VALUE_RE` (`:108`), and `scan_json_tree_clean` (`:191-233`) imposes no maximum string length cap before calling `is_forbidden_energy_value` (`:204`).
  2. Lookahead `(?!/\s)` at `:108` rejects `3 w/o pinning`, while `:109` matches `j = 3`.
- **Live Reproduction:**
  - `is_forbidden_energy_key('1' + '.'*8000 + 'x')`: `False` in **`6.0015s`**
  - `is_forbidden_energy_value('1' + '.'*8000 + 'x')`: `False` in **`6.1372s`**
  - `is_forbidden_energy_value('3 w/o pinning')`: **`True`** (false positive)
  - `is_forbidden_energy_value('j = 3')`: **`True`** (false positive)

### Additional Non-Blocking Observations (`external audit`, `verify_oracle_ast_purity`)
- Returned diagnostic counts at `:324-331` are hardcoded `0` literals rather than measured AST counters, and `oracle_funcs` lookup at `:295` skips `AsyncFunctionDef` and class methods.
