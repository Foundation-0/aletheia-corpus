# External & Deterministic Delta2 Audit — `Foundation-0/aletheia` `S132` (`5e4f03ed`)

- **Target Repository:** `Foundation-0/aletheia` (`isPrivate == false`, `studies/so_d_geodesic_retraction/` & `tests/test_so_d_geodesic_retraction.py`)
- **Commit Audited:** `5e4f03edd46ec0ee981336574b65f25293052e82`
- **External Provenance:** Read-only external review (`grok 1.0.92` `grok-4.7-build-fast`) + isolated `/dev/shm` `3× -I` `--check` & R5 test parity, `aletheia mutate`, whole-file `ast.BoolOp` inversion, `aletheia audit-check`, and live Python reproducers
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Study File Manifest (`5e4f03edd46e`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `studies/so_d_geodesic_retraction/README.md` | 35 | 6705 | `c7f8359132cec1e8feb73e0132548969bf1768c6d52f178f9cd378faa9dabb3b` |
| `studies/so_d_geodesic_retraction/REPORT.md` | 97 | 12294 | `b8a52cd2780b742d3aa4ede0215980d61b04170f147698b161051ede84812e12` |
| `studies/so_d_geodesic_retraction/phase1_binary_gate_results.json` | 1548 | 54003 | `9b6ae98da15ee62324ac5b98a4b57cd5c6730b9ffd21e182473b8964e5465ec8` |
| `studies/so_d_geodesic_retraction/phase1_hardware_determinism.json` | 86 | 2480 | `591abc9a8a5f38d1590f409fb33e767a47ed1074ccf696ee909b578a87a4b815` |
| `studies/so_d_geodesic_retraction/phase2_geodesic_retraction_results.json` | 2652 | 92161 | `278bbeb7959d1995b90aad65707893137a73b71d2f621c7c0cc03eb040e2e19d` |
| `studies/so_d_geodesic_retraction/phase2_hardware_determinism.json` | 86 | 2478 | `e3e1cc0054e5a3284f43659ae3e3977dc1737e37bb78df99299b95c41afc83c7` |
| `studies/so_d_geodesic_retraction/preregistration_phase1_binary_gate.md` | 36 | 5266 | `441867f0a81cf4323542ec1bf5a915140fedc3bc3e0e0aae72f2f677291c4d40` |
| `studies/so_d_geodesic_retraction/preregistration_phase2_geodesic_retraction.md` | 20 | 4204 | `41df4e46669f17a42da33351ea3e6180d44499e99255955006d76e197091ced9` |
| `studies/so_d_geodesic_retraction/so_d_geodesic_retraction_certificate.json` | 157 | 5589 | `92ca3e64f49d6bc852c6fe6a5057f3a3883ab3d7c47eb328a270fd3942e786d0` |
| `studies/so_d_geodesic_retraction/test_so_d_geodesic_retraction_r5.py` | 566 | 36424 | `c5968a3673c025ac039513aed99197daa46432bc6095472379e14bbc3d4b8f0a` |
| `studies/so_d_geodesic_retraction/verify_so_d_geodesic_retraction.py` | 965 | 44858 | `11bd2e50a08d375e600f687e7f7cc20ba9dc0e739e4e88a6222b572eee85eafa` |
| `tests/test_so_d_geodesic_retraction.py` | 96 | 3037 | `f5721dc1ed89313bfc06668b0418d8ab9252edeccb573798f3ff8077fb9d0b5b` |

- **Total Bundle:** `6,344` lines / `269,499` bytes (`12` files).

---

## 2. Deterministic Verification & Disproved External Claims

- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `--check` (`312698acc51b...` `ef1cda74...`, `CONFIRMED`, `PASS`) and R5 tests passed **×3**.
- **Exhaustive Mutation & `BoolOp` Coverage:**
  - `aletheia mutate` on `verify_so_d_geodesic_retraction.py`: **`139 / 139 = 100.0%` KILLED** (`0` survivors, `null_mutant: "passed"`, `truncated: false`).
  - Whole-file `ast.BoolOp` inversion on `verify_so_d_geodesic_retraction.py`: **`38 / 38 = 100.0%` KILLED** (`0` survivors).
- **External Claims Disproved Live:** `_mat_det_q` (`verify_so_d_geodesic_retraction.py:331-353`) deep-copies `mat` before Gaussian elimination (so downstream Cayley checks are not reading a mutated matrix), and `verify_oracle_ast_purity` (`:255`) explicitly forbids `ast.Div`.

---

## 3. Blocking Findings (Live-Reproduced)

### Finding 1 (MED): `parse_prereg_thresholds` Lacks Finite Range Bounds & `--require-pinned` Is Ignored Outside `--check`
- **Locations:** `studies/so_d_geodesic_retraction/verify_so_d_geodesic_retraction.py:566-590`, CLI entrypoint
- **Live Reproduction:**
  - Substituting `1e309` -> `'shell_err_max': inf` (vacuous `err < inf` bound).
  - Substituting `1.5` -> `'p_holm_alpha': 1.5` (no `(0, 1]` check; makes every p-value pass).
  - Substituting `99/6` -> `'min_commits': 99` (no `0 <= min_commits <= 6` upper check against `/6`).
  - Running `verify_so_d_geodesic_retraction.py --json --require-pinned` exits **`RC=0`** while silently ignoring `--require-pinned` outside `--check`.

### Finding 2 (MED): `verify_oracle_ast_purity` Bypassable via `(2).__pow__(-1)` and Leaks Raw `SyntaxError`
- **Location:** `studies/so_d_geodesic_retraction/verify_so_d_geodesic_retraction.py:246-283`
- **Live Reproduction:**
  - Injecting `_x = (2).__pow__(-1)` inside `_mat_det_q` returned `oracle_functions_checked: 7` with zero errors (`__pow__`, `__rpow__`, `__ipow__`, `__getattribute__` absent from `_ORACLE_FORBIDDEN_ATTRS`; runtime call evaluates to float `0.5`).
  - Calling `verify_oracle_ast_purity("def (\n")` raised an unwrapped `SyntaxError` rather than `StudyVerifyError`.
  - Also `verify_oracle_ast_purity` scans only `ORACLE_FUNC_NAMES` rather than non-oracle helpers or whole module pure-Q scope.

### Finding 3 (MED): `is_forbidden_energy_value` Misses Per-Token Shorthand & Hardware Telemetry Field Names
- **Location:** `studies/so_d_geodesic_retraction/verify_so_d_geodesic_retraction.py` (`is_forbidden_energy_value`)
- **Live Reproduction (`blocked=False` — Allowed Through Policy Gate):**
  - `"J/token"`, `"W/tok"`, `"nvml_power"`, `"mah_consumed"`, `"energy_per_token"`.
  - Also add regression tests for rejected finite bounds / `--require-pinned` / `__pow__` / `SyntaxError` and these energy-claim strings so `139/139` mutate & `100%` `BoolOp` hold after fixes.
