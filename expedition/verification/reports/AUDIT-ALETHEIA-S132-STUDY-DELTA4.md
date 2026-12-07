# External & Deterministic Delta-4 Audit — `aletheia` S132 `SO(d)` Geodesic Retraction (`#4138`)

- **Timestamp (UTC):** `2026-11-26T20:38:30Z`
- **Target Repo & Commit:** `publish/aletheia-s132-geodesic-retraction` (`4d02449c78fedf59ca3d52373e9f5f536f2b1e5c`, `parent = origin/main @ 49abcbac6641328f8a980690ee4dbbe05008a779`, `git merge-tree --write-tree origin/main HEAD` -> `RC=0`, `12` changed files)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator: `hermes v0.23.4` (read-only archive snapshot, `39` lines — disjoint from Delta-3 `claude 2.1.332`): **`PASS`** (`HIGH 0 · MED 0 · LOW 2` non-blocking notes)
  - Independent Local Deterministic & Adversarial Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`): `aletheia audit-check`, `3× -I` CLI & R5 parity, live ReDoS timing, live energy-policy & fail-closed I/O/JSON probes, dual `aletheia mutate`, and whole-file AST `BoolOp` sweep
- **Overall Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 2` non-blocking notes)

---

## 1. Audited Artifact SHA-256 Manifest (`12` Changed Files)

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
| `studies/so_d_geodesic_retraction/test_so_d_geodesic_retraction_r5.py` | `0c94b95e88ec0e7e0bfb143bc71355198e6483417438778b7df8a199724da85a` |
| `studies/so_d_geodesic_retraction/verify_so_d_geodesic_retraction.py` | `b6cf2ded06c941d734f8d6e72e2a133ec717bb011c998f8ffc119005bb6ca203` |
| `tests/test_so_d_geodesic_retraction.py` | `f5721dc1ed89313bfc06668b0418d8ab9252edeccb573798f3ff8077fb9d0b5b` |

*(All `12/12` changed files verified bit-identical between repo working tree and frozen read-only archive snapshot.)*

---

## 2. Deterministic, Mutation, & Live Probe Matrix (`100% PASS`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| Mergeability & Snapshot Parity | `git merge-tree --write-tree origin/main HEAD` + SHA-256 check | **`RC=0`**, `12/12` files match read-only archive |
| Hygiene & Safety Scan | `aletheia audit-check studies/so_d_geodesic_retraction --strict-ancestors --safety-scan --strict-unseeded` | **`PASS`** (`0` leaks, `0` bare asserts, `0` safety findings) |
| `3× -I` CLI Parity (`--json` & `--check --require-pinned`) | `verify_so_d_geodesic_retraction.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | Bit-identical stdout SHA-256 `92ca3e64f49d6bc852c6fe6a5057f3a3883ab3d7c47eb328a270fd3942e786d0` (`--json` ×3) & `312698acc51b...` (`--check --require-pinned` ×3) |
| `3× -I` Unit & R5 Test Suites | `test_so_d_geodesic_retraction_r5.py` (`6/6`) & `tests/test_so_d_geodesic_retraction.py` (`2/2`) | **`6/6 OK` ×3** & **`2/2 OK` ×3** (`0` skipped) |
| Dual Mutation (`default`) | `aletheia mutate studies/so_d_geodesic_retraction/verify_so_d_geodesic_retraction.py --max-mutants 0` | **`211 / 211 KILLED` (`100.0%`)**, `0` survived, `null_mutant=passed`, `truncated=False` |
| Dual Mutation (`--guards require_ok`) | `aletheia mutate ... --guards require_ok --max-mutants 0` | **`211 / 211 KILLED` (`100.0%`)**, `0` survived, `null_mutant=passed`, `truncated=False` |
| Whole-File AST `BoolOp` Sweep | `ast.And` <-> `ast.Or` across `verify_so_d_geodesic_retraction.py` (`57` sites) | **`57 / 57 KILLED` (`100.0%`)** (`survived=[]`) |
| Live Energy / ReDoS & I/O Probes | Isolated probes against read-only snapshot | ReDoS `dot8000` `33.23 ms`; `5/5` energy leaks caught (`<= 0.04ms`); `4/4` clean phrases allowed (`<= 0.05ms`); `SYM` / `FIFO` / `4400D` / `1E200` / non-isolated `4400D` -> **`RC=2`** (`0` tracebacks) |

---

## 3. Disjoint External Collaborator Review (`hermes v0.23.4`, `PASS`)

1. **Pure-Q Geodesic / Holonomy / Student-t Math (`NONE`):** Cayley transform `Q = (I - \gamma S)(I + \gamma S)^{-1}` computed entirely in `Fraction` (`:681-694`) via `q_div` integer cross-multiplication (`:611-615`); projector `P_\perp` (`u_1 \cdot u_2 = 0`, `\|u\|^2 = 4`, `:723-725,:734,:761-790`), contraction bound (`:730,:735,:749-750`), exact closed-form `df=2` (`:823`) / `df=4` (`:835-836`) p-values, and Holm step-down (`:845-853`) analytically verified with zero floats on the oracle path.
2. **F1 — Closed-Allowlist `verify_oracle_ast_purity` (`NONE`):** Top-level import allowlist (`:63-80,:441-457`), `FloorDiv|MatMult|Mod` & `format_spec` bans (`:435-439`), computed-callable & dunder/float/truediv attribute bans (`:460-472,:534-537,:578-583`), strict `Fraction` whitelist/shadow bans (`:474-526`), closed-world free-var allowlist covering `require_ok` (`:53-62,:81-95,:556-598`), and `132+1` negative controls (`R5:85-185`).
3. **F2 — Fail-Closed I/O, JSON & Structured `RC=2` (`NONE`):** Ancestor symlink checks (`:205-209,:242-246`), `O_NOFOLLOW|O_NONBLOCK` (`:211-215,:249-253`), `fstat`/`S_ISREG` (`:217-221`), streaming `1 MiB` cap (`:49,:224,:227`), BOM + strict UTF-8 (`:231-237`), `1024`-digit `parse_int`, `parse_constant`, dup-key/depth bounds (`:298-304,:342-367`), `OverflowError` handling (`:383-390`), and structured `RC=2` error mapping across `StudyVerifyError`/`OSError`/`RecursionError`/`UnicodeDecodeError` (`:1313-1318`).
4. **F3 & F4 — Energy Guard & Linear Runtime (`NONE`):** `NFKC->NFKD` normalization + homoglyph refusal (`:265-295`), allowlisted `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`, bounded regex quantifiers (`:137-175`) preventing quadratic backtracking (`33.23 ms` verified live), catching all tested leaks while permitting clean comparators.
5. **R5 Non-Vacuity & Doc/Cert Parity (`NONE`):** `805`-line `R5` suite (`6` tests, `0` `@skip`), SHA pins matching across certificate, verifier, integration test, `README.md`, and `REPORT.md`.

**Non-Blocking Residual Notes (`2 LOW`):**
- `test_so_d_geodesic_retraction_r5.py:792-794` passes `PYTHONINTMAXSTRDIGITS=0` to a `python3 -I` child (where `-I` implies `-E`, so `4400`-digit rejection triggers via the internal `1024`-digit `parse_int` cap `:350-353` rather than CPython's env knob).
- `main()` (`:1313-1318`) catches `StudyVerifyError/OSError/RecursionError/UnicodeDecodeError`; a re-signed tampered bundle yielding `inf` float conversion during `json.dumps(..., allow_nan=False)` (`:1304`) raises `ValueError` rather than structured `RC=2` (`10**400` and `1e200` probes both handled cleanly).
