# AUDIT-HOLOSPHERE-QWEN4MAX: Live `nvcc 13.4` 27/27, `Lean 4.36.0` 36/36, `tests/run_all.py x3 -I` & `audit-check` Verification (Verifier 1)

- **Audit ID:** `AUDIT-HOLOSPHERE-REPO-EXT` (`#3155` — Verifier 1)
- **Date (UTC):** `2026-11-25`
- **Target:** `Projects/holosphere/` -> `Moissanite-Labs/holosphere` (`HEAD == 0dd34190eb89f6626d28087fb1b1a349661e4117`, `56` tracked files)
- **Provenance:** `qwen 0.28.4 -m qwen4-max --advisor off --approval-mode yolo --exclude-tools edit write_file ...` (`sessionId: 3f323e1b-fd37-4855-84bc-8986728a65aa`), strictly read-only (`56/56` pre/post SHA-256 `OK` verified, `0` repo/tmp/`.so`/`.pyc`/`.olean` residuals), CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, `nvcc` compilation to auto-cleaned `TemporaryDirectory()` only — `0` GPU runtime), `SOP-11` zero-model-pollution prompt.
- **Final Verdict:** **`VERIFIED_WITH_NITS`** (`0` defects in build/tests/Lean/gates; `7` nits `N1-N7` including `cuda_bridge.py` BHTD `omega.shape` guard, CI Lean coverage, `pyproject.toml` PEP 639/`package-data`, and `README.md:67` `lean/HoloSphereInvariants.lean` path typo).

---

## Verdict

**VERIFIED_WITH_NITS** — every mandatory gate passed live at `HEAD == 0dd34190eb89f6626d28087fb1b1a349661e4117` with zero writes, zero GPU runtime, and full pre/post parity. No defects (`D#`) demonstrated in build/gates; 7 nits (`N1`-`N7`) recorded below, all cosmetic, documentation, CI-coverage, or GPU-path hardening items.

---

## Repository Gates, 27-Kernel PTX & Lean 4.36.0 Verification

### 1. Git, DCO, Hygiene, Pre/Post Parity

| Check | Result |
|---|---|
| `HEAD` pre & post | `0dd34190eb89f6626d28087fb1b1a349661e4117` (exact match) |
| `git status --short` pre & post | empty / empty |
| Tracked files | **56 / 56** pre & post |
| DCO `Signed-off-by:` | **8 / 8** commits (full history) |
| ELF binaries / weight files / `.pyc` / `__pycache__` / CRLF | **0 / 0 / 0 / 0 / 0** across all 56 files |
| Bare `assert` (`ast.Assert`, all 39 `.py` files) | **0** |
| SHA-256 parity | **56/56** — aggregate `ae41d8300e7d88edeecefdea6d31e9f9f0f8cfd9b596aba3cb5b58113ced1d42` identical pre & post |
| Post residue sweep (repo walk + temp root) | **0** `__pycache__`/`.pyc`/`.olean`/`.so`/tmp files; **ELF=0**; temp leftovers `[]` |

Raw byte-scan hits (classified, not leaks): `Makefile:15` (help text `"0 <unix-home> leaks"` — pattern mention, no username), `tests/test_repo_hygiene.py:24-25` (scanner regex literals, self-exempted at line 37). Aletheia's independent `leak_count=0` corroborates.

### 2. Live nvcc 13.4 — 27/27 Zero-Spill (compile-only, auto-cleaned tempdir)

`nvcc release 13.4, V13.4.92`; `rc=0`; **27 entry functions / 27 property blocks / 27 register reports; 27/27 with `0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads`; 0 warnings**. Shared object (`1,549,896 B`) built inside `tempfile.TemporaryDirectory()` (`TMPDIR` pinned there), never executed, directory confirmed removed. `17` `__global__` templates instantiate to `27` kernels; `extern "C"` block (`holosphere/kernels/csrc/su2_holonomy_scan_sm86.cu:1588-2073`) exposes `27` matching host entrypoints (`19` explicit + `8` macro-generated).

| # | Kernel (sm_86) | Regs | Smem (B) |
|---|---|---|---|
| 1-2 | `hopf_s3_cayley2x2_{bwd,fwd}` bf16 | 45 / 23 | 0 / 0 |
| 3-4 | `hopf_s3_cayley2x2_{bwd,fwd}` f32 | 46 / 25 | 0 / 0 |
| 5-6 | `cayley2x2_{bwd,fwd}` bf16 | 30 / 22 | 0 / 0 |
| 7-8 | `cayley2x2_{bwd,fwd}` f32 | 31 / 22 | 0 / 0 |
| 9-10 | `bhtd_{bwd,fwd}` bf16, tanh | 56 / 40 | 1920 / 2176 |
| 11-12 | `bhtd_{bwd,fwd}` f32, tanh | 61 / 38 | 1920 / 2176 |
| 13-14 | `bhtd_{bwd,fwd}` bf16, no-tanh | 48 / 40 | 1920 / 2176 |
| 15-16 | `bhtd_{bwd,fwd}` f32, no-tanh | 53 / 38 | 1920 / 2176 |
| 17-18 | `fused_spherical_slerp_hopf_{bwd,fwd}` bf16 | 55 / 40 | 0 / 0 |
| 19 | `siliquant_a16_dequant_hopf` | 26 | 0 |
| 20-21 | `hopf_s3_residual_{bwd,fwd}` | 28 / 21 | 0 / 0 |
| 22-23 | `fused_spherical_slerp_hopf_{bwd,fwd}` f32 | 56 / 48 | 0 / 0 |
| 24-25 | `su2_untransport_{bwd,fwd}` | 23 / 20 | 0 / 0 |
| 26-27 | V1 `su2_holonomy_scan_qkv_{bwd,fwd}` | 39 / 34 | 108 / 144 |

Max 61 regs, max 2176 B smem — all within `sm_86` budgets, zero spill everywhere. *(Note BF16 SLERP backward uses 55 regs vs 56 pre-fix, reflecting the `m2 < 1e-3f` guard.)*

### 3. Live Lean 4.36.0 & R5

- `lean --version`: **4.36.0** (commit `611c117b`, Release); `lean/lean-toolchain` = `leanprover/lean4:v4.36.0`.
- Direct `lean --stdin` census of `lean/HoloSphereInvariants.lean`: `rc=0`, **stderr empty, 0 warnings**; **36 theorem lines** = 2 axiom-free + 34 depending only on `{propext, Quot.sound}`; **`Classical.choice`=0, `sorryAx`=0**, forbidden axioms `[]`. Source SHA `0ce44d8063ba721cd73edabea7a0b17a4ee6b505ca05297f290dc012dd15d5fb` matches tracked-file hash and verifier output.
- `lean/verify_holosphere_lean.py --verify-lean --json`: `rc=0`, `theorems_verified=36`.
- `--check --json`: `rc=0`, `status=OK`, `full_replay=true`, `track_id=holosphere-lean-invariants`, `payload_sha256=7184a42d...ca7bee4`, `certificate_sha256=94c60c74...907d819`.
- **R5 suite, stock Python 3.14.8** (`torch=None, numpy=None` confirmed via `find_spec`): `-I -B` -> **Ran 14 tests, OK** (10.751 s); `-I -O -B` -> **14 OK** (11.057 s); `-I -B -W error` -> **14 OK** (10.230 s). **14/14 x3.**
- Telemetry purity: `holosphere/telemetry.py:13-21` imports only stdlib + `holosphere.errors`. Nuance: literal stock `-I -B -c "import holosphere.telemetry"` returns `ModuleNotFoundError` because Python 3.14 `-I`/`-P` drops cwd from `sys.path` on an uninstalled checkout; with an explicit repo-root `sys.path` insert: **import OK, `torch` not loaded, `numpy` not loaded**.

### 4. Full Suite x3 & Black-Box Aletheia

`tests/run_all.py` under `<aletheia-gpu-venv>` (Python 3.12.16), `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`:

| Mode | rc | tests_run | failures / errors / skipped | summary_sha256 |
|---|---|---|---|---|
| `-I -B` | 0 | **24** | 0 / 0 / 0 | `d4a034a6...736bc2` |
| `-I -O -B` | 0 | **24** | 0 / 0 / 0 | identical |
| `-I -B -W error` | 0 | **24** | 0 / 0 / 0 | identical |

**24/24 OK x3, bit-identical** `summary_sha256 = d4a034a68cac546f5ac9f8ba4c03a6d24b3308d2c03f75f8abfd3e2979736bc2`.

`aletheia audit-check . --lean-audit --strict-ancestors --safety-scan --strict-unseeded --json` (black-box subprocess; tool directory never read): `rc=0`, **`passed=true`, `status=PASS`**, `failures=[]`. Summary fields: `files_scanned=56`, `py_files_scanned=39`, `json_files_scanned=1`, `crlf_count=0`, `pycache_count=0`, **`leak_count=0`**, `syntax_error_count=0`, **`bare_assert_count=0`**, `unseeded_rng_warning_count=0`, `json_error_count=0`, `lean_files_checked=1`, **`lean_findings_count=0`**, `lean_notices_count=0`, `ancestor_permission_findings_count=0`, **`safety_findings_count=0`**, `path_findings_count=0`, `symlink_count=0`, `non_regular_count=0`, `unreadable_count=0`, `pinned_mismatch_stale_count=0`, `pinned_mismatch_unknown_count=0`. Sub-audits: `lean_audit.clean=true`, `safety_scan.clean=true`, `ancestor_permissions.passed=true` (5 dirs).

---

## Code, Packaging & Safety Audit Findings

**Defects: none (`D# = 0`).** Verified guards: antipodal `m2 < 1e-3` radial-term drop (`holosphere/geometry/su2.py:17,48`), `q_norm(0)` -> identity `(1,0,0,0)` at `n2 <= eps^2` (`su2.py:66-67`), `eps` finite-and-positive gates (`su2.py:20`, `holosphere/kernels/cuda_bridge.py:558`, `holosphere/kernels/dispatch.py:87`), q/k/v `stride % 4` and omega `stride % 3` validation (`cuda_bridge.py:281-289`), `map_mode` allowlist (`cuda_bridge.py:557`, `dispatch.py:86`). README quickstart preset `s114_entity` exists (`holosphere/models/config.py:110`); LICENSE is full Apache-2.0; `.gitignore` covers `*.so`, bytecode, and weight extensions.

- **N1 — `Makefile:15`**: help echo contains the literal unix-home prefix pattern string (no username). Cosmetic; the repo's own leak regex and aletheia both ignore it.
- **N2 — `tests/test_repo_hygiene.py:24-25`**: self-referential scanner literals (unix-home regex, `AUDIT-`), self-exempted at line 37.
- **N3 — `.github/workflows/ci.yml:38-47`**: Lean step gates on `shutil.which('lean')` and runs `--check` (certificate replay, which needs no Lean binary); live `--verify-lean`, R5 suite, and `nvcc` zero-spill check never run in CI, and stock runners lack Lean.
- **N4 — `pyproject.toml:10,31`**: `license = { file = "LICENSE" }` table form is deprecated under PEP 639 (warns on `setuptools >= 77`); classifier advertises Python 3.13 while CI tests `3.11`/`3.12`.
- **N5 — `README.md:67` and `research/SCORECARD_S106_S114.md:47`**: cite `holosphere/lean/HoloSphereInvariants.lean`; the actual path is `lean/HoloSphereInvariants.lean`.
- **N6 — `holosphere/kernels/cuda_bridge.py:257-289` (BHTD fast path)**: stride gates are present, but `omega` shape (`shape[-1] == 3`, `shape[-2] == d_head // 4`) is not explicitly validated before launch, and `dispatch.py:92` forwards `omega` unchecked. Recommend adding two `require_ok` shape guards.
- **N7 — packaging / invocation nuances**: (a) `pyproject.toml:46-48` has no `package-data`, so `csrc/*.cu` is excluded from built wheels unless installed from a checkout; (b) stock `-I -B -c "import holosphere.telemetry"` needs package installation or explicit `sys.path` under Python 3.14 isolation (`-I` drops cwd).

---

## Exact Commands Executed

All gates ran as clean isolated `python3 -B -I -c` invocations (Gates 1-4 plus read-only recon), cwd = `Projects/holosphere/`, every subprocess under `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`, each gate in an independent `try/except`. No compiled binary executed; no GPU device touched; no file created, edited, or deleted.

- `git rev-parse HEAD`; `git status --short` (pre/post); `git ls-files` (`56` paths, pre/post SHA-256 `ae41d830...`); `git rev-list HEAD` (`8` commits DCO check); byte scans across all 56 files (`ELF`, weight exts, CRLF, leaks, `AUDIT-`, AST `ast.Assert`).
- `/opt/cuda/bin/nvcc --version`; `/opt/cuda/bin/nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v --shared -Xcompiler -fPIC holosphere/kernels/csrc/su2_holonomy_scan_sm86.cu <opt_o> <td/lib.so>` (inside auto-cleaned `TemporaryDirectory()`).
- `lean --version`; `lean --stdin` on `lean/HoloSphereInvariants.lean`; `/usr/bin/python3 -I -B lean/verify_holosphere_lean.py --verify-lean --json` & `--check --json`; `/usr/bin/python3 {-I -B | -I -O -B | -I -B -W error} lean/test_holosphere_lean_r5.py` (`14/14 x3`); stock Python `holosphere.telemetry` torch/numpy absence check.
- `<venv> {-I -B | -I -O -B | -I -B -W error} tests/run_all.py` (`24/24 x3`); `PYTHONPATH=<expedition aletheia-fix-lean-gates-v2> <venv> -B -m aletheia audit-check . --lean-audit --strict-ancestors --safety-scan --strict-unseeded --json` (black-box CLI).
- Read-only inspections: `Makefile`, `.github/workflows/ci.yml`, `pyproject.toml`, `.gitignore`, `LICENSE`, `README.md`, `lean/verify_holosphere_lean.py`, `lean/test_holosphere_lean_r5.py`, `lean/lean-toolchain`, `holosphere/geometry/su2.py`, `holosphere/kernels/cuda_bridge.py`, `holosphere/kernels/dispatch.py`, `holosphere/telemetry.py`, `holosphere/errors.py`, `holosphere/models/config.py`, `tests/run_all.py`, `tests/test_repo_hygiene.py`, plus `.cu` greps.
