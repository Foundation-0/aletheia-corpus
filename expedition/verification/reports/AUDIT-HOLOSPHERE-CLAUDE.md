# AUDIT-HOLOSPHERE-CLAUDE: Architecture, Public Release, Packaging & Claim Calibration Audit

- **Audit ID:** `AUDIT-HOLOSPHERE-REPO-EXT` (`#3155` — Verifier 2)
- **Date (UTC):** `2026-11-25`
- **Target:** `Projects/holosphere/` -> `Moissanite-Labs/holosphere` (`HEAD == 0dd34190eb89f6626d28087fb1b1a349661e4117`, `56` tracked files)
- **Provenance:** `claude 2.1.332 -p --strict-mcp-config --effort medium --tools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit" --permission-mode dontAsk`, strictly read-only (`0` writes, `0` GPU runtime, `0` CUDA builds), CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`), `SOP-11` zero-model-pollution prompt.
- **Final Verdict:** **`NEEDS_FIX`** — core geometry, $SU(2)$ adjoint, `Cayley2x2` adjoint, Hopf invariance, tied-`sqk` equivariance, and `27`-kernel / `36`-theorem structural counts are verified sound; four small doc/telemetry/scope blockers (`D1` `cayley_decay` divergent $\ln R$ sum docstring, `D2` non-canonical int/float cooldown hashing in `HoloSphereTuningProfile.profile_sha256()`, `D3` internal repo/tracker/author identity decision before pushing public, `D4` `34+36` vs `36` in-repo Lean scope & `QuatZ` integer domain clarification) need resolution before public launch.

---

## Verdict

**NEEDS_FIX.** The core math is sound. The $SU(2)$ scan adjoint, the `Cayley2x2` closed-form adjoint, the Hopf fiber invariance and the tied-`sqk` equivariance were verified by hand, and all four hold. The blockers are mostly about what the docs and docstrings claim, plus one decision on whether the internal project references are meant to be public, and a non-canonical SHA-256 hash when `inter_step_cooldown_ms` is `int` vs `float`. Every item below is a small edit; none needs a redesign.

---

## Public Release, Packaging & Claim Calibration Review

### Blockers (D#)

- **D1. `cayley_decay` `"bounded cumulative phase"` claim is wrong (`holosphere/geometry/hopf.py:119-120`).** The schedule is `t_r = t_max * tau / (r + tau)`, so each pass angle `phi_r = 2 * atan(t_r)` shrinks like `2 * t_max * tau / r`. The sum of those angles grows like `2 * t_max * tau * ln R`, which has **no upper bound** (about `3.2 * ln R` with defaults `t_max=0.8, tau=2`). What is actually guaranteed is per pass: `c_r >= (1 - t_max^2)/(1 + t_max^2) > 0`, and `phi_r -> 0`. The model applies each pass rotation to `core_out` separately and never composes them (`holosphere/models/transformer.py:331-346`), so the code behaves correctly; only the docstring needs fixing (`README.md:18` and `docs/MANIFESTO.md:30` accurately claim only `phi_r -> 0` and `c_r > 0`).
- **D2. The profile hash is not canonical (`holosphere/telemetry.py:175, :186-194`).** `validate()` converts `inter_step_cooldown_ms` to float only for checking; `asdict()` serializes the original value. Observed in `python3 -I -B`: `HoloSphereTuningProfile(inter_step_cooldown_ms=0)` and `HoloSphereTuningProfile(inter_step_cooldown_ms=0.0)` produce **different** `profile_sha256()` digests, contradicting `"Canonical SHA-256 digest"` (`:193`), so a JSON payload containing `0` stamps a different hash than `0.0`. Fix: normalize numeric fields to their canonical types in `__post_init__` or `from_dict` before hashing.
- **D3. Internal identifiers and identity decision before publishing.** `git grep` finds internal references across 27 of 56 tracked files:
  - Issue-tracker references `Foundation-0/aletheia#98..#107` (`README.md:60-67`, `docs/MANIFESTO.md:41-45`, `research/SCORECARD_S106_S114.md:7,18,28,44`).
  - Internal workspace/infra names (`track-s110`, `mlos` Zone-B, `intel-rapl`).
  - Sibling repos `Moissanite-Labs/silikernels` and `Moissanite-Labs/silisense` (`README.md:6,68,116`, `docs/MANIFESTO.md:3,47`, `holosphere/telemetry.py:7`, `holosphere/kernels/csrc/README.md:3` — verify public accessibility, especially `silisense` before linking as hyperlink!).
  - Legacy `silisphere_*` C ABI and `SILISPHERE_SM86_LIB` env var (`holosphere/kernels/cuda_bridge.py:32,51-66`).
  - Separately, all 8 commits (`git log --format`) carry a corporate domain author email whereas `pyproject.toml` lists `"Moissanite Labs"`. Confirm whether public history should keep it or use a noreply identity before pushing. Zero unix-home path leaks or `AUDIT-*` tags exist in tracked files.
- **D4. Lean claim scope (`README.md:67`, `research/SCORECARD_S106_S114.md:47`, `docs/MANIFESTO.md:22`, `holosphere/kernels/csrc/README.md:12`).**
  - `"VERIFIED (34 + 36 thms)"`: only the `36` theorems live in this repo (`grep` counts `36` public and `50` private `theorem` declarations in `lean/HoloSphereInvariants.lean`); the external `34` S112 theorems are not reproducible from this repo.
  - Both lines cite `holosphere/lean/HoloSphereInvariants.lean` instead of `lean/HoloSphereInvariants.lean`.
  - `lean/HoloSphereInvariants.lean` uses pure integer `QuatZ` (`0` `Float`/`Real`/`Rat` references) — clarify that Lean verifies exact algebraic identities over `Z` while FP32/BF16 bounds are empirically measured separately.

### Nits (N#)

- **N1. CI never runs the Lean check.** `.github/workflows/ci.yml:43-47` skips the step when `lean` is missing, and `ubuntu-latest` does not install Lean 4.36.0 — either install the toolchain or avoid calling it `"wired into CI"`.
- **N2. Possible CI install failure / `--no-deps` caveat.** `ci.yml:23` and `README.md:90` invoke `pip install --no-build-isolation --no-deps -e .`, requiring pre-installed `setuptools>=68` (which Python 3.12 runners may omit without explicit install), and `--no-deps` skips `torch>=2.3` from `pyproject.toml:36`.
- **N3.** `pyproject.toml` advertises Python 3.13, while `.github/workflows/ci.yml:13` tests only `3.11` and `3.12`; `torch` is a hard dependency even though `holosphere.telemetry` imports cleanly without `torch` (`'torch' in sys.modules == False` verified).
- **N4. `make cuda-build` help text overstates check (`Makefile:14`, `:46-48`).** Help claims `"verifying 0 B register spill"`, whereas the recipe prints `ptxas -v` without failing on nonzero spill. (`make clean` `:53-56` deletes explicit known globs only and is safe.)
- **N5. Number attribution (`README.md:68` vs `research/SCORECARD_S106_S114.md:55`).** `README.md:68` places `"97.69% STREAM Triad"` in the V2 row, whereas `SCORECARD_S106_S114.md:55` attributes `97.69%` to standalone `H14a V1 T=2048` (V2 `T=2048` achieved `92.37%` Triad).
- **N6. `H14c` / `2D_3` / `2I` code & scorecard status.** `H14c` and `2D_3`/`2I` appear only in a docstring (`holosphere/benchmarks/prereg_s114_suite.py:9`), with no runnable implementation in `holosphere/`, `tests/`, or `benchmarks/`; `research/SCORECARD_S106_S114.md:60-61` lists `H14b` and `H14c` without explicit `PENDING`/`PREREGISTERED` verdict badges.
- **N7. Narrow hygiene test (`tests/test_repo_hygiene.py:24-25`).** Skips `.lean` and `.json` files and does not scan org/repo slugs.

---

## Geometry, Kernel-Bridge & Model API Findings

**Verified correct:**
- **Antipodal guard and identity fallback:** `SLERP_ANTIPODE_ETA = 1e-3` (`holosphere/geometry/su2.py:17`), radial backward term dropped when `x2 < eta` (`su2.py:48`), `safe_quat_unit_norm` returns `(1,0,0,0)` when `norm^2 <= eps^2` (`su2.py:59-67`).
- **Fail-closed `eps > 0` checks:** `_require_pos_eps` at `su2.py:20-21`, `dispatch.py:87`, `torch_ops.py:53,116`, `hopf.py:34`.
- **`cayley_su2`** (`su2.py:130-147`): exact `(1-r^2, 2w)/(1+r^2)` unit quaternion.
- **`Cayley2x2` adjoint** (`holosphere/geometry/beltrami.py:89-97`): `Q^T g` and `2/(1+w^2) * (g_0 y_1 - g_1 y_0)` exact.
- **`[C,K]=0`** (`beltrami.py:183-191`): paired `(2j, 2j+1)` eigenvalues guarantee exact commutator nullity.
- **`SU(2)` scan adjoint** (`holosphere/kernels/torch_ops.py:66-83`) & **Hopf fiber rotation** (`hopf.py:65-82`): exact by manual derivation.
- **Stride guards (`holosphere/kernels/cuda_bridge.py:280-291`)** & **FP32 `pi_path` (`torch_ops.py:130, 145`, `cuda_bridge.py:293`)**: verified `% 4` / `% 3` guards and float32 `u_out` allocation.
- **Block-4 tied `sqk` (`holosphere/models/blocks.py:109, 127-131, 173, 183-184`)** & **Cayley block routing (`:271-272`)**: exact 4-block $SU(2)$ equivariance preserved, zero dead params.

**Remaining Code Nits:**
- **N8. Zero-fallback gradient scale in `torch_ops.py:57-60, 81-83`.** Inputs with `||du||^2 <= eps^2` are snapped to constant `(1,0,0,0)`, yet backward computes `(g - <g,u>u)/norm ~ 10^6*|g|` instead of `0` (only reachable by direct callers of `su2_unit_prefix_scan_fast`, not `su2_exp`/`cayley_su2`). Fix: mask `grad_delta_u` on `n2 <= eps^2`.
- **N9. BF16 `pi_path` transport nuance (`torch_ops.py:140, 144, 150`).** `pi_path` stays FP32, while transport multiplies run in `q.dtype`/`o.dtype`, so under BF16 `L(Pi^-1)L(Pi)` is approximate — qualify comment `:144`.
- **N10. Overstated docstrings:** `su2_exp` called `"Exact"` (`su2.py:116`) despite `eps` smoothing; `cayley_acute_cos_sin` `"never saturates"` (`hopf.py:95`); `CayleyBlock2x2SO` `"4 FMAs/pair"` (`beltrami.py:109`) vs `"7 FMAs"` (`beltrami.py:36`).
- **N11.** `tau` lacks finiteness check (`hopf.py:102, 124`, `tau=inf -> NaN`); `cayley_su2` overflows if `|w|^2` overflows FP32 (prevented under `angle_scale * tanh`).
- **N12. Telemetry robustness (`holosphere/telemetry.py`):** frozen dataclass validates only on `validate()`, not `__post_init__`; unhashable `backend` raises `TypeError` instead of `HoloSphereError` (observed); no upper bounds on numeric fields.
- **N13. Inconsistent errors & defaults:** plain `ValueError` at `hopf.py:184`, `torch_ops.py:183`, `blocks.py:124`, `transformer.py:354`; `transport_v` defaults differ (`True` in `blocks.py:82` vs `False` in `dispatch.py:80`); CUDA `fused_spherical_step` ignores `eps` (`dispatch.py:170-171`).
- **N14. CUDA SMEM doc contradiction (`su2_holonomy_scan_sm86.cu:964-965` vs `holosphere/kernels/csrc/README.md:14`).** `.cu` comment calls `sh_q[4][34]` `"100% bank-conflict-free"` while `csrc/README.md:14` lists splitting `sh_q[4][34]` into conflict-free scalar arrays as a V2.1 task; also `17` `__global__` definitions expand to `27` via BHTD macros (`:1868, :1892`).

---

## Exact Inspections Performed

All checks read-only and CPU-only (`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`, `0` repo/tmp writes, `0` CUDA runs):
1. `git rev-parse HEAD` (`0dd34190...`), `git status --short`, `git ls-files | wc -l` (`56`), `git log`, `git grep` leak scan, `pyproject.toml`, `Makefile`, `.github/workflows/ci.yml`, `LICENSE` (Apache-2.0), `.gitignore`.
2. Full reads: `holosphere/telemetry.py`, `holosphere/geometry/su2.py`, `holosphere/geometry/hopf.py`, `holosphere/geometry/beltrami.py`, `holosphere/errors.py`, `holosphere/__init__.py`, `holosphere/kernels/csrc/README.md`, `holosphere/kernels/dispatch.py`, `holosphere/kernels/torch_ops.py`, `holosphere/models/controls.py`, `README.md`, `docs/MANIFESTO.md`, `research/SCORECARD_S106_S114.md`.
3. Targeted greps & slices: `cuda_bridge.py`, `su2_holonomy_scan_sm86.cu`, `blocks.py`, `config.py`, `transformer.py`, `tests/test_repo_hygiene.py`, `holosphere/benchmarks/prereg_s114_suite.py`, `lean/HoloSphereInvariants.lean`.
4. Read-only `python3 -I -B` probe confirming `holosphere.telemetry` imports without `torch`, `0` vs `0.0` cooldown `profile_sha256()` mismatch (`D2`), and unhashable `backend` `TypeError`.

---

## Delta Sign-Off (`AUDIT-HOLOSPHERE-DELTA` @ `1fab6806ada52592f32abafcb3a3cf0bd0025f34`, `2026-11-25`)

- **Verifier & Harness:** External collaborator via Mistral Vibe CLI (`vibe 3.1.4`, `--model zai-glm-5-3`, session `adc2cef2-e896-b7c9-ed52-02952a15d422`), zero-model-pollution `SOP-11` prompt, strictly read-only & CPU-only (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `56/56` pre/post SHA-256 `OK`, `git status --short` clean pre/post, temporary compile dir under `/dev/shm` removed and verified absent).
- **Delta Audited:** `0dd34190eb89..1fab6806ada5` (`bf1bd1e` hardening + `1fab680` live H14b/H14c scorecard sync, `14` changed files).
- **Delta Verdict:** **`VERIFIED_WITH_NITS`** (**`0` blockers**, ready to create & push public `Moissanite-Labs/holosphere`!; `DCO=1` across all `10` commits, `ELF=0`, `WEIGHTS=0`, `PYC=0`).

### Closure Matrix (`0dd34190eb89..1fab6806ada5`)
| Prior Item | Target | Status | Delta Verification Summary |
| :--- | :--- | :--- | :--- |
| **`D1`** Bounded cumulative phase | `holosphere/geometry/hopf.py` | **CLOSED** | `cayley_decay` docstring states per-pass `phi_r -> 0`, `c_r >= (1-t_max^2)/(1+t_max^2) > 0`, cumulative sum `~ 2*t_max*tau*ln(R)`, plus `isfinite` guards on `t_max`/`tau`. |
| **`D2` + `N12`** `0`/`0.0`/`-0.0` & `backend=[]` | `holosphere/telemetry.py`, `tests/test_telemetry_cayley_vardepth.py` | **CLOSED** | `_require_finite_float` maps `0.0 if fval == 0.0` + `__post_init__` canonicalization; `_require_str` rejects unhashable `backend=[]` with `HoloSphereError` in both `validate()` & `from_dict()`; regression tests pass in-suite. |
| **`N6`** `omega.shape` validation | `holosphere/kernels/cuda_bridge.py:257-267,568-576` | **CLOSED** | `QKV_SHAPE`/`QKV_DIM`/`OMEGA_SHAPE` guards verified on V2 BHTD autograd path & V1 `cuda_su2_holonomy_transport`. |
| **`N8`** Zero-fallback grad mask | `holosphere/kernels/torch_ops.py:53-83`, tests | **CLOSED** | `active = n2 > eps^2` masks chain-rule term to exact `0.0` on fallback lanes; autograd finite-grad regression passes. |
| Kernel & doc sync (`N14` + Triad + Lean paths/scope) | `su2_holonomy_scan_sm86.cu`, `README.md`, `docs/MANIFESTO.md`, `research/SCORECARD_S106_S114.md`, `S110_S111*`, `csrc/README.md` | **CLOSED** | `.cu` SHA-256 `8171710f675fbc0f...` byte-identical to `publish/silikernels-su2-holonomy/cuda/sm86/su2_holonomy_scan_sm86.cu`; SMEM comments match (`float4 sh_q[4][34]` = `2,176 B`, `sh_m{x,y,z}[4][40]` = `1,920 B`); all paths fixed to `lean/HoloSphereInvariants.lean`; `36/36` `QuatZ` scope separated from external `34` S112 & empirical FP32 parity; `V1 97.69%` vs `V2 92.37%` STREAM Triad cleanly attributed; `.cu` internal tags & S110/S111 refs scrubbed. |
| **`H14b = CONFIRMED` & `H14c = FALSIFIED` Sync** | `README.md`, `research/SCORECARD_S106_S114.md` | **CLOSED** | Cross-checked against `track-s114-silisphere-fused-kernel-transformer/s114_h14bc_gpu_results.json` (`34ade51f44c513657bd9fbe190e791982649e9abb94092ddb1024af24527e6bc`) & `mlos_zone_b_s114_h14bc.json`: `21` H14b runs (`CayleySU2` `-11.31%` T2048 `2.6098` `t=-15.4256` `p_t=0.004176`, `-20.16%` vs Std, `T512 -4.80%` `p_t=0.00228`, Eq-Step `-7.14%`, `0.80x`/`0.84x` mJ/tok; `Stage1a -10.81%`/`-7.40%`; `SU2-Unlooped -10.00%` `0.76x`/`0.83x`; Full-Entity C3 fail `1.31x`/`1.36x`; `MTP8 +0.66%`; half-span `0.1616%`) and `30` H14c runs (`Full-Covariant 35.30%` S3 OOD `t=10.2225` `p_t=0.009434`, A5 `2.58%` vs `2.42%` RoPE, softmax convex-hull framing) transcribe honestly. |
| Packaging (`pyproject.toml`, `ci.yml`, `Makefile`) | PEP 639 + CI matrix | **CLOSED** (advisory `N2`) | `license = "Apache-2.0"` + `license-files`, csrc `package-data`, CI `3.11/3.12/3.13`. |

### Fresh Gate Results (`@ 1fab6806ada5`)
- **Tests (`tests/run_all.py` via repo venv, `-I -B`, `-I -O -B`, `-I -B -W error`):** **`24/24 OK ×3`** (`skipped=0`), bit-identical `summary_sha256 = d4a034a68cac546f5ac9f8ba4c03a6d24b3308d2c03f75f8abfd3e2979736bc2`.
- **Lean 4:** `make lean-verify` `rc=0`, `status: "OK"`, `full_replay: true`, cert `94c60c74f5891729ed84131304f25ca860ebddb4a2ff936e7e6205400907d819`, `36/36` `^theorem` declarations, `0` warnings/`sorry`; `python3 -I -B lean/test_holosphere_lean_r5.py` `14/14 OK`.
- **Offline `nvcc 13.4 V13.4.92` (`sm_86`, `/dev/shm` scratch, `0` GPU runs):** **`27/27` kernels `0 B` stack / `0 B` spill stores / `0 B` spill loads**.
- **Black-Box Audit (`aletheia audit-check . --lean-audit --strict-ancestors --safety-scan --strict-unseeded --json`):** **`PASS`** (`files_scanned=56, crlf=0, leak=0, safety=0, pycache=0, bare_assert=0, unseeded=0, lean=0, ancestors=0, symlinks=0`).

### Residual Advisory Nits (`0` Blockers)
1. **`N1` (Non-Blocking):** `README.md:18,43,80,97` & `docs/MANIFESTO.md:4,30` retain documented protocol anchors (`W10-OBS-31` / `PREREG-S114` / `Track S114`); zero emails or user-home paths remain.
2. **`N2` (Advisory):** `.github/workflows/ci.yml` pins `setuptools>=68` while `pyproject.toml` uses PEP 639 SPDX `license = "Apache-2.0"` (formally stabilized in `setuptools>=77`).

