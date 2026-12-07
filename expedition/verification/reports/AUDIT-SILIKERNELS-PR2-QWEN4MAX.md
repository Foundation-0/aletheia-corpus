# AUDIT-SILIKERNELS-PR2-QWEN4MAX: Live `nvcc 13.4` 27/27 Zero-Spill Build, PTX & CUDA Audit (Verifier 1)

- **Audit ID:** `AUDIT-SILIKERNELS-PR2-EXT` (`#3136` — Verifier 1)
- **Date (UTC):** `2026-11-25`
- **Target:** `publish/silikernels-su2-holonomy/` (`Moissanite-Labs/silikernels`, `isPrivate == false` verified, `HEAD == f18e90b6f5a0eb4db73dd71d35faed5daa58e9d4` vs `origin/main @ 34e07603ab67`)
- **Provenance:** `qwen 0.28.4 -m qwen4-max --advisor off --approval-mode yolo --exclude-tools edit write_file ...` (`sessionId: 5d4fb822-00c3-4b92-84ea-e1d718329d2c`), strictly read-only (`25/25` pre/post tracked file SHA-256 `OK` verified independently), CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, `nvcc` compilation to auto-cleaned `TemporaryDirectory()` only — `0` GPU runtime executions), `SOP-11` zero-model-pollution prompt.
- **Final Verdict:** **`NEEDS_FIX`** — `27/27` `sm_86` kernels verified **`0 B stack frame, 0 B spill stores, 0 B spill loads`** via live `/opt/cuda/bin/nvcc 13.4` (`V13.4.92`), bit-identical upstream mirror (`15f9b3a2...`), `DCO=1`, `merge-tree RC=0`; blocked before release by `Makefile:77` `CYA-GAP-03` (`audit-check` fail) plus public README/receipt gap (`N1`).

---

## Verdict

**NEEDS_FIX**

All git/DCO/merge/hygiene gates pass, the upstream mirror is byte-identical, and **all 27 kernels compile with 0 B stack / 0 B spill stores / 0 B spill loads** (independently re-measured, corroborated by 0 `ld.local`/`st.local` in PTX). The CUDA numerics, SMEM padding, and barrier safety are **sound** (no D-level code defects found). The single hard blocker in this pass is the project's own mandatory gate: `aletheia audit-check --strict-ancestors --safety-scan` returns **`status: FAIL`** on one build-safety finding (`Makefile:77`, unguarded recursive force-remove of a variable, `CYA-GAP-03`). README/receipts are also stale relative to PR #2 (`N1`), and three numerics nits are noted. Fix D1 (and README/receipts + public-diff hygiene) before merge.

---

## Git, Hygiene & Compilation Gates

| Gate | Measured result |
| :--- | :--- |
| `git rev-parse HEAD` | `f18e90b6f5a0eb4db73dd71d35faed5daa58e9d4` — **matches expected** |
| Branch | `feat/su2-holonomy-scan-sm86` |
| `git status --short` (pre / post) | `''` / `''` — clean before and after |
| `origin/main` | `34e07603ab679b36c5ee5edfc10d192a58d226b2` |
| DCO (`origin/main..HEAD`) | **DCO=1** — 2/2 commits `Signed-off-by:` (`f18e90b`, `5efd908`) |
| `git merge-tree --write-tree HEAD origin/main` | **RC=0**, tree `850996bc3628a5038934dc3230e54df468f78463` |
| `git diff --stat origin/main..HEAD` | `Makefile` 6 +/-, `cuda/sm86/su2_holonomy_scan_sm86.cu` 2074 + -> 2 files, 2079 insertions, 1 deletion (`M Makefile`, `A ...su2_holonomy_scan_sm86.cu`) |
| Tracked files | 28 |
| ELF / binary(NUL) / WEIGHTS / PYC / CRLF / unix-home leak scans | **all empty** (0 each) |
| Mirror sha256 parity | `cuda/sm86/su2_holonomy_scan_sm86.cu` == `../../track-s114-silisphere-fused-kernel-transformer/su2_holonomy_scan_sm86.cu` -> **MATCH**, both `15f9b3a2cd55752edc24e33664f8c6a3d60a8ade24036345ef7ebdc9def1f79f` |
| Pre/post sha256 of all tracked files | **HASH_PARITY OK** (zero repo writes) |
| `nvcc --version` | release **13.4, V13.4.92** (`/opt/cuda/bin/nvcc`) |
| `--shared -Xcompiler -fPIC` compile | **RC=0**, `libtest.so` 1,545,800 B (temp dir, auto-cleaned; never executed) |
| Kernel count / zero-spill | **27 / 27**, `ALL_ZERO_SPILL=True` |
| Static `--ptx` diagnostics | RC=0, **27** `.visible .entry`; `ld.local`=0, `st.local`=0; `atom.global`=9, `bar.sync`=32, `shfl.sync`=321, `st.shared`=48, `ld.shared`=44 |

### Complete 27-kernel `nvcc --ptxas-options=-v` table

Namespace `silisphere_sm86::` omitted. Template args shown in `[ ]`: `bf16`=`__nv_bfloat16`, `f32`=`float`; BHTD bool = `CAYLEY_MAP` (`cayley`=pure-rational `cayley_su2`, `exp`=`su2_exp`). **Every row: stack=0, spill_stores=0, spill_loads=0.**

| # | Kernel | regs | smem_bytes | stack | spill_stores | spill_loads |
|---|--------|------|-----------|-------|--------------|-------------|
| 1 | `holosphere_hopf_s3_cayley2x2_bwd_sm86[bf16]` | 45 | 0 | 0 | 0 | 0 |
| 2 | `holosphere_hopf_s3_cayley2x2_fwd_sm86[bf16]` | 23 | 0 | 0 | 0 | 0 |
| 3 | `holosphere_hopf_s3_cayley2x2_bwd_sm86[f32]` | 46 | 0 | 0 | 0 | 0 |
| 4 | `holosphere_hopf_s3_cayley2x2_fwd_sm86[f32]` | 25 | 0 | 0 | 0 | 0 |
| 5 | `holosphere_cayley2x2_bwd_sm86[bf16]` | 30 | 0 | 0 | 0 | 0 |
| 6 | `holosphere_cayley2x2_fwd_sm86[bf16]` | 22 | 0 | 0 | 0 | 0 |
| 7 | `holosphere_cayley2x2_bwd_sm86[f32]` | 31 | 0 | 0 | 0 | 0 |
| 8 | `holosphere_cayley2x2_fwd_sm86[f32]` | 22 | 0 | 0 | 0 | 0 |
| 9 | `su2_holonomy_scan_qkv_bhtd_bwd_sm86[bf16,cayley]` | 56 | 1920 | 0 | 0 | 0 |
| 10 | `su2_holonomy_scan_qkv_bhtd_fwd_sm86[bf16,cayley]` | 40 | 2176 | 0 | 0 | 0 |
| 11 | `su2_holonomy_scan_qkv_bhtd_bwd_sm86[f32,cayley]` | 61 | 1920 | 0 | 0 | 0 |
| 12 | `su2_holonomy_scan_qkv_bhtd_fwd_sm86[f32,cayley]` | 40 | 2176 | 0 | 0 | 0 |
| 13 | `su2_holonomy_scan_qkv_bhtd_bwd_sm86[bf16,exp]` | 48 | 1920 | 0 | 0 | 0 |
| 14 | `su2_holonomy_scan_qkv_bhtd_fwd_sm86[bf16,exp]` | 40 | 2176 | 0 | 0 | 0 |
| 15 | `su2_holonomy_scan_qkv_bhtd_bwd_sm86[f32,exp]` | 53 | 1920 | 0 | 0 | 0 |
| 16 | `su2_holonomy_scan_qkv_bhtd_fwd_sm86[f32,exp]` | 38 | 2176 | 0 | 0 | 0 |
| 17 | `fused_spherical_slerp_hopf_bwd_bf16_sm86` | 56 | 0 | 0 | 0 | 0 |
| 18 | `fused_spherical_slerp_hopf_fwd_bf16_sm86` | 40 | 0 | 0 | 0 | 0 |
| 19 | `siliquant_a16_dequant_hopf_sm86` | 26 | 0 | 0 | 0 | 0 |
| 20 | `hopf_s3_residual_bwd_sm86` | 28 | 0 | 0 | 0 | 0 |
| 21 | `hopf_s3_residual_fwd_sm86` | 21 | 0 | 0 | 0 | 0 |
| 22 | `fused_spherical_slerp_hopf_bwd_sm86` (f32) | 56 | 0 | 0 | 0 | 0 |
| 23 | `fused_spherical_slerp_hopf_fwd_sm86` (f32) | 48 | 0 | 0 | 0 | 0 |
| 24 | `su2_untransport_bwd_sm86` | 23 | 0 | 0 | 0 | 0 |
| 25 | `su2_untransport_fwd_sm86` | 20 | 0 | 0 | 0 | 0 |
| 26 | `su2_holonomy_scan_qkv_bwd_sm86` (V1) | 39 | 108 | 0 | 0 | 0 |
| 27 | `su2_holonomy_scan_qkv_fwd_sm86` (V1) | 30 | 144 | 0 | 0 | 0 |

SMEM cross-check: BHTD fwd 2176 B = `float4 sh_q[4][34]` (`4*34*16`); BHTD bwd 1920 B = `float sh_m{x,y,z}[4][40]` (`3*4*40*4`); V1 fwd 144 B = `float4[8]+float4`; V1 bwd 108 B = `float3[8]+float3`. All consistent with source.

### `aletheia audit-check` exact JSON summary (black-box CLI)

`status = "FAIL"`, `passed = false`. Mapped requested fields (from `summary` / `safety_scan`):

| Field | Value |
| :--- | :--- |
| `status` | **FAIL** |
| `crlf` (`crlf_count`) | **0** (`crlf_files: []`) |
| `leak` (`leak_count`) | **0** (`leak_findings: []`) |
| `safety` (`safety_findings_count`) | **1** — `safety_scan.clean=false`, `gap_id=CYA-GAP-03`, `file=Makefile`, `line=77`, `detail=unguarded_rm_rf_variable` |
| `bare_assert` (`bare_assert_count`) | **0** (`bare_asserts: []`) |

Also: `files_scanned=28`, `json_files_scanned=8`, `py_files_scanned=0`, `syntax_error_count=0`, `ancestor_permissions.passed=true` (`--strict-ancestors`, `checked_dirs=7`, 0 findings). Sole failure: `"agent safety-surface findings (1 findings, 0 skipped, 0 undecodable, 0 unreadable)"`.

---

## Code, Numerics & Memory Audit Findings

### Defects (block merge)

**D1 — Build-safety gate failure: unguarded recursive force-remove of a variable.** `Makefile:77` (target `clean:` at `Makefile:76`) performs an unguarded recursive force-delete on `$(BUILD)` (`rm` with recursive/force flags on a Makefile variable). The project's `--safety-scan` rejects this as `CYA-GAP-03 / unguarded_rm_rf_variable`, forcing `audit-check status=FAIL`. Although `BUILD := build` is safe in default invocations, an override (`make clean BUILD=...`) is unsafe. Remediate to pass the gate cleanly (e.g., use literal `build` instead of variable expansion or add non-empty/safe path validation).

### Nits (non-blocking)

**N1 — README/receipts do not reflect PR #2.** `git diff --name-status origin/main..HEAD` shows only `Makefile` (M) + the `.cu` (A); `README.md` and `receipts/` are unchanged from the initial release. The `README.md` "Verified Silicon Records" table (`README.md:13-22`) documents the qwen25/foundry/s71/blockh4/decoder/transcode/hf families but has **no row for the 27 SU(2) holonomy kernels**, and none of the 8 `receipts/*.json` (s52/s58/s71) covers them (e.g. `s52_sm86_ptx_sass_inspection.json` lists foundry kernels; `s58_sm86_engine_sass_inspection.json` `kernel_count=16` engine kernels). The `Makefile` target `libsu2_holonomy_scan_sm86.so` **is** present and the commit's "27/27 0B-spill" claim is independently verified above — but the new kernels are undocumented and lack a dedicated receipt.

**N2 — SLERP eps-floor stiffness / threshold discontinuity (analytically O(1/eps), finite-precision O(eps^-3) intermediate).** `cuda/sm86/su2_holonomy_scan_sm86.cu:772-774` (f32) and `:1379-1381` (bf16): `m_active = m2 > eps*eps`, `inv_m = m_active ? rsqrtf(eps*eps + m2) : 0`, `inv_m3 = inv_m^3`. Just above `m2 = eps^2` (eps=1e-6), the **intermediate** `inv_m3 ~ 3.5e17 = O(eps^-3)`. In exact arithmetic, `-dot_go_m * inv_m3 * m_i` has `dot_go_m * m_i = O(eps^2)`, leaving analytical gradient `O(eps^-1) ~ 1e6`; in FP32 arithmetic right near `m2 ~ eps^2`, forming `inv_m3 ~ 3.5e17` can still introduce severe cancellation/overflow sensitivity, alongside the jump discontinuity (`0 -> ~1e6`) at `m2 = eps^2`. Worth gating with a smooth `m2 < eta` (`1e-3`) radial cutoff for training stability.

**N3 — Float `atomicAdd` non-determinism.** `grad_alpha_logit` accumulated via float `atomicAdd` at `:839-842` (f32) / `:1448-1451` (bf16) across rows -> run-to-run bitwise variation (order-dependent rounding); requires zero-init (documented `:719`). The integer syndrome counter `atomicAdd(syndrome_errors, 1u)` at `:942` is order-independent/deterministic. Mathematically correct sum; reproducibility nit only.

**N4 — `q_norm(0)` zero-quaternion stickiness (unreachable in normal flow).** `:142-146`: `inv = rsqrtf(fmaxf(n2, eps*eps))`, so `q_norm(0) = 0` (zero is a fixed point) and the backward projection would amplify by `1/eps` if reached. The generators guarantee unit norm — `su2_exp_from_raw` (`:186-198`) and `su2_cayley_from_raw` (`:200-210`) — and the scan carry starts at identity, so zero is normally never produced unless upstream numerical underflow hits `(0,0,0,0)`. Defensive return of `q_identity()` is recommended.

### Verified correct (no defect)

- **SMEM bank-conflict padding — conflict-free in both phases.** `sh_q[4][34]` (`:1008`): with `f_local = tid&3`, `t_local = tid>>2`, the transposed write `sh_q[f_local][t_local]` (`:1023`) has word-bank `(f_local*136 + t_local*4) mod 32 = (f_local*8 + t_local*4) mod 32`; each 8-thread/128 B beat hits all 32 banks exactly once (unpadded stride 32 would give 4-way conflicts). Warp-scan read `sh_q[wid][lane]` (`:1027`) is a contiguous row -> conflict-free. `sh_m{x,y,z}[4][40]` (`:1104-1106`): SoA write (`:1142-1144`) bank `(f_local*40 + t_local) mod 32 = (f_local*8 + t_local) mod 32` -> 8 distinct banks/beat; read `sh_m*[wid][lane]` (`:1148`) conflict-free. The `"100% bank-conflict-free"` comment (`:964`) is accurate.
- **Tail-mask / partial `T` / partial `n_blocks` barrier safety.** V2 fwd/bwd: `f_ok = (f < n_blocks)` (`:1002`/`:1098`) and `t < seq_len` guard **only** global loads/stores and the `du`/`m` computation; every `__syncthreads()` (`:1024,1038,1055` fwd; `:1145,1164,1237` bwd) is unconditional and reached by all 128 threads (out-of-range lanes contribute identity/zero). V1 (`:335,357,379,396` / `:437,486,511,573`) likewise; the `wid==0` section is warp-uniform with full-mask shuffles. SLERP early `return` is **whole-warp uniform** (`warp_global >= n_rows`) and these kernels use no `__syncthreads()` (warp shuffles only) -> safe. No barrier divergence anywhere.
- **`cayley_su2` / `Cayley2x2` math.** `su2_cayley_from_raw` (`:200-210`) = `((1-n2)/(1+n2), 2w/(1+n2))`, unit-norm, SFU-free; BHTD Cayley backward (`:1228-1237`) `dw_i = two_d*(g_i - two_d*proj*w_i)` matches the analytic derivative. `cayley2x2_quad_fwd` (`:246-262`) uses Weierstrass `cos_theta=(1-w^2)/(1+w^2)`, `sin_theta=2w/(1+w^2)`; `cayley2x2_quad_bwd` (`:265-296`) `gx = R^T g`, `gw = 2d*(g.x*y1 - g.y*y0)` — correct.
- **`hopf_s3` order.** `hopf_rot_quad` (`:620-627`) rotates `(x,y)` by `+phi` and `(z,w)` by `-phi` (Hopf S^1 fiber action); `hopf_rot_quad_t` (`:629-636`) is its exact transpose/adjoint. `hopf_s3_residual` fwd/bwd (`:853-925`) normalize `(1,d.yzw)` (`norm >= 1`, never zero) and backward projection `(gu - (gu.u)u)*inv_u` is correct.
- **`su2_exp` small-angle care.** `dsinc_div_th` Taylor `-1/3 + theta^2/30 - theta^4/840` for `theta<1e-2` (`:555-560`, `:1255-1260`) matches `(theta*cos(theta)-sin(theta))/theta^3` expansion, avoiding cancellation; Cody-Waite `sincosf_nospill` (`:167-184`) hi+lo constants sum to `pi/2`.

---

## Verification Commands Executed

All under `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`, CPU-only, zero repo writes (pre/post sha256 parity OK), outputs into an auto-cleaned `tempfile.TemporaryDirectory()`. No compiled binary, CUDA runtime, or GPU device was touched.

- One `python3 -B -I -c` batch (each gate in its own `try/except`), running:
  - `git rev-parse HEAD`; `git branch --show-current`; `git status --short` (pre & post); `git rev-parse origin/main`
  - `git rev-list origin/main..HEAD` + `git show -s --pretty=%B` / `--pretty=%s` per commit (DCO)
  - `git merge-tree --write-tree HEAD origin/main`
  - `git diff --stat origin/main..HEAD`; `git diff --name-status origin/main..HEAD`
  - `git ls-files` + per-file byte scans (ELF magic, NUL, weight extensions, `.pyc`/`__pycache__`, CRLF, unix-home leak) + sha256 pre/post parity
  - sha256 of `cuda/sm86/su2_holonomy_scan_sm86.cu` vs `../../track-s114-silisphere-fused-kernel-transformer/su2_holonomy_scan_sm86.cu`
  - `/opt/cuda/bin/nvcc --version`
  - `/opt/cuda/bin/nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v --shared -Xcompiler -fPIC cuda/sm86/su2_holonomy_scan_sm86.cu <opt_o> <tmp>/libtest.so` (parsed all 27 `ptxas info` entries)
  - `/opt/cuda/bin/nvcc -O3 -std=c++17 -arch=sm_86 --ptx cuda/sm86/su2_holonomy_scan_sm86.cu <opt_o> <tmp>/k.ptx` (static diagnostics)
  - `PYTHONPATH=../../publish/aletheia-fix-lean-gates-v2 <venv>/bin/python -B -m aletheia audit-check . --strict-ancestors --safety-scan --json` (black-box CLI)
  - `receipts/*.json` summary read; `.cu` source-line landmark scan
- Targeted reads of `Makefile`, `README.md`, and `cuda/sm86/su2_holonomy_scan_sm86.cu` ranges (`131-610`, `611-950`, `956-1355`).

**Bottom line:** code/compilation/numerics pass `27/27` zero-spill `sm_86`; remediate **D1** (`Makefile:77` safety gate) and address **N1** (document the 27 kernels + add a receipt) alongside public-diff reference cleanup before PR #2 merge.
