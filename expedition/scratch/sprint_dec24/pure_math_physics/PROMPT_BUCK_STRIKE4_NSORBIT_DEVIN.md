# STRIKE 4 (DEVIN FUSION — NON-CLAUDE): Deep `certificate/nsorbit/` 153-File CUDA/Python Engine Tomography & Real-Silicon RTX 3080 (`SM_86`) Certified-Kernel Transfer

## Ground-Truth Raw T0 Inputs
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_emad_buckmaster_headliner/clones/buckmaster-ns/certificate/` (`README.md` + ALL 153 Python/CUDA files in `nsorbit/{__main__.py,adjoint/,arith/,assembly/,bounds/,cells/,checks/,count/,data/,defect/,driver/}`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_emad_buckmaster_headliner/clones/buckmaster-audit/ASSUMPTIONS.md`

**Workspace output directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike4_nsorbit_gpu_devin` (create it; write ALL deliverables inside it).

## Concrete Engineering & Scientific Objectives
1. **Complete `certificate/nsorbit/` Architecture Dissection (`NSORBIT_CUDA_ENGINE_TOMOGRAPHY.md`):**
   - Inspect EVERY submodule (`adjoint`, `arith`, `assembly`, `bounds`, `cells`, `checks`, `count`, `data`, `defect`, `driver`) directly from the source files (cite exact `file:line`).
   - Document verbatim:
     - All 14 verification stages, exact GPU/CUDA/Triton/PyTorch/CuPy kernels, exact precision & rounding-mode strategy (`fp64`, directed rounding vs ball radius inflation, error-free transforms, matrix multiplications, triangular solves, Cholesky/elimination).
     - Exact memory/streaming design for 80,670 files / 1.4 TB across 8x H200 GPUs.
     - Exact mathematical operators inside `cells/`, `bounds/`, `defect/`, `adjoint/`, `assembly/`, `count/`.
2. **Stage A -> B Bare-Operator Extraction & Genuine Silicon Transfer (Strict Law 5 `NO_FORCED_LINK`):**
   - Strip Navier-Stokes vocabulary to bare GPU numerical-certification primitives (e.g., certified interval/ball matrix multiplication via Ozaki integer-split or directed-rounding radius bounds, hierarchical cell-pruning with rigorous defect certificates, verified triangular/Cholesky error enclosure).
   - Build a clean, production-grade Python/PyTorch/Triton certified-ball linear algebra & hierarchical cell-bound kernel module (`nsorbit_certified_kernels_sm8x.py`) supporting Ampere+ (`cc >= (8, 0)`, explicitly tested on our local **`NVIDIA GeForce RTX 3080 Laptop GPU`, `SM_86`**, 8 GiB VRAM — ZERO hardcoded `SM_89` assumptions!).
3. **Real-Silicon RTX 3080 (`SM_86`) Benchmark + Exact `int`/`Fraction` Oracle Audit (`K-06` Guarded!):**
   - Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (which has `torch 2.15.0+cu132`, `triton 3.9.0`, `pynvml`/`nvidia-ml-py`).
   - Wrap GPU execution STRICTLY inside:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 180 -- ...`
   - Benchmark our certified-ball GEMM (Ozaki int-split / split-mantissa enclosure vs naive fp64 + worst-case Higham margin vs exact `Fraction` CPU ground truth) and hierarchical cell-pruning kernel on RTX 3080 (`SM_86`) with real NVML power/energy/VRAM telemetry (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`, clean VRAM teardown to `0` allocated!).
   - Include adversarial planted-error negative controls (must catch 100% of injected 1-ULP and Strassen-like perturbations!) and matched-null throughput/tightness comparisons. Report honestly if naive fp64+margin beats or loses to split-mantissa certification (Law 4!).
4. **Dual Independent Exact Verifiers (R4 3-Mode Parity):**
   - Write CPU exact verifier `verify_nsorbit_kernels.py` + 0-shared-code `verify_nsorbit_kernels_independent.py` (`int`/`Fraction`, zero bare `assert`s, byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`).
5. **Deliverables:** `NSORBIT_CUDA_ENGINE_TOMOGRAPHY.md`, `nsorbit_certified_kernels_sm8x.py`, `RTX3080_SM86_BENCHMARK_RECEIPT.json`, `verify_nsorbit_kernels.py`, `verify_nsorbit_kernels_independent.py`, `SHA256SUMS.txt`, `STRIKE4_RECEIPT.md` (`<=30 lines`).


## UPDATED T0 ADDENDUM (FROM `buckmaster_ns_full_t0/T0_HARVEST_RECEIPT.md` & `BUCKMASTER_T0_DEEP_ANATOMY.md`)
- Full fresh T0 harvest + deep anatomy is ALREADY on disk at:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/`
  including `BUCKMASTER_T0_DEEP_ANATOMY.md`, `SOP19_INTERPOSITION.json`, AND ALL 5 cloned repos of `tristanbuckmaster`:
  - `repos/navier-stokes` (2,468 files: 89p paper + 600K-line Lean + 153-file `certificate/nsorbit`)
  - `repos/navier-stokes-certificate-audit` (1,012 files)
  - `repos/navier-stokes-certificate-julia` (34 files, 866 conditions, Stage 13 `n_- = b` tree Schur elimination)
  - `repos/fluid_lean` (3,806 files — 3D Euler & Boussinesq Lean 4 formalisations!)
  - `repos/tristanbuckmaster.github.io`
- Verbatim T0 anchor facts:
  - Rotating DSS profile: `W(s+P, y) = R * W(s, R^{-1} y)`, blow-up rate `(T-t)^{-1/4}`, residual `d_s W + 1/2 W + 1/2 (y . grad) W - Delta W + (W . grad) W + grad q = 0`, decay `|grad^j W| <= C (1+|y|)^{-1-j}` (j=0,1,2), `|grad q| <= C(1+|y|)^{-3}`.
  - Certificate: 48-parameter trial field `W^q = W_0 + sum q_i W_i`, second model `W^s`, 48 adjoint fields, 866 conditions across 14 stages, double-pair interval arithmetic on 8x H200 + Arb/FLINT 200-bit final step, Fourier-azimuthal mode weights (`mode_azimuthal_gain`), tree Schur-complement elimination (`n_- = b` Sylvester-inertia test).
  - Fractional NS variant includes `alpha = 501/500` (inside `1 < alpha < 5/4`).
  - Also inspect open issues `#26-29` (and open PR) on `tristanbuckmaster/navier-stokes` via `gh issue list -R tristanbuckmaster/navier-stokes --state open` (read-only!) for author-confirmed live gaps!
  - Cross-pollination anchor: check our own `Track S21d` Pure-Z/Q Krawczyk & Bareiss Sylvester-inertia certification in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (if relevant to `n_- = b` inertia!).
- **MANDATORY K-06 HOST RESOURCE GUARD FOR LEAN:** Whenever running `lean -o` or `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh`, ALWAYS wrap it in:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- <cmd>`
  so concurrent strikes serialize cleanly through the `lean` pool!
