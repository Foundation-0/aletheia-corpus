# Deep Portal Excavation: `terrorproforma/GraPHIC`

**Role:** Portal Excavator (`portal-graphic`)  
**Target Portal:** `https://github.com/terrorproforma/GraPHIC` (PyPI: `graphic-pic==1.0.0`)  
**Interposition JSON:** `$HOME/Projects/expedition/scratch/INTERPOSE_GRAPHIC.json`  
**Audit Date (UTC):** `2026-12-04`  
**Methodology:** Aletheia Laws 1–5 + SOP-9 / SOP-10 / SOP-16 / SOP-18 / SOP-19 (`CS-28`) / SOP-22 / SOP-23 (`OWN_TERMS_FIRST`, zero GPU execution per `K-06`).

---

## 1. Repo & GitHub Deep Excavation (SOP-9, SOP-10, SOP-18)

### 1.1 Public Repository Telemetry & Governance Check
- **Publicity:** `isPrivate == false` (verified via `gh api repos/terrorproforma/GraPHIC`).
- **License:** `MIT` (`LICENSE`, `pyproject.toml`, `CITATION.cff`).
- **Default Branch:** `main` at commit `f2810a472b8e0aacef45515f680c89dae8ef170` (unprotected; **only 1 branch** exists).
- **History & Activity:** Created `2026-12-01T17:01:10Z`, last pushed `2026-12-04T03:06:11Z`, **`20` commits** total (spun out cleanly from `terrorproforma/open-cft`).
- **Community & CI:** `4` stars, `0` forks, `0` open/closed PRs, `0` open/closed issues, **`0` GitHub Actions workflow runs** (no `.github/workflows/`, no `CONTRIBUTING.md`, no `SECURITY.md`).
- **Package Distribution:** Live on PyPI as [`graphic-pic` v1.0.0](https://pypi.org/project/graphic-pic/) (`requires-python>=3.10`; core runtime dependencies strictly `numpy>=1.24,<3` and `warp-lang>=1.14,<2`; PyTorch isolated inside `surrogate-models/`).
- **Author Identity:** GitHub `terrorproforma` ("Dirtman", `public_repos=10`, `followers=9`, X/Twitter `@terrorproforma`), identified in `pyproject.toml` and `CITATION.cff` as **Angus Muffatti** (RMIT aerospace / electric-propulsion background; 2017 CFT MDO publications with T. Fahey & H. Ogawa).

### 1.2 Codebase Inventory & Integrity Audit
Cloning into `/tmp/portal_graphic` (~53.2 MB pack / ~73 MB checkout: `73M modern/`, `384K MDO/`, `192K surrogate-models/`):
- **File Breakdown:** `227 .py`, `6 .cu` (`10,250` LOC native CUDA C++), `38 .json`, `6 .sha256`, `1 .tex` (`105 KB`), `1 .bib` (`43` verified citations), `1 .pdf` (`18 MB`, 29 pp., 13 figures), `1 .md` manuscript (`34 KB`), `3 .html` (`PHYSICS_TRACKER.html`, WebGL2 3D showcase, MDO dashboard), `24 .png`, `1 .gif`.
- **Native CUDA C++ Kernels (`modern/src/cft_revival/pic2d/cuda/`, `10,250` LOC):**
  - `super_particle_kernel.cu` (`4,349` LOC): 8 fused electron step variants (CIC/TSC × SMEM/warp-agg × FP64/FP32-SoA) + birth commit kernels (`11` `__global__` kernels).
  - `tile_smem_2d_kernels.cu` (`2,219` LOC): 22 `__global__` kernels — spatial `32×32` tile histogram/prefix/scatter, exact `int64` CIC deposition, Cartesian & axisymmetric `(r,z)` fused push+deposit, `__match_any_sync` warp-aggregated push+deposit, SMEM FFT/DST-I + Thomas + multi-SM PCR (`tile2d_pcr_complex_x_f64`, `tile2d_pcr_real_x_f64`, `tile2d_pcr_var_z_f64`), persistent single-block axisymmetric PCG (`tile2d_axisym_pcg_f64`).
  - `powis2025_penning_kernels.cu` (`1,609` LOC): 23 `__global__` kernels specialized for the `256×256` Powis et al. (2025) Penning benchmark (`float4` AoS particles, dual-row packed 512-pt SMEM FFT/DST-I, P2P multi-GPU density reduction & E-field broadcast).
  - `ecsim_mg_kernels.cu` (`1,069` LOC): 9 `__global__` kernels — fused `L0` Black RBGS+residual+restrict and prolong+add+Red, division-free Galerkin coarse assembly, persistent single-block dynamic-SMEM coarse V-cycle (`ecsim_mg_vcycle_persistent_f32_kernel`), symmetric 4-color Gauss–Seidel coarsest solver.
  - `dsmc_kernels.cu` (`722` LOC): 8 `__global__` kernels — warp-aggregated cell counting, 2-level Blelloch scan, shared-memory Bird NTC VHS collisions, diffuse wall reflection.
  - `deposit_smem_tile.cu` (`282` LOC): 3 `__global__` kernels — warp-aggregated and SMEM-tiled `int64` CIC/TSC deposition.
- **Python Core (`modern/src/cft_revival/pic2d/`, `105,426` LOC across ~60 modules + `orbit_mc/` + `graphic/` alias):** Largest modules are `warp_backend.py` (`5,900` LOC), `domain_decomp.py` (`4,663` LOC), `simulation.py` (`4,270` LOC), `git_discharge.py` (`3,942` LOC), `git_ion_optics.py` (`3,790` LOC), `landmark_hall_2d.py` (`3,645` LOC), `magnetic_nozzle.py` (`3,379` LOC), `particle_resampling.py` (`3,196` LOC), `electrospray_p3m.py` (`3,074` LOC), `warp_azimuthal_3d.py` (`3,073` LOC).
- **Surrogate & MDO Subsystems:**
  - `surrogate-models/`: Modular PyTorch shootout lab comparing `ufno-2d` (U-Net + FP32-safe `SpectralConv2d`) vs `transolver` (ICML 2024/2025 $O(NG)$ Physics-Attention) on steady-state 2D/3D fields and 2-step Markovian residual macro-step rollouts (`common/dynamics.py`).
  - `MDO/`: Pure-NumPy asynchronous multi-fidelity SA-MDO (Owen-scrambled Sobol/LHS DoE, atomic file-per-design Spot-preemption-safe ledger, Deb feasibility-first NSGA-II, Matérn-3/2 RBF + kNN uncertainty, greedy maximin farthest-point Sobol acquisition, GCP Vertex AI Spot launcher).
- **Verification & Provenance Integrity:**
  - `77` test files (`680` `def test_` functions with `169` `@pytest.mark.parametrize` blocks, consistent with the documented `1,448` collected tests; GPU execution intentionally skipped per `K-06`).
  - All 3 SHA-256-pinned LXCat/Phelps/Miller xenon cross-section tables (`xenon-cross-sections-v1.json`, `xenon-cross-sections-v2.json`, `xenon-ion-neutral-cross-sections-v1.json`) pass `sha256sum -c` (`3/3 OK`).

### 1.3 Author Sibling Portals & Hugging Face Scan (SOP-10 / SOP-18)
- **Hugging Face Hub:** `0` models, `0` datasets, `0` spaces under `terrorproforma`, `muffatti`, or `graphic-pic`.
- **All `10` Public GitHub Repositories (`isPrivate == false`) of `terrorproforma`:**

| Repo | Lang | License | Stars | Fork | Last Push | Relevance / Notes |
| :--- | :--- | :--- | :---: | :---: | :--- | :--- |
| **`GraPHIC`** | Python | MIT | 4 | No | `2026-12-04` | **Target portal** (standalone GPU PIC-MCC/DSMC + P3M + MDO + surrogates) |
| **`open-cft`** | HTML/Py | MIT | 0 | No | `2026-12-04` | **Direct parent/companion**: 2017 RMIT FYP MATLAB CFT archive + 2026 modernization + CFT result JSONs |
| **`maths`** | Python | None | 0 | No | `2026-11-30` | **High-value sibling math portal**: `chairman-counterexample` (Liu–Reis Conjectures 19 & 21 with 6 exact-rational/MILP verifiers), `detector-chains` ($\kappa_3..\kappa_{12}$ ladder), `planar-cost-lower-bound`, `subtree-shuffling-counterexample`, `2026-rounding-counterexamples`, `bns-prompt-collapse-jet-replication`, `theoretical-physics-program` |
| **`spacecraft-trajectory-optmiser`** | Python/C++ | None | 0 | No | `2026-09-09` | **High-value sibling optimization portal (`SpacePDHCG`)**: GPU-native C++/CUDA factorization-free PDHCG + GPU QOCO interior-point solver + GTOC12 asteroid-mining fleet optimizer (`13,526.961` weighted kg) |
| **`openEMS-CUDA`** | C++ | GPL-3.0 | 0 | Yes | `2026-09-21` | Experimental CUDA engine fork of `openEMS` EC-FDTD electromagnetic solver |
| `explore-better` | JS | MIT | 0 | No | `2026-10-26` | Windows dual-pane file manager with MCP tools |
| `dropcutdone` | JS | None | 0 | No | `2026-10-24` | Utility app |
| `voice2gpt` | Python | MIT | 0 | No | `2026-07-23` | Audio transcription to OpenAI API |
| `rsvp-reader` | JS | None | 0 | No | `2026-01-17` | Speed-reading tool |
| `3d-printed-bearings` | — | MIT | 7 | No | `2024-06-19` | Mechanical CAD models |

### 1.4 Outbound Nested Link DAG (Depth 1 $\to$ 2, Cycle-Safe, Public-Only)

```text
[D0] github.com/terrorproforma/GraPHIC (commit f2810a4, MIT)
 ├──[D1] pypi.org/project/graphic-pic/ (v1.0.0 live wheel, verified 200 OK)
 ├──[D1] github.com/terrorproforma/open-cft (companion 2017 RMIT FYP + CFT datasets)
 │    └──[D2] doi:10.3390/aerospace4040055 (Fahey, Muffatti, Ogawa 2017, Aerospace 4(4):55)
 │    └──[D2] archive.ists.ne.jp/upload_pdf/2017-b-32.pdf (Muffatti & Ogawa, ISTS 2017-b-32)
 ├──[D1] github.com/terrorproforma/maths (author sibling: Liu-Reis counterexamples, detector-chains)
 │    └──[D2] DGG/Goemans flow counterexample (Rybin) & Jacobian starting map (Alpoege/Mathew) [attributed in README]
 ├──[D1] github.com/terrorproforma/spacecraft-trajectory-optmiser (SpacePDHCG: CUDA PDHCG + QOCO + GTOC12)
 ├──[D1] modern/paper/references.bib (43 citations; live arXiv API verified on all 3 eprints):
 │    ├──[D2] arXiv:2510.21261v1 (Powis et al. 2025 — 17-code 2D ExB Penning benchmark, PICASO-G / LTP-PIC)
 │    ├──[D2] arXiv:2511.17710v2 (Hakobyan et al. 2025 — Entity Kokkos PIC; miskeyed as Philippov2025)
 │    ├──[D2] arXiv:2603.16624v1 (Boella et al. 2026 — Accelerating ECsim with OpenACC)
 │    ├──[D2] doi:10.1016/j.jcp.2017.01.002 (Lapenta 2017 — Exact ECsim)
 │    ├──[D2] doi:10.1137/17M1116672 (Crouzeix & Palencia 2017 — Numerical range spectral set C <= 1 + sqrt(2))
 │    ├──[D2] doi:10.1007/s44205-025-00133-1 (Marks & Gorodetsky 2025 — WarpX H100 Hall 2D ES)
 │    ├──[D2] doi:10.1006/jcph.1998.5965 (Johansen & Colella 1998 — Cut-cell embedded boundary Poisson)
 │    ├──[D2] doi:10.1088/1361-6595/ab46c5 (Charoy et al. 2019 — LANDMARK 2D Hall benchmark)
 │    ├──[D2] doi:10.1088/1361-6595/ac0a4a (Villafana et al. 2021 — LANDMARK 2D Penning)
 │    ├──[D2] doi:10.1063/1.4775084 (Turner et al. 2013 — Helium RF-CCP PIC-MCC benchmark)
 │    └──[D2] doi:10.1016/j.cpc.2016.02.007 (Lehe et al. 2016 — FBPIC spectral-azimuthal PIC)
 ├──[D1] modern/spec/pic2d/sources/lxcat_biagi-v7.1_xe_extract.txt (LXCat Biagi v7.1 / Phelps Xe cross sections)
 └──[D1] surrogate-models/transolver/model.py -> Wu et al. (ICML 2024 / Transolver++ Physics-Attention)
```

---

## 2. Stage A $\to$ Stage B Polymerized Analysis (`OWN_TERMS_FIRST` + Law 2b + Law 5)

### 2.1 Stage A — GraPHIC on Its Own Terms (Exact Architecture & Mathematical Operators)

GraPHIC targets the runtime barrier of unscaled electrostatic/semi-implicit kinetic Particle-In-Cell with Monte Carlo Collisions (PIC-MCC) and Direct Simulation Monte Carlo (DSMC) for low-temperature and partially magnetized plasmas (Hall thrusters, cusped-field/HEMPT thrusters, gridded ion optics & ring-cusp chambers, Penning discharges, magnetic nozzles, RF capacitive discharges, and ionic-liquid electrosprays), eliminating artificial $\varepsilon_0$ or ion-mass scaling.

Its core mathematical and GPU execution operators (verified directly from source) are:

1. **Exact Cylindrical Semi-Implicit ECsim (`ecsim_exact.py:1-70, 210-260`):**
   - On axisymmetric cylindrical mesh $(r, z)$ with vacuum dielectric finite-volume Laplacian $A_{\mathrm{vac}}$ (SPD, incorporating ceramic permittivity $\varepsilon_r$) and Lewis (1970) energy-conserving electric field $E_p(\phi) = -G_p \phi$ ($G_p \mathbf{1} = 0$), implicit-midpoint velocity advance ($\theta = \tfrac{1}{2}$) with poloidal $\mathbf{B}_p = (B_r, 0, B_z)$ and $\boldsymbol{\beta}_p = \frac{q_p \Delta t}{2 m_p}\mathbf{B}_p$ solves linearly via the inverse Boris/Cayley matrix:
     $$\alpha_p = \frac{1}{1 + |\boldsymbol{\beta}_p|^2}\left(I - [\boldsymbol{\beta}_p]_\times + \boldsymbol{\beta}_p \boldsymbol{\beta}_p^T\right), \qquad R(\boldsymbol{\beta}_p) = 2\alpha_p - I \in SO(3).$$
   - Because $B_\theta = 0$, the $(r, z)$ block $\alpha_{p,(r,z)}$ is strictly SPD (eigenvalues $1$ and $(1 + |\boldsymbol{\beta}_p|^2)^{-1}$). Eliminating $\bar{\mathbf{v}}_p = \alpha_p \mathbf{v}_p^n - \frac{q_p \Delta t}{2 m_p}\alpha_p G_p \phi^{n+\theta}$ into discrete Gauss–Ampère yields the strictly SPD linear system:
     $$(A_{\mathrm{vac}} + M_{\mathrm{imp}})\phi^{n+\theta} = A_{\mathrm{vac}}\phi^n + \theta \Delta t \sum_p q_p W_p G_p^T (\alpha_p \mathbf{v}_p^n)_{(r,z)}, \qquad M_{\mathrm{imp}} = \frac{\theta \Delta t^2}{2}\sum_p \frac{q_p^2 W_p}{m_p} G_p^T \alpha_{p,(r,z)} G_p.$$
   - For $\theta = \tfrac{1}{2}$ and grounded/reflecting boundaries, $\Delta(K + \tfrac{1}{2}\phi^T A_{\mathrm{vac}}\phi) = 0$ identically to linear-solver tolerance for arbitrary $\Delta x/\lambda_D$ and $\omega_{pe}\Delta t$ (reported $|\Delta E/E_0| = 2.60 \times 10^{-12}$ over $10^5$ steps at $\Delta x/\lambda_D = 30$).

2. **Hybrid Multi-SM Fused-`L0` + Persistent Single-Block Dynamic-SMEM Multigrid (`ecsim_mg_kernels.cu:12-93, 599-1068`):**
   - Fuses fine-level (`L0`) Black Red-Black Gauss–Seidel + residual + restriction and prolongation + update + Red sweep to eliminate global memory roundtrips.
   - Collapses coarse V-cycle levels (`L1..L_last`) into a **single persistent CUDA block** holding all coarse vectors in dynamic shared memory (`extern __shared__ float smem[]`), with symmetric 4-color Gauss–Seidel forward (`0→3`) + backward (`3→0`) sweeps on the coarsest grid so the preconditioner satisfies $M = M^T > 0$ exactly for outer FP64 PCG.

3. **Native CUDA Dual-Path Spectral/Tiled Engine (`tile_smem_2d_kernels.cu` & `powis2025_penning_kernels.cu`):**
   - **3-Kernel Shared-Memory 2D DST-I Poisson Solver (`powis2025_penning_kernels.cu:127-306`):** Packs two real odd-extended rows into the real and imaginary channels of a single 512-point shared-memory radix-2 FFT, solves interior modes using **exact discrete 5-point finite-difference eigenvalues** $\lambda_k = \frac{4}{\Delta x^2}\sin^2\left(\frac{\pi k}{2N}\right)$ (preventing continuous-$k^2$ aliasing), and inverses back in 3 kernels total. General grids (`tile_smem_2d_kernels.cu:1512-1601, 2117-2164`) pair SMEM FFT/DST-I with $O(\log_2 N_x)$ shared-memory Parallel Cyclic Reduction (PCR) for constant- and variable-coefficient tridiagonal solves.
   - **Adaptive Dual-Path Push+Deposit:** Uses register-only `__match_any_sync` warp subgroup aggregation (`0 KB` SMEM) below `1.5M` particles/species (`tile2d_push_deposit_warp_agg_cartesian_f64`) vs. GPU spatial `32×32` tile-sorting into `8,192`-particle load-balanced chunks with SMEM-preloaded field halos above `1.5M` (`78.95%` Compute SOL, `62.75%` occupancy, `0 B` spills, `0%` L2 miss in `ncu 2026.2.1` on RTX 5090).
   - **Deterministic Fixed-Point `int64` Charge Deposition (`kernels.py:26`, `tile_smem_2d_kernels.cu:344-347`):** Quantizes bilinear CIC weights by `FIXED_POINT_SCALE = 2^40` with residual 4th corner `q11 = 2^40 - q00 - q10 - q01`, guaranteeing exact discrete partition of unity and schedule-independent integer atomic addition.
   - **Zero-Build NVRTC JIT (`cuda_smem_deposit.py:78-119`):** Compiles `.cu` sources at runtime via `libnvrtc` targeting native CUBIN first (`sm_<arch>`), then PTX fallback (`compute_<arch>` → `compute_90` → `compute_80`), launching directly on Warp's active CUDA stream for native `wp.ScopedCapture` full-step CUDA graphs.

4. **Multi-Physics & Multi-Topology Extensions:**
   - **Johansen–Colella Cut-Cell Embedded Boundaries (`cut_cell.py`):** Exact frustum volume/face apertures + analytic GPU ray-cone wall impact (`intersect_piecewise_cone_wp`).
   - **Closed-Form $O(1)$ Stretched Sheath Meshes (`mesh.py`, `stretched_mesh.py`):** Monotonic $\sinh/\tanh$ maps with closed-form inverses.
   - **Spectral-Azimuthal 3D3V Spokes (`azimuthal_3d.py`, `warp_azimuthal_3d.py`):** Register Chebyshev recurrence for azimuthal harmonics $m=0\dots M$ + dense real BLAS GEMM replacing small-mode `rfft` (`3.97×–5.01×` faster).
   - **Hybrid 3D P3M Electrospray (`electrospray_p3m.py`):** Axisymmetric FP64 SSOR-PCG long-range PM + 3D spatial-hash exact Ewald-split short-range Coulomb N-body PP kernel.
   - **Collisional & Distributed Stack:** Zero-pass 64-bit radix-hash Takizuka–Abe / Nanbu cumulative-angle Coulomb pairing (`coulomb.py`, `warp_coulomb.py`), native `.cu` Blelloch-scan Bird NTC VHS DSMC (`dsmc_kernels.cu`), and multi-GPU NCCL/Gloo Schur-complement / Additive-Schwarz domain decomposition (`domain_decomp.py`).
   - **Surrogates & MDO (`surrogate-models/`, `MDO/`):** `ufno-2d` vs `transolver` steady + 2-step Markovian macro-step rollout, feeding Deb feasibility-first NSGA-II + Matérn-3/2 RBF + maximin Sobol active learning over a Spot-preemption-safe file-per-design ledger.

---

### 2.2 Code-Level Audit: Strengths, Verified Discrepancies, & Law-2b Obstructions

#### Genuine Engineering Strengths
- **Extraordinary silicon discipline:** NVRTC native-CUBIN-first JIT (`sm_120`/`sm_90`/`sm_80`), full-step CUDA graph capture with fixed-address telemetry ring buffers, dual-row packed 512-pt SMEM DST-I with exact discrete 5-pt FD eigenvalues, and split-species positive FP32 accumulation subtracted in FP64 are legitimately top-tier GPU kernel engineering.
- **High provenance hygiene:** SHA-256-pinned LXCat cross sections (`3/3 OK`), zero artificial $\varepsilon_0$/mass scaling by default, explicit caveats in `paper_perf_literature.json`, and fail-closed validation on simultaneous cut-cell + stretched-mesh activation (`test_pic2d_cutcell_stretched_integration.py:6`).

#### 7 Concrete Code-Level Findings (Prototype Friction vs. Real Mathematical Obstructions)

| ID | Category | Exact `file:line` Evidence | Technical Finding & Law-2b Classification |
| :--- | :--- | :--- | :--- |
| **F1** | **Real Math Obstruction + Silent Field Drop** | `em_3d_bridge.py:259-289`, `darwin_em.py:888`, `ecsim_exact.py:34,210-236` | **`DarwinEMCoupler.apply_to_backend()` silently drops BOTH `b_theta_self` and `e_theta_ind` on `WarpBackend` and `CPUBackend`** (only copying `b_r_tot`, `b_z_tot`); `e_theta_ind` (`-\partial A_\theta/\partial t`) is **never applied to any particle pusher in any backend** (diagnostic-only at `em_3d_bridge.py:443`). **Mathematical obstruction:** feeding $B_\theta \neq 0$ into `ecsim_exact.py` adds skew-symmetric entries $\pm \beta_\theta/(1+|\boldsymbol{\beta}|^2)$ to $\alpha_{p,(r,z)}$, making $M_{\mathrm{imp}}$ **non-symmetric** and breaking symmetric PCG + symmetric 4-color GS MG! (*Law-2b Rescue*: wire non-normal GMRES + F2's Chebyshev preconditioner when $B_\theta \neq 0$, and add $E_\theta$ kick to Boris push!) |
| **F2** | **Dead Code + Math Precision Error** | `chebyshev_precond.py:26,402,454-500,513` + repo-wide `rg` | **`ChebyshevRightPreconditioner` (1,107 LOC) is completely unwired** from all production solvers and benchmarks (imported ONLY in `test_pic2d_chebyshev_precond.py`, tested on synthetic `build_hall_ecsim_test_operator`), despite Paper Sec 2.1 presenting its `2.73×`/`4.03×` speedups alongside live ECsim. Moreover, lines 26/402/513 label Crouzeix's **open conjecture** ($C = 2.0$) as *"Crouzeix's theorem (Family 325, constant C = 2.0)"* instead of Crouzeix & Palencia's (2017) proven theorem **$C \le 1 + \sqrt{2} \approx 2.4142$**; and 12-step Lanczos with Parlett residual padding is a heuristic, not a certified enclosure of $W(D^{-1}A)$. |
| **F3** | **Doc-vs-Code Precision Discrepancy** | `powis2025_penning_kernels.cu:1203-1335`, `powis2025_tile.py:134-138` vs `GraPHIC_GPU_Kinetic_Plasma_Simulation.md:136`, `README.md:25` | Paper Sec 5.1 states the flagship `500 µs` Powis 2025 benchmark uses *"exact `int64` deposition"* and README attributes the `35.4 ps/p-step` run to `TileSmem2DEngine`. In code, `Powis2025TileSolver` executes `powis_tile_push_deposit_p4` (`powis2025_penning_kernels.cu`), which uses **`float4` FP32 particles, FP32 SMEM `(s_ex, s_ey)`, and split-species FP32 `atomicAdd`** (FP64 Boris velocity rotation + FP64 subtraction before DST-I) — NOT `int64` fixed-point! The general `TileSmem2DEngine` (`tile_smem_2d_kernels.cu`) genuinely uses FP64 SoA + exact `int64` deposition (at `43.7–49.0 ps/p-step`). |
| **F4** | **Silent Fallback Composition Gap** | `warp_backend.py:3424, 3447` | Both `CutCellWallGPU` (line 3424) and `WarpSuperParticleBridge` / `super_particle_kernel.cu` (line 3447) guard on `and not self.stretched_active`. Activating stretched wall-sheath meshes ($\beta > 0$) silently disables the bare-metal CUDA `L8`/`L9` super-kernel and falls back to Warp kernels. |
| **F5** | **Kernel Complexity & Hard Caps** | `tile_smem_2d_kernels.cu:31-35,1511,1608-1623`, `kernels.py:26` | (a) `t2d_warp_subgroup_sum_i64` uses an $O(|G|)$ serial peer shuffle loop (`while (rem != 0u)`, up to 31 steps/warp under cell clumping) rather than $O(\log_2 |G|)$ tree/butterfly reduction (5 steps max). (b) `T2D_PCR_MAX = 512` caps SMEM PCR at 512 interior rows; `T2D_MAX_TILES = 1024` caps grids at `1024×1024`. (c) `T2D_FP_SCALE = 2^40` allows silent signed `int64` wraparound if $> 2^{23} \approx 8.39\text{M}$ unit-weight particles accumulate on a single node (no overflow guard). |
| **F6** | **Surrogate PINO & MDO Acquisition Gaps** | `surrogate-models/common/losses.py:93-109`, `MDO/core/optimizer.py:232-245` | (a) The "PINO term" only penalizes bulk $(\log_{10} n_e - \log_{10} n_i)^2$ (omitting Gauss's law $\nabla\cdot(\varepsilon\nabla\phi) = -\rho/\varepsilon_0$ and assuming singly charged $Z=1$, violated when $\mathrm{Xe}^{2+}/\mathrm{Xe}^+ = 0.156$ in NSTAR discharge). (b) `propose_active_learning_wave` ignores surrogate epistemic uncertainty inside NSGA-II (mean-only Deb feasibility sorting, vulnerable to stochastic PIC-MCC noise near hard constraint cliffs like `phi_saddle_v <= -5 V`). |
| **F7** | **Citation Misattribution & Missing CI** | `paper_perf_literature.json:90`, `references.bib:153`, `gh api .../actions/runs` | Entity (`arXiv:2511.17710`) is misattributed in `paper_perf_literature.json:90` as `"S. Philippov, A. Galishnikova, et al."` (live arXiv API confirms first author is **Hayk Hakobyan**; Alexander Philippov is 8th author — correctly listed in `references.bib` under key `Philippov2025`, but text citations should say Hakobyan et al. 2025). Repo has `0` GitHub Actions workflows (no automated CPU CI on PRs). |

---

### 2.3 Stage B — Domain-Stripped Coordinate-/Unit-Free Primitives

Stripping all plasma/propulsion labels yields six clean mathematical/computational primitives:
1. **`PRIM-1` (Cayley-Coupled Symplectic Elliptic Invariant & Skew Obstruction):** Discrete gradient/divergence adjoint pair $(G_p, G_p^T)$ ($G_p\mathbf{1}=0$) coupled to SPD elliptic operator $A_{\mathrm{vac}}$ via rational Cayley $SO(3)$ midpoint inverse $\alpha_p = (I - [\beta_p]_\times + \beta_p\beta_p^T)/(1+|\beta_p|^2)$, conserving quadratic energy $\frac{1}{2}\sum m_p|v_p|^2 + \frac{1}{2}\phi^T A_{\mathrm{vac}}\phi$ identically iff the active-subspace projection $\alpha_{p,\parallel}$ is symmetric ($\beta_\perp = 0$); non-zero out-of-plane generator $\beta_\perp \neq 0$ induces a structural symmetry-breaking obstruction into a non-normal right-half-plane operator.
2. **`PRIM-2` (Non-Normal Numerical-Range Chebyshev Contraction):** Cartesian splitting $M = D^{-1}A = H + iK$, right-half-plane elliptic enclosure $W(M) \subseteq E(d, c)$, Crouzeix–Palencia spectral-set bound ($C \le 1 + \sqrt{2}$), and SpMV-only 3-term Manteuffel/Beckermann polynomial preconditioner $I - Mp_m(M) = R_{m+1}(M)$.
3. **`PRIM-3` (Persistent Single-Block Hierarchical Preconditioner + Packed Dual-Real SMEM Spectral-PCR Direct Solver):** Multi-level V-cycle with symmetric 4-color Gauss–Seidel smoother collapsed into one persistent SMEM block, alongside dual-real packed radix-2 SMEM FFT/DST-I with exact discrete 5-point FD eigenvalues coupled to $O(\log_2 N)$ multi-SM Parallel Cyclic Reduction and multi-rank Schur-complement domain decomposition.
4. **`PRIM-4` (Deterministic Fixed-Radix Partition-of-Unity Accumulation + Adaptive Warp/Tile Scatter-Gather Crossover + NVRTC CUBIN-First CUDA Graphs):** Exact `int64` `2^40` partition-of-unity accumulation (`q11 = 2^40 - q00 - q10 - q01`), dual-path contention crossover (`__match_any_sync` register-only vs `32×32` tile-sorted chunk worklists + SMEM halos, `78.95%` Compute SOL on `sm_120`), and zero-build NVRTC `sm_120`/`compute_90`/`compute_80` JIT under CUDA graphs.
5. **`PRIM-5` (Embedded Cut-Cell Finite Volume + Closed-Form Coordinate Maps + Ewald Spatial-Hash N-Body + Chebyshev-GEMM Spectral Projection):** Second-order volume/face-aperture embedded boundaries + analytic piecewise-cone ray-casting, $O(1)$ invertible $\sinh/\tanh$ maps, exact Ewald-split short/long-range 3D Coulomb N-body kernel, and Chebyshev-recurrence real GEMM replacing small-mode `rfft`.
6. **`PRIM-6` (Multi-Fidelity Neural Operator + Preemption-Safe Asynchronous SA-MDO):** FP32-safe Fourier U-Net vs $O(NG)$ Physics-Attention (`Transolver`) with 2-step Markovian residual macro-step rollouts, coupled to stateless atomic file-per-design Spot-preemption-safe multi-objective active learning (Deb NSGA-II + Matérn-3/2 RBF + maximin Sobol).

---

## 3. Turn-0 Domain-Stripped Interposition (`SOP-19` / `CS-28` + `SOP-16`)

Executed live via:
`python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "terrorproforma/GraPHIC" --text "<Stage-B primitives>" --json > "$HOME/Projects/expedition/scratch/INTERPOSE_GRAPHIC.json"`

**Interposition Summary:** `5/7` pillars hit (`architecture_silicon=8`, `optimization_quantization=6`, `historical_heritage=2`, `physical_engineering=2`, `pure_math_formal=1`; `bio_connectome=0`, `verification_swarm=0`), `8` verified RAG archive nodes returned (`siliconcordat/weft`, `Moissanite-Labs/holosphere`, `track-s138`, `track-s235`, `track-s20e`, `track-s147`, `track-s120`, `track-s130`).

### 3.1 Full 7-Pillar + Active-Vector Audit Matrix

| Pillar / Active Vector | Turn-0 Score | Verdict | Exact-Operator Bridge (`B*`) or Law-5 Reject (`LR-*`) |
| :--- | :---: | :--- | :--- |
| **Architecture & Silicon** (`HoloSphere`, `SiliKernels`, `HoloEmit`, `SiliSense`) + **Blackwell `sm_120`** (`EXP-BREV-POLYMERIZED-SM120`) | `8` | **EXACT BRIDGE (`B1`, `B2`)** + Partial Reject (`LR-3`) | `B1`: Exact rational Cayley $SO(3)$ rotation (`2α-I`) matches `LoopCDStrang` (`Track S130`) & `EXP-BREV-POLYMERIZED-SM120` Arm 3 Cayley+Strang-BCH. `B2`: NVRTC native `sm_120` CUBIN-first JIT, dual-real packed SMEM FFT, persistent single-block dynamic-SMEM hierarchy, and dual-path `__match_any_sync` vs `32×32` Tile-SMEM (`78.95%` SOL on `sm_120`) transfer directly to `HoloEmit`/`SiliKernels`. (`LR-3`: `"rollout"` is PDE integration, not RL token rollouts.) |
| **Pure Math & Formal Proofs** (`math0`, `quotient-lp-bounds`, `point-charges`, `incentre-lattices`) + **Lean `4.36.0`** + **HALO (`XT-10`/`XT-12`)** | `1` | **EXACT BRIDGE (`B1`, `B3`, `B6`)** | `B1`: ECsim discrete Hamiltonian conservation ($\Delta(K+E_f)=0$ for $\theta=\tfrac{1}{2}, B_\theta=0$) & skew-symmetry obstruction ($B_\theta \neq 0$) are pure $\mathbb{Q}$-algebraic identities formalizable in Pure-`Init` Lean `4.36.0` (`0` Choice/`sorry`) as an unseen theorem family for `HALO` `XT-10`. `B3`: Certified numerical-range $W(M)$ + Crouzeix–Palencia ($C=1+\sqrt{2}$) non-normal bounds connect to `Track S21d` certified spectral enclosures and `XT-12` `GaugeShadow` non-normal update diagnostics. `B6`: Sibling `terrorproforma/maths` (Liu–Reis exact-rational counterexamples) & `SpacePDHCG` (CUDA PDHCG LP/SOCP). |
| **Physical & Manufacturing Systems** (`OptiFab`, `point-charges`) | `2` | **EXACT BRIDGE (`B4`)** | `B4`: Ewald-split 3D N-body Coulomb spatial-hash kernel (`electrospray_p3m.py`) shares the exact continuous/discrete electrostatic kernel of `Foundation-0/point-charges` (dynamical proposal vs exact $\mathbb{Z}/\mathbb{Q}$ certification); Johansen–Colella cut-cell EB + stateless Spot-safe SA-MDO + neural-surrogate `.npz` episode pipeline is a direct architectural blueprint for `aska-physical/optifab`. |
| **Historical & Foundational Corpora** (`Bayt al-Hikma` / `SOP-16`) | `2` | **EXACT BRIDGE (`B5`)** + Reject (`LR-6`) | `B5`: Exact fixed-radix `int64` partition-of-unity accumulation (`2^40`, `q11 = 2^40 - q00 - q10 - q01`) & register Chebyshev recurrence share the exact finite-radix/exact-recurrence algebraic invariant of `bayt-al-hikma` (al-Kāshī exact arithmetic discipline; zero non-associative float drift). (`LR-6`: `Track S147` fractals is a non-bridge echo.) |
| **Optimization & Quantization** (`SiliQuant`, `Weft`) | `6` | **MIXED: Narrow Bridge (`B2d`/`B3`) + 2 REJECTS (`LR-1`, `LR-2`)** | **Reject `LR-1`:** `2^40` `int64` fixed-point is *lossless* 64-bit associative accumulation, NOT sub-4-bit lossy LLM quantization (`NVFP4`/`BlockH4`). **Reject `LR-2`:** `"finite-difference"` is exact 5-pt Laplacian eigenvalues, NOT `SPSA`/`MeZO` zeroth-order ES. **Narrow Transfer (`B2d`):** Deterministic `int64` fixed-radix reduction pattern transfers cleanly to cross-GPU deterministic ActGram / gradient accumulation in `Weft`/`SiliQuant`. |
| **Biological & Connectome Systems** (`Track S102` MaleCNS / `S20c`) | `0` | **CONFIRMED N/A (`LR-4`)** | No sparse signed Dale's-law graph message passing or cavity/BP operator (`Transolver` uses dense global soft slices). |
| **Verification, Governance & Swarm** (`Aletheia` / `CS-01..CS-28`) | `0` | **CONFIRMED N/A (`LR-7`)** | Good static SHA-256 table hygiene (`modern/spec/`), but no adversarial mutation gate, blinded audit isolation, or multi-agent collusion governance. |
| **Meta VLM Firewall** (`EXP-META-SAM31-FIREWALL-SCALE`) | `—` | **CONFIRMED N/A (`LR-5`)** | Zero vision-language model, multimodal perception, or prompt-injection surface. |

### 3.2 Explicit Law-5 False-Bridge Reject Ledger (`LR-1..LR-7`)
1. **`LR-1` (`quantized`/`packed` $\not\to$ `SiliQuant` `NVFP4`/`BlockH4`):** 64-bit `2^40` fixed-point charge deposition increases bit-width to ensure integer associativity; zero rate-distortion codebook isomorphism.
2. **`LR-2` (`finite-difference` $\not\to$ `LoRA-ES`/`SPSA`/`MeZO`):** Exact discrete Laplacian symbol $\frac{4}{h^2}\sin^2(\frac{\pi k}{2N})$, not black-box derivative estimation.
3. **`LR-3` (`rollout` $\not\to$ RL/vLLM inference rollouts):** Deterministic autoregressive 2-step PDE field stepping (`MacroStepRolloutWrapper`), not stochastic policy sampling.
4. **`LR-4` (`bio_connectome` `S102`):** Zero sparse signed connectome/BP equivalence.
5. **`LR-5` (`Meta VLM`):** Zero multimodal safety/VLM operator overlap.
6. **`LR-6` (RAG `Track S20e` Sokoban Farkas & `Track S147` Fractals):** Generic keyword PPR neighbors (`spectral`, `elliptic`, `recurrence`); no typed morphism.
7. **`LR-7` (`Aletheia` Governance):** Static SHA-256 specs only; no mutation-tested verifier harness.

---

## 4. Forward-Unlock (`SOP-22`) & Upstream Contribution (`SOP-23`)

### 4.1 Falsifiable Forward-Unlock Experiments (`SOP-22`)

| Exp ID | Target Pillar / Vector | Concrete Hypothesis & Typed Artifact | Negative Controls & Preregistered Kill Gates | Compute Tier |
| :--- | :--- | :--- | :--- | :--- |
| **`EXP-G1`** | **Pure-`Init` Lean `4.36.0` / `HALO` `XT-10` / `math0`** | Formalize GraPHIC's **exact discrete ECsim conservation theorem** (rational Cayley $SO(3)$ orthogonality, $\alpha_{p,(r,z)}$ symmetry iff $\beta_\theta=0$, SPD of $A_{\mathrm{vac}} + M_{\mathrm{imp}}$, and $\Delta(K+E_f)=0$ for $\theta=\tfrac{1}{2}$) **plus the constructive $B_\theta \neq 0$ symmetry-breaking counterexample** in Pure-`Init` Lean `4.36.0` (`0` Choice, `0` sorry, `0` floats, `leanchecker --fresh RC=0`) as a new 12-theorem unseen physics-operator family for `HALO` `XT-10`. | **Control:** Mutated theorem with $\theta \neq \tfrac{1}{2}$ or $B_\theta \neq 0$ must fail symmetric conservation proof. **Kill gate:** Abort if any lemma requires `Classical.choice`, `native_decide`, or non-rational reals; require `100%` `leanchecker --fresh` pass and `3× -I` bit-identical verification. | **Local CPU / Lean `4.36.0`** (`$0`, `<15 min`) |
| **`EXP-G2`** | **Blackwell `sm_120` / `HoloEmit` / `SiliKernels`** | Port two GraPHIC silicon primitives into `SiliKernels`/`HoloEmit` on Brev `sm_120`: (1) zero-build NVRTC native-`sm_120`-CUBIN-first JIT loader (`cuda_smem_deposit.py:78-119`), and (2) $O(\log_2 |G|)$ tree/butterfly warp-subgroup `int64` fixed-radix (`2^40`) accumulator replacing `t2d_warp_subgroup_sum_i64`'s $O(|G|)$ serial loop, benchmarked against FP32 atomic & serial-loop baselines for deterministic ActGram / histogram accumulation. | **Controls:** (a) Bit-for-bit identical `int64` totals across randomized thread permutations (`0` ULP drift vs FP32 atomic drift); (b) adversarial high-clumping (`|G|=16..32`) warp workload. **Kill gate:** Reject `O(log |G|)` kernel unless `>=1.4×` faster than serial loop at `|G| >= 16`, `0 B` register spills in `ncu`, and `0` bit divergence vs exact reference. | **Brev `sm_120`** (`<$1.50`, `~10 min`) |
| **`EXP-G3`** | **`math0` / `GraPHIC` Law-2b Rescue (`F1` + `F2`)** | Wire `ChebyshevRightPreconditioner` (corrected to certified Crouzeix–Palencia constant $C = 1 + \sqrt{2}$ with exact Gershgorin/SVD-certified enclosing ellipse on $H, S$) into a minimal 2D Darwin-$B_\theta \neq 0$ ECsim solver prototype (adding $B_\theta$ into $\alpha_{p,(r,z)}$ and $E_\theta$ into Boris push), comparing unpreconditioned GMRES vs Crouzeix–Palencia Chebyshev-GMRES vs broken symmetric PCG. | **Controls:** (a) $B_\theta = 0$ limit reproduces exact ECsim energy conservation (`|\Delta E/E_0| < 10^{-11}`); (b) $B_\theta \neq 0$ symmetric PCG diverges or stalls while Chebyshev-GMRES converges within certified $(1+\sqrt{2})\rho^k$ bound. **Kill gate:** Kill if empirical GMRES residual ever violates certified $(1+\sqrt{2})$ bound or if Chebyshev preconditioning yields `<1.5×` iteration reduction at $|\beta_\theta| \in [0.1, 2.0]$. | **Local CPU** (`$0`, `~20 min`, pure NumPy/SciPy) |
| **`EXP-G4`** | **`OptiFab` (`aska-physical/optifab`)** | Adapt GraPHIC's stateless atomic file-per-design Spot-preemption-safe MDO ledger (`MDO/core/ledger.py`) + upgrade Deb feasibility-first NSGA-II (`MDO/core/optimizer.py`) to **uncertainty-aware probability-of-feasibility** $P(\mathrm{cv}(\mathbf{x}) \le 0)$ using surrogate predictive variance, benchmarking on noisy synthetic multi-objective cliff benchmarks (`git_optics` / `OptiFab` truss-thermal constraints). | **Control:** Mean-only Deb NSGA-II baseline (`MDO/core/optimizer.py` verbatim) under identical evaluation budget and matched noise seeds. **Kill gate:** Reject upgrade unless feasible hypervolume improves by `>=10%` with paired Wilcoxon $p < 0.01$ and `>=50%` reduction in infeasible cliff-edge evaluations. | **Local CPU** (`$0`, `~15 min`) |

### 4.2 Concrete `SOP-23` Upstream Contribution Opportunities (MIT License)

`terrorproforma/GraPHIC` is MIT-licensed with no `CONTRIBUTING.md` or automated CI yet. Five tightly scoped, high-signal, non-invasive upstream PRs/issues are ready if the PI authorizes outreach (strictly using relative repo paths, zero host-path or internal-track leakage):

1. **PR-1 (Math Precision & Docs — `F2` + `F7`):** Fix Crouzeix–Palencia constant in `modern/src/cft_revival/pic2d/chebyshev_precond.py` (default `crouzeix_factor = 1.0 + math.sqrt(2.0)` with explicit docstring distinguishing Crouzeix–Palencia's proven theorem $1+\sqrt{2}$ from Crouzeix's open conjecture $2.0$); clarify in `modern/paper/GraPHIC_GPU_Kinetic_Plasma_Simulation.{md,tex}` that `chebyshev_precond.py` is a standalone non-normal operator module; fix Entity (`arXiv:2511.17710`) attribution in `modern/scripts/paper_perf_literature.json` (`Hakobyan et al. 2025`).
2. **PR-2 (Doc-vs-Code Precision Parity — `F3`):** Clarify in `README.md` and `modern/paper/GraPHIC_GPU_Kinetic_Plasma_Simulation.{md,tex}` Sec 5.1 that the `500 µs` Powis 2025 solver (`powis2025_tile.py` / `powis2025_penning_kernels.cu`) uses `float4` FP32 particles + split-species FP32 `atomicAdd` (with FP64 Boris velocity rotation and FP64 subtraction prior to DST-I), whereas the general `TileSmem2DEngine` (`tile_smem_2d_kernels.cu`) uses FP64 SoA + exact `int64` fixed-point deposition.
3. **Issue / PR-3 (Darwin EM Self-Field Coupling & Fail-Closed Guard — `F1`):** Report that `DarwinEMCoupler.apply_to_backend()` (`modern/src/cft_revival/pic2d/em_3d_bridge.py`) currently omits `b_theta_self` on `WarpBackend`/`CPUBackend` and never applies `e_theta_ind` to any pusher; propose either a fail-closed warning/flag when `include_self_b_theta=True` or `include_inductive_e_theta=True` on 2D backends, or wiring `e_theta_ind` + non-normal `ChebyshevRightPreconditioner` into `ecsim_exact.py`.
4. **PR-4 (CUDA Warp-Subgroup Reduction Optimization & Overflow Guard — `F5`):** Replace the $O(|G|)$ serial loop in `t2d_warp_subgroup_sum_i64` (`modern/src/cft_revival/pic2d/cuda/tile_smem_2d_kernels.cu`) with an $O(\log_2 |G|)$ tree/butterfly shuffle reduction and document the `2^23` per-node `int64` fixed-point headroom.
5. **PR-5 (Lightweight CPU GitHub Actions CI):** Add a minimal `.github/workflows/ci.yml` running `sha256sum -c` on `modern/src/cft_revival/pic2d/spec_data/*.sha256` and fast CPU-only `pytest` smoke tests (`MDO/tests/test_mdo.py`, `surrogate-models/tests/`, and pure-CPU `pic2d` unit tests).

---

## 5. Sibling Portal Queue Recommendation (SOP-18)

Two sibling public repositories discovered under `terrorproforma` merit dedicated follow-up excavations:
1. **`terrorproforma/maths`** (exact-rational/MILP counterexamples to Liu–Reis weighted-chairman Conjectures 19 & 21, $\kappa_3..\kappa_{12}$ detector-chain ladder, rounding/subtree-shuffling counterexamples) $\to$ direct intersection with `Foundation-0/math0` and `quotient-lp-bounds`.
2. **`terrorproforma/spacecraft-trajectory-optmiser` (`SpacePDHCG`)** (GPU-native C++/CUDA PDHCG + QOCO interior-point solver) $\to$ direct intersection with `quotient-lp-bounds` / `OptiFab` GPU conic optimization.
