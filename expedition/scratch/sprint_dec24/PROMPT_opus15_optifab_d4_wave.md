# Task: Solve Numerical Dispersion Anisotropy in Silicon Photonics & Medical Ultrasound Inverse Design Using the Unique 4:1 D4 Isotropic Laplacian (`optifab-d4-wave`)

## Civilizational & Industrial Open Problem
Two billion-dollar physical-engineering industries share the exact same computational bottleneck:
1. **Silicon Photonics & Optical Interconnects** (breaking the copper energy/bandwidth wall in high-performance computing and telecom via compact SOI waveguides, bends, splitters, and wavelength demultiplexers): adjoint inverse design requires thousands of 2D/3D wave-equation / frequency-domain Helmholtz solves.
2. **Medical Ultrasound & High-Contrast Acoustic Tomography:** focusing acoustic pulses cleanly through heterogeneous tissue without phase distortion or false grating lobes.

Standard 5-point Yee/FDTD and 5-point Helmholtz finite-difference stencils suffer severe **angular numerical dispersion anisotropy** — wave phase velocity differs substantially between grid-axis propagation ($0^\circ$) and diagonal propagation ($45^\circ$). To hold phase error below $1^\circ$ over a $20$-wavelength silicon waveguide or tissue path, engineers must oversample grids to `20–40` points per wavelength (PPW), multiplying memory by $16\times$ and 2D/3D runtime by $64\times$–$256\times$, AND causing 5-point adjoint inverse-design optimizers to **overfit grid anisotropy** (producing designs that degrade when evaluated on an accurate fine reference mesh!).

## Core Mathematical Weapons (Grounded in Our Verified Study)
From our formally verified Lean 4 study (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_LAPLACIAN_PRECESSION_RECEIPT.md`):
1. **Unique `4:1` $D_4$ 9-Point Isotropic Laplacian (`nine_point_unique`):** Among ALL 9-parameter $3\times 3$ stencils normalized by $w_o + 2 w_d = 1$, the unique stencil isotropic through degree 4 has orthogonal weight $w_o = 2/3$, diagonal weight $w_d = 1/6$ (`4:1` ratio), center weight $-10/3$ (`[-10/3; +2/3 axial; +1/6 diagonal]` normalized by $1/h^2$):
   $$\widehat{\Delta}_{9}(\xi) = -|\xi|^2 + \frac{1}{12}|\xi|^4 + O(|\xi|^6)$$
   — eliminating ALL $O(|\xi|^4)$ angular anisotropy!
2. **Exact Dispersion-Matched / Modified-Equation Time-Stepping & CFL Limit (`ninePoint_euler_iff`):** Because the isotropic $O(|\xi|^4)$ term is purely radial ($+\frac{1}{12} h^2 \Delta^2$), combining the `4:1` 9-point spatial operator with exact fourth-order/Lax–Wendroff time correction (or exact Helmholtz dispersion correction $k_{\text{eff}}^2 = k^2(1 - \frac{1}{12}(kh)^2)$) yields **fourth-order isotropic accuracy on a compact $3\times 3$ stencil** with known exact stability limit!
3. **Exact Discrete Carrier Demodulation:** Separating fast optical/acoustic carrier $e^{-i\omega_0 t}$ from slowly varying envelope $\Psi$ (explicitly accounting for the verified drift term $-i\sin\omega_0(\Psi_{t+1}-\Psi_{t-1})$ from `OPUS56_LAPLACIAN_PRECESSION_RECEIPT.md` Qualification 9!) accelerates narrowband waveguide and continuous-wave ultrasound envelope solves cleanly.

## Engineering & Scientific Deliverables (Inside `$PWD`: Clean, Self-Contained Open-Source Package `optifab_d4_wave/`)
Build a fast, rigorously validated scientific wave-physics & photonic inverse-design solver (pure CPU: Python 3 + NumPy/SciPy sparse solvers + optional compiled C99 kernel via `gcc -O3` for time-domain stepping — ZERO GPU, ZERO external cloud calls):

1. **Core Stencil, Helmholtz & Time-Domain Wave Engine (`optifab_d4_wave/stencils.py`, `helmholtz.py`, `td_wave.py`):**
   - Implement BOTH standard 5-point (`5pt`) AND isotropic `4:1` 9-point (`9pt-D4`, plus dispersion-corrected `9pt-D4-Helmholtz` and `9pt-D4-LaxWendroff` time-stepper) with absorbing PML (Perfectly Matched Layer) boundaries.
   - Exact sparse-matrix reverse-mode adjoint gradient $\partial J / \partial \varepsilon(x, y)$ for frequency-domain Helmholtz permittivity design ($\nabla^2 E + k_0^2 \varepsilon(x,y) E = -i \omega J_{\text{src}}$), verified to `< 1e-8` against central finite differences!
   - Implement exact discrete carrier-demodulated envelope propagator cleanly noting the exact drift term `-i sin(omega)(Psi_{t+1} - Psi_{t-1})`.

2. **Three Real Industrial & Medical Physics Benchmarks (Head-to-Head vs Standard 5-Point Baselines, Honest Tradeoffs):**
   - **Benchmark 1 — Angular Numerical Dispersion & Compute-Accuracy Pareto (`0°` to `45°` across `6..32` PPW over `20` wavelengths):**
     - Measure exact phase-velocity error $|c_{\text{num}}(\theta) - c| / c$ and angular anisotropy $\max_\theta c_{\text{num}} - \min_\theta c_{\text{num}}$ for `5pt`, raw `9pt-D4`, and dispersion-corrected `9pt-D4-Helmholtz` / `9pt-D4-LW`.
     - Quantify the exact spatial coarsening factor and wall-clock/memory reduction required to achieve `< 1°` phase error over `20` wavelengths!
   - **Benchmark 2 — Silicon Photonics Adjoint Inverse Design (Compact $90^\circ$ SOI Waveguide Bend & $1\times 2$ Power Splitter, $\varepsilon_{\mathrm{Si}} = 12.1$, $\varepsilon_{\mathrm{SiO_2}} = 2.07$, $\lambda_0 = 1.55\,\mu\text{m}$):**
     - Run topology/density adjoint inverse design (with standard blur/projection filter for manufacturability!) on a coarse design grid (`10–12` PPW) using (i) standard `5pt` Helmholtz and (ii) `9pt-D4-Helmholtz` (exact same optimizer, budget, initialization, and physical device footprint).
     - **THE CRITICAL PHYSICAL TEST (Zero Cheating):** Evaluate BOTH final designed permittivity structures on an independent **`4×`-finer reference ground-truth mesh** (`40–48` PPW) to measure **true physical transmission efficiency (dB)** AND the **coarse-to-fine grid-artifact transfer error**! Report honestly whether `9pt-D4` eliminates grid-anisotropy overfitting and achieves higher true physical transmission or faster convergence!
   - **Benchmark 3 — Medical Ultrasound Phased-Array Focusing through Heterogeneous Tissue (Speed-of-Sound Contrast $c \in [1450, 1620]\,\text{m/s}$, Skull/Fat Aberration Layer):**
     - Compare time-domain `5pt` leapfrog vs `9pt-D4` isotropic wave solver on focal-spot intensity, focal localization error (`mm`), sidelobe suppression (`dB`), CFL stability boundary verification (`ninePoint_euler_iff` exact threshold check!), and wall-clock runtime at matched physical phase accuracy.

3. **Zero-Shared-Code Independent Verification Suite (`tests/verify_all.py`):**
   - Exact-$\mathbb{Q}$ (`fractions.Fraction`) verification of the `4:1` $D_4$ stencil weights, degree-4 isotropy cancellation (`coeff(xi_x^4) == coeff(xi_y^4) == 1/2 * coeff(xi_x^2 xi_y^2) == 1/12`), non-existence of degree-6 isotropy on $3\times 3$, and exact `CFL` boundary stability check.
   - Analytical Green's function / Bessel $H_0^{(1)}(k r)$ comparison in homogeneous 2D medium + exact adjoint gradient verification (`< 1e-8` vs finite differences) + negative control demonstrating `5pt` angular distortion and unstable $\tau > \tau_{\max}$ blowup!
   - Run full verification in `-I -B`, `-I -O -B`, and `-I -B -W error` (`0` bare `assert`s, `0` `__pycache__`).
   - Generate `SHA256SUMS` (`sha256sum -c --strict SHA256SUMS` OK) and clean engineering `README.md` (ZERO `/home/<user>` paths, ZERO internal IDs, ZERO model/CLI names).

## Deliverable
Write a crisp engineering & benchmark receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS15_OPTIFAB_D4_WAVE_RECEIPT.md` summarizing:
- Exact angular dispersion & `<1°` phase-error compute/memory speedup vs `5pt`
- Exact SOI $90^\circ$ waveguide bend & $1\times 2$ splitter true fine-mesh transmission (`dB`) & coarse-to-fine transfer gap (`9pt-D4` vs `5pt`)
- Exact medical ultrasound focusing accuracy, sidelobes, and CFL threshold verification
- Verification summary (`3× -I` parity, adjoint error, exact-$\mathbb{Q}$ stencil checks, `SHA256SUMS`) and any honest physical limits encountered.
