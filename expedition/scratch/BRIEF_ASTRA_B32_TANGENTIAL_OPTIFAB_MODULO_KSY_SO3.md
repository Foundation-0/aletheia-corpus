VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: One clean, CI-green PR on aska-physical/optifab (branch feat/modulo-ksy-optical-phase-so3) shipping (1) a production C11 + exact-Q verified fault-tolerant modulo-ADC interferometric wavefront phase unwrapper braiding sparse-plus-low-rank modulo decomposition (Y = Z + G + E mod 2pi) with bivariate robust jet/slope recovery under up to 25% dead/spiked/clustered optical sensor pixels, and (2) a crease-free 2-chart hinged Cayley-Rodrigues + Gram-SDP SO(3) multi-mirror alignment kernel that preserves >=10x on-axis acceleration while eliminating the codim-1 off-axis crease obstruction (0.474 -> <1e-12) uniformly across all of SO(3).
WHY_FRONTIER_ULTRA: Solving simultaneous modulo-2pi phase wrapping plus 25% adversarial dead/spiked sensor corruption without 2pi tear propagation, and eliminating the topological codim-1 antipodal/off-axis crease in split-reflection SO(3) optical alignment via exact algebraic Gram-SDP / 2-chart Cayley hinging, requires deep geometric/topological insight paired with exact rational certification and high-throughput C11 systems engineering.
ANTI_ROTE_CONFIRMATION: Zero rote formalization or synthetic benchmarks; every kernel targets physical interferometric metrology and multi-mirror optical alignment in aska-physical/optifab, verified against Itoh/Poisson/median baselines under matched nulls, adversarial antipodal SO(3) sweeps, ASan/UBSan, and independent exact-Q oracles.

# Astra Ultra Build 32 (Tangential Frontier): Fault-Tolerant Modulo-ADC Interferometric Phase Unwrapping & Crease-Free Hinged SO(3) Alignment

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/optifab-tangential-modulo-ksy`
**Git Branch:** `feat/modulo-ksy-optical-phase-so3` (already checked out off `aska-physical/optifab` `origin/main`)
**Receipt Path (REQUIRED):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B32_TANGENTIAL_OPTIFAB_MODULO_KSY_SO3_DEC12.md`

## Scientific Context & Tangential Physical Engineering Objective
This build transfers two exact algebraic operators directly into **physical optical metrology and precision mirror alignment** (`aska-physical/optifab`) — completely outside ML/LLM workloads:

### Part 1 — Fault-Tolerant Modulo-ADC Interferometric Phase Unwrapping ($Y = Z + G + E \pmod{2\pi}$ × Robust Bivariate Jet Recovery)
In optical interferometry and Shack–Hartmann / phase-shifting profilometry, wrapped phase measurements $\tilde{\phi}_{ij} \in (-\pi, \pi]$ follow:
$$\tilde{\phi} = \mathcal{W}(\phi_{\mathrm{true}} + E) = \phi_{\mathrm{true}} - 2\pi Z + E, \qquad Z \in \mathbb{Z}^{H \times W}$$
where $\phi_{\mathrm{true}} = G$ is a smooth physical wavefront (Zernike polynomial superposition: piston, tilt, defocus, astigmatism, coma, spherical aberration, trefoil) and $E$ is sparse/clustered gross sensor corruption (dead pixels, hot spikes, dust/diffraction dropouts up to `25%` of the aperture). Classical Itoh path integration and least-squares Poisson unwrappers fail catastrophically under `E != 0`, propagating global $2\pi$ tear artifacts.
1. Inspect `optifab/` layout, existing C/Python modules, tests, and CI workflow (`.github/workflows/`).
2. Engineer a fast, deterministic **C11 fault-tolerant modulo-phase unwrapper** (plus clean Python binding) combining:
   - **Robust local bivariate jet / median-of-chords gradient estimator** (resistant to up to `25%` dead/spiked/clustered pixels, computing curl-consistent wrapped gradient estimates without propagating spikes),
   - **Exact integer residue / robust cut-rank peeling** separating gross outlier support $\hat{\Omega}_E$ and exact integer wrap counts $\hat{Z} \in \mathbb{Z}^{H\times W}$ from the smooth optical wavefront $\hat{G}$ (Zernike/DCT harmonic projection + integer rounding residual check),
   - **Zero-float exact-$\mathbb{Q}$ algebraic verifier** (`fractions.Fraction` over dyadic/rational wrapped phases on synthetic exact-integer wrap instances) proving exact integer wrap recovery $Z = \hat{Z}$ on clean + sparse-corrupted exact testbeds.
3. Benchmark head-to-head against 3 real baselines (**Itoh 2D path unwrapper**, **DCT least-squares Poisson unwrapper**, and **median-prefiltered Poisson unwrapper**) across realistic optical apertures (`64x64` and `128x128`, multi-mode Zernike aberrations spanning `4pi..16pi` peak-to-valley) at corruption rates `0%, 5%, 10%, 15%, 25%` (both i.i.d. dead/spiked and `3x3` clustered dropouts) plus matched scrambled-phase / out-of-sample nulls (`>= 100` draws). Report exact RMSE (rad), $2\pi$-tear rate, exact integer wrap recovery accuracy, throughput (frames/s & ms/frame), and honest breakdown regime (e.g., Nyquist steep-slope > $\pi$/pixel limit!).

### Part 2 — Crease-Free 2-Chart Hinged $SO(3)$ Optical Alignment (Curing the `0.474` Off-Axis Crease Obstruction)
Prior experiments applying split-reflection relaxation to $SO(3)$ optical mirror alignment achieved a `~20x` accuracy/speed gain on near-axis poses (`0.00208` vs `0.0427`), **but hit a sharp codim-1 off-axis crease obstruction** with residual `0.474` on general large-angle / off-axis poses!
1. Diagnose and prove the exact geometric/topological obstruction (single-chart Cayley/reflection cut-locus singularity near $\theta = \pi$ or sign-flip branching across non-commuting off-axis rotations).
2. Engineer a **crease-free 2-chart hinged Cayley–Rodrigues + Gram-SDP ($\det G_{ijk} \ge 0$) $SO(3)$ alignment kernel** in C11 + exact-$\mathbb{Q}$ verification:
   - Use an explicit $SO(3)$-atlas hinge (primary Cayley chart for $\operatorname{tr}(R) > -1/2$, secondary $\pi$-rotation-shifted chart $R' = R_a R$ with orthogonal axis $a \in \{e_1, e_2, e_3\}$ selected deterministically by maximal diagonal entry $\max_k R_{kk}$ so the active chart ALWAYS stays bounded strictly away from $\theta = \pi$, conditioning $\kappa \le \sqrt{3}$!),
   - Enforce exact orthogonality & chirality ($\det R = +1$, $G = \hat{X}\hat{X}^\top$, $\det G_{ijk} \ge 0$ verified in exact $\mathbb{Q}$ via rational Cayley maps $R(q) = (I-S)(I+S)^{-1}$!),
   - Verify on **`>= 2,000` adversarial $SO(3)$ poses** spanning: (a) near-axis alignment, (b) general Haar-random off-axis poses, (c) antipodal boundary band $\theta \in [\pi - 10^{-6}, \pi]$, and (d) multi-mirror noisy alignment chains. Confirm:
     - Preserves/improves the `>= 10x` on-axis gain,
     - **Completely eliminates the `0.474` off-axis crease** (worst-case Frobenius/geodesic error `< 1e-12` across all `2,000+` noiseless poses, including exact $\theta = \pi$, and strict dominance over single-chart split-reflection and naive Kabsch/SVD under noisy off-axis measurements + matched null!).

## Hard Engineering, Resource & Hygiene Constraints
- **Time & Resource Budget:** Target completion in **12–18 minutes**. CPU-only (`CUDA_VISIBLE_DEVICES=""`), **strictly `< 800 MiB` peak RSS**, `WEIGHTS=0`. Do NOT touch or rebuild heavy Lean/Mathlib trees unless a fast `< 30s` check exists; focus on bulletproof C11 (`-O3 -Wall -Wextra -Werror`, ASan/UBSan clean) + zero-float exact-$\mathbb{Q}$ Python oracles + repo test suite.
- **Verification Discipline (R1–R5):** Independent zero-shared-code verification; test Python under `-I -B`, `-I -O -B`, and `-I -B -W error` (zero bare `assert`s in verification logic).
- **PR & Writing Discipline:**
  - Commit cleanly on `feat/modulo-ksy-optical-phase-so3`, push to `origin`, and open **1 clean PR** on `aska-physical/optifab`.
  - Write PR body & docs in clean, direct technical prose (British spelling where natural, dense causal reasoning, zero hype intros, **ZERO internal IDs** like `B32`, `LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`, **ZERO `[REDACTED_SECRET:unix_home_path]` host paths**, **ZERO secrets**).
- **Required Compact Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B32_TANGENTIAL_OPTIFAB_MODULO_KSY_SO3_DEC12.md` (`<= 35` lines): exact PR URL, commit SHA, Part 1 optical phase-unwrapping table (RMSE, tear rate, integer wrap recovery, ms/frame vs Itoh/Poisson/median at 0..25% corruption + honest Nyquist obstruction), Part 2 crease-free hinged $SO(3)$ max error across `2,000+` poses (including $\theta = \pi$) vs single-chart `0.474` crease, ASan/UBSan & test verdicts, and bare-form takeaway.
