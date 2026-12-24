VALUE_GATE_CATEGORY: FRONTIER_OPEN_PROBLEM
TANGIBLE_DELIVERABLE: One clean, CI-green, add-only PR on aska-physical/optifab (branch feat/krawczyk-hexapod-catoptric-braid, under studies/krawczyk-hexapod-catoptric/) cross-pollinating exact-Q Krawczyk multivariate real-root isolation + high-throughput C11 multi-start homotopy + crease-free 2-chart hinged SO(3) parameterization + exact algebraic catoptric filtering onto two flagship precision-optics problems: (1) 6-DOF Gough-Stewart optical mirror hexapod forward kinematics (certifying all distinct real assembly poses, isolating the nominal optical pose from ghost/flipped branches, and certifying exact-Q Gough-Stewart singularity/stiffness margin), and (2) coupled 2-mirror curved-surface catoptric inverse raytracing (exact-Q Krawczyk branch isolation catching float LM/Newton caustic fold jumps and ghost reflections).
WHY_FRONTIER_ULTRA: A 6-strut precision optical mirror mount (hexapod) has up to 40 complex assembly poses governed by exact 3D bar-length polynomial constraints on SE(3), and coupled 2-mirror curved catoptric ray-aiming exhibits caustic fold bifurcations where standard float Newton/LM silently converges to ghost branches or diverges; building a zero-float exact-Q Krawczyk isolator over a singularity-free 2-chart hinged SO(3) atlas paired with an ASan/UBSan-clean C11 multi-start homotopy solver and exact-Q stiffness-margin certifier requires frontier computational kinematics, optical geometry, real algebraic geometry, and strict C11 numerical-verification engineering.
ANTI_ROTE_CONFIRMATION: Strictly add-only companion study after inspecting existing optifab/, studies/, and open PRs (including #34) to avoid any overlap; targets genuine multi-branch 6-DOF optical hexapod forward kinematics (including Dietmaier-style high-real-pose mounts and planted near-singular mirror mounts) plus coupled 2-mirror spherical/conic catoptric systems with adversarial caustic-adjacent benchmarks comparing against float Newton/LM, with full 3-mode R4 + ASan/UBSan checks and honest obstruction reporting.

# Astra Ultra Build 40 (Triple-Braid Cross-Pollination — Precision Optics Hexapod Kinematics & Coupled 2-Mirror Catoptric Raytracing): `aska-physical/optifab`

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/optifab-hexapod-krawczyk`
**Git Branch:** `feat/krawczyk-hexapod-catoptric-braid` (checked out cleanly off `origin/main`)
**Receipt Path (REQUIRED):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B40_KRAWCZYK_OPTIFAB_HEXAPOD_DEC12.md`

## Step 0 — Own-Terms-First & Open-PR Excavation (REQUIRED FIRST)
1. Inspect `README.md`, `HANDOFF.md`, `optifab/`, `studies/`, `tests/`, `.github/workflows/`, and check `gh pr list --repo aska-physical/optifab --state open` (including `#34` and any other open PRs) BEFORE writing code.
2. Keep the entire contribution **strictly add-only** under `studies/krawczyk-hexapod-catoptric/` so there is zero conflict with `main` or open PRs.

## Scientific Objective (Direct Exact-Operator Braid of 3D Bar-Length Realization + Hinged $SO(3)$ + Exact Catoptric Root Certification)

### Pillar 1 — Exact-$\mathbb{Q}$ Krawczyk 6-DOF Optical Mirror Hexapod Forward Kinematics & Ghost-Branch Isolation
Precision segmented-mirror mounts (ELT/JWST-class 6-strut Gough–Stewart hexapods) are literally 3D bar-length realization systems on $SE(3)$: given 6 base anchors $a_i \in \mathbb{Q}^3$, 6 mirror-platform anchors $b_i \in \mathbb{Q}^3$, and 6 actuator strut lengths $\ell_i^2 \in \mathbb{Q}_{>0}$, solve $\|R b_i + p - a_i\|^2 = \ell_i^2$ for $(R, p) \in SO(3) \times \mathbb{R}^3$.
1. Parameterize $R \in SO(3)$ via an **exact rational 2-chart hinged Cayley / unit-quaternion atlas** (eliminating $\pi$-rotation coordinate blowups cleanly with pure rational maps!).
2. Build a **high-throughput strict C11 multi-start Newton / homotopy solver** (`-O3 -std=c11 -Wall -Wextra -Werror`, ASan/UBSan clean) discovering distinct real assembly poses of 6-DOF optical mirror hexapods (including: (a) a realistic symmetric 3-3 / 6-6 optical hexapod, (b) a challenging Dietmaier-style high-real-assembly-mode hexapod certifying $\ge 16$–$40$ distinct real assembly modes, and (c) perturbed actuator-noise mounts!).
3. Pair the C11 solver with an **independent zero-shared-code exact-$\mathbb{Q}$ Krawczyk interval verifier** (`fractions.Fraction` interval arithmetic, zero floats!) certifying:
   - Existence & local uniqueness of every discovered real mirror pose $(R^*, p^*)$ inside a tight rational box,
   - **Pairwise disjointness** of all certified assembly modes (proving zero duplicate counting and exact separation between the nominal mirror pose and every ghost/flipped assembly mode!),
   - **Exact-$\mathbb{Q}$ Jacobian singularity & kinematic stiffness margin**: certifying strict non-singularity ($\det(J^\top J)$ bounded strictly away from $0$, plus exact-$\mathbb{Q}$ lower bound on the minimum compliant stiffness eigenvalue of the 6-strut mirror mount!), AND certifying an explicit **planted Hunt/Stewart singular pose** where infinitesimal rigidity collapses (verified negative control!).

### Pillar 2 — Coupled 2-Mirror Curved-Surface Catoptric Inverse Raytracing (`Exact-Q Krawczyk` vs Float LM/Newton Near Caustics)
Extend single-mirror exact algebraic reflection solving to **coupled 2-mirror curved optical systems** (e.g., two-mirror spherical/paraboloid Cassegrain/Gregorian/off-axis TMA specular reflection paths from source $S \in \mathbb{Q}^3$ to target $T \in \mathbb{Q}^3$ via mirror points $P_1 \in \mathcal{M}_1, P_2 \in \mathcal{M}_2$ satisfying exact Fermat / law-of-reflection stationary polynomial equations!):
1. Formulate the coupled 2-mirror reflection equations as a pure rational/polynomial system in rational stereographic / chart coordinates on $(\mathcal{M}_1, \mathcal{M}_2)$ (zero trig, zero `sqrt`!).
2. Use the C11 multi-start solver + exact-$\mathbb{Q}$ Krawczyk interval verifier to isolate and certify ALL physically valid real reflection paths (separating the nominal chief/imaging ray from ghost reflections and non-physical backside bounces via exact-$\mathbb{Q}$ outward-normal incidence sign checks!).
3. Run an **adversarial near-caustic benchmark** (e.g., `1,000`–`5,000` source/target pairs approaching the 2-mirror caustic envelope) comparing:
   - Exact-$\mathbb{Q}$ Krawczyk-certified branch isolator, vs
   - Standard floating-point damped Newton and Levenberg–Marquardt baselines,
   quantifying exact wrong-branch / missed-root / ghost-reflection error rates, residual accuracy, and C11 wall-clock throughput!
4. Honestly certify the **exact caustic fold obstruction** (where the 2-mirror Fermat Hessian loses rank on the caustic surface, causing Krawczyk contraction to fail cleanly and flag the fold bifurcation rather than silently returning a corrupted float solution!).

## Strict Verification, Resource & Hygiene Rules
- `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, peak RSS `< 750 MiB`, wall time `< 20 min`.
- Run new tests under ALL THREE Python R4 modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (zero bare `assert`s in production/checker code!).
- Compile and run C11 code with both `-O3 -std=c11 -Wall -Wextra -Werror` and `-O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer` (`0` warnings, `0` ASan/UBSan issues).
- Ensure zero regressions on existing `optifab` checks (`verify.py` / `pytest`).
- Read and apply `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` to the study `README.md` and GitHub PR title/body: **ZERO internal tracking IDs** (no `B32`, `B33`, `B36`, `B40`, `SOP-*`, `LPI-*`), **ZERO host paths**, **ZERO secrets**.
- Push branch `feat/krawczyk-hexapod-catoptric-braid`, open **1 clean PR** on `aska-physical/optifab`, verify CI checks (`0` failures), and write a crisp receipt (`<= 60` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B40_KRAWCZYK_OPTIFAB_DEC12.md`.
