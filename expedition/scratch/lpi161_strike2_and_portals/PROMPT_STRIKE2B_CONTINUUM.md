# LPI-161 Strike #2B: Continuum & Physics False-Bedrock Resurrections (#1 Krawczyk, #3 Matrix Diffusion)

## Mission
Execute rigorous exact-Q verification + structural theorem certification for the two Continuum / Physics False-Bedrock Resurrections from `LPI-160`:
- **FB-01 (Interval Krawczyk Interior Certificate):** `cartography/CONVERGENCE_WEAVES.md:L934` (`all 16^2–64^2 grids pass, interior fails` -> peel to exact interval-arithmetic **Krawczyk operator** `K(Y) = y_0 - C f(y_0) + (I - C J(Y))(Y - y_0) subseteq int(Y)` guaranteeing unique zero / non-vanishing / rigorous interior closure!).
- **FB-03 (Matrix Diffusion Turing Symmetry Breaking):** `cartography/frontier_portals.md:L2185` (`equal scalar diffusion cannot break symmetry` -> peel to **anisotropic / cross-diffusion matrix** `det(J - q D) = (4q - 1)(q - 1) < 0` on `q in (1/4, 1)` for `J = [[2, 1], [-7, -3]]`, `D = diag(1, 4)`, plus exact general `2x2` & `nxn` rational characterization of the Turing instability band, trace/det conditions, and exact critical wavenumber `q_*` & minimum diffusion ratio `d_2/d_1`!).

## First Step (Inspect Exact Context)
1. Read entries `#1` and `#3` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi160_false_bedrock_audit/FALSE_BEDROCK_CANDIDATES.json`.
2. Inspect `cartography/CONVERGENCE_WEAVES.md` around `L934` and `cartography/frontier_portals.md` around `L2185` (plus any linked files in `scratch/` or `Foundation-0/continuum` / `Foundation-0/physics0` / `Foundation-0/point-charges`) to locate the exact system `f(y) = 0` from `#1` and the exact reaction-diffusion portal from `#3`!

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/continuum_resurrections/`)
1. `verify_fb01_krawczyk_cert.py` — pure exact `fractions.Fraction` interval arithmetic (`Interval(lo, hi)` with exact rational endpoints, ZERO float rounding leaks!) implementing the Krawczyk operator `K(Y) subseteq int(Y)` on the exact problem from `CONVERGENCE_WEAVES.md:L934` (plus matched negative controls: singular/non-contracting boxes MUST be rejected!). Certify honestly whether Krawczyk closes the interior gap or identifies an exact true-bedrock bifurcation/singularity!
2. `verify_fb03_matrix_diffusion.py` — exact `fractions.Fraction` oracle verifying:
   - Exact `J = [[2,1],[-7,-3]]`, `D = diag(1,4)` (`tr(J) = -1 < 0`, `det(J) = 1 > 0` so homogeneous equilibrium is strictly stable, yet `det(J - qD) = 4q^2 - 5q + 1 = (4q-1)(q-1) < 0` for all `q in (1/4, 1)` with exact minimum `-9/16` at `q_* = 5/8`!).
   - Exact necessary & sufficient **sharp Turing diffusion-ratio theorem** in `Q`: for any stable `2x2` Jacobian `J` with `a > 0, d < 0, tr(J) < 0, det(J) > 0`, prove & verify the exact minimum ratio `rho_* = (d_2/d_1)_min = ((sqrt(det J) + sqrt(-bc))/a)^2` (and rational exact form `a d_2 + d d_1 > 2 sqrt(d_1 d_2 det J)`), plus **cross-diffusion (`D` non-diagonal)** extension where even `d_1 = d_2` breaks symmetry via off-diagonal skew/symmetric coupling, plus exact connection to our **Regime-I/II/III inertia phase boundary** (`LPI-158` `continuum#88`!).
   - Include negative controls (`D = c I` equal scalar diffusion NEVER breaks symmetry for any `q >= 0` when `tr(J) < 0, det(J) > 0`: exact proof `det(J - q c I) = (q c)^2 - q c tr(J) + det(J) > 0`!).
3. Run BOTH scripts under **`3x R4`** (`-I -B`, `-I -O -B`, `-I -B -W error`, **0 bare `assert`s**!).
4. Write `REPORT_STRIKE2B_CONTINUUM.md` (full math + Law-4 honesty + 4-Test False-Bedrock Sieve) and `SUMMARY_STRIKE2B_CONTINUUM.md` (strictly `<= 30L`: exact verified theorems, numbers, honest kills/boundaries, and PR readiness for `Foundation-0/continuum` / `Foundation-0/math0`).
