# Strike O-1 (`K-12` Biology / Structural Molecular Geometry): Parity-Odd Rational `Spin(3)` / `U - 3P` Chirality Invariants vs. `SO(3)`-Averaged Flow & HKL `U - 4P` Error Control

You are executing an original, **100% clean-room**, CPU-only mathematical biophysics & molecular-geometry study in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/bio_chirality_avgflow_u3p/`

## Clean-Room & Licensing Guard (NON-NEGOTIABLE)
- **ZERO copied code** from any external proprietary or custom-licensed repository (in particular, do NOT copy any source from `nvidia-bionemo/avgflow` or `NVIDIA/cuEquivariance`). Derive every formula, test cloud, exact rational invariant, and float64 comparison from first principles in pure Python!
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/opus73_spin3_chirality_homology/MANUSCRIPT.md` and `verify_spin3_homology.py` strictly as mathematical reference for the proved exact-rational `Spin(3)` Wigner $D^\ell(q)$ (`\ell = 1..4`) and `U - 3P` vs Harris–Kamien–Lubensky (`cond-mat/9901174` eq. 16) `U - 4P` theorems, then implement your biomolecular study cleanly with independent verification!
- CPU-only (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, zero bare `assert`s, zero internal IDs (`LPI-*`, `SOP-*`, `ASTRA-*`, `OPUS-*`, `AUDIT-*`, `EXP-*`, `CS-*`, `K-*`) or `/home/<user>` paths or model/vendor names inside the study directory, `PYCACHE=0`.

## Scientific Hypothesis & Preregistered 3-Arm Exact-Operator Experiment
Parity-even $SO(3)$-averaged descriptors and pairwise-distance flow-matching models are mathematically blind to 3D molecular chirality ($X \mapsto -X$, i.e. $O(3) \setminus SO(3)$ inversion separating L- vs D-enantiomers), while floating-point axis-angle rotation charts exhibit removable singularities / NaN gradients near the identity rotation $q = (1,0,0,0)$. Meanwhile, the published quartic chirality invariant in Harris–Kamien–Lubensky (`cond-mat/9901174` eq. 16) contains an algebraic coefficient error ($U - 4P$ instead of the exact $U - 3P$).

Construct a complete, exact-rational (`fractions.Fraction` / `int`, zero float in the exact core!) + controlled float64 numerical-stability comparison across canonical and synthetic chiral biomolecular point clouds:
- **Test Cloud Families (Exact Rational Coordinates + Mirror Pairs $(X, -X)$ + Achiral Controls):**
  1. **Tetrahedral L/D-amino-acid $C_\alpha$ neighborhoods ($n = 4$, labeled & unlabeled):** Asymmetric chiral amino-acid tetrahedra (representing $N, C_\alpha, C, C_\beta$ / distinct side-chain weights and unlabeled 4-point irregular chiral tetrahedra) + planar/reflection-symmetric achiral 4-point controls (e.g. glycine-like mirror-symmetric configuration).
  2. **Helical backbone fragments (right-handed $\alpha$-helix vs left-handed mirror helix, $n = 6, 8, 12$):** Rational-coordinate discrete helical backbones testing multi-residue handedness + achiral zig-zag/planar ribbon controls.
  3. **12-point symmetric chiral clusters & HKL discrepancy family:** The `(1,2,3)` and `(1,2,4)` 12-point chiral cloud family (`U - 3P` yields `-49` and `21`; HKL eq. 16 `U - 4P` yields `-98` and `-63`) plus additional rational `(a,b,c)` chiral clusters testing sign-inversion / ratio failure of `U - 4P`!
  4. **Exact degree-threshold witness clouds:** Fixed-origin minimal odd degree `7` (confirming all permutation-invariant parity-odd polynomial invariants of odd degrees `1, 3, 5` vanish identically on every unlabeled cloud, while degree `7` separates chiral mirror pairs) AND centered/translation-invariant minimal odd degree `9` (confirming odd degrees `1, 3, 5, 7` vanish identically on centered clouds while degree `9` separates chiral mirror pairs) + verified achiral 3-point example!

- **Three Preregistered Arms (Pure Python exact `Fraction` core + isolated clean-room float64 flow-velocity / identity-rotation stability probe):**
  1. **Arm A — Parity-Even / Pairwise-Distance $SO(3)$-Averaged Flow Baseline:**
     - Constructs an $SO(3)$-averaged flow matching descriptor / conditional score built strictly from pairwise distances $\|x_i - x_j\|^2$ and parity-even spherical multipoles (or odd-degree invariants strictly below the `7` / `9` threshold).
     - Proves mathematically & empirically: identically `0` mirror separation (`score(-X) == score(X)` to exact `0/1` in `Fraction` and `0.0` in float64) -> **`50.0%` (chance) L/D enantiomer discrimination** across all chiral pairs, zero coordinate leakage!
  2. **Arm B — Zero-Sqrt Rational `Spin(3)` $D^\ell(q)$ + Minimal Parity-Odd & Exact `U - 3P` Channel:**
     - Uses zero-square-root rational Wigner $D^\ell(q)$ matrices ($\ell = 1..4$, homogeneous degree $2\ell$ in unit quaternion $q = (w,x,y,z)$ with exact Cayley/Padé chart on $[0, 3/4]$ having bounded denominators $\ge 2/5, 3/14$) + minimal degree-7 (fixed origin) / degree-9 (centered) permutation-invariant pseudoscalar + exact 12-point **`U - 3P`** quartic chirality invariant.
     - Proves mathematically & empirically:
       - Exact $SO(3)$ equivariance/invariance: $I(R(q) X) = I(X)$ with **exact `0/1` error** across rational $SO(3)$ rotations (including identity $q = (1,0,0,0)$ and rational non-axis rotations with denominators $1, 25, 49, 81$)!
       - Exact parity-odd sign flip: $I(-X) = -I(X) \ne 0$ -> **`100.0%` exact L/D enantiomer separation** across all chiral pairs AND exact `0/1` on every achiral control!
       - Clean-room float64 identity-rotation stability probe: directly compare naive axis-angle `acos((tr(R)-1)/2) / sin(theta)` vs rational quaternion/Cayley $D^\ell(q)$ at $\theta \in \{0, 10^{-15}, 10^{-12}, 10^{-8}, 10^{-4}\}$ radians — quantify exact NaN/Inf/loss-of-precision failure in naive axis-angle vs **0 NaN / 0 Inf / `< 1e-14` error** for rational quaternion $D^\ell(q)$!
  3. **Arm C — HKL Equation 16 (`U - 4P`) Error Control:**
     - Evaluates Harris–Kamien–Lubensky eq. 16's `U - 4P` alongside exact `U - 3P` across the `(1,2,3)`, `(1,2,4)` and broader rational `(a,b,c)` chiral cluster family: proves exact mismatch (`-49, 21` vs `-98, -63`, no constant rescaling reconciles them, AND exhibits exact rational clusters where `U - 4P` even has the **OPPOSITE SIGN** to the true $SO(3)$-averaged chirality invariant `U - 3P` — check explicitly whether sign flip happens for `(1,2,4)`: `+21` vs `-63`! YES!! `+21 > 0` vs `-63 < 0` is an EXACT **OPPOSITE-SIGN** chirality inversion on `(1,2,4)`!! Highlight and verify this!).

- **Kill Gates (Preregistered):**
  - **KG-1:** Kill parity-obstruction claim if Arm A separates ANY mirror-image enantiomer pair above chance without leaking coordinates.
  - **KG-2:** Kill Arm B promotion if ANY rational rotation gives nonzero equivariance error (`!= 0/1`), if identity rotation $q = (1,0,0,0)$ produces ANY NaN/Inf, if ANY achiral control scores nonzero, or if ANY chiral test pair fails exact sign separation.
  - **KG-3:** Kill Arm C discrepancy claim if ANY nonzero constant $c \in \mathbb{Q}^\times$ makes $c(U - 4P) = U - 3P$ across `(1,2,3)` and `(1,2,4)`.

## Mandatory Anti-Self-Seal R4 Verification Suite (Built In From Day 0!)
Create inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/bio_chirality_avgflow_u3p/`:
1. `bio_chirality_certificates.json` (exact rational strings `"p/q"` + integer counts + float64 stability telemetry separated clearly into its own section)
2. `verify_bio_chirality.py` (exact `Fraction`/`int` core with ZERO float/complex in exact checks + isolated float64 identity-rotation stability check + template-bound prose verification for `MANUSCRIPT.md` & `STUDY_REPORT.md`)
3. `independent_checks.py` (100% zero-shared-code independent recomputation of all exact invariants, `U - 3P` vs `U - 4P` sign flip `+21` vs `-63`, equivariance checks, and enantiomer separation counts)
4. `mutate_bio_chirality.py` (comprehensive data + source-logic + fresh-write refusal mutations, `0` survivors / `0` misattributions / `0` exception-only)
5. `run_r4.py` (`--write --jobs 2` and `--check --jobs 2`, 3 Python modes `-I -B` / `-I -O -B` / `-I -B -W error` byte-identical, AST-folded cleanliness check across all tracked files including `R4_RECEIPT.json`, atomic seal staging, `PYCACHE=0`)
6. `MANUSCRIPT.md` & `STUDY_REPORT.md` (strict honest novelty tags `N0` for known $SO(3)$ parity blindness & HKL mechanisms vs `N1_prov` for the biomolecular exact-rational bridge, opposite-sign `U - 3P` vs `U - 4P` failure on `(1,2,4)`, and singularity-free rational `D^l(q)` stability comparison; zero internal IDs, zero em/en dashes!)
7. `R4_RECEIPT.json` & `SHA256SUMS.txt`

## Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/bio_chirality_avgflow_u3p_RECEIPT.md` (outside the study dir) summarizing Arm A / B / C exact results, kill-gate verdicts, pinned R4 counts, independent replay output, cleanliness check, and full `SHA256SUMS.txt`.
