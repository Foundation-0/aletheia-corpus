# SOP-25 x SOP-27 Recursive Why-Peeling & T1-T4 False-Bedrock Sieve: `LPI-245` Iterated Incentre-Lattice Subdivision

You are running an independent, exact-oracle `SOP-25 x SOP-27` recursive Why-Peeling and 4-test false-bedrock sieve (`T1` prototype/bug split, `T2` basis/metric/representation swap, `T3` dual/quotient/inversion flip, `T4` explicit true-bedrock certificate) on the public report:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi245_incentre_fractal/REPORT_LPI245_ITERATED_INCENTRE_FRACTAL.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi245_incentre_fractal/verify_lpi245_incentre_fractal.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi245_incentre_fractal/lpi245_results.json`

## Hard Rules
- Strictly public workspace ONLY. Do NOT read `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]` or `[REDACTED_SECRET:private_org_ref]/`.
- Zero bare `assert`s; pass 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on any exact verification script you write (`scratch/lpi245_incentre_fractal/verify_sop27_peel_lpi245.py`).
- Zero em dashes (`—`) anywhere in your markdown output.
- Do NOT write model weights (`WEIGHTS=0`).
- Every surprise must be peeled down to `T1`/`T2`/`T3`/`T4` with an explicit exact algebraic or `fractions.Fraction` / `SymPy` certificate, OR tagged `FALSE_BEDROCK_SUSPECT` if no `T4` proof exists.

## Surprises & Walls to Peel Recursively (Layers 1 -> Bedrock)

1. **Surprise A (Dense Edges vs Permanent Vertex-Free Holes / Merge 2 Falsification):**
   - Edges reach closure dimension 2 with ink `Theta(2^k)`, yet vertices leave permanent holes (forcing a positive covering-radius floor on `S^2` and losing to Fibonacci).
   - Peel: Is this `T4` structural to ANY pure interior stellar 1->3 subdivision (because old edges are never split, so every edge's tubular neighborhood / opposite-angle collapse prevents vertex penetration, or specifically which geometric invariant traps vertices)?
   - Test `T2`/`T3` repair: What minimal edge-splitting rule (e.g., incentre + longest-edge midpoint bisection, or incentre + incircle touchpoint `D,E,F` 1->4 split!) eliminates permanent vertex holes, and what happens to (i) dyadic `pi`-rationality of angles, (ii) diagonal-`L_II` Schur sparsity, and (iii) spherical covering radius vs Fibonacci? Verify numerically/exactly!

2. **Surprise B (Exact Cotangent Stiffness Invariance Under Schur Condensation):**
   - `REPORT_LPI245` reports that cotangent stiffness is invariant under Schur condensation of the incentre `I`, whereas unit-bar conductance grows as `1 + 2 (5/3)^k`.
   - Peel (`T2` invariance check!): Does flat-2D cotangent Schur invariance depend on the **incentre** specifically, or is it an EXACT `T4` identity for **ANY interior point `P` inside any flat triangle** (because affine functions are harmonic, so minimizing Dirichlet energy over `u(P)` recovers the exact affine interpolant, hence the exact same Dirichlet quadratic form on the 3 boundary vertices)?
   - Prove algebraically (exact symbolic / `Fraction` check for arbitrary interior point `P` vs incentre `I`!), AND test what breaks on (i) **curved `S^2` spherical triangles** (non-zero Gaussian curvature defect!) and (ii) **unit-bar unweighted graphs** (`5/3` factor)!

3. **Surprise C (Four-Point Squared-Resistance Tripod Sign Flip at `k = 2`):**
   - `REPORT_LPI245` reports that the squared-resistance tripod test changes sign at `k = 2` on the hub and three first dots.
   - Peel: Extract the exact rational numbers (`Fraction`) for `k = 0, 1, 2, 3, 4` under BOTH unit-bar conductance and cotangent conductance (`T2` metric swap!). Is the sign flip a genuine topological cycle-curvature transition (`T4`) or a unit-bar metric artifact (`T2`)? Check against our `SignedDefect` / `Tripod` invariant (`continuum` metric convention).

4. **Surprise D (Count-vs-Area Measure Bifurcation + 3D Dihedral `T4` Break + `d+1 = 2^m` Binary Addressing):**
   - Peel why count measure locks at `E[max] = 2/3` (`120 deg`) while area measure collapses to the degenerate boundary (`135 deg` / `0 deg`), and prove the exact mechanism (`sin(pi x_i)` Jacobian weighting on the Sierpinski gasket!).
   - Peel the 3D dihedral `T4` break (`cos theta = -2/3` on `T_24` vs `d+1 = 2^m` Kleetope addressing at `d = 3, 7, 15, 63`): what does `d = 63` (`S^63`) Kleetope addressing actually give or fail to give for sparse neural/diffusion indexing (`Tidepool` / `interp` / `quant`)?

## Required Deliverables
1. Verification script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi245_incentre_fractal/verify_sop27_peel_lpi245.py` (R4 3-mode parity PASS, `0` bare asserts).
2. Full peel report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi245_incentre_fractal/SOP27_WHY_PEEL_LPI245_ITERATED_INCENTRE_FRACTAL.md` (with explicit Layer-by-Layer peel table, `T1`/`T2`/`T3`/`T4` verdict per surprise, exact rational/symbolic certificates, minimal repairs, and ML/Tidepool transfer verdicts; ZERO em dashes).
3. Compact receipt (`<=12L`) written to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi245_incentre_fractal/RECEIPT_SOP27_PEEL_LPI245.md` with SHA-256 hashes and R4 parity status.
