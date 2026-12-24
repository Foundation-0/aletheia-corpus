FAST, LASER-FOCUSED EXACT-$\mathbb{Z}/\mathbb{Q}$ PHYSICS TOMOGRAPHY — Build, certify, and audit a standalone exact-$\mathbb{Z}/\mathbb{Q}$ verifier for **`P653` (`TopoPhotonics`, `aska-physical/optifab` pillar)** and **`P654` (`[REDACTED_EXCLUDED:recon_ref]-Bench` Maxwell 5-charge `18 > 16` equilibria, `Foundation-0/point-charges` pillar)** in `$HOME/Projects/expedition/scratch/p653_p654_optifab_maxwell5`!

Working directory: `$HOME/Projects/expedition/scratch/p653_p654_optifab_maxwell5`

Step 1 (FAST targeted read — DO NOT read unrelated sections!):
1. Run `rg -n "P653|P654|TopoPhotonics|Maxwell|[REDACTED_EXCLUDED:recon_ref]" "$HOME/Projects/expedition/scratch/FINDINGS_ALPHAXIV_PULSE9_DEC15.md"` and read ONLY the `P653` and `P654` sections (plus any exact data/script paths cited inside those two sections!).

Step 2 (Build & Run `verify_p653_p654.py` — ZERO Floats, ZERO Bare `assert`s!):
1. **`P653` (`TopoPhotonics` -> `OptiFab` Exact Algebraic Core):**
   - Certify over exact `fractions.Fraction` / `int`:
     - Unimodular $2\times 2$ photonic transfer matrices ($\det M = 1$) across topological SSH / photonic crystal unit cells, exact trace-map band-gap vs passband separation ($|\operatorname{tr} M| > 2$ vs $|\operatorname{tr} M| \le 2$),
     - Exact chiral symmetry ($\sigma_z H \sigma_z = -H$), topological transition boundary ($t_1 = t_2$), exact edge zero-mode exponential decay ratio $(-t_1/t_2)^n$ for $t_1 < t_2$ vs non-normalizable blowup for $t_1 > t_2$, and matched-null symmetry-breaking perturbations!
2. **`P654` (`[REDACTED_EXCLUDED:recon_ref]-Bench` Maxwell 5-Charge `18 > 16` Equilibria -> `point-charges` Exact Algebraic Core):**
   - Extract the exact 5-charge Maxwell configuration (or construct/verify the exact symmetric 3D / planar 5-charge counterexample cited in `P654` — e.g. square-pyramid / trigonal-bipyramid / regular-polygon-plus-center Maxwell 5-charge configuration with exact rational coordinates & charges!) and certify in exact `fractions.Fraction` / Sturm / exact-interval arithmetic:
     - Strictly `> 16` (specifically `18`!) distinct isolated electrostatic equilibria (breaking the naive $(n-1)^2 = 16$ heuristic!), with explicit rational sign-change / interval-isolation brackets proving every root is distinct and non-degenerate!
     - Exact Earnshaw harmonic-Laplacian identity ($\operatorname{tr} H(\Phi) = 0$) at every equilibrium point (indefinite saddle, zero local extrema),
     - Explicit matched-null configuration achieving $\le 16$ equilibria!
3. **Pass ALL Verification Gates & Clean Dotfiles:**
   - Emit deterministic sorted-key JSON cert `P653_P654_CERT.json` with SHA-256.
   - Verify `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> byte-identical & `FAILURES=0`.
   - Remove any hidden sandbox dotfiles (`.mcp.json`, `.claude`, `.muse`, `.agents`, etc.) BEFORE running `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/expedition/scratch/p653_p654_optifab_maxwell5"` -> MUST `PASS`!
4. **Write Receipt to BOTH paths:**
   - `$HOME/Projects/expedition/scratch/p653_p654_optifab_maxwell5_receipt.txt`
   - `./p653_p654_optifab_maxwell5_receipt.txt`
   with fields (`<=15` lines): `CHECKS=`, `FAILURES=0`, `CERT_SHA256=`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`, `P653_OPTIFAB_VERDICT=`, `P654_MAXWELL5_VERDICT=`, `LEAN_OPTIFAB_TARGET=`, `LEAN_POINT_CHARGES_TARGET=`, `VERDICT=`.
