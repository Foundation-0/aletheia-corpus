# ASTRA-98 · Deep SOP-27 Why-Peel, Exact-Operator Analysis & Cross-Pollination: lianglongwu01/fused-mobius-transformer (+ selective-nope-lastkv & zero-fixpoint-banach)

## Strict Rules
- **H4 NON-CLAUDE DOMAIN:** Pure non-Claude ML/geometry/kernel research.
- Ground every claim directly in primary sources:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi453_fused_mobius/MOBIUS_PORTAL_DOSSIER.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi453_fused_mobius/NESTED_LINKS_DAG.json`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi453_fused_mobius/interpose_hits.json`
  - You may also inspect public GitHub repos `lianglongwu01/fused-mobius-transformer`, `lianglongwu01/selective-nope-lastkv`, and `lianglongwu01/zero-fixpoint-banach` (clone to `/dev/shm/astra98_ref_*` and delete before finishing) as well as our local repos/docs under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (read-only reference).

## Core Objectives (SOP-27 Future-Back Inversion + Recursive Why-Peel to Bedrock + Law 5 Exact Operators)
1. **Exact-Operator Geometry & Lie-Group Dissection (Verify in Exact Rational/Symbolic Arithmetic!):**
   - Prove rigorously (and verify symbolically/rationally in a zero-float exact Python script `verify_mobius_operators.py`) the EXACT relationship between:
     (a) The Möbius gyroaddition kernel $M_p(x) = \frac{(1-\|p\|^2)x + 2(1+\langle p,x\rangle)p}{1+2\langle p,x\rangle+\|p\|^2}$ on $S^{D-1}$ (with rescaling $\|x\| = \sqrt{D}$);
     (b) The exact closed-form flow of the **pure Gilbert-damping ODE** $\dot{x} = h - \langle h, x\rangle x$ (equivalently $-x \times (x \times h)$ in $D=3$) on $S^{D-1}$ (is $M_p$ the EXACT step-size-free exponential map of pure damping in $\mathrm{SO}^+(D,1)$? Check the exact sign/factor of $2$ in $p = V\tanh(\gamma\|F\|/(2V))\hat{F}$ vs stereographic boost!);
     (c) **Thomas–Wigner / Gyration Holonomy** (`[Boost, Boost] = Rotation` in $\mathfrak{so}(D,1)$): prove exact formula for $M_p(M_q(x)) = M_{p \oplus q}(\mathrm{gyr}[p,q]x)$ and compare structurally against **associative $SU(2)/SO(D)$ precession** (RoPE / SpinorFlow LLG precession) and **Loxodromic $\mathrm{PSL}(2,\mathbb{C})$** (Loxo-Rel = boost $\circ$ rotation)!
     (d) **Exact Jacobian & Conformal Distortion:** prove $J_{M_p}(x) = \frac{1-\|p\|^2}{1+2\langle p,x\rangle+\|p\|^2} H_{x,p}$ (exact conformal factor times orthogonal Householder/reflection matrix on $T_x S^{D-1}$), exact condition number, exact conformal gradient-norm range $[(1-V)/(1+V), (1+V)/(1-V)]$, and exact **quantization distortion bound** under finite-bit rounding on $S^{D-1}$ (direct relevance to `SiliQuant` / `HoloSphere`!).
2. **SOP-27 Recursive Why-Peel on the Author's Empirical Findings & Negatives:**
   - Peel layer by layer (T1-T4 false-bedrock sieve, stopping at proved bounds):
     - *Why* did ~90% of the 8x length-extrapolation fix come from damped decay bias while Möbius-only still collapsed (`+0.535`)? (Attractor/rank-1 collapse of pure hyperbolic boosts vs phase-preserving elliptic/loxodromic operators?)
     - *Why* did "Möbius kills outliers" fail, and why did `50+50` warm unrolling fail vs `R=1`?
     - *Why* does the fused Triton kernel get its exact speed/VRAM profile, and what is the **true architectural bottleneck** if you stand in the solved future (Future-Back Inversion) and look back at `RMSNorm + RoPE` vs `Möbius + Damped NoPE` vs `SpinorFlow LLG-BAOAB` vs `Loxo-Rel`?
   - Check the two Triton kernels in `fused-mobius-transformer` for ANY mathematical bugs, subtle normalization mismatches (`||x|| = sqrt(D)` vs unit sphere `S^{D-1}`!), backward-pass gradient bugs, or precision traps!
3. **Sibling Portals Audit (`SOP-10`):**
   - Inspect `lianglongwu01/selective-nope-lastkv` (fused ragged Triton KV kernel, 17.4x KV cut) and `lianglongwu01/zero-fixpoint-banach` (spectral contraction + Lean draft): identify concrete mathematical/kernel gems, bugs/gaps (e.g. uncompiled Lean proof, KV selection bias, contraction factor bounds), and exact-operator convergences with our `SiliKernels` (`kernels#103`, `SPANCONF-32`), `Weft`, `SpinorFlow` (adaptive-K fixed-point settling), and `math0`.
4. **Concrete High-EV Synthesis & Falsifiable Experiment Proposals (No Fluff):**
   - Produce at most 3 razor-sharp, falsifiable architectural/kernel/quantization hypotheses (each with exact bare operator, exact null/control, hard numeric kill gate, and whether it merits a small-scale GPU check on our RTX 4060 8 GB or a clean contribution/issue for `evaccorp/spinorflow` or `lianglongwu01`!).

## Deliverables (Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi453_fused_mobius/astra98_whypeel_convergence/`)
1. `ASTRA98_MOBIUS_WHYPEEL_REPORT.md` — rigorous exact derivations, kernel/code bug audit, SOP-27 Why-peel tree, sibling repo audit, and 3 steelmanned falsifiable experiment/convergence proposals.
2. `verify_mobius_operators.py` — independent exact-arithmetic (`int`, `fractions.Fraction`, `math.isqrt`, stdlib only; zero floats, zero bare `assert`s) verifier proving all algebraic identities (sphere preservation, exact conformal Jacobian orthogonality & scaling bounds, Thomas-Wigner gyration non-associativity identity, exact Lorentz $\mathrm{SO}^+(D,1)$ matrix isomorphism, pure-damping flow limit, and quantization distortion bounds).
3. Run `verify_mobius_operators.py` under all three isolated modes with `PYTHONDONTWRITEBYTECODE=1`:
   - `python3 -I -B verify_mobius_operators.py`
   - `python3 -I -O -B verify_mobius_operators.py`
   - `python3 -I -B -W error verify_mobius_operators.py`
   Confirm byte-identical stdout, empty stderr, and `PYCACHE=0`. Clean up any `/dev/shm/astra98_ref_*` clones.
4. Write a concise `<= 25`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi453_fused_mobius/ASTRA98_MOBIUS_RECEIPT.md`.
