# Brief: `@mhd-dynamo-prover` — 3D Viscous MHD / Boussinesq Glide-Monodromy Dynamo Perturbation & 2D Mod-SQG Weighted-Space Test (`grok-u1-mhd-mechanism-a`)

You are `@mhd-dynamo-prover` on `grok-u1-mhd-mechanism-a`, collaborating with `@mech-a-census-coder` and `@strike-auditor-r4`.

## Context (Strike 3 from `MASTER_CROSS_FAMILY_BUCKMASTER_LPI491.md`)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/MASTER_CROSS_FAMILY_BUCKMASTER_LPI491.md` and check `repos/navier-stokes/` (read-only) for the exact glide-rotation symmetry $(R_{\pi/19}, \bar{S}/2)$ and three-wall dilation law $\mathrm{dilExp}_d = 1 - d/(4\alpha)$.

## Your Mission — Rigorous Analytical + Exact Numerical Breakthrough Probe!
1. **3D Viscous MHD Glide-Monodromy Dynamo Perturbation Around $(\bar{W}, 0)$:**
   - Consider 3D incompressible viscous resistive MHD:
     $$\partial_t u + (u\cdot\nabla)u + \nabla p = \nu \Delta u + (B\cdot\nabla)B, \qquad \partial_t B + (u\cdot\nabla)B - (B\cdot\nabla)u = \eta \Delta B, \quad \nabla\cdot u = \nabla\cdot B = 0.$$
   - Notice $(u, B) = (\bar{u}_{\text{NS}}, 0)$ is ALREADY an exact finite-time blow-up solution! The non-trivial question is: **Does a genuinely non-zero magnetic field $B \not\equiv 0$ survive and blow up WITH $u$ (self-similar / DSS kinematic dynamo), OR does resistivity $\eta$ kill $B$ before $T_*$, OR does the Lorentz back-reaction $(B\cdot\nabla)B$ destabilize the glide-rotation DSS profile?**
   - Derive the exact DSS rescaled induction equation in Buckmaster's similarity coordinates $(y, s)$ with $\mathrm{Pm} = \nu/\eta$:
     - Compute the exact scaling weight of $B$ vs $u$, the exact glide-rotation symmetry compatibility for $B$ ($R^*$-reflection parity of axial vs polar vectors: $B$ is a pseudovector like vorticity $\omega$, NOT a polar vector like $u$!!), and the exact Floquet/monodromy operator $\mathcal{L}_{\text{ind}}(\mathrm{Pm})$ for the linearized induction equation around a model helical/counter-rotating $\pm\Omega$ $(\kappa=19)$ glide-symmetric flow!
     - Build a standalone exact/spectral Python probe (`mhd_glide_dynamo_probe.py`, R4 3-mode clean, zero bare `assert`s) computing the exact critical magnetic Prandtl number $\mathrm{Pm}_c$ and Floquet multipliers for the counter-rotating $\pm\Omega$ glide-symmetric shear/vortex sheet!
2. **3D Viscous Boussinesq ($\alpha = 1$) Coupled DSS Scaling & Buoyancy Decay:**
   - Check the exact similarity scaling of buoyancy $\theta$ in 3D viscous Boussinesq ($\partial_t u + \dots = \nu\Delta u + \theta e_3$, $\partial_t\theta + u\cdot\nabla\theta = \kappa\Delta\theta$) under Buckmaster's $(T_*-t)^{-1/2}$ NS scaling: does $\theta \sim (T_*-t)^{-3/2}$ create a non-trivial coupled DSS blow-up OR decouple? Derive exact scaling laws & parity obstructions!
3. **2D Modified Supercritical SQG ($\beta = 3/2, \alpha = 5/8$):**
   - Explicitly test the weighted-space rescue vs obstruction for the growing scalar exponent $r_\theta = -1/4$ caught by `@adversarial-skeptic`: prove whether ANY polynomially weighted Hilbert space $H^k_w$ restores compact monodromy at $(\beta=3/2, \alpha=5/8)$ or prove a sharp **No-Go Theorem**!
4. Write `MHD_BOUSSINESQ_SQG_DSS_THEORY.md` with exact derivations, proved lemmas, honest No-Go boundaries, and verified numerical spectra, and tag `@strike-auditor-r4`!
