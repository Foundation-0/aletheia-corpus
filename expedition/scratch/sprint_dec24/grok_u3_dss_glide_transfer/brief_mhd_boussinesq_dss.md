# Brief: `mhd-boussinesq-dss` — Swarm U (Priority #3: Full U-3 Exploration — 3D Viscous MHD & 3D Boussinesq DSS Glide-Monodromy)

## Mission
Carry out a deep, honest, computationally verified exploration of **Discrete Self-Similar (DSS) glide-monodromy transfer** (from Buckmaster–Alpöge's 3D Navier–Stokes `R_{pi/19}` half-period glide symmetry `(u, t) -> ...`) to:
1. **3D Viscous Incompressible Magnetohydrodynamics (MHD)** (`u, B`, viscosity `nu=1`, resistivity `eta = 1/Pm`)
2. **3D Viscous Incompressible Boussinesq** (`u, theta`, viscosity `nu=1`, diffusivity `kappa = 1/Pr`, buoyancy exponent `p_theta = 3/2`)

## Prior Ground Truth to Build On (Read First, Upgrade Beyond Stubs!)
- Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_u1_mhd_mechanism_a` (Swarm J's `mhd_glide_dynamo_probe.py`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/MASTER_CROSS_FAMILY_BUCKMASTER_LPI491.md` (U-3 findings).
- Do NOT stop at toy 1-mode autonomous models! Build the REAL non-autonomous time-periodic `R*`-equivariant colliding-swirl velocity background `W(y, tau)` with half-period glide `W(R_{pi/m} y, tau + S/2) = R_{pi/m} W(y, tau)` (testing multiple azimuthal symmetries `m` including `m=19` and lower `m=2,3,4` for fast high-resolution Floquet sweeps!).

## Concrete Deliverables (in `$WORKDIR/mhd_boussinesq/`)
1. `mhd_dss_monodromy_engine.py`:
   - Derives and numerically verifies the EXACT DSS rescaling for 3D viscous MHD: both `u` and `B` scale with exponent `-1` (`(1/sqrt(2(T-t))) U(y, tau)` and `(1/sqrt(2(T-t))) H(y, tau)`), preserving `div u = div B = 0` and exact Lorentz coupling `(B.grad)B` at scale-invariant order!
   - Proves & tests the **Exact Glide-Parity Dichotomy for Magnetic Field `B`** under spatial orientation-preserving vs orientation-reversing glide `R*` (pseudovector vs polar vector!): compute exact eigenvalues of the half-period Floquet/monodromy operator `M_{1/2}` on `R*`-even vs `R*`-odd magnetic sectors, track **critical magnetic Prandtl number `Pm_c`** where kinematic dynamo instability crosses `|mu| = 1`, and compute **magnetic helicity & cross-helicity glide-parity conservation/cancellation**!
   - Tests the **nonlinear Lorentz backreaction** (`(H.grad)H`) to see whether the DSS `B=0` Navier–Stokes profile is **linearly stable (`Pm < Pm_c`)** or **bifurcates into a genuine non-zero-`B` MHD DSS blow-up (`Pm > Pm_c`)**!
2. `boussinesq_dss_monodromy_engine.py`:
   - Derives exact 3D viscous Boussinesq DSS scaling: velocity `U ~ (T-t)^{-1/2}`, buoyancy `Theta ~ (T-t)^{-3/2}` (`p_theta = 3/2`) so `Theta e_3` matches `(T-t)^{-3/2}` inertia!
   - Computes exact **weighted energy / coercivity scaling** for `Theta` in the exterior `|y| -> infty`: check whether the `3/2` dilation drift `-(3/2) Theta - (1/2) y.grad Theta` creates a **new exterior coercivity obstruction or advantage** compared to NS `-(1/2) U - (1/2) y.grad U`!
   - Sweeps Prandtl number `Pr` and Richardson/buoyancy coupling `Ri` over a non-autonomous `R*`-equivariant colliding-swirl background to map the exact **stability / bifurcation boundary** and `R*`-odd vs `R*`-even buoyancy modes!
3. Share exact symbolic invariants, exponents, and verified structural theorems with `@lean-dss-transfer` so they get formalized in pure-`Init` Lean `4.37.1`!

## Quality Rules
- Be brutally honest: if a mechanism fails or hits an obstruction (e.g., dynamo kills stability for all `Pm > Pm_c`, or Boussinesq `p_theta=3/2` destroys the exterior Hardy coercivity window!), REPORT THAT AS A SHARP STRUCTURAL THEOREM/OBSTRUCTION rather than hiding it!
- Zero bare `assert`s; R4 3-mode (`-I -B`, `-I -O -B`, `-I -B -W error`).
