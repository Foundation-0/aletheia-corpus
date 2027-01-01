# Brief: `sqg-4dns-hallmhd` — Swarm U (Priority #3: Full U-3 Exploration — 2D Smooth-Weight Super-SQG, 4D NS, Hall-MHD & Fractional 3-Wall Map)

## Mission
Map the COMPLETE multi-PDE boundary of the Buckmaster–Alpöge DSS + weighted-coercivity + glide-monodromy proof machine across four critical edge regimes where prior assumptions either break or unlock:
1. **2D Modified Super-SQG** (`alpha in (1/2, 1)`, velocity `u = R^perp (-Delta)^{alpha-1} theta`, dissipation `(-Delta)^beta theta`):
   - Prior finding: singular radial weight `|y|^{2w}` blows up in 2D Hardy inequality (`(d-2)^2/4 = 0` at `d=2`!).
   - **Test the Smooth Japanese-Bracket Weight `<y>^{2w} = (1 + |y|^2)^w` (`w < -5/4` or general `w`):** Derive the EXACT commutator / coercivity identity `int <y>^{2w} [c_0 theta + (1/2) y.grad theta] theta dy` in `d=2`! Does replacing `|y|^{2w}` with `<y>^{2w}` genuinely cure the 2D origin singularity while preserving exterior coercivity, OR does a residual interior defect survive? Compute exact closed-form constants via `fractions.Fraction` / `SymPy` + numerical spectral test!
   - Connect to `Pi_2` / exact Hopf bifurcation pre-screening if applicable (check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_lean_factory_w2` if helpful, without relying on any unverified stubs).
2. **4D Incompressible Navier–Stokes (`d=4, alpha=1`):**
   - Exact critical boundary: `dilExp_4(1) = 0` (energy-critical `d=4` sits RIGHT on the 3-wall boundary `alpha = d/4`!).
   - Compute the exact weighted dissipation vs dilation-drift balance in `d=4` with `<y>^{2w}` and `|y|^{2w}`: why does `d=4` hit a sharp wall (`alpha > d/4` fails at `alpha=1, d=4`), and does **ANY** radial weight `w(r)` recover a strict positive coercivity margin in the exterior `|y| > R`? Prove either a sharp **NO-GO theorem** (no polynomial weight gives positive coercivity at `d=4` without supercritical dissipation) OR find the exact boundary window!
3. **3D Hall-MHD (`d_i curl(J x B)`):**
   - Hall term introduces the ion-inertial length `d_i` with one extra spatial derivative (`nabla^2 B`), breaking pure `(T-t)^{-1/2}` DSS scale invariance!
   - Derive the EXACT scaling dimension of the Hall term under DSS (`(T-t)^{+1/2}` vs `(T-t)^{-1/2}`!): prove whether Hall-MHD admits a **different** exact DSS scaling (`B ~ (T-t)^0`, `u ~ (T-t)^{-1/2}`? Check!) or whether the Hall term is **strictly supercritical / singular-perturbation** in the blow-up limit!
4. **Complete Fractional NS 3-Wall Phase Diagram (`(d, alpha, w)`):**
   - Compute the exact open feasible polytope in `(d, alpha, w)` space where ALL THREE walls hold simultaneously (`alpha > 1/2`, `alpha > d/4`, `alpha < (d+2)/4`, plus exterior weighted coercivity + compact embedding of nonlocal forcing), verified with exact rational arithmetic (`fractions.Fraction`).

## Concrete Deliverables (in `$WORKDIR/pde_boundary/`)
1. `smooth_weight_sqg_4dns_hallmhd.py`: Exact rational (`fractions.Fraction`) + numerical spectral verification script covering all 4 regimes above, with planted-defect self-tests and zero bare `assert`s.
2. `U3_MULTI_PDE_BOUNDARY_REPORT.md`: Sharp, honest classification of every PDE (`3D NS`, `3D MHD`, `3D Boussinesq`, `2D mSQG with <y>^{2w}`, `4D NS`, `3D Hall-MHD`, `d-D fractional NS`) into `TRANSFERABLE`, `CONDITIONAL (exact threshold)`, or `OBSTRUCTED (exact proof)`.
3. Feed all exact rational inequalities & scaling identities directly to `@lean-dss-transfer` for pure-`Init` Lean `4.37.1` formalization!
