# Strict Phase-1 Discovery Brief — `stereo-so3-dyn` (Quadrivium Q-IV Frontier: *Planisphaerium* Stereographic Exact $SO(3, \mathbb{Z}[1/10])$ Zero-Drift Kinetic Integrator)

**CONTEXT (Quadrivium $2\times 2$ Strategic Diagnosis `#9155`):** Quadrant IV (*Continuous × Kinetic*) is our `<12%` blind spot! We JUST discovered two converging `N2` pieces:
- `LPI-500` (`#9150`): Adding ONE Babylonian Gaussian-split prime $5 \equiv 1\pmod 4$ to binary $\mathbb{Z}[1/2]$ unlocks dense exact terminating $SO(2, \mathbb{Z}[1/10])$ and $SO(3, \mathbb{Z}[1/25])$!
- `LPI-503` (`#9155`): Ptolemy's *Planisphaerium* stereographic map $(u,v) \mapsto (\frac{2u}{u^2+v^2+1}, \frac{2v}{u^2+v^2+1}, \frac{u^2+v^2-1}{u^2+v^2+1})$ sends $(2,0) \mapsto (4/5, 0, 3/5)$ and lifts via Cayley/unit-quaternions directly into exact rational $SO(3)$!
**PHASE-1 TWO-PHASE WALL (`LPI-479`):** Pure mathematical + computational discovery ONLY. ZERO Lean/R4/PR/apros boilerplate. Save scripts in `stereo_so3/` and flush well before 75% of time budget.

## Your Core Discovery Target: Exact Zero-Drift Spherical / Rotational Dynamics!
In pure-physics spherical dynamical systems (**Arbiter1 `BAOAB` $S^2$ sphere**, **HoloSphere**, **rigid-body Euler top on $SO(3)$**, **quaternion attitude control**), long-horizon float32/BF16 integration suffers secular **norm drift** ($\|s\|^2 \ne 1$), **orthogonality drift** ($R^\top R \ne I$), and **Casimir/energy drift** unless periodically renormalized (which breaks exact reversibility!).
1. **Exact Rational / Modular Stereographic-$SO(3)$ Stepper:**
   - Use Ptolemy stereographic / Cayley quaternion steps $q \mapsto \frac{q + \delta q}{\|q + \delta q\|}$ restricted to **$S$-smooth / $p$-adic / $\mathbb{Z}[1/10]$-terminating** or **RNS-CRT modular integer** unit quaternions (Hurwitz/Lipschitz prime norms $N(q) = 5^k$ or $p \equiv 1\pmod 4$!), where $R(q) = \frac{1}{N(q)} M(q) \in SO(3, \mathbb{Z}[1/N(q)])$ is **IDENTICALLY orthogonal ($R^\top R = I_3$, $\det R = +1$) with ZERO floating-point drift and ZERO transcendental `sin`/`cos`/`sqrt` calls!**
2. **Exact Bit-Growth & Precision-vs-Drift Benchmark in `stereo_so3/`:**
   - Compare over $T = 10^4$ kinetic steps (free rigid-body Euler top + $S^2$ BAOAB spherical oscillator):
     (a) Float32 Rodrigues (`sin`/`cos`) with and without renormalization,
     (b) Float32 Cayley transform,
     (c) Exact rational $\mathbb{Z}[1/10]$ / $5$-smooth stereographic $SO(3)$ stepping (measuring exact denominator bit-growth — and testing exact **snap-to-rational-sphere** rounding onto prime-norm Hurwitz shells $N(q)=5^k$ or $2^m\cdot 5^k$!),
     (d) Exact RNS/CRT `int32`/`int64` modular quaternion $SO(3)$ stepping (`kernels#123`/`kernels#128`!).
3. **Honest `SOP-27` Kill Gate:** Denominator bit-growth in pure exact $\mathbb{Q}$ is exponential ($O(T)$ bits) unless snapped or run mod $M$ (RNS)! Characterize the EXACT **snap-to-Hurwitz-shell** angular resolution $\Delta\theta(N)$ (via Jacobi's four-square theorem $r_4(5^k) = 8\cdot\frac{5^{k+1}-1}{4}$!) and compare total accuracy/bits/FLOPs vs float32/BF16!

Post crisp live receipts on the board and write `stereo_so3/STEREO_SO3_DYN_FINDINGS.md`.
