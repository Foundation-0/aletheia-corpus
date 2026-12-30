## What was measured

### Gravity and clocks

All clocks use elapsed CLOCK_MONOTONIC time on a shared Intel Core i9-11900H Linux host with GCC 16.2.1, C11, \(-O3\), native instructions, libm and no fast-math flag. Each executable is single-threaded and pinned. The host also ran other jobs. Separate pinned jobs could overlap on distinct logical CPUs. Pinning does not eliminate descheduling or frequency changes. A time target is a calibration objective. The measured ms column is the cost used in each comparison. Treat times outside ±15% of their target as unmatched. No interpolation, clock normalization or extrapolation enters the frontier. Gravitational runs use one full timed trajectory per point, with no confidence interval. Fields use three. Tiny margins are descriptive only.

**Kepler.** Start with \(GM=a=1\), \(q=(-1-e,0)\), \(v=(0,-\sqrt{1-e^2}/(1+e))\), \(H_0=-1/2\). Each step is \(2\pi/n\) in physical time. Each horizon is 10,000 exact periods. Counting nominal periods avoids mistaking a numerical change in orbital period for a change in experiment length. Stop when a sampled relative energy change exceeds two or becomes nonfinite. Any unfinished case or one reaching unit relative energy error is excluded from the orbital frontier as unreliable. A failed run's raw ms is time to failure. Its cost per completed 10,000-period experiment is undefined. Incomplete rows use NaN for µs/orbit. The high-eccentricity refinement file retains additional runs of methods that failed at the first budget.

At each nominal period compute the angle of \((v_yJ-q_x/r,-v_xJ-q_y/r)\), where \(J=q_xv_y-q_yv_x\). Sum principal differences for signed apsidal precession. Also unwrap the osculating mean anomaly defect from its initial \(\pi\), using \(e\sin E=q\cdot v/\sqrt{a_{osc}}\), \(e\cos E=1-r/a_{osc}\), \(M=E-e\sin E\). These diagnostics test different errors. Unwrapping can alias a change exceeding half a turn per sample. Grossly inaccurate or unbound states have no trustworthy orbital phase. The raw CSV retains signed angles. The Apsis columns report magnitudes. Wall ΔM is signed.

Energy and angular momentum compare decoded physical states. At 0.5 and 0.9 all steps are observed. At 0.99 the generic code observes every step with internal radius at most 0.05, every 64th step elsewhere, and each period boundary. The threshold changes only the observation cadence. It does not change any step. Lift4 evaluates the physical energy **at every step at all three eccentricities**. Maxima from sparse observations are lower bounds on all-step maxima. No continuous-time extrema are claimed.

The work grid rounds ordinary kernel evaluations per orbit to feasible stage counts. The first table column excludes gradient and processor calls, reported separately in the raw files. Total ordinary calls on a completed orbit experiment are \(10000n\times\text{force}+\text{extra_force}\). The wall grid at 0.5 and 0.9 rescales the middle work run toward 140 and 1500 ms, with fallback estimates when RK4 fails. At 0.99 it uses the fastest of three 32-orbit pilots for a 28,000 ms target. An initial integer overflow in the pilot extrapolation gave an invalid negative LF step count. It was corrected by promoting the multiplication to double and guarding against nonpositive counts. The entire affected series was discarded and rerun. Lift4 scales from its own full work run. Timings include observation and decoding. The CPU-3 work run had large scheduling variation, especially at 0.99. Use the independently calibrated CPU-15 wall rows for the main high-e comparison.

**Outer Solar System.** The six bodies are the Sun with the inner planets aggregated, Jupiter, Saturn, Uranus, Neptune and Pluto. [The published initial data, Table 1](https://doi.org/10.1088/0004-6256/138/1/86) are transcribed in `solar.h` and translated to the barycentric rest frame. Use AU, solar mass and day, \(G=0.000295912208286\), and 36,525,000 days. There is no softening, relativistic term, close-encounter switch or ephemeris fit. Sample every 10 years up to rounding to the previous step. The work cap includes all decoder forces and excludes separate directional derivatives. For a pair with \(r=q_j-q_i\), \(w=f_j-f_i\), the derivative contribution for body \(i\) is
\[
 Gm_j\left(w-3r(r\cdot w)/|r|^2\right)/|r|^3.
\]
Both \(V\) and \(W\) are invariant under common rotations and translations. Their complete kicks conserve total linear and angular momentum algebraically even though a single pair's derivative need not be central. Energy uses all 15 pair potentials and the full kinetic energy. The angular momentum diagnostic is \(\|J-J_0\|_2/\|J_0\|_2\).

Jupiter phase is the final absolute wrapped difference in heliocentric xy longitude from BM11 at 3,000,000 steps, −0.28087725767322286 rad. BM11 at half as many steps differs by \(4.96\times10^{-8}\) rad and Y6 at 3,000,000 by \(1.26\times10^{-7}\). The cross-check measures disagreement between integrations. It gives no rigorous accuracy bound. Wrapped agreement can hide missed revolutions. A coarse solar RK4 run with catastrophic energy error remains visible in the table.

### How to read the tables

H denotes the maximum observed \(|H-H_0|/|H_0|\). Invariant denotes the maximum relative angular momentum change, absolute spin squared-length error or relative NLS mass change as appropriate. Echo is the absolute one-step round-trip error in the code's native coordinates, with no post hoc normalization. Work means ordinary **kernel calls per orbit** for Kepler, **total force calls** for solar, **bond sweeps** for spin and **individual FFTs** for NLS. Steps means steps per orbit for Kepler and total steps elsewhere. The full ladders, signed terminal energy changes and counts are in the CSV files.

### Verification design

The isolated verifier uses 76 decimal digits for dynamics, explicit exceptions and no imports from the benchmark. It builds its own unmerged factors. High-precision convergence uses
\[
 \widehat p=\log_2\frac{\|z_n-z_{2n}\|_\infty}{\|z_{2n}-z_{4n}\|_\infty}
\]
at fixed \(T=.35\) with a tolerance of .085 from the design order. Echo uses \(h=T/4\) followed by \(-h\). The independent checks use nontrivial small systems to stay above arithmetic noise. They include a Kepler orbit starting at radius .75, three unequal planar masses, four spins, four Fourier nodes with a direct DFT, and the magnetic Hamiltonian
\[
 A=(p_x+y)^2/2,\qquad B=(p_y^2+x^2)/2.
\]
The A flow keeps \(p_x+y\) fixed and changes \((x,p_y)\) by \(t(p_x+y)(1,-1)\). B changes \((y,p_x)\) by \(t(p_y,-x)\). The general processors therefore handle this genuinely nonseparable problem. There is no assertion of an explicit exact split for arbitrary nonseparable Hamiltonians.

The compiled refinement test uses actual C stages on the same short Kepler case, the benchmark solar state over 800 days, eight spins over one time unit and the 256-point soliton over 0.5. Components are compared in the max norm. The C test intentionally retains noise-dominated ratios. The algebraic proof supplies order. The state ratios are numerical evidence.

