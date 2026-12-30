### Spin dynamics and the coadjoint double bracket

On the product of unit coadjoint orbits use
\(\{F,G\}=\sum_i s_i\cdot(\partial_i F\times\partial_i G)\), with \(L_H f=\{f,H\}\).
The eight-site periodic chain has \(H=\sum_i s_i\cdot s_{i+1}\), with even starting indices in \(A\) and odd in \(B\). Each subflow consists of four disjoint pairs. For one pair \((i,j)\), \(m=s_i+s_j\) is constant and \(\dot s_i=m\times s_i\). Thus the exact time-\(t\) map rotates both vectors by \(t|m|\) about \(m\), using the identity when \(m=0\). With \(v=m\times s_i\), the increment is
\[
\Delta s_i = \frac{\sin(t|m|)}{|m|}v+
\frac{1-\cos(t|m|)}{|m|^2}m\times v,\qquad \Delta s_j=-\Delta s_i .
\]
Each map is Hamiltonian on the product of spheres, preserving the orbit forms, total spin and every squared length in exact arithmetic. No normalization is applied. A spinor implementation can lift each rotation to \(\exp(-it\,m\cdot\sigma/2)\) for Pauli matrices \(\sigma\). The benchmark integrates the conservative spin equation. Damping in the Landau–Lifshitz–Gilbert equation changes the geometric claim.

The Jacobi identity gives \([L_A,L_B]=L_{\{B,A\}}\) and
\([L_B,[L_A,L_B]]=L_W\), where \(W=\{B,\{A,B\}\}=-L_B^2 A\).
Along \(B\), write \(m_i\) for the sum of the two spins of the odd bond containing \(i\), \(v_i=m_i\times s_i\) and \(w_i=m_i\times v_i\). The exact expression is
\[
W=-\sum_{i\ \mathrm{even}}(w_i\cdot s_{i+1}+2v_i\cdot v_{i+1}+s_i\cdot w_{i+1}).
\]
The middle term and the acceleration terms follow from differentiating the dot product twice. On the four-site example \((e_x,e_y,e_z,-e_y)\), repeated cross products give \((A,L_B A,L_B^2 A,L_B^3 A)=(0,-2,-2,16)\). At aligned spins all positive derivatives vanish. Thus \(L_B W\) varies on the leaf and the third adjoint does not vanish. A modified kick that assumes commutation would be unjustified. The generic processors use only exact rotations.

The initial azimuth and height at site \(j=0,\ldots,7\) are \(0.35j+0.14j^2\) and \(0.6\sin(2.3j)-0.2\). Spin runs end at \(T=3000\). The long series has 100,000 steps with \(h=0.03\). In `spin.csv`, `max_invariant` is the largest sampled \(|s_i^2-1|\) across sites and `phase` stores the maximum Euclidean change of the total spin vector. This quantity does not certify a chaotic trajectory's phase. In `spin_extended.csv` the processed methods repeat the long test with 64-bit significands in C `long double`, recomputed initial data, half-angle evaluation and unmerged step boundaries, retaining the same double coefficients. It is a separate precision check, outside the timing comparisons. Its P4, P6 and P8 sampled Casimir errors were \(6.96\times10^{-17},1.00\times10^{-16},1.21\times10^{-16}\), respectively. Those errors are below one **binary64** epsilon. The binary64 trajectories themselves accumulate much larger roundoff.

### NLS dynamics and spatial resolution control

The focusing equation \(i u_t=-u_{xx}/2-|u|^2u\) has the line solution \(u=\operatorname{sech}(x)e^{it/2}\), by \(\operatorname{sech}''=\operatorname{sech}-2\operatorname{sech}^3\). Use periodic Fourier collocation at 256 points of \([-32,32)\), \(T=8\), and a radix-2 FFT with unnormalized forward transform. Flow \(A\) multiplies Fourier modes by \(e^{-it k^2/2}\), \(k=2\pi\ell/64\), and flow \(B\) multiplies samples by \(e^{it|u_j|^2}\). Each preserves discrete mass exactly before floating-point rounding. RK4 differentiates the same collocation system. With \(\Delta x=64/N\), the recorded Hamiltonian and mass are
\[
H_N=\frac{\Delta x}{2}\left(\frac1N\sum_k k^2|\widehat u_k|^2-\sum_j |u_j|^4\right),\qquad
M_N=\Delta x\sum_j |u_j|^2.
\]
In `nls.csv`, `max_invariant` is the maximum relative change in \(M_N=\|u\|_2^2\). A signed relative mass change \(d\) gives relative norm change \(d/(1+\sqrt{1+d})\). The final `phase` is the absolute principal angle of \(e^{-iT/2}\sum_j \overline{u_j(0)}u_j(T)\) in radians. It includes spatial and finite-domain errors.

Running `CPU=6 ./fields_resolution.sh` generates `nls_resolution.csv`. The stationary defect is \(\|\dot u(0)-iu(0)/2\|_2/\|u(0)\|_2\). At fixed box length, these signed phase errors for P6 illustrate cancellation between time and spatial errors.

| Grid | Stationary defect | 256 steps | 512 steps | 1024 steps | 2048 steps |
|---:|---:|---:|---:|---:|---:|
| 128 | 4.14e−4 | +2.36e−4 | +2.36e−4 | +2.36e−4 | +2.36e−4 |
| 256 | 4.28e−8 | −6.51e−9 | −8.97e−11 | +9.63e−12 | +1.21e−11 |
| 512 | 8.30e−14 | −6.52e−9 | −9.96e−11 | −4.62e−14 | +2.39e−12 |

Y6 and PRK10 also approach roughly \(+10^{-11}\) radians on the 256-point grid. The especially small P6 residual on 512 points at 1024 steps increases again at 2048 steps. Small differences at this scale cannot establish an order or a speedup.

### Field timing and work counts

The `work` series uses the most steps within each cap. A spin sweep processes four bonds, so one RK4 step counts as eight sweep equivalents. A kinetic flow costs two individual FFTs, an NLS RK4 step eight FFTs, and each energy sample one forward transform. Consecutive equal generators at internal step boundaries are merged within each output interval. All processor operations count, including the inverse applied to a copy for every output. The `pair_P4`, `pair_P6` and `pair_P8` rows repeat Strang at exactly the corresponding achieved FFT count. No equal-cost assumption is made for local nonlinear phases or spin trigonometry.

Outputs occur at steps \(\lfloor jn/m\rfloor\) for \(j=1,\ldots,m\), \(m=100\) for spin and \(m=8\) for NLS. Energy columns give maximum sampled absolute and signed terminal changes divided by \(|H(0)|\). These maxima can miss excursions between samples. The `reverse` column is the maximum sitewise Euclidean or complex error after one forward and one backward step from the initial state. Timing includes stage setup, kinetic phase tables, propagation, output decoding and diagnostics. It excludes common FFT roots, initial data and initial energy, reversal, calibration and file writes. Each time is a median of three trials with all three retained. The `wall` series estimates a step count from the middle work cap, rescales once after a pilot and reports the actual median against the 40 ms spin or 25 ms NLS target.
