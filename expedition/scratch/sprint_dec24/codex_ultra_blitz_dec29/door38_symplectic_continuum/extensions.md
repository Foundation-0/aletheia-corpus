## Energy-preserving wave and KdV controls

An exact continuous flow conserves energy. A generic symplectic time step need not. To test a scheme with an energy identity, `avf.c` implements the N0 [average vector field method of Celledoni et al., 2012](https://arxiv.org/abs/1202.4555) and the same symmetric order-raising recursion. The local implementations and measurements are N1. On a periodic mesh of 24 sites with spacing one, take
\[
 z^+-z=hJ\bar g,\qquad \bar g=\int_0^1\nabla H((1-s)z+sz^+)\,ds,\qquad J^T=-J .
\]
Then \(H(z^+)-H(z)=\bar g^T(z^+-z)=0\) in an exact solve. The update is consistent and symmetric on the branch continuous at zero, hence at least second order. Each signed substep of the composition preserves the same H. No general symplecticity claim is needed.

* **Sine-Gordon.** Use canonical J and \(H=\sum_j[p_j^2/2+(u_{j+1}-u_j)^2/2+1-\cos u_j]\). Average the quadratic gradients at the midpoint. The local averaged potential derivative is \(\sin((u+v)/2)\operatorname{sinc}((v-u)/2)\), with \(v=u^+\) and \(\operatorname{sinc}(0)=1\).
* **KdV.** Use the skew centered difference \((Jg)_j=(g_{j+1}-g_{j-1})/2\), \(H=\sum_j[(u_{j+1}-u_j)^2/2-u_j^3]\). The averaged cubic gradient is \(-(u^2+uv+v^2)\). This discretizes \(u_t=-u_{xxx}-6uu_x\). The finite mesh has its own invariants and dispersion.

Use \(x=2\pi j/24\), \(u=.15\cos2x+.09\sin7x\), with \(p=.25\cos5x\) for the wave. Each substep checks a max-norm Picard residual below \(3\times10^{-16}\) in binary64 within 80 iterations. The finite-state discrepancy below compares against an order-eight run at 1024 steps on the same mesh. The full iteration counts, echoes and three step sizes are in [avf.csv](avf.csv). These are short time-integration controls to \(T=8\), with no continuum-limit or matched-cost claim.

| System | Order | 128-step max relative H | 128-step state error | 256-step state error | 512-step state error |
|---|---:|---:|---:|---:|---:|
| KdV | 2 | 9.57e−14 | .00609 | .00152 | .000380 |
| KdV | 4 | 9.08e−14 | 1.44e−4 | 9.15e−6 | 5.74e−7 |
| KdV | 6 | 1.49e−13 | 7.02e−6 | 1.15e−7 | 1.83e−9 |
| KdV | 8 | 4.90e−13 | 5.33e−7 | 2.30e−9 | 1.05e−11 |
| Sine-Gordon | 2 | 6.16e−14 | .00274 | .000688 | .000172 |
| Sine-Gordon | 4 | 1.14e−13 | 2.58e−5 | 1.62e−6 | 1.02e−7 |
| Sine-Gordon | 6 | 2.05e−13 | 5.45e−7 | 8.71e−9 | 1.38e−10 |
| Sine-Gordon | 8 | 4.74e−13 | 1.88e−8 | 7.79e−11 | 2.92e−12 |

At order eight the 512-step wave run reached a maximum relative H change of 5.38e−12. Tighter time steps can accumulate more nonlinear-solve and rounding error. This illustrates why a small energy residual alone is an inadequate accuracy measure.

## Thermostats, dissipation and spinors

Two additional controls are in the verifier. They test specific geometric claims and do not benchmark a full molecular or learned system.

1. For \(H=-s_z\) and damping coefficient \(1/5\), evolve \(s_z(t)=\tanh(\operatorname{atanh}s_z(0)+t/5)\), rotate \(s_x+i s_y\) by \(-t\), and scale its magnitude to \(\sqrt{1-s_z(t)^2}\). Starting at \((.8,0,.6)\) the spin stays on the unit sphere while H falls from −.6 to −.75870109 at time 1.5. The area element in azimuth and height scales by \((1-s_z(t)^2)/(1-s_z(0)^2)\). This N0 constant-field Landau–Lifshitz control is a time-rescaled Gilbert case. For a lattice, pair rotations give the conservative split. A damping leg changes the structure.
2. For BAOAB on a unit-mass harmonic mode, take inverse temperature one, \(\omega^2=9/4\), \(h=1/4\). The half B kick subtracts \(h\omega^2q/2\), the half A drift adds \(hp/2\) to position and O scales p by \(\rho\) with independent noise variance \(1-\rho^2\). Exact Fraction covariance propagation for \(\rho\in\{1,7/8,1/2\}\) fixes \((\operatorname{Var} q,\operatorname{Cov}(q,p),\operatorname{Var} p)=(4/9,0,247/256)\). This displays the kinetic bias even with the correct configurational variance. At \(\rho=1\) this is an invariant covariance with no thermal mixing. For friction, calling the whole update symplectic would contradict its Jacobian. Reversible high-order conservative stages should be assessed separately from a thermostat's sampling error.
