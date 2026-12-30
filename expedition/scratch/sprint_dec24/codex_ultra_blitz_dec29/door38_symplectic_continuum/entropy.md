## Resolution, volume and reversibility in a nonlinear lattice

**The same final histogram entropy can hide different outcomes.** At step size 0.32, both FG4 and RK4 took a small cloud from one local histogram cell to many cells and back to one. After reversal FG4 put all 256 points in the original cell. RK4 put all 256 in a different cell.

### Model and shadow Hamiltonian

Use fixed ends \(q_0=q_9=0\), \(r_j=q_{j+1}-q_j\), and

\[
 H=\tfrac12\sum_{j=1}^8 p_j^2+
 V(q),\qquad V=\sum_{j=0}^8(r_j^2/2+r_j^4/4).
\]

Let \(U_{jk}=\sqrt{2/9}\sin(\pi jk/9)\). Start at \(q=1.4U_{:1}+0.45U_{:2}\), \(p=0\). For the bond difference matrix \(D\), the gradient is \(g=D^T(r+r^3)\), and \(K=V''=D^T\operatorname{diag}(1+3r^2)D\), with componentwise powers. FG4 uses the kick \(p\gets p-hg+h^3Kg/12\). No dense Hessian is required.

For drift–kick–drift leapfrog (LF), the two third-degree log terms give \((2g^Tg-p^TKp)/24\) as the order-\(h^2\) correction to the Hamiltonian. The modified kick subtracts \(g^Tg/24\) from that coefficient. We therefore monitor, **on internal kernel variables**,

\[
 H_{[2]}=H+\frac{h^2}{24}(c\,g^Tg-p^TKp),\qquad c_{\mathrm{LF}}=2,\quad c_{\mathrm{FG4}}=1.
\]

The measured physical energy uses a decoded copy at every step. The shadow is a truncated series. The long-time interpretation requires a small step and controlled trajectories, as discussed by [Hairer, Lubich and Wanner, §§4–5](https://www.math.mcgill.ca/gantumur/docs/down/gniverlet.pdf). The underlying RK4 and LF formulas are N0. The combined comparison, implementation and diagnostics are N1.

Each row advances to \(T=32{,}000\) in 100,000, 200,000 or 400,000 steps and then repeats with negative step. Each maximum is the largest absolute change from that observable's initial value, divided by physical \(H_0\). Echo is the infinity norm of the full state error after both legs.

| Scheme | h | Physical max | Kernel max | Kernel shadow max | Forward log volume | Echo |
|---|---:|---:|---:|---:|---:|---:|
| LF | .32 | 6.302e−3 | 6.302e−3 | 4.550e−5 | 0 | 1.39e−12 |
| LF | .16 | 1.558e−3 | 1.558e−3 | 2.781e−6 | 0 | 2.33e−12 |
| LF | .08 | 3.887e−4 | 3.887e−4 | 1.735e−7 | 0 | 1.24e−12 |
| FG4 | .32 | 6.795e−6 | 4.077e−3 | 7.053e−6 | 0 | 3.21e−12 |
| FG4 | .16 | 4.232e−7 | 1.020e−3 | 4.427e−7 | 0 | 4.74e−12 |
| FG4 | .08 | 2.651e−8 | 2.551e−4 | 2.772e−8 | 0 | 5.31e−12 |
| RK4 | .32 | 8.632e−2 | — | — | −241.290 | .453 |
| RK4 | .16 | 3.567e−3 | — | — | −7.858 | .460 |
| RK4 | .08 | 1.146e−4 | — | — | −.248 | .0138 |

For FG4, halving the step gives slopes 1.999 and 2.000 on the uncorrected kernel energy, 3.994 and 3.998 on its shadow, and **4.005 and 3.997** on the physical energy. LF gives 2.016 and 2.003 on energy and 4.032 and 4.003 on the shadow. At \(h=.32\), the FG4 physical maxima through times 320, 3,200 and 32,000 were 6.21e−6, 6.62e−6 and 6.79e−6. RK4 reached 1.08e−3, 1.08e−2 and 8.63e−2, ending with a loss of energy. This is an equal-step diagnostic. It makes no wall-time claim.

### Three entropy measurements

**Fine-grained volume.** For a smooth invertible map \(F\) of a continuous density \(\rho\), change of variables gives \(S(F_*\rho)-S(\rho)=\mathbb E_\rho\log|\det DF|\) for differential entropy in nats. Hamiltonian flow has zero divergence, and every LF or FG4 shear including the processor has a block triangular Jacobian with unit diagonal. Their zero log volumes follow algebraically in real arithmetic. Floating-point rounding remains visible in the echoes.

For RK4 we propagate the derivative of each stage with the same stage weights using \(Df=\left(\begin{smallmatrix}0&I\\-K&0\end{smallmatrix}\right)\). We reset the derivative to identity each step and sum each local log determinant by pivoted elimination. A centered difference check covers all 256 Jacobian entries at the initial point. At the origin the code also checks the determinant against \(\prod_k(1-z_k^6/72+z_k^8/576)\), the squared RK4 stability moduli with \(z_k=2h\sin(\pi k/18)\). The single-path column above measures local volume along a trajectory. The ensemble average below estimates a change in differential entropy under the invertibility hypothesis. Positive local determinants on the samples do not prove global injectivity. The numerical artifact here is **contraction**, so a universal claim of positive spurious entropy production would have the wrong sign.

**Modal entropy.** For \(Q=U^Tq,P=U^Tp\), sum \((P_k^2+4\sin^2(\pi k/18)Q_k^2)/2\) into 2, 4 or 8 contiguous equal-size mode groups and normalize by the total harmonic energy. Compute \(-\sum_b w_b\log w_b\) on these weights. This diagnostic omits the quartic interaction, a limitation of this [FPUT spectral entropy measure](https://pmc.ncbi.nlm.nih.gov/articles/PMC9954834/). For FG4 at \(h=.08\), the three initial values were approximately \((0,0,.598645)\). They changed to \((.006154,.109368,.699110)\) at \(T\), then returned within 3e−14 of their initial values. Eight-mode entropy already fell from .66088 at 28.8 to .63669 at 35.2. Redistribution is reversible and nonmonotone in this example.

**Local measurement.** Perturb all 16 initial coordinates in a cube of half-width .001 using points 1–256 of the [Halton sequence](https://doi.org/10.1007/BF01386213) in the first 16 prime bases. Measure the empirical Shannon entropy of the projected \((q_4,p_4)\) counts in nested square bins of width \(d\), with one cell centered on the original unperturbed pair. All three entropies start at zero. Each entry below uses a forward horizon of 3,200 before the reverse leg. The final two columns test the finest grid after reversal.

| Scheme | h | Mean forward log volume | d=.125 | d=.025 | d=.005 | Echo entropy | Points in original cell |
|---|---:|---:|---:|---:|---:|---:|---:|
| FG4 | .32 | 0 | .691 | .714 | 2.585 | 0 | 256 |
| FG4 | .16 | 0 | .691 | .714 | 2.712 | 0 | 256 |
| FG4 | .08 | 0 | .691 | .714 | 2.712 | 0 | 256 |
| RK4 | .32 | −24.273 | 0 | .743 | 2.193 | 0 | 0 |
| RK4 | .16 | −.786 | .669 | .768 | 2.692 | .427 | 39 |

At .16, the two finest-grid forward entropies differ by only .020 nats although the volume and return tests separate the methods. Refining a nested histogram can itself raise count entropy. The physical comparison uses the **same bins over time**. The finite cloud, chosen origin and short chain limit interpretation. This experiment demonstrates reversible local spreading and a numerical source of apparent irreversibility. It establishes neither equipartition nor a continuum limit.

To reproduce both raw files, use a single CPU. The run used GCC 16.2.1 with a 256 MiB virtual-memory cap. The echo rows in `entropy.csv` retain the forward maxima and accumulate log volume across both legs.

```sh
export CUDA_VISIBLE_DEVICES=""
ulimit -v 262144
gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror entropy.c -lm -o entropy
taskset -c 4 ./entropy > entropy.csv
taskset -c 4 ./entropy --ensemble > ensemble.csv
```
