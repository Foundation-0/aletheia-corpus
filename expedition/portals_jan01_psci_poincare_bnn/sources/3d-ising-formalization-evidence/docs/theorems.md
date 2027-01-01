# Theorem index

[Overview](../README.md) · [Illustrated guide](paper-II.md) · [Reading guide](../3d-ising-lean/Challenges/README.md) · [Definition index](../3d-ising-lean/Challenges/DEFINITIONS.md) · [Verification profiles](../3d-ising-lean/Verification/README.md)

This guide uses the paper’s notation. The original index is preserved inside the [verified snapshot](../verification/README.md#check-the-inputs-offline).

The [combined profile](../3d-ising-lean/comparator.json) follows the order below. Click a Lean name to read its standalone statement or the last column to see its proof. A row may cover one clause of a numbered result.

[Paper I](#paper-i) · [Paper II](#paper-ii) · [Specific heat](#specific-heat) · [Proof library](../3d-ising-lean/Ising/README.md)

## Paper I

[Differential Transcendence and Non-Holonomicity of the Three-Dimensional Ising Model](https://arxiv.org/pdf/2612.02396v1) uses the namespace `Ising3D` here. The reference is arXiv v1. [Proof guide](../3d-ising-lean/Ising/PaperI/README.md) · [Compare these ten](../3d-ising-lean/Verification/paper-I.json).

| Paper | Lean statement | What the target checks | Proof |
| --- | --- | --- | --- |
| Theorem 2.1 | [`combR_aniso_function_no_ADE`](../3d-ising-lean/Challenges/PaperI.lean#L725) | For $0<r\le121/10000$, no polynomial relation in the mixed jets holds on the polydisc for any of the two pressures or their exponentials. | [DifferentialTranscendence](../3d-ising-lean/Ising/PaperI/Anisotropic/Functions/DifferentialTranscendence.lean#L152) |
| Corollary 2.2 | [`equalTransverse_specialization_no_ADE`](../3d-ising-lean/Challenges/PaperI.lean#L740) | Given the rational coefficient expansions, specialization at a longitudinal parameter transcendental over $\mathbb Q$ excludes a formal algebraic ODE. | [Specialization](../3d-ising-lean/Ising/Shared/Consequences/DifferentialEquations/Specialization.lean#L121) |
| Proposition A.1 | [`first_cyclotomic_pole`](../3d-ising-lean/Challenges/PaperI.lean#L755) | Rational representatives of every $R_{j,k}$ and $T_n$, with $T_n=\sum_{j+k=n}R_{j,k}$. At each primitive root of order $r\ge2$, all slices and sums of order below $2r-1$ are regular. $T_{2r-1}$ has a simple pole. | [CyclotomicPole](../3d-ising-lean/Ising/PaperI/Anisotropic/Functions/CyclotomicPole.lean#L19) |
| Theorem 3.1, formal | [`lowT_formal_main`](../3d-ising-lean/Challenges/PaperI.lean#L783) | Coefficientwise limit, support bound, parity of the extremal coefficient and differential transcendence for both transverse derivatives. | [FormalObstruction](../3d-ising-lean/Ising/Shared/LowTemperature/Expansion/FormalObstruction.lean#L19) |
| Theorem 3.1, analytic | [`low_temperature_analytic_limit`](../3d-ising-lean/Challenges/PaperI.lean#L810) | The holomorphic logarithms of $\Xi_L$ vanish at the origin. After division by $L^3$ they converge locally uniformly on the complex polydisc of radius $e^{-24}$. The limit sums the series, gives the physical pressure for both couplings above six and excludes algebraic ODEs in both derivative conventions. | [ThermodynamicFunctions](../3d-ising-lean/Ising/PaperI/LowTemperature/ThermodynamicFunctions.lean#L19) |
| Corollary 3.2 | [`low_temperature_differential_transcendence`](../3d-ising-lean/Challenges/PaperI.lean#L850) | Differential transcendence and non-D-finiteness in the transverse variable for $e^{\mathcal F}$, every $\delta^j\mathcal F$, the response $2-4\delta\mathcal F$ and the full pressure and partition function on the slit domain. Includes both derivative conventions, the response derivative and the principal-branch factorization. | [ThermodynamicFunctions](../3d-ising-lean/Ising/PaperI/LowTemperature/ThermodynamicFunctions.lean#L58) |
| Theorem 4.1 | [`comb_partition_span_not_finite`](../3d-ising-lean/Challenges/PaperI.lean#L885) | Infinite-dimensional derivative spans over $\mathbb C(z)$ for the normalized partition function $G$ and all $Z$ satisfying $Z^2(1-z^2)^3=4G^2$. | [PartitionSpan](../3d-ising-lean/Ising/Shared/Isotropic/Partition/PartitionSpan.lean#L111) |
| Theorem 4.4 | [`combQI_main_thm_indep`](../3d-ising-lean/Challenges/PaperI.lean#L905) | The derivative pairs of $H$ and the energy each have transcendence degree two. The jets of each pressure through order two have transcendence degree three. The energy clause assumes $J\ne0$. | [IndependenceAndTranscendence](../3d-ising-lean/Ising/PaperI/Isotropic/Independence/IndependenceAndTranscendence.lean#L354) |
| Theorem 4.5 | [`artTower_growthStatement_holds`](../3d-ising-lean/Challenges/PaperI.lean#L940) | For every integral series representing the prescribed exponential with constant term one, the weighted Hasse-jet dimension modulo two has no quadratic upper bound. | [GrowthTheorem](../3d-ising-lean/Ising/Shared/Theta/Growth/GrowthTheorem.lean#L28) |
| Theorem 4.6 | [`combQI_main_thm_mer`](../3d-ising-lean/Challenges/PaperI.lean#L952) | Identifies the base field of Laurent expansions and proves individual transcendence of six germs over $\mathrm{Mer}(\mathbb C)$. The energy clause assumes $J\ne0$. | [IndependenceAndTranscendence](../3d-ising-lean/Ising/PaperI/Isotropic/Independence/IndependenceAndTranscendence.lean#L317) |

The first-pole target tests the assertions about rational representatives. The derivative-span target is a non-holonomicity statement for the partition functions. No assertion of D-finiteness or non-D-finiteness of the isotropic pressures is among these targets.

The rational family $T$ constructed in [A.1](../3d-ising-lean/Challenges/PaperI.lean#L755) supplies the input of [Corollary 2.2](../3d-ising-lean/Challenges/PaperI.lean#L740). The latter tests the formal specialization. Its [analytic interpretation](../3d-ising-lean/Ising/Shared/Anisotropic/Domain/Domain.lean#L83) uses the small polydisc.

In Corollary 3.2, [`NoTransverseODE`](../3d-ising-lean/Challenges/PaperI.lean#L644) rules out both algebraic and linear equations for $V\partial_V$ and $\partial_V$ with $Q$ fixed. The normalized functions use the whole polydisc. The full pressure and partition function use the principal branches of the logarithms on the slit polydisc.

## Paper II

[An exact solution to the three-dimensional Ising model: the arithmetic construction](https://arxiv.org/abs/2612.31314v1) uses the namespace `IsingGalois`. In Eq. (4.35), $\mathtt{Pal}_n(y)$ is the polynomial called `Bpoly n` in Lean. The C labels identify declarations in the original formalization and need not be consecutive. [Proof guide](../3d-ising-lean/Ising/PaperII/README.md) · [Compare these ten](../3d-ising-lean/Verification/paper-II.json).

| Paper | Lean statement | What the target checks | Proof |
| --- | --- | --- | --- |
| Theorem 4.4 · C8 | [`divisibility_and_degree`](../3d-ising-lean/Challenges/PaperII.lean#L495) | For $n\ge1$, exact divisibility of $C_n$ by $(1-y)^n$ with integral quotient $\mathtt{Pal}_n$ of degree at most $2n$. | [DivisibilityAndDegree](../3d-ising-lean/Ising/PaperII/Results/Arithmetic/DivisibilityAndDegree.lean#L107) |
| Sections 2–3 and Theorem 4.5 · C9 | [`partition_function_and_coefficient_traces`](../3d-ising-lean/Challenges/PaperII.lean#L503) | On any periodic cube with $L\ge3$ the degree is six, all exponents are nonnegative and the normalized polynomial gives the positive spin partition function. For $L>2n$, one cube yields every $G_m$ through order $n$ and the entire row $C_n$. Both the field trace (4.45) and the root average (1.6) recover each $a_{n,k}$. | [SpinNormalization](../3d-ising-lean/Ising/PaperII/Results/Arithmetic/SpinNormalization.lean#L21) |
| Theorem 6.1 · C13 | [`pressure_in_magnetic_field`](../3d-ising-lean/Challenges/PaperII.lean#L560) | Thermodynamic limit, pressure expansion and absolute and uniform convergence for $0<y\le1$ and every real $h$. The error is between zero and $\mathrm{sech}^{2N+2}(h)/\sqrt N$ for $N\ge1$. | [FieldSeriesAndRemainder](../3d-ising-lean/Ising/PaperII/Results/Pressure/FieldSeriesAndRemainder.lean#L239) |
| Theorem 6.2 · C16 | [`pressure_germ_and_recovery`](../3d-ising-lean/Challenges/PaperII.lean#L593) | The Newton series sums on the open unit disk. Exact high-field data determine a germ at zero. Holomorphy extends equality to the disk. Taylor or interval data determine the pressure, including its zero-field limit. Formal and analytic inversion recover $\mathtt{Pal}_n(y)$ for $0<y<1$. Infinitely many parameters determine real coefficients and one transcendental parameter determines integer coefficients. The array recovers the pressure. | [PressureGerm](../3d-ising-lean/Ising/PaperII/Results/Pressure/PressureGerm.lean#L60) |
| Theorem 6.6 · C69 | [`magnetic_transcendence_and_block_support`](../3d-ising-lean/Challenges/PaperII.lean#L679) | Both rooted sums have finite support at every order. Three formal series are differentially transcendental over the rational function field with coefficients in $\mathbb C((y))$. For transcendental $y\in(0,1)$ five specialized series are differentially transcendental, including the lattice correction, normalized pressure and minus-spin density. | [BlockSupport](../3d-ising-lean/Ising/PaperII/Results/MagneticField/BlockSupport.lean#L29) |
| Corollary 7.2 · C18 | [`magnetization_and_zero_field_remainder`](../3d-ising-lean/Challenges/PaperII.lean#L704) | For $0<y\le1$, magnetization is the field derivative at every $h\ne0$ and has a right limit at zero. The scaled moments and zero-field remainder both converge to $m_{\rm sp}/\sqrt{\pi}$. | [FieldDerivative](../3d-ising-lean/Ising/PaperII/Results/Pressure/FieldDerivative.lean#L17) |
| Theorem 8.1, (1.10) · C65 | [`critical_temperature_bounds`](../3d-ising-lean/Challenges/PaperII.lean#L720) | Integral polynomial, largest root, critical coupling bound, convergence $K_N\to K_c$ and decreasing upper bounds tending to $1/K_c$. | [TemperatureAndHeatBounds](../3d-ising-lean/Ising/PaperII/Results/CriticalPhenomena/TemperatureAndHeatBounds.lean#L1115) |
| Section 8.2, after (8.11) · C67 | [`heat_difference_error`](../3d-ising-lean/Challenges/PaperII.lean#L741) | Error estimate for $N\ge1$ and $0<d<1/3$ without a power-law assumption. | [TemperatureAndHeatBounds](../3d-ising-lean/Ising/PaperII/Results/CriticalPhenomena/TemperatureAndHeatBounds.lean#L1189) |
| (8.12) · C110 | [`critical_exponent_from_differences_power_law`](../3d-ising-lean/Challenges/PaperII.lean#L760) | **Assumes (8.10).** Eventual positivity and recovery of $\alpha$ by the iterated log-ratio limit. | [PowerLawExponent](../3d-ising-lean/Ising/PaperII/Results/CriticalPhenomena/PowerLawExponent.lean#L158) |
| (8.13) · C106 | [`heat_three_terms_from_finite_rows`](../3d-ising-lean/Challenges/PaperII.lean#L780) | Unconditionally, $p$ is $C^2$ on $(0,1)$ and $b_{N,j}\to b_j$ for each fixed $j\ge4$. **Under (8.10)**, $\alpha<1$, the two denominators are eventually positive and the iterated three-term limit equals $\alpha$. | [FiniteRowExponent](../3d-ising-lean/Ising/PaperII/Results/CriticalPhenomena/FiniteRowExponent.lean#L58) |

### Reading the domains

- **C9.** The [spin identity](../3d-ising-lean/Challenges/PaperII.lean#L503) uses the periodic graph of side $L\ge3$. For every vertex set $S$, its internal edge count satisfies $e(S)\le 3\lvert S\rvert$. Thus Lean's subtraction in $\mathbb N$ agrees with subtraction in $\mathbb Z$. The root average evaluates $\mathtt{Pal}_n$ even at the root $1$.
- **C16.** [`IsExactPressureGerm`](../3d-ising-lean/Challenges/PaperII.lean#L292) means analyticity at zero and agreement along arbitrarily large positive fields. It is equivalent to equality with $f_y$ in a neighborhood of zero. The conclusion on the **whole disk** uses holomorphy there. The inverse-series step excludes $y=1$.
- **C69.** The sums use the cubic lattice and the degree-six tree. The [finite support and formal conclusions](../3d-ising-lean/Challenges/PaperII.lean#L679) precede the quantifier over real $y$.
- **C18.** [`HasDerivAt`](../3d-ising-lean/Challenges/PaperII.lean#L704) asserts actual differentiability away from zero. At zero the statement uses the limit from positive fields.

### Specific heat

Take $\tau=1-K/K_c$ and let $p(\tau)$ be the zero-field pressure. The [truncated pressure](../3d-ising-lean/Challenges/PaperII.lean#L441) uses the largest root $y_N$ from C65 and the first $N$ coefficient rows. Define

$$
H_g(d)=\frac{g(d)-2g(2d)+g(3d)}{d^2},\qquad
b_{N,j}=\frac{H_{p_N}(1/j)}{j},\qquad b_j=\frac{H_p(1/j)}{j}.
$$

**Without a power law**, C65 gives $K_N\to K_c$ and C67 bounds the error in $H$ by $(2/\sqrt N+12\lvert K_N-K_c\rvert)/d^2$ for $0<d<1/3$. The first two clauses of [C106](../3d-ising-lean/Challenges/PaperII.lean#L780) prove $p\in C^2(0,1)$ and $b_{N,j}\to b_j$ at each fixed $j\ge4$. The first eight targets also hold without a power law.

**For recovery of the exponent**, [C110](../3d-ising-lean/Challenges/PaperII.lean#L760) and the last clause of C106 assume (8.10),

$$
(1-\tau)^2p''(\tau)\sim A_+\tau^{-\alpha}\quad(\tau\downarrow0),\qquad A_+>0,\quad\alpha>0.
$$

C110 gives the iterated limit of $\log_2(H_{p_N}(1/q)/H_{p_N}(2/q))$, taking $N\to\infty$ first and then $q\to\infty$. Its two second differences are eventually positive. C106 proves $\alpha<1$ and uses [the quotient `heatThree`](../3d-ising-lean/Challenges/PaperII.lean#L484),

$$
D_j(b)=(j+1)b_{j-1}b_{j+1}-jb_j^2,\qquad
A_j(b)=\frac{j^2b_j^2-(j^2-1)b_{j-1}b_{j+1}}{D_j(b)}.
$$

For all sufficiently large $j$, $b_j>0$ and $D_j(b)>b_j^2$. At each such fixed $j$, the finite denominator $D_j(b_{N,\cdot})$ is positive for all sufficiently large $N$. In that order the limits are

$$
\lim_{N\to\infty} A_j(b_{N,\cdot})=A_j(b),\qquad
\lim_{j\to\infty} A_j(b)=\alpha.
$$

The threshold in $N$ may depend on $j$. Neither formula asserts a diagonal limit, a convergence rate, the existence of (8.10) or a numerical value for $\alpha$. The library also contains a [separate single-row temperature formula](../3d-ising-lean/Ising/PaperII/Results/CriticalPhenomena/MomentEdge.lean#L705). Numerical fits are outside these targets.
