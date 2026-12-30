## Prior art and independent audit of published weights

**Attribution.** N0 covers published schemes and routine consequences. N1 covers the local implementations, cross-checks and measured comparisons against named baselines. N2 would require a defensible advance against comparable prior work. No N2 claim is made.

| Scheme or result | Tag and scope | Source |
|---|---|---|
| RK4, LF, Strang, symmetric composition and backward error analysis | N0. Symplecticity concerns the two-form. Long-time near-conservation needs small steps and regularity. | [Hairer, Lubich and Wanner, *Geometric Numerical Integration*, 2nd ed., 2006](https://doi.org/10.1007/3-540-30666-8) |
| Y4 / FR and Y6 | N0. Forest–Ruth and the fourth-order triple jump coincide with the same choice of outer flow. Y6 uses the seven-factor solution A. | [Forest and Ruth, 1990](https://doi.org/10.1016/0167-2789(90)90019-L), [Yoshida, 1990, Table 1](https://tlakoba.w3.uvm.edu/math6737/for_final_topics/SSM_1990_Yoshida.pdf) |
| PEFRL | N0. The position form has four forces per step. | [Omelyan, Mryglod and Folk, 2002, Eq. 20](https://arxiv.org/pdf/cond-mat/0110585#page=5), [journal version](https://doi.org/10.1016/S0010-4655(02)00451-4) |
| BM6, BM11, PRK6, PRK10 | N0. BM means the kick-first SRKN families with 6 and 11 stages in Table 3. The general PRK splittings in Table 2 have 6 and 10 stages. | [Blanes and Moan, 2002, p. 318](https://personales.upv.es/serblaza/2002JCAM.pdf#page=6) |
| Chin4, force gradients | N0. Forward fourth-order factorization with a cubic term in the central kick, and higher-order extensions. | [Chin, 1997](https://doi.org/10.1016/S0375-9601(97)00003-0), [Omelyan, Mryglod and Folk, 2002](https://doi.org/10.1103/PhysRevE.66.026701) |
| FG4 | N0 kernel of Takahashi–Imada type, N1 choice and test of a processor. The original quantum trace correction and the classical change of variables have different objectives. | [Takahashi and Imada, 1984](https://doi.org/10.1143/JPSJ.53.3765), [Hairer, McLachlan and Skeel, §1.2](https://www.unige.ch/~hairer/preprints/taka-imada.pdf#page=3), [Chambers, 2019](https://doi.org/10.1093/mnras/sty3447) |
| FG6, FG8 and P4, P6, P8 | N0 composition and conjugacy principles, N1 specific combinations and tests. High-order processed modified potentials already appear in the literature. | [Wisdom, Holman and Touma, *Symplectic Correctors*, 1996, Fields Institute Communications 10, 217–244](https://web.mit.edu/wisdom/www/Symplectic_Correctors.pdf), [Blanes, Casas and Ros, Table 1](https://personales.upv.es/serblaza/2000NAA.pdf#page=5) |
| Hamiltonian spin-pair rotations, split-step Fourier NLS, BAOAB | N0. Each has a different preserved structure. | [Frank, Huang and Leimkuhler, 1997](https://doi.org/10.1006/jcph.1997.5672), [Weideman and Herbst, 1986](https://doi.org/10.1137/0723033), [Leimkuhler and Matthews, 2013](https://doi.org/10.1093/amrx/abs010) |

### Rounded tables and nearby exact algebraic solutions

The standalone command `python3 -I -B -W error audit_published.py` reproduces `published_receipt.txt` without reading C code. It gives identical output in all three requested interpreter modes. It tests printed decimals as exact fractions, then isolates nearby algebraic solutions. In a family with extra parameters, fixing some at printed values selects one representative. This does not recover unknown extra digits of an author's optimizer. The C benchmark runs ordinary binary64 weights, with extra digits for Y6A.

The middle columns below are maximum absolute word defects through nominal order \(p\), first in the free algebra and then after RKN reduction. The final column bounds **all** word defects through \(p\) on each certified box, using the free algebra except for SRKN11b.

| Source table | p | Printed, free | Printed, RKN | Refined enclosure |
|---|---:|---:|---:|---:|
| Y6A | 6 | 1.50e−15 | 2.18e−15 | <1.38e−67 |
| PEFRL | 4 | 1.73e−17 | 1.73e−17 | <1.37e−71 |
| PRK6 | 4 | 3.84e−17 | 3.84e−17 | <1.03e−71 |
| PRK10 | 6 | 1.43e−16 | 1.43e−16 | <7.23e−69 |
| SRKN6b | 4 | 1.40e−16 | 1.40e−16 | <2.05e−71 |
| SRKN11b | 6 | 1.48e−5 | 5.93e−17 | <2.08e−69 |

**The distinction matters for spins and NLS.** For quadratic kinetic energy and a position potential, \([B,[B,[B,A]]]=0\). Substitute \(ABBB\mapsto 3BABB-3BBAB+BBBA\) until no occurrence remains. With A before B, each substitution increases lexicographic order at fixed length and the leading word has no self-overlap, so reduction is unambiguous. SRKN11b has a generic degree-five residual. It is only a fourth-order baseline on unrestricted splits. PRK10 provides the general sixth-order comparison.

**Proof of isolation.** Coordinates \(z\) are the independent left halves of the outer then inner coefficient arrays. Reflection and consistency fill the middle entry or pair. For Y6A they are the first three leapfrog weights in application order. For a palindrome the first unsatisfied defect is an odd-degree Lie element. The degree-three tests use AAB, ABB. At degree five use AAAAB, AAABB, AABAB, AABBB, ABABB, ABBBB. Lyndon brackets are triangular in these words. In the RKN quotient omit AABBB and ABBBB, the leading words of the two independent degree-five consequences of the relation. For Y6A use AAB, AAAAB, AABAB. Indeed, writing the log of leapfrog as \(hF+h^3E_3+h^5E_5+\cdots\), the cubic error is a multiple of \(E_3\). On its zero set the fifth-degree error lies in the span of \(E_5,[F,[F,E_3]]\). The certified nonsingular three-row Jacobian implies that the last two tests have rank two on this span, by restricting to directions tangent to the first equation.

For the selected equations \(f\), choose independent columns by pivoting and hold every other coordinate fixed. At each rational center \(z_0\), invert the square Jacobian exactly to obtain \(J^{-1}\). The closed infinity-norm box of radius \(r=10^{-74}\) satisfies
\[
 \|J^{-1}f(z_0)\|_\infty<r/4,\qquad
 \|J^{-1}\|_\infty Lr<1/2.
\]
Here \(L\) bounds the Hessian as a bilinear map. If \(n\) coordinates vary, \(s\) bounds the column sums of absolute stage derivatives, \(C=\sum_i |c_i(z_0)|+nsr\), and \(R\) bounds the absolute coefficient sum after reducing any single word, take
\[
 L=R(ns)^2\max_{0\le j\le p-3} C^j/j!.
\]
This follows by differentiating the exponential product twice and bounding absolute coefficient sums by the scalar exponential series. One derivative analogously gives \(Rns\max_{0\le j\le p} C^j/j!\) for all words through \(p+1\). Thus \(z\mapsto z-J^{-1}f(z)\) contracts the box into itself, and the root has invertible Jacobian. It is isolated and algebraic since the system is polynomial over the rationals. The verifier also checks a nonzero degree-\(p+1\) defect throughout each box. These bounds concern formal coefficients. They do not bound trajectory errors.

## Alignment with continuum and spinor dynamics

All three requested PRs were open at the read-only inspection on 2026-12-29. The links below pin the reviewed text. No upstream code was executed.

* [#101, research intake, 5cc964c](https://github.com/Foundation-0/continuum/blob/5cc964c906658bd801d3234088987227ef74d7a8/studies/entropic-madelung-equilibrium/README.md) distinguishes an exploratory transcript from a derivation, and stationary regularity from stability under perturbation.
* [#102, d440074](https://github.com/Foundation-0/continuum/blob/d4400746ee13ca42502dafcd284fb93db056e16d/studies/entropic-madelung-equilibrium/THEOREM.md) gives a vacuum counterexample to the original horizon mechanism. Finite-time lattice invariants here carry no implication for gravitational regularity, cosmic censorship or thermodynamic equilibrium.
* [#104, c0f35da, §6](https://github.com/Foundation-0/continuum/blob/c0f35dab73a16d5ab192cf0e0631540afb578397/studies/entropic-madelung-equilibrium/connections/CONNECTIONS.md#6-the-finite-resolution-identities) separates the one-step marginal defect from path memory. Let \(\pi\) collect block masses, \(\Pi\) average within blocks, \(\Pi_\vee\) average within \(P\vee\Phi^{-1}P\), and \(\Phi_*\) push forward a finite probability law. Then
\[
 R\mu=\pi\Phi_*(\Pi_\vee\mu-\Pi\mu),\qquad
 \|R\mu\|_1\le\sqrt{2D(\Pi_\vee\mu\Vert\Pi\mu)}.
\]
Only masses of the source–destination intersections determine the next block marginal. The inequality follows from contraction and Pinsker in nats. For an exact example take \(i\mapsto i+2\pmod8\), blocks \(0,1,2,3\) and \(4,5,6,7\). A point mass at zero has fine, refined and block-averaged entropies \(0,\log2,\log4\), respectively, with \(\|R\mu\|_1=1\). Equal mass at 0 and 2 instead gives zero defect while \(D(\mu\Vert\Pi\mu)=\log2\). A projected histogram or modal entropy alone cannot estimate this closure error.

**Transfer to spinors.** For a pure quaternion \(s\), rotation through \(\theta\) about unit \(u\) is \(s\mapsto q s\bar q\) with \(q=\cos(\theta/2)+u\sin(\theta/2)\). Both signs of \(q\in S^3\) give the same spin. In the local Door 30 file `triton_kalman_csp1_scan.py`, `adjoint` divides \(m s\bar m\) by \(\|m\|^2+\epsilon\). Its norm factor is \(\|m\|^2/(\|m\|^2+\epsilon)\). Test the pure rotation and the regularized readout separately. The local SpinorFlow guide `PEER_SPINORFLOW_GUIDED_CAPACITY_EXPANSION_RAW.md` also uses damped dynamics. A conservative rotation provides a control for its precession step. Neither the full estimator nor the driven network inherits a symplecticity claim.

For unit spins, adding \(\alpha s\times(s\times\nabla H)\) gives \(\dot H=-\alpha\|s\times\nabla H\|^2\) per site in the dissipative contribution. For canonical BAOAB with constant friction and a fixed Gaussian draw, \(p\gets e^{-\gamma h}p+\eta\) in the O step scales the canonical two-form by \(e^{-\gamma h}\) and phase volume by \(e^{-d\gamma h}\) for \(d\) momentum components. Reverse-time high-order stages cannot be applied naively to the stochastic step because its covariance contains \(1-e^{-2\gamma h}\). Compare stationary sampling bias and autocorrelation for a thermostat. Reserve Casimir, volume and reversal tests for the corresponding conservative dynamics.

## SOP-27 Why-Peel and staging plan

Why can higher order fail to buy both smaller energy and smaller phase errors per second? The leading error constant depends on the observable. A symplectic map can stay on a nearby energy surface with the wrong frequency. Conjugation can correct the coordinates while leaving the kernel's eigenvalues at a fixed point unchanged. The cost of observing corrected coordinates then determines how much step refinement fits in a time budget.

| Check | Evidence and decision |
|---|---|
| T1. Implementation | Trace a decoded state, check both processor directions, and compare the rational weight audit with the implemented family. A mislabeled SRKN11b or an energy measured on internal variables can imitate a loss of order. |
| T2. Objective | Require both phase and energy on the same run. Compare echoes with cell identities. Neither a small energy error nor a recovered histogram entropy certifies return of the state. |
| T3. Cost | Count force gradients and transforms separately and include decoding in timed output. Equal kernel force counts do not fix wall time, especially for dense output. |
| T4. Decision | Promote a multiplier only after both errors improve at least eightfold against the strongest applicable comparator at a common measured budget, with repeat timings and the same observation cadence. Retain a losing configuration as a regression case. |

1. **Foundation-0/physics0.** Stage a short methods note with links to coefficient enclosures, mutation checks, the pinned C harness and complete work tables. Follow the [hub's verification and project guidance](https://github.com/Foundation-0/physics0/blob/913468f093f82d869dc58b404039ea0a416cfb80/README.md). Keep larger code and raw receipts in a companion package. Label proofs, numerical evidence and unresolved performance questions separately.
2. **Foundation-0/continuum.** Stage an independent lattice study with the volume calculation, the eight-state example, the local histograms and all reverse runs. Add a check that detects a return to the wrong cell. Link the pinned §6 of #104 and keep the gravitational hypotheses outside the claim.
3. **Moissanite-Labs follow-up.** Propose CPU fixtures for quaternion sign invariance, the regularization factor and a friction sweep with fixed draws. Require a separate sampling study before changing any training or Langevin default. This is a proposed interface only.
