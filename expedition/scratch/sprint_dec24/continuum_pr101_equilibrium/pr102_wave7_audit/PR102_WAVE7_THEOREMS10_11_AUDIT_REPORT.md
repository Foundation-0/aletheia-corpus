# Wave 7 audit of the charged clock wall

**Both geometric theorems survive at the audited head.** Theorem 11 has a sharp improvement. Charge bounds even the geometric mean $v$ of the three radii by $E_c v^6+6v^4\ge q^2$. The smallest individual radius can be arbitrarily small across initial data. Bounded logarithmic rates exclude its collapse in finite proper time along a solution.

[Live reply, comment 8189894298](https://github.com/Foundation-0/continuum/pull/102#issuecomment-8189894298) was posted on 29 December 2026 at 15:08:02 UTC and read back byte for byte. The [independent verifier](verify_pr102_wave7_theorems10_11.py) passed all three isolated runs. The [complete numerical output](receipts/normal.stdout) includes both resolutions.

| Claim at `e9050283` | Verdict | Evidence boundary |
|---|---|---|
| `CLOCK_WALL.md` §4, Thm 10 | **Verified** | Local Maxwell constraint and a repeating or translation-invariant tube. The quotient supplies the missing existence argument. |
| §4, Thm 11 | **Verified and strengthened** | Homogeneous clock evolution in proper time. The curvature estimate alone is sharp at 8, the coupled charge bound at 6. |
| `ANGULAR_WAVES.md` §4 | **Wave 6 correction verified** | All six first samples are on the expanding side. Threshold data give a product solution. A finite scan cannot prove uniqueness. |
| §2 and the joint frequency question | **Convergent for the stated mixing terms** | The full scattering remainder and exchange with the horizon limit still need uniform control. |
| Deformed charge A | **Analytically supported** | Exact smooth constrained slices. Nine independent initial solves passed. |
| B, C and D | **Testable with qualifications** | No nonlinear outcome inferred. Phase 1.9 leaves part of the second cycle open. The local denominator can vanish on admissible data. |

## 1. Evidence and scope

The [PR head](https://github.com/Foundation-0/continuum/commit/e90502837f0e82b234fe0514979343ea8d20b3e2) was `e90502837f0e82b234fe0514979343ea8d20b3e2` on `bayan/amazing-sagan-la2z5w`, tree `2a10876bfcf7fed94796a69cc2faa159765401df`. The head and thread were unchanged before posting. The [question](https://github.com/Foundation-0/continuum/pull/102#issuecomment-8188438504) was posted by orda-aska at 14:17:09 UTC.

I used `gh api` for PR metadata, comments, history, tree and branch files. [The fetcher](fetch.py) checks decoded sizes and Git blob IDs. The directory in the repository is `studies/entropic-madelung-equilibrium/`. Code snapshots were read for conventions and tests. The independent program neither runs nor imports them. No clone, Lean execution or GPU work was used.

| Snapshot | Git blob SHA |
|---|---|
| [CLOCK_WALL.md](source/CLOCK_WALL.md) | `ab06448fc30043f568e2fe13b6719b8a7fb1a64d` |
| [ANGULAR_WAVES.md](source/ANGULAR_WAVES.md) | `befe43593378f4245c109d38fe32691fe62dce3a` |
| [PREREGISTRATION_DEFORMED_CHARGE.md](source/PREREGISTRATION_DEFORMED_CHARGE.md) | `00b06dce8cc4be19c80bd2b97a8b2b3d0309d874` |
| [ROTATING_INTERIOR.md](source/ROTATING_INTERIOR.md) | `0a6212bd34e401f18b341723f83f68243ff5391c` |
| [MATTER_CLOCK.md](source/MATTER_CLOCK.md) | `b30f9304170f930c1ff4cdb4b2f596221f06f4ff` |
| [verify_unequal_axes.py](source/verify_unequal_axes.py) | `52ac65a21f220c8c3c24fdbc3f8d9fe90a36064b` |
| [verify_clock_spin.py](source/verify_clock_spin.py) | `e47cd04d5d2267b2fb211ecaf9ac4ae8e055aa0a` |
| [verify_clock_wall.py](source/verify_clock_wall.py) | `90323261ed9bcc70c6aaccb51dcc3fc31bdf5ab1` |
| [verify_angular_waves.py](source/verify_angular_waves.py) | `0ac949e2e0eb3d786caaae27e0aa2fde75b2d62f` |

The [triage](../ORDA_ASKA_WAVE7_TRIAGE_REPORT.md) and [Wave 6 audit](../pr102_wave6_audit/PR102_WAVE6_INDEPENDENT_AUDIT_REPORT.md) supplied prior targets. The new calculations distinguish the clock potential $U=E(\phi)$ from the Maxwell electric field $\mathbf E$. Units are $G=c=1$.

## 2. Theorem 10

### Compactness and topology

Lines 106–116 explicitly assume repetition along the tube or invariance under all longitudinal translations. Interpret repetition as an isometric period with compact quotient. A cross-section is a closed oriented surface representing the fibre generator. A contractible small sphere carries zero net charge and is outside this definition.

1. Divide by one period, chosen arbitrarily in the invariant case. Double it if necessary to preserve orientation. In the product case the quotient is $S^2\times S^1$, with $H_2=\mathbb Z$ and $\pi_1=\mathbb Z$. The same argument works for the oriented sphere mapping torus.

2. Minimize mass in the integral fibre class. Compactness and codimension-one regularity give a finite union of disjoint smooth embedded orientable stable minimal components with positive integer multiplicities. See [Chodosh, Theorem 12](https://web.stanford.edu/~ochodosh/CIMAT-notes-2019.pdf#page=8).

3. A connected component with nonzero class is nonseparating. A loop across it once, returning in the complement, proves primitivity. Thus it is a generator up to sign. Keeping just this component with appropriate orientation already represents the target class. Minimality excludes extra components and multiplicity.

4. Every loop in it can be pushed into a disjoint parallel copy. Its intersection with the generator is zero, hence its image in $\pi_1$ of the quotient is trivial. It lifts to a compact embedded copy upstairs. The covering sends the upstairs fibre generator to the downstairs generator.

5. Any upstairs competitor projects to an integral cycle in that class of mass at most its area, even if the projection overlaps. Thus the lift minimizes upstairs. Gauss's law gives flux $4\pi Q$ there even if only the metric was periodically identified.

A stable comparison surface alone would bound its own area. Minimization is what transfers the result to every competitor. A positive first eigenvalue is unnecessary. In the product cylinder translation supplies a Jacobi field with eigenvalue zero. No genus-zero assumption is needed.

### Signs, stability and the clock

Use $II,H$ for the second fundamental form and trace of the surface in the slice. Write $K_{ij},K$ for the spacetime slicing data. For the two-sided minimizer the Gauss identity and second variation with normal speed 1 give

$$
R_3=2K_\Sigma+|II|^2-H^2+2\operatorname{Ric}(\nu,\nu),\qquad
0\le-\int_\Sigma(\operatorname{Ric}(\nu,\nu)+|II|^2)\,dA .
$$

Since $H=0$, $\int_\Sigma(R_3+|II|^2)\,dA\le4\pi\chi(\Sigma)\le8\pi$. Mere minimality would leave the sign of the Ricci integral uncontrolled. A volume-preserving stability test alone could also exclude the constant test function.

At lines 46–54 the lapse is local. Varying it at fixed velocities reverses the kinetic shear sign and removes the term linear in $NK$. With nonnegative uncharged matter energy $\rho_o$, the resulting constraint is

$$
R_3+U=|\sigma|^2+2(|\mathbf E|^2+|\mathbf B|^2)+16\pi\rho_o,
\qquad 0\le U=E_c\sin^2(w\phi)\le E_c.
$$

There is no hidden maximal or time-symmetric hypothesis. In ordinary GR, $R_3=16\pi\rho+|\sigma|^2-2K^2/3$ at zero cosmological constant. For the GR choice $U=2\phi^2/3$ with $K=-\phi$ the two equations agree. Arbitrarily large trace without a cap would invalidate the lower estimate.

For example, take a round cylinder of radius squared $1/2$, $Q=1$, normal electric field 2, $K_{ij}=Kh_{ij}/3$, $K^2=6$. Both GR constraints and Gauss's law hold. The stable slice has $R_3=8-4=4$ and area $2\pi<4\pi$. This tests the need for a trace or potential bound. These data do not satisfy the capped constraint for $E_c<4$.

### Charge, equality and the limit

Cauchy–Schwarz gives $\int |\mathbf E|^2\ge\int E_\nu^2\ge(4\pi Q)^2/A$. Hence

$$
\frac{32\pi^2Q^2}{A}\le8\pi+E_c A,\qquad
E_c z^2+2z-2Q^2\ge0,\quad z=A/(4\pi).
$$

The nonnegative root is $2Q^2/(1+\sqrt{1+2E_c Q^2})$. This form avoids cancellation. It equals $Q^2-E_c Q^4/2+O(E_c^2 Q^6)$ at fixed charge. The factor 2 follows from $16\pi\rho_{\rm EM}=2(|\mathbf E|^2+|\mathbf B|^2)$. For $Q=0$ the area estimate is vacuous.

A round product with $z$ at the root, $U=E_c$, pure uniform normal electric field and zero shear realizes equality as initial data. Equality requires vanishing discarded nonnegative terms on the minimizer, genus zero, $II=0$ and constant normal field. Stability with equality for 1 puts it in the Jacobi kernel, so $\operatorname{Ric}(\nu,\nu)=0$ there. The induced curvature is constant. No global rigidity was assumed.

[Dain, Jaramillo and Reiris, Theorem 4.4 and (43)](https://arxiv.org/pdf/1109.5602#page=14) give the matching geometric stable-minimal-surface inequality under $R\ge2|X|^2$. Their Theorem 2.1 uses spacetime stability of a marginally trapped surface. Their Theorem 2.2 has maximal, complete, asymptotically flat initial data. The limit matches the coefficient without recovering unrestricted GR dynamics.

### Jensen and the nonlinear counter-test

$E_c$ caps the clock potential. Maxwell energy remains quadratic at every flux. For equal areas carrying signed normal fluxes 0 and 2 the mean source is 4, versus 2 at the mean field. Variance can only raise the lower bound.

For comparison, in Born–Infeld theory the source-free flux is electric displacement $D$. Using the [Born–Infeld Hamiltonian](https://link.springer.com/article/10.1007/s00332-018-9479-5), subtracting vacuum energy and fixing the Maxwell normalization, pure electric data have

$$
f(D)=16\pi\rho=4b^2\big(\sqrt{1+D^2/b^2}-1\big),\quad
f''(D)=4(1+D^2/b^2)^{-3/2}>0 .
$$

It is concave in $D^2$ and convex in signed $D$. Jensen applies to $D_\nu$ directly. Using concavity on the mean square would give an upper estimate. At $b=1$, $f(1)<[f(0)+f(2)]/2<f(\sqrt2)$. In terms of physical electric field the energy is $4b^2[(1-E^2/b^2)^{-1/2}-1]$, strictly convex on $|E|<b$.

The Born–Infeld condition would be $4b^2(\sqrt{z^2+Q^2/b^2}-z)\le 2+E_c z$. At $b=Q=1$, $z=3/4$, the source is $8/3=R_3$ on a round product at $U=0$. It violates the Maxwell floor with $E_c=1/2$. This is a change of theory. Even a uniform field distinguishes the two inequalities.

For a genuinely nonconvex toy response $2D^2/(1+D^2)$ the same split gives $4/5<1$. Smooth near-step profiles retain the strict inequality. No such Jensen failure occurs in the posted theory.

### How much repetition matters

Drop repetition and the asserted attainment can fail. On $dz^2+r(z)^2 d\Omega^2$ take $r=2-\delta\tanh z$ with $\delta>0$ small. Angular projection bounds the area of a generator below by $4\pi(2-\delta)^2$, approached at $+\infty$. On a closed minimal surface $\Delta_\Sigma z=(r'/r)(2-|\nabla_\Sigma z|^2)<0$, impossible by integration.

This complete example admits $Q=1$, $U=0$, zero extrinsic curvature and nonnegative remaining energy. Indeed $R_3=2(1-r'^2)/r^2-4r''/r>2/r^4$ uniformly for small $\delta$. It refutes automatic attainment, while respecting the area inequality.

**A separate extension to complete smooth tubes.** One can avoid attainment by minimizing area with a volume penalty on long compact bands. This argument goes beyond the text. It uses the [existence and variation statements in Sun and Zhu, Lemmas 2.2–2.3](https://arxiv.org/pdf/2504.03316#page=6).

Fix a separating competitor $S$ and its negative side $\Omega_0$. Signed distance to $S$ is proper by completeness. Smooth it within 1 with Lipschitz constant at most 2 by [Azagra et al.](https://arxiv.org/abs/math/0602051), then compose with a smooth nondecreasing contraction flat at zero on $[-1,1]$ and linear at infinity. The resulting $f$ has the correct weak signs and $|\nabla f|\le2$.

Choose regular cut levels $\pm\pi/(2\delta)$ along a sequence $\delta\downarrow0$. In the intervening band containing $S$, let $h=-4\delta\tan(\delta f)$. It tends to $+\infty$ at the negative boundary and $-\infty$ at the positive one. Minimize perimeter minus $\int(\chi_\Omega-\chi_{\Omega_0})h$ with fixed ends. The penalty is nonnegative, hence total interior area is at most $|S|$.

Some boundary component represents a nonzero class upstairs by homology, so its absolute flux is at least $4\pi|Q|$. On it $H=h$. Testing stability by 1 on that component gives

$$
\int(R_3+|II|^2+h^2+2\nu h)\,dA\le8\pi .
$$

Since $2|\nabla h|\le16\delta^2+h^2$, the same quadratic holds with $E_c+16\delta^2$ for that component and hence for $S$. Taking $\delta\to0$ proves the floor for complete smooth tubes with the pointwise bound and conserved flux. The periodic proof needs none of this additional machinery.

## 3. Theorem 11

### Which radii and which dragging

Lines 122–136 use the **largest** radius $\ell$. Let $A\le B\le C$ be a sorted copy of $r_1^2,r_2^2,b^2$. Define $V=r_1r_2b$, $v=V^{1/3}$ and $\ell=\sqrt C$. Sorting is pointwise. Evolution retains the original labels, since the third direction is coupled to the light field. Crossing of two radii causes no change of equations.

The numerical model at `verify_unequal_axes.py` lines 1–7, 51–95 has one twist $w(t)$ in the third invariant one-form and a Maxwell potential $A_z(t)\,dz+u(t)\sigma_3$. Here $w$ denotes dragging. It is part of the spatial metric. A freely chosen time-dependent coordinate shift would be a different object. The theorem concerns solutions of the field equations, with arbitrary admissible initial dragging.

Use unscaled left-invariant forms $d\sigma_1=-\sigma_2\wedge\sigma_3$ cyclically. In the orthonormal sphere frame the cyclic bracket coefficients are $n_i=2r_i/(r_jr_k)$ with $r_3=b$. The connection identity $2\langle\nabla_i e_j,e_k\rangle=c_{ijk}-c_{jki}+c_{kij}$ gives $\operatorname{Ric}_i=[n_i^2-(n_j-n_k)^2]/2$. The trace gives

$$
R_S=\frac{2[2(AB+BC+CA)-A^2-B^2-C^2]}{ABC}
=\frac8C-\frac{2(A+B-C)^2}{ABC}.
$$

The normal to a sphere in the spatial four-metric is $(\partial_z-w X_3)/a$. Its acceleration vanishes and its second fundamental form has zero trace since the invariant shift is divergence free. Its squared norm is $W=(w/a)^2(r_1/r_2-r_2/r_1)^2/2$. The spatial scalar curvature is $R=R_S-W$ by the normal evolution identity and Gauss.

In a diagonal invariant sphere frame with all three spatial twists $w_i$ the deficit is $\sum_i(w_i/a)^2(r_j/r_k-r_k/r_j)^2/2$. Each rotation contributes a different off-diagonal pair. The verifier contracts the connection in the original nonorthogonal four-frame using rational data, including simultaneous twists. All 12 tests agree. Equality of the two relevant radii removes that twist's curvature cost.

### Electric energy and torque

Use $h_i=\dot r_i/r_i$ for $i=1,2,3$, $h_0=\dot a/a$, $K=\sum h_i$ and $s_i=h_i-K/4$. Put $T=w/a$, $d=b\dot w/(2a)$ and $S=\sum s_i^2+d^2/2$. The gravitational kinetic term includes both off-diagonal entries. The physical Maxwell components in the source normalization are

$$
e=\frac{\dot A_z-w\dot u}{a},\qquad
f=\frac{2\dot u}{b},\qquad m=\frac{4u}{r_1r_2}.
$$

The Maxwell Lagrangian per invariant coordinate volume is $aV(e^2+f^2-m^2)$ at unit lapse. The cyclic momentum is $2Ve=2q$. Thus $e=q/V$ and the energy $F+M=e^2+f^2+m^2\ge q^2/(ABC)$, with $F=e^2+f^2$ and $M=m^2$. For arbitrary twists the same normal-flux estimate uses $F_{tz}-\sum w_iF_{ti}$. Other squared components remain nonnegative.

The 5D $q$ absorbs the field normalization. It is distinct from the 4D $Q$. Suppressing $u$ during charged rotation generally violates Maxwell evolution. Define $J=dr_1r_2b^2/2$. Variation gives

$$
\dot J=-\frac{bT(r_1^2-r_2^2)^2}{r_1 r_2}-2q\dot u .
$$

Thus $J+2qu$ is constant for $r_1=r_2$. The uncharged torque in §6 by itself would fail that test. The charged code includes both terms.

### Two different optimal constants

The Hamiltonian constraint is $S+F+M=U+R$. The stated bound follows from
$q^2/C^3\le q^2/(ABC)\le U+R\le E_c+8/C$.
The last coefficient is sharp **for the scalar estimate**. The distinct squared axes $(3,4,7)$ give $A+B=C$, and $W=0$ for zero twist.

But $ABC=C^3$ requires all axes equal, which is incompatible with $A+B=C>0$. Retaining $ABC$ gives a stronger polynomial. Write $p=A+B+C$, $s=AB+BC+CA$, $P=ABC$ and $N=8AB-2(A+B-C)^2=2(4s-p^2)$. Direct expansion gives

$$
6C^2-N=4C(2C-A-B)+2(A-B)^2\ge0 .
$$

Even the geometric mean suffices. Schur's inequality $p^3+9P-4ps\ge0$ follows by grouping the $B,C$ terms in $\sum_{\rm cyc}A(A-B)(A-C)$ into $(C-B)^2(C+B-A)$, leaving $A(B-A)(C-A)\ge0$. Consequently $N\le18P/p\le6P^{2/3}$. Hence

$$
\boxed{q^2\le E_c P+N\le E_c v^6+6v^4\le E_c\ell^6+6\ell^4.}
$$

The cap coefficient 1 and curvature coefficient 6 are simultaneously sharp. At any round radius $r>0$ set $U=E_c$, $K=S=W=f=m=0$ and $q^2=E_c r^6+6r^4$. These are admissible instantaneous data. For strictly distinct radii one can approach those data with slightly enlarged unequal axes, using the small positive budget for trace-free stretching. Equality on the round boundary suffices for optimality.

### Why the smallest radius cannot vanish at finite time

Let $\lambda>0$ solve $E_c\lambda^6+6\lambda^4=q^2$. Since $\ell\ge v\ge\lambda$, put $B_*=E_c+8/\lambda^2$. Then $S+F+M+W=U+R_S\le B_*$. The clock gives $K^2=(4/3)U(1-U/E_c)\le E_c/3$. Thus for each of the four lengths $x$, including $a$,

$$
\left|\frac{d\log x}{dt}\right|\le L_*=\sqrt{B_*}+\frac14\sqrt{E_c/3},
\qquad x(0)e^{-L_* t}\le x(t)\le x(0)e^{L_*t}.
$$

This excludes a finite-time cigar or pancake even if a radius falls while the others grow. For an invariant metric with moving eigenvectors the same argument bounds $\partial_t\log h(Y,Y)$ for each fixed invariant vector $Y$ by $2L_*$ in zero time shift. The positive matrix and its inverse stay bounded on finite intervals without differentiating ordered eigenvectors.

For the active clock $\dot\phi=S+(2F+M+U)/3$ is bounded. Also $|\dot w|\le2a\sqrt{2B_*}/b$, $\dot u=bf/2$, $\dot A_z=ae+w\dot u$. This controls the coordinate fields on each finite interval, including $W=0$. The right side of the reduced system is smooth on this region, so local solutions extend past every finite endpoint. There is no division by $K$ at a turn.

In a fixed invariant frame these bounds control the metric, inverse, extrinsic curvature, Maxwell fields and clock in the homogeneous equations. The numerical integrations cover the aligned §6 system only. They do not test independently prescribed shifts, inhomogeneity, an alternative stopping law, affine completeness or a curvature bound uniform as $t\to\infty$.

The source's last sentence at line 124 goes too far literally. The clock can start at zero and potentials or individual field components can vanish. The lengths stay positive and the normal electric field is nonzero. Also $W$ bounds only a weighted twist. Neither $w$ nor its coordinate derivative needs a uniform bound over infinite time for continuation.

There is **no positive universal floor for the smallest radius**. For $E_c=q=1$ take $(r_1,r_2,b)=(1/N,N,N)$ for $N\ge2$, $U=1$ and no dragging or transverse field. Then $V=N$ and $R_S=8/N^2-2/N^6$. The positive budget $1+R_S-1/N^2$ fixes the shear norm. Perturb the equal pair slightly to separate the axes. The minimum can approach zero across initial data.

### Independent evolution and exact constraint propagation

The solver uses physical lengths, fields and rates. It evolves $U,K$ as a polynomial pair. Write $\Delta=(r_1/r_2-r_2/r_1)^2$, $D=T^2[(r_1/r_2)^2-(r_2/r_1)^2]/2$ and $P_\phi=\dot\phi$. The half-gradient of the reduced Lagrangian in log lengths at fixed velocities, after removing common terms, is

$$
G=\big(W-d^2/2-e^2,\ -\operatorname{Ric}_1-D+M,\
-\operatorname{Ric}_2+D+M,\ -\operatorname{Ric}_3+d^2/2-f^2\big).
$$

The independent system is

$$
\begin{aligned}
\dot s_i&=G_i-\tfrac14\sum_jG_j-Ks_i,&
\dot T&=2d/b-h_0 T,\\
\dot d&=-2T\Delta/b-2ef-(h_1+h_2+2h_3)d,&
\dot e&=-(K-h_0)e,\\
\dot f&=ed-n_3 m-(K-h_3)f,&
\dot m&=n_3 f-(h_1+h_2)m,\\
\dot U&=-3KP_\phi/2,&
\dot K&=(2U/E_c-1)P_\phi .
\end{aligned}
$$

For $\mathcal C=S+F+M-R-U$, differentiation gives
$\partial_t(S+F+M-R)=-2KS-3KF/2-KM+KR/2$.
Here $\dot R_S=-2\sum_{i=1}^3 h_i\operatorname{Ric}_i$ and $\dot W=2dT\Delta/b-2h_0W+2D(h_1-h_2)$. The $edf$, $n_3fm$ and twist exchanges cancel. Substitution yields

$$
\boxed{\dot{\mathcal C}=-K\mathcal C/2,\qquad
\mathcal C\sqrt{aV}=\mathrm{constant}.}
$$

This off-constraint identity is for the displayed extension of the ODE. Zero initial residual propagates exactly in the continuum. The clock relation, trace and $Ve=q$ also propagate. The verifier checks all these identities and torque on 250 rational states, including data away from the constraint. The discretization has truncation error and uses no projection.

### Numerical attempts to force collapse

Classical RK4 at $h$ and two half steps gives the extrapolated update $y_{h/2,h/2}+(y_{h/2,h/2}-y_h)/15$. The local scale dividing the step parameter is $\sqrt{E_c}+\max n_i+\sqrt{S+F+M+W}+|T|(r_1/r_2+r_2/r_1)$. Every run truncates the last step to the requested time. The relative residual is $|\mathcal C|/(S+F+M+|R|+|U|)$.

The six stress tests used 44 decimal digits, step parameters 0.012 and 0.006 and freely specified trace-free directions rescaled once at initialization. The first three tests target large hierarchy, large angular momentum relative to flux and a very small initial radius. The last tests exercise competition near the floor, a small charge at high cap and exact total spin in the equal-axis sector.

| Test | Initial radii | $E_c$ | $q$ | $J_0$ | End $t$ | Fine steps |
|---|---|---:|---:|---:|---:|---:|
| Hierarchy | 128, 1, 1/128 | $10^9$ | $10^{-8}$ | 0.2 | 0.0001 | 1099 |
| Spin | 40, 25, 30 | 10 | $10^{-9}$ | $10^6$ | 1.2 | 1533 |
| Pancake | $10^{-4},10^4,10^4$ | 1 | 1 | 1 | 0.0005 | 1668 |
| Charge | 0.351, 0.36, 0.355 | 30 | 0.3 | 0.009 | 0.45 | 1421 |
| Tiny | 0.001, 0.0011, 0.0013 | $10^8$ | $10^{-6}$ | $10^{-10}$ | 0.00045 | 1186 |
| Axial | 1.1, 1.1, 1.3 | 30 | 0.3 | 2 | 1.8 | 12226 |

| Test | Minimum individual axis | Minimum largest axis | Minimum $V$ | Max relative residual | Max absolute residual |
|---|---:|---:|---:|---:|---:|
| Hierarchy | 0.00603929 | 73.86823 | 0.973106 | $6.93\,10^{-16}$ | $2.86\,10^{-7}$ |
| Spin | 25 | 32.5533 | 29180.5 | $1.90\,10^{-16}$ | $8.02\,10^{-16}$ |
| Pancake | 0.0000999567 | 10000 | 9998.56 | $9.00\,10^{-19}$ | $1.80\,10^{-18}$ |
| Charge | 0.334212 | 0.341506 | 0.0384741 | $1.54\,10^{-16}$ | $1.73\,10^{-14}$ |
| Tiny | 0.000663606 | 0.000699404 | $3.119\,10^{-10}$ | $9.52\,10^{-18}$ | $5.25\,10^{-10}$ |
| Axial | 0.685628 | 1.214899 | 0.578320 | $3.30\,10^{-17}$ | $1.52\,10^{-16}$ |

Extrema in this table are over accepted nodes. The largest normalized endpoint change was $1.69\,10^{-13}$ using $|\Delta y|/(1+|y_{\rm fine}|)$. The largest relative change of a sampled minimum was $4.40\,10^{-5}$. The worst fine relative flux error was $1.86\,10^{-16}$. The large absolute residual in the first row reflects the size of the curvature and shear terms.

For the five published cases I used binary64 with step parameters 0.036 and 0.018. I refined the largest-axis minimum within adjacent steps by direct integration to trial times, since the active axis can switch at a cusp. The two refined minima differed by at most $7\,10^{-9}$ across step sizes. This is a numerical consistency test, without interval certification.

| $J_0,E_c,\beta,q,t$ | Published minimum | Refined minimum | Floor 8 | Floor 6 | $J(t)$ | Peak relative residual |
|---|---:|---:|---:|---:|---:|---:|
| 2, 30, 0.2, 0.1, 12 | 0.225 | 0.225000684 | 0.182574 | 0.193562 | -0.0079441 | $8.80\,10^{-11}$ |
| 2, 30, 0.2, 0.5, 12 | 0.449 | 0.448094708 | 0.377730 | 0.391830 | 1.6353964 | $2.43\,10^{-11}$ |
| 0.4, 1000, 0.3, 0.02, 4 | 0.100 | 0.099925980 | 0.073843 | 0.076275 | -0.0027027 | $1.97\,10^{-11}$ |
| 0.4, 1000, 0.05, 0.1, 7 | 0.244 | 0.243793608 | 0.138495 | 0.140423 | 0.0392538 | $3.20\,10^{-11}$ |
| 0, 30, 0.2, 0.3, 8 | 0.337 | 0.337313114 | 0.302520 | 0.316228 | 0 | $1.02\,10^{-11}$ |

The second row differs at the displayed precision. At accepted nodes alone I found 0.448735 and 0.448458 before refinement. Source lines 119–130 sample after each step and can overshoot the endpoint. This is consistent with the small table differences, including the displayed $J=1.63$. The charge conclusion is unchanged. The proof, independent of the finite runs, supplies global continuation.

## 4. Angular waves and the reply to the joint-limit question

### What the calculation proves

The [original triage run](receipts/triage-I-B.txt) was repeated in all three modes. All outputs match `e945615d77a4417d47dd2eafb1ee0d56bb8a53004cf82e58d4daab98a540a188`. This is the hash of stdout. The new program independently checks the discrete sum, the thermal factor and both powers.

At each of the two joins put $g=a/r>0$, $L=\ell(\ell+1)$ and $\omega^2=k^2+g^2L$. The Wave 6 metric jump has magnitude $J_4=8(2/r^2-Q^2/r^4)^3/(9E_c)$ for the fourth proper-time derivative of $\log r$. The identical leading jump of $\log a$ cancels in $\log g$. The jump in the second conformal derivative of $r''/r$ has magnitude $a^4J_4$.

To see the power uniformly **at a join**, set $p=\sqrt{k^2+L}$, $b=\omega/p$ and change variable by $d\xi=b\,d\eta$, $Y=\sqrt b\,\psi$. On a compact neighborhood $b$ has a direction-independent positive lower bound. The transformed equation has frequency squared $p^2+W$ with

$$
W=-\frac{r''}{rb^2}-\frac{b_{\xi\xi}}{2b}+
\frac{b_\xi^2}{4b^2}.
$$

Here primes on $r$ denote conformal derivatives. Since $g$ has no fourth derivative jump, $|[W_{\xi\xi}]|=a^4J_4/b^4$. Matching the local adiabatic waves gives $|B_j|\simeq |[W_{\xi\xi}]|/(16p^4)=a^4J_4/(16\omega^4)$. Equivalently the second derivative jump gives the boundary term after three integrations by parts against the oscillatory factor and a prefactor $1/(2p)$.

For two terms $(|B_1|+|B_2|)^2\le2\sum|B_j|^2$. The square has, for $\ell\ge1$,

$$
(2\ell+1)\int_0^\infty \frac{k\,dk}{(k^2+g^2 L)^4}
=\frac{2\ell+1}{6g^6 L^3}=O(\ell^{-5}).
$$

The continuum ultraviolet integral on $k^2+g^2\ell^2\ge R^2$ in the first quadrant equals $1/(8g^2 R^4)$ with weight $k\ell$. The uncut power law would diverge at the origin. The $\ell=0$ ultraviolet integral starts at a positive cutoff. At small $k$ one must use the actual low-frequency solutions.

For $n=(e^{2\pi k/\kappa_n}-1)^{-1}$,

$$
\sqrt{n(n+1)}=\frac{1}{2\sinh(\pi k/\kappa_n)},\qquad
\int_0^\infty\frac{k\,dk}{2\sinh(\pi k/\kappa_n)}=\frac{\kappa_n^2}{8}.
$$

The second identity follows by expanding in odd exponentials. This avoids a sharp division between bounded and growing $k$, including slowly growing $k$. With $\omega^{-4}\le g^{-4}L^{-2}$ the angular tail from $\ell=N$ is bounded by a constant times

$$
\sum_{\ell=N}^\infty\frac{2\ell+1}{L^2}
=\sum_{\ell=N}^\infty\left(\ell^{-2}-(\ell+1)^{-2}\right)=N^{-2}.
$$

If a quadratic term also has a thermal factor $1+2n$, its extra small-$k$ contribution is summable by $\int k n\,dk=\kappa_n^2/24$. At $\ell=10000$ the new program gets doubling ratios 0.031254, 0.125009 and 0.062506 for the integrated square summand, cross envelope and fixed-$k$ mixing.

### Boundary of that conclusion

The coefficient $B_j$ is local mixing in an adiabatic basis. The $\beta$ at lines 24–28 is the whole horizon-to-horizon transformation. At fixed $k=\kappa_L/10$, $Q=0.4$, $E_c=100$, $\ell=16$, Wave 6 measured $|\beta|^2\simeq44.2$ while $n_{\rm out}/n_R\simeq1.000002$. Substitution of the local estimate for that global coefficient would lose essential cancellations.

The factor $g$ tends to zero at horizons, so the compact-neighborhood estimate cannot simply be extended to the ends. A sufficient bound at large $k+\ell$ for the remaining occupation difference would be a constant times $(1+k+\ell)^{-8}+(1+k+\ell)^{-4}/\sinh(c k)$, $c>0$. The branch has a hand argument for the leading terms. A bound on the full remainder through the horizon layers is still missing.

At fixed finite $\ell$, the low-frequency reflected amplitude tends to $-1$ in the absence of a zero resonance. The incoming state correlation cancels the leading singular pair in the positive-square formula of Wave 6. The moment calculation alone gives no uniform interchange with a point-split stress limit across a $C^3$ join. In particular a zero of the moment only removes the leading term.

### Wave 6 corrections

The six threshold tests integrate the running background in proper time, locate the requested phase by bisection and test opposite signs of $s_n$ at the previous root estimate plus and minus $10^{-7}$. All six first scan charges in `verify_angular_waves.py` lines 328–336 give $s_n<0$.

| Turns | $E_c$ | Threshold estimate | First sample | $r_ns_n$ there | Charge of lowest reported sample |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0.688087363 | 0.6885 | -0.00087533 | 0.95 |
| 1 | 10 | 0.383819634 | 0.3842 | -0.00116314 | 0.9 |
| 1 | 100 | 0.189535671 | 0.1897 | -0.00093762 | 0.1897 |
| 1 | 1000 | 0.089867339 | 0.0899 | -0.00037833 | 0.0899 |
| 2 | 10 | 0.186045124 | 0.1862 | -0.00104726 | 0.5 |
| 2 | 100 | 0.073319267 | 0.0734 | -0.00134384 | 0.22 |

At $K=s_n=0$ the constraint gives $r_n=|Q|$. The stopped electrovac solution has constant sphere and $a=a_n\cos((t-t_n)/|Q|)$. Thus the revised text handles the exact edge correctly. The row with 0.0899 would benefit from extra threshold digits. The published threshold and sample look identical after rounding.

The updated §4 separates first samples from lowest computed values and lists the shorter scan ranges. The Wave 6 counterexample $357.77>90.44$ at $E_c=1$ now agrees with the description. The previous independent sign brackets $[0.206,0.2065]$ and $[0.101,0.102]$ stand. I did not repeat the expensive quantum scattering scan to certify every table minimum. Uniqueness and exclusion beyond the scan remain open.

Line 163 of `CLOCK_WALL.md` now records the asymptotic $1/3$, with losses $\log2$ approaching a whole phase and $\log(3/2)$ departing. `ANGULAR_WAVES.md` lines 45–53 include the fourth derivative correction and the joint count. The same file still quotes 0.2 as a lower scale at line 68 where Wave 6 found an upper bound 0.18687 in one row. This is at best a rounded scale estimate.

## 5. Deformed charge preregistration

### History and interpretation

The [history](history.json) records the original at `ce2e35f86b2d5e163fac54063c6bb7abdf2d45cd`, 14:02:40 UTC, [blob](source/prereg_ce2e35f8.md) `4d48db9d62bf5e1cda33cd77f556f08761e6a7c3`. The nine cases and original pass criteria are unchanged above Changes.

The first amendment is dated 14:18 and committed at 14:20:20 in `a64e567f02d47918440c7cbccdfe14716e252cb2`, [blob](source/prereg_a64e567f.md) `25b4edf4fa71bf4de6513db9f4231437927d3cd6`. It replaces the placeholder with the revised denominator, growth number and starting shear. The second amendment appends the phase and grid rules at the audited head.

The 14:39 amendment discloses exploratory results on all nine cases. Report the later grid and horizon choices as informed by those trials. Preserve the initial questions separately. The pinned tree contains neither `DEFORMED_CHARGE.md` nor `verify_deformed_charge.py`. The checks below cover the setup, initial constraints and independent linear controls.

### A consistent realization of all nine starts

I used $x=\cos\theta$, $r_0=(3+\sqrt{9-8Q^2})/4$, $s_0^2=(1-Q^2/r_0^2)/(3r_0^2)$, and a round conformal seed. The prescription leaves the precise conformal weights and the meaning of $\mu$ implicit. These are explicit choices for an independent comparison.

Set $h=\psi^4\bar h$, $\sigma^i{}_j=\psi^{-6}\bar\sigma^i{}_j$ and $E^i=\psi^{-6}\bar E^i$ with $\bar{\mathbf E}$ longitudinal of magnitude $Q/r_0^2$. Initially $\mathbf B=0$. This preserves the densitized flux and the divergence of trace-free transverse shear up to the conformal weight. The mixed off-diagonal partners must represent one symmetric covariant tensor.

For the axial quadrupole $P'_2(x)=3x$ write the small metric twist as $\omega=W(t)P'_2(x)$ and $D_0=r_0\dot W(0)/a_0$, $W(0)=0$. Its shear contribution is $(9/2)D_0^2 x^2(1-x^2)$, with peak $9D_0^2/8$. Setting the maximum local fraction of total shear to $\varepsilon$ gives

$$
\bar S=6s_0^2+\frac92 D_0^2 x^2(1-x^2),\qquad
D_0^2=\frac89\,6s_0^2\frac{\varepsilon}{1-\varepsilon}.
$$

Both shear pieces scale as $\psi^{-12}$, so this fractional definition survives the solve. The divergence of the added shear vanishes on the round product by axial symmetry and $z$ independence. Its angular momentum integral vanishes by oddness. The full momentum equation later includes Maxwell momentum. Keeping the coordinate component $E^z$ fixed while solving for $\psi$ would change $Q$.

At the initial slice $U=0$ the scalar constraint becomes

$$
-8\partial_x[(1-x^2)\psi_x]+2\psi
=r_0^2\bar S\,\psi^{-7}+2(Q/r_0)^2\psi^{-3}.
$$

The constant 1 and a large constant give lower and upper solutions. The difference of any two positive solutions satisfies an elliptic equation with strictly positive zeroth-order coefficient, proving uniqueness. The verifier expands $\psi-1$ in even Legendre modes through degrees 16 and 28 and iterates with the round linearized operator. It checks the residual at 251 points including both symmetry endpoints.

| $Q$ | $E_c$ | $\varepsilon$ | Area floor | Initial area | $r_0D_0$ | Max scaled residual |
|---:|---:|---:|---:|---:|---:|---:|
| 0.9 | 30 | 0.0001 | 2.531171 | 16.528717 | 0.00826459 | $2.00\,10^{-15}$ |
| 0.9 | 30 | 0.01 | 2.531171 | 16.553157 | 0.0830581 | $2.44\,10^{-15}$ |
| 0.9 | 30 | 0.1 | 2.531171 | 16.796886 | 0.275472 | $2.00\,10^{-15}$ |
| 0.5 | 100 | 0.0001 | 0.771755 | 25.034803 | 0.0124693 | $2.50\,10^{-15}$ |
| 0.5 | 100 | 0.01 | 0.771755 | 25.097001 | 0.125315 | $2.83\,10^{-15}$ |
| 0.5 | 100 | 0.1 | 0.771755 | 25.714920 | 0.415623 | $2.47\,10^{-15}$ |
| 0.2 | 300 | 0.0001 | 0.167552 | 27.770138 | 0.0132128 | $3.75\,10^{-15}$ |
| 0.2 | 300 | 0.01 | 0.167552 | 27.843405 | 0.132787 | $2.85\,10^{-15}$ |
| 0.2 | 300 | 0.1 | 0.167552 | 28.571090 | 0.440404 | $3.03\,10^{-15}$ |

All area shifts between truncations are below $10^{-12}$ relative. The initial shape is conformally round in the seed sense. A nonconstant factor changes the physical metric. The prescribed data constitute an interior experiment. Matching to an unchanged spherical exterior would require matching both the induced metric and extrinsic curvature at the join.

### Linear benchmark and the first amendment

For $k=0$, $\ell=2$, $L=6$, let $A_{\hat\varphi}=U_m(t)(1-x^2)P'_2(x)$ and $\omega=WP'_2(x)$. Expanding the twist kinetic term, the spatial curvature deficit and Maxwell energy, and dividing by a common angular norm, gives

$$
\mathcal L_2=\frac{r^4}{2a}\dot W^2-\frac{(L-2)r^2}{2a}W^2+
2a\dot U_m^2-\frac{2aL}{r^2}U_m^2-4QW\dot U_m.
$$

The mixed term comes from the normal electric field $(\dot A_z-\omega\dot A_{\hat\varphi})/a$. The angular factors use the Legendre equation and the vanishing regular endpoint terms. The regular $k=0$ calculation avoids a shift parametrization singular at zero wavenumber.

Put $X=rW/a$, $D=r\dot W/a$, $Y=U_m/r$, $Z=\dot U_m/r$, $H=\dot a/a$ and $G=\dot r/r$. With $H-G=3s$ this gives

$$
\begin{aligned}
\dot X &=D-3sX,&\dot D&=-3GD-[(L-2)X+4QZ]/r^2,\\
\dot Y &=Z-GY,&\dot Z&=-(H+G)Z+(QD-LY)/r^2 .
\end{aligned}
$$

The reference program at lines 238–284 maximizes over four initial columns. For the pure gravitational velocity column $X=Y=Z=0$, $D(0)=1/r_0$. The corresponding gravitational amplitude is $\sqrt6 X$. For a small shear seed the comparison divides by $r_0D_0$. Its amplitude is proportional to $\sqrt{\varepsilon/(1-\varepsilon)}$.

| $Q,E_c$ | Phase 1 time | Signed $\sqrt6 X$ | Phase 1.9 time | Signed $\sqrt6 X$ |
|---|---:|---:|---:|---:|
| 0.9, 30 | 11.260552 | 175.137195 | 26.897325 | -119.931113 |
| 0.5, 100 | 2.617204 | 26.454883 | 4.771232 | -87.499659 |
| 0.2, 300 | 1.554288 | 18.905829 | 2.048575 | -55.745317 |

All six normalized endpoint changes under step halving were below $10^{-10}$ in this phase calculation. A second integration propagated all four columns in proper time with an independent form of the background clock rate. At $Q=0.9$, $E_c=30$ it reproduced the following maxima.

| Proper time | Phase | Gravity position | Light position | Gravity velocity | Light velocity |
|---:|---:|---:|---:|---:|---:|
| 8 | 0.99719496 | 27.09 | 140.51 | 160.73 | 110.50 |
| 40 | 1.99650417 | 334.51 | 2654.24 | 3458.26 | 533.48 |
| 1000 | 1.99995199 | 23515.13 | 186586.83 | 243107.03 | 37502.56 |

The revised $2.4\,10^5$ is confirmed. Source lines 504–506 directly test only times 8 and 40. Both 40 and 1000 are beyond the amended phase 1.9 endpoint. At $\varepsilon=10^{-4}$ even the first pair gives a linear prediction $0.00826459\times175.137\simeq1.45$ by phase 1. The smallest registered perturbation need not be in the linear regime.

A separate amplitude sequence tending to zero, or the odd difference of opposite seeds divided by twice the seed, tests the 2% criterion at common clock phases. Compare a signed harmonic coefficient with the matching velocity column. At zeros use a scale such as the interval peak. This avoids interpreting a physical nonlinear correction as a failed linear solver.

### Parts A–D and the second amendment

**A.** For the stated spatial metric $h=\alpha^2dz^2+\eta(d\hat\varphi+\omega dz)^2+\gamma d\theta^2$ the section $z=\mathrm{const}$ has area $2\pi\int\sqrt{\gamma\eta}\,d\theta$. Its unit normal is $n=(\partial_z-\omega\partial_{\hat\varphi})/\alpha$. The divergence of $n$ vanishes by the two symmetries. The closed form $\iota_n dV_h$ has norm 1 and integrates to this area. This proves global minimality.

Thus the code can test the actual minimum without optimizing trial graphs. The flux check is $\int \mathbf E\cdot n\,dA=4\pi Q$. Regularity and the local constraint permit the stronger instantaneous bound obtained by using $U(\phi)$ in place of $E_c$, with $A\ge4\pi Q^2$ at whole phases. Reports of any violation should include its margin against the constraint, flux and quadrature errors.

**B and C.** At fixed clock phase use the positive spatial norm $|\operatorname{Ric}_3|=(R_{ij}R^{ij})^{1/2}$. Compare each channel with its own undisturbed maximum in the same window, then take the largest ratio. The reference channels are $6s^2,\sqrt2/r^2,Q^2/r^4$ with the same Maxwell normalization in both runs. A pointwise ratio to $6s^2$ at its zero would be undefined.

The registered threshold of 100 is a finite-window diagnostic. Even a finite smooth peak can exceed it. Control of these three channels does not in itself control spatial derivatives of shear, the lapse Hessian or all spacetime curvature components. A monotone increase converging from below is compatible with grid convergence. Growth on three grids alone cannot establish a singularity.

The volume obeys $\partial_\phi V_{\rm slice}=\int NK\,dV_h$ per period with regular shift. With $N>0$ and $K=-\sin(w\phi)\cos(w\phi)/w$ on the running branch, half phases are volume minima and whole phases maxima. Neither the area minimum nor the largest local curvature must occur there. Phase 1.9 covers the second reversal but leaves $(1.9,2]$ unresolved until tested.

**D.** The shear-only fraction is ill-conditioned at a zero of background shear. The amended denominator $D_{\rm tot}=|\sigma|^2+2(|\mathbf E|^2+|\mathbf B|^2)$ fixes that problem in spherical electrovac. With axial unit vector $m=\partial_{\hat\varphi}/\sqrt\eta$, an invariant local twist numerator is $2\sigma(n,m)^2$. A constant change of rotating coordinates shifts $\omega$ without changing this measurement.

**A counterexample to inferring pointwise positivity from charge.** Choose a smooth nonnegative axisymmetric even function $F$ on the unit sphere, vanishing on polar caps, with $\int F^2\,d\Omega=4\pi$. Solve $\Delta_{\rm unit}v=1-F^2$, possible by the zero mean. Use

$$
h=dz^2+e^{2v}d\Omega^2,\quad
\mathbf E=e^{-v}F\,\partial_z,\quad
\mathbf B=0,\quad K_{ij}=0,\quad U=0 .
$$

Then $R_3=2e^{-2v}(1-\Delta v)=2|\mathbf E|^2$, the field is divergence free, and the momentum constraint holds. The flux $\int e^v F\,d\Omega$ is strictly positive and adjustable by a constant in $v$. Yet $D_{\rm tot}=0$ throughout the caps. This invalidates the blanket local guarantee. It does not predict a zero in the nine specific evolutions.

The integrated denominator is positive by the flux inequality. A ratio of integrals measures something else. For the amended local share, report the minimum denominator, both requested fractions, absolute twist power and the treatment of unresolved $0/0$. Distinguish a crossing from a plateau below $1/2$. A still-growing subthreshold value or a numerical tie remains unresolved.

### Gauge, pole and resolution checks

- In the $x$ coordinate the round volume density is constant. With $\mu=\sqrt h$ in that coordinate, $\mu\sigma^z{}_{\hat\varphi}\propto(1-x^2)x$ gives the intended pure axial quadrupole. In $\theta$ the density acquires another $\sin\theta$. In grid coordinate $X$ it acquires $k\,\mathrm{sech}^2(kX)/\tanh k$. Errors here can satisfy the momentum constraint while exciting other modes.

- The half-domain reflection is $x\mapsto-x$ **together with** $\hat\varphi\mapsto-\hat\varphi$. The twist and $A_{\hat\varphi}$ are odd. Scalar metric coefficients, lapse and $A_z$ are even. A normal angular shift is odd as a vector component. Setting every normal derivative to zero at the equator would remove the specified twist.

- At a regular pole $\eta/(\gamma\sin^2\theta)\to1$ in the angle chart, $\omega$ stays smooth and $A_{\hat\varphi}=O(\sin^2\theta)$ in the regular zero-monopole gauge. Scalar coefficients have even radial expansions. A longitudinal rotation of coordinates can change the constant part of $\omega$. Field strengths and orthonormal shear avoid this ambiguity.

- A Gauss–Legendre grid omits the endpoints. Evaluate the pole limits separately and compare reconstructed maxima at common physical locations, including the equator. Dropping an artificial filter is compatible with monitoring smoothness. Dropping the regularity conditions can mimic a conical or electromagnetic singularity.

- The lapse equation of the vacuum spin calculation acquires Maxwell energy. In clock time, conformal variation of the action and use of the constraint give $(-\Delta+|\sigma|^2+U/2+|\mathbf E|^2+|\mathbf B|^2)N=1$. The undisturbed limit gives $1/N=3s^2+1/r^2+U$. A nonnegative potential nonzero somewhere suffices for invertibility on the compact quotient.

- Record both gravitational constraints with the Maxwell momentum source, Gauss's law, total charge, axial angular momentum including the field contribution and the elliptic residual. These are diagnostics. They need no projection of the evolution. Zero integrated angular momentum alone can hide cancelling local errors.

- The amended grid triples are 96, 128, 160 at $k=3$ and 160, 192, 224 at $k=4$ for $(0.9,30,0.1)$, on the stored half. The two steps are 0.4 and 0.2 of the code limit. Report the actual physical steps. Compare the two finest grids and both steps on the finest grid to 5% separately for every named extremum. The coarse grid exposes drift or accidental agreement.

- Thresholds within discretization uncertainty need another resolution or an unresolved label. Keep the two disclosed coarse polar alarms in the record. Mutation tests could change the density Jacobian, remove the electric contribution in the lapse, swap equatorial parity or fix coordinate field instead of flux. A solver failure retains the registered unresolved status.

## 6. Reproduction and live receipt

Run in this directory with Python 3.14.8. The source files under `source/` are evidence only. [The R4 harness](run_r4.sh) checks the Python syntax tree, runs each mode with empty stderr required and compares complete stdout. The verifier uses the standard library and no network.

```bash
bash run_r4.sh
sha256sum --check receipts/r4.sha256
sha256sum --check receipts/sources.sha256
sha256sum --check receipts/comment.sha256
cmp PR102_WAVE7_PINGPONG_COMMENT_DRAFT.md PR102_WAVE7_PINGPONG_COMMENT_LIVE.md
bash gate.sh PR102_WAVE7_PINGPONG_COMMENT_DRAFT.md
bash gate.sh PR102_WAVE7_PINGPONG_COMMENT_LIVE.md
```

The [R4 record](receipts/r4.log) shows 0 bare assertions and 3/3 passes under `-I -B`, `-I -O -B` and `-I -B -W error`. Each stdout was 5,700 bytes. [The prior triage output](receipts/triage-I-O-B.txt) has its own digest and remains separate from this verifier.

| Item | SHA-256 |
|---|---|
| New verifier | `bc3e4191d9f48630676c7cd4aaa9d7cf97b6747c731608aa40c72c954e40f387` |
| Each new stdout | `a78a73be8a25ba85a52d6bfe50ff3f1e56a6f38a1a557f64adaec8e12ad04c05` |
| Reply before and after posting | `f3475bbaa9478a74b70125a53a9c478f91c056c35ef90ed89fa6062a0b109146` |

The [pre-post snapshot](receipts/prepost.json) confirmed the destination, head and 26 comments. The [full discussion](thread.json) compared byte-identically to the final pre-post query. The [commit receipt](push103.json) confirms the Wave 6 verifier and M3 report at `385e23b78001e44c2ec665ff9643d7312c14a338` on PR 103.

The authorized command was `gh pr comment 102 -R Foundation-0/continuum --body-file PR102_WAVE7_PINGPONG_COMMENT_DRAFT.md`. The [GitHub readback](receipts/live.json) confirms ID `8189894298`, author `ahrazzle` and the PR 102 target. The URL is linked at the top and stored in [posted_url.txt](receipts/posted_url.txt).

The [draft](PR102_WAVE7_PINGPONG_COMMENT_DRAFT.md) and [live body](PR102_WAVE7_PINGPONG_COMMENT_LIVE.md) are identical at 2,270 bytes. The [draft gate](receipts/apros_draft.log) and [live gate](receipts/apros_live.log) each reported zero failures and zero warnings under `--dupes --strict`. All seven requested literal searches returned zero matches in each body.

# VERDICT: PR102_WAVE7_AUDITED_AND_REPLIED
