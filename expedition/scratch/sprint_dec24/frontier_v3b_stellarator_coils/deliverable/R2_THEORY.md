# Which transform does torsion bound?

The unqualified inequality for total transform fails. The vacuum Riccati equation controls the transform **relative to the normal frame**. The positive weak-shaping limit controls its magnitude. Both corrections matter even when the axis is smooth.

## Signs and frame

Use increasing arclength $l$, $t'=\kappa n$, $b=t\times n$, $n'=-\kappa t+\tau b$, positive flux and $G>0$. Set $B_0=1$. Take a periodic reference poloidal frame of zero linking. Let $n_f$ count the signed turns of the Frenet normal relative to it. Positive rotation follows $t\times n$. Then $\iota_N=\iota-n_f$ and $w=2\pi\iota_N/L$.

A frame rotation by $\gamma$ subtracts $\gamma'$ from the angular rate and adds it to the frame connection. In the Frenet gauge this connection is torsion. Rotating the frame also changes the curvature components and field phase. One cannot keep the Frenet scalar equations unchanged in an arbitrary gauge.

For a smooth embedded closed axis with strictly positive curvature, the linking number of a sufficiently narrow Frenet ribbon equals writhe plus $\int\tau\,dl/(2\pi)$. Writhe need not be an integer. It does not separately shift the transform. A QA branch with $n_f=0$ can have nonzero writhe.

A zero of curvature makes the Frenet equations used here singular. In particular, $\bar\eta/\kappa$ diverges for fixed nonzero $\bar\eta$.

For the frame convention see [Landreman and Sengupta, 2019](https://arxiv.org/abs/1908.10253). The linking relation is the [Călugăreanu–White formula](https://arxiv.org/abs/math-ph/0503012). Self-intersecting axes, inflections and frames glued with jumps require separate treatment.

## Torsion inequality

Write $q=\bar\eta^2/\kappa^2$. The first-order transverse displacement in the normal plane is $v=(\sqrt q\cos\theta,(\sin\theta+\sigma\cos\theta)/\sqrt q)$, choosing $\bar\eta>0$ by phase. Orthogonality in vacuum gives

$$\sigma'=-w(1+q^2+\sigma^2)-2q\tau.$$

For periodic $\sigma$, define $Q=\int q^2 dl$, $S=\int\sigma^2 dl$, $U=\int\tau^2 dl$, $H=\int q\tau dl$. Integration gives $w(L+Q+S)=-2H$. The exact gap is

$$U(L+Q+S)^2-4LH^2=U[(L-Q)^2+S(2L+2Q+S)]+4L(QU-H^2).$$

Cauchy–Schwarz makes the right side nonnegative. Hence $|\iota-n_f|\le L\,\mathrm{rms}_l(\tau)/(2\pi)$. The tighter prefactor $2\sqrt{LQ}/(L+Q+S)$ is available when the shape is known. At nonzero transform equality requires $S=0$, $Q=L$, and $\tau$ proportional to $q$. Substitution forces $q=1$ and constant torsion. The resulting helix cannot close. Optimality over closed axes is unresolved.

### Explicit obstruction to the total-transform statement

Take $R=1+0.6\cos(8\phi)$ and $Z=-0.6\sin(8\phi)$. The axis is embedded since $R>0$. With $v=x'$, $a=x''$, $j=x'''$ in geometric angle, set $D=|v\times a|^2$, $P=(v\times a)\cdot j$, $M=(v\times a)\times v$. The code certifies $36-|v|^2>0$, $D\pm P>0$ and $-M_R\cos(8\phi)+M_Z\sin(8\phi)>0$.

The last inequality gives winding $+8$ in the $(R,-Z)$ section. Projection from the normal plane preserves orientation because the toroidal tangent component stays positive. Each inequality reduces to a polynomial in $c=\cos(8\phi)$. Substitute $c=(1-u)/(1+u)$, clear positive denominators and check the positive coefficients and missing endpoint. Thus the torsion bound is below 6.

At $g=\bar\eta^2=0$, the Riccati shooting solution with $\sigma(0)=0$ and $w=0$ has $\partial_w\sigma(L)=-L$. Smooth dependence and the implicit function theorem give a periodic solution with $w\to0$ for small positive $g$. Then $\iota\to8$. This counterexample concerns the first-order system. It makes no claim of a globally exact quasisymmetric field.

## Single harmonic

Write $R=1+dR_1\cos N\phi$, $Z=dZ_1\sin N\phi$, with integer $N\ge2$, $R_1 Z_1\ne0$, fixed $g>0$ and bounded constant $B_{2c}$. Assume a regular stellarator-symmetric perturbation branch about the unit circle. Here $n_f=0$. The first curvature and torsion amplitudes are $K=(N^2-1)R_1$ and $T=-N(N^2-1)Z_1$.

The second-order mean of torsion with arclength weight is $-KT/[2(N^2-1)]$. Expanding the integrated equation gives
$$\iota_N=d^2\frac{gKT(2N^2-1)}{(1+g^2)(N^2-1)}+O(d^3).$$

The independent calculation uses the two metric constraints $T_x\cdot x_r=T_x\cdot x_\theta=0$, with $T_x=(\partial_l+w\partial_\theta)x$. It removes the unknown longitudinal cubic by taking three times the angular cubic coefficient minus the poloidal derivative of the radial quadratic coefficient. This follows from the powers of $r$ in the displacement.

The area condition $\det(v,u_\theta)+2\det(u,v_\theta)=-\kappa v_n$ fixes the sine and cosine components of the binormal displacement in the quadratic vector $u$. Expanding $1/|T_x|$ fixes the normal second harmonics. Solving the remaining two equations yields $B_{20}-\langle B_{20}\rangle=dgK\cos N\phi/(1+g^2)+O(d^2)$, independent of $B_{2c}$.

The peak-to-peak range uses $2|dgK|/(1+g^2)$ at leading order and the torsion maximum uses $|dT|$. Consequently

$$\lim_{d\to0}\frac{\iota_N}{\operatorname{range}(B_{20})\max|\tau|}=-\operatorname{sgn}(R_1Z_1)\frac{2N^2-1}{2(N^2-1)}.$$

For $N=2$, $R_1=Z_1=1$ the limit is $-7/6$. Round 1 cancelled signed amplitudes and then used an absolute value in its numerical test. Neither the signed nor the absolute formula supplies a finite-amplitude inequality.

## Numerical scope

The 81, 101 and 121 point collocation solves in `r2_symbolic_verify.py` give $\iota_N=0.4200000$, range $9.46\times10^{-8}$, $V''=-16.7788$ in the near-axis flux convention, and $0.4200<0.7507<1.7326$. The last number uses interpolated extrema. The minimum sampled Jacobian divided by radius is about 0.717 at radius 1/6 on the quadratic truncation. Eight poloidal nodes give a diagnostic only.

SymPy checks polynomial identities. Periodic integration, Cauchy–Schwarz, smooth dependence, and the perturbation hypotheses remain mathematical arguments. Neither the finite-axis residual nor the Lean outline constitutes a formal existence proof.
