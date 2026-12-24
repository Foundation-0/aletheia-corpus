# What vanishes at the AeST binding threshold?

## The reduced energy

Take the [Minkowski reduction](../../research/robust-spectral-stability-202612/THEORY.md)
in units $Q_0=Q=1$, $\mathcal K''=4$. Let $r=k^2(1+z)^2>0$, $0<B<2$,
$\lambda\ge-1/2$, $b=2-B$, $d=2+B\lambda$ and $v=1/(2Br)$.
Here $z$ labels a physical wavenumber. No expanding solution enters this
calculation. In the basis $(\chi,p,P)$, $P$ is the conserved charge.

Substitute $\gamma=p/8$, $\phi=P/(4r)$ and
$E=((p+P)/(2r)-b\chi)/B$ into the transform in
[`hessian`](../../research/robust-spectral-stability-202612/verify.py).
Polarising the resulting energy gives

$$
\begin{aligned}
\mathcal H &= p(\gamma+\phi)+(p+P)(E-\phi)-4\gamma^2\\
&\quad-r[-2\phi^2+BE^2+2bE\chi-b(1+\lambda)\chi^2],\\
H &= \begin{pmatrix}
2rbd/B&-b/B&-b/B\\
-b/B&1/8+v&v\\
-b/B&v&v-1/(4r)
\end{pmatrix}.
\end{aligned}
$$

Write $A=H_{11}, L=H_{12}, U=H_{13}, V=H_{23}$ using one-based
indices. Set $T=rd+4(1+\lambda)$ and $S=br\lambda-4(1+\lambda)$.
The leading minors are $A$, $\Delta_2=bT/(4B)$ and
$\Delta_3=bS/(16Br)$. The certificate checks the entire polynomial
identity behind the congruence

$$
2\mathcal H =
\frac{(A\chi+Lp+UP)^2}{A}
+\frac{(\Delta_2p+(AV-LU)P)^2}{A\Delta_2}
+\frac{\Delta_3}{\Delta_2}P^2.
$$

Since $d=1+b/2+B(\lambda+1/2)>0$ and $1+\lambda>0$,
the first two pivots are positive. The triangular change of variables
is invertible, including when the last coefficient vanishes. Thus
$S_P=S/(4rT)$ decides the full inertia by Sylvester's law.

| Condition | Inertia $(n_+,n_-,n_0)$ |
|---|---|
| $S<0$ | $(2,1,0)$ |
| $S=0$ | $(2,0,1)$ |
| $S>0$ | $(3,0,0)$ |

The source lists the zero count second. Here it comes last.
For $-1/2\le\lambda\le0$ the first row holds throughout. For $\lambda>0$
there is one transverse crossing at $r_*=4(1+\lambda)/(b\lambda)$,
since $\partial_r S=b\lambda>0$. At $B=\lambda=1$ it occurs at $8$.
The fast pair still has $\omega^2=\Delta_2=8$ there.

Why can a momentum minor suggest a different boundary? The $(p,P)$
determinant is $(br-4)/(32Br^2)$. Its zero lies below $r_*$ whenever
$r_*$ exists. At $(r,B,\lambda)=(1/2,1/2,-1/2)$ the determinant is
$-13/16$ and $c_s^2=\partial_r\Delta_2=21/16$. The latter exceeds unity,
so this example also separates the speed test from $H_{pp}>0$.
A negative charge direction alone cannot diagnose a propagating ghost.
At $B=2$ the first row vanishes. At $(3,3,1)$ and $(1,1,-3)$
the first pivot is negative. These are controls outside the theorem.

## Which rank bound applies?

For a Hermitian split $H=U_0+V_0$, $U_0\succeq0$, the projected
envelope uses $u=\mathrm{tr}\,U_0$, $t=\mathrm{tr}\,V_0$,
$F_H=\mathrm{tr}(H^2)$ and a budget $\beta\ge n_+(V_0)$.
The symbol $\beta$ avoids confusing that budget with $2-B$.
For $u>0$ and $\tau_H=u+t>0$, the two branches of
$R_{\rm opt}(u,t,F_H,\beta)$ are

$$
\begin{cases}
u^2/(F_H-t^2/\beta) & \beta>0,\ t>0,\ t\tau_H\ge\beta F_H,\\
\max(0,\tau_H^2/F_H-\beta) & \text{otherwise}.
\end{cases}
$$

The target of projection is the compression away from the positive
space of $V_0$. For the **full** matrix use the spectral split
$U_0=H_+$, $V_0=-H_-$, $\beta=0$. Indeed $\tau_H>0$ by the diagonal
entries and $t\le0$. Then $R=\tau_H^2/F_H$. This case follows directly
by bounding $\tau_H$ by the sum of positive eigenvalues and applying
Cauchy–Schwarz. A nonzero budget and a choice of projected subspace
would pose another question. The ratio also depends on the chosen
coordinate normalisation, whereas inertia survives congruence.

**Exact slack.** Scale by $M=8BrH$, put $w=br$ and denote the diagonal
by $X=16r^2bd$, $Y=Br+4$, $Z=2b$. The off-diagonals are $-8w,-8w,4$.
For $\tau=\mathrm{tr}\,M$ and $F=\mathrm{tr}(M^2)$ the ratio is unchanged.
Expansion gives

$$
n_+(H)-R
= \mathbf 1_{S>0}+
\frac{(X-Y-Z)^2+512(w-B/128)^2+B(32-B/32)}{F}.
$$

In particular $R<2$ everywhere. The numerator after the indicator is
$2F-\tau^2$. On the binding surface it is the squared difference of
the two positive eigenvalues of $M$. The ratio is continuous there,
so the gap increases by one in the right limit as $r$ passes $r_*$.

On the 96 rational triples in [the certificate](CERT.json) the smallest
gap is $169/305$ at $(1/2,3/2,2)$, with $\tau_H=21/8$ and $F_H=305/64$.
There is **no uniform positive gap** on the entire cone. Take
$r=B=h\downarrow0$, $d=1/(2br^2)$, $\lambda=(d-2)/B$.
Eventually $S<0$. The diagonal of $M$ tends to $(8,4,4)$, and the
only surviving off-diagonal pair equals $4$. Thus $R\to2$.

### A sharp bound on the binding surface and the positive side

For $S\ge0$ we have $w>4$. In this region

$$
1<R<66/65.
$$

The lower inequality follows from two strictly positive eigenvalues
and no negative eigenvalue. To prove the upper one put
$x=B/b>0$, $y=(w-4)/4>0$, so that $\lambda\ge1/y$. Define

$$
\begin{aligned}
A_0&=X/w=16rd\ \ge 64(1+y)(1+x+x/y),\\
t_0&=(Y+Z)/w=x+\frac{2+x}{(1+x)(1+y)},\\
c_0&=128-\frac{xy}{(1+x)(1+y)^2}.
\end{aligned}
$$

The second elementary invariant is
$(\tau^2-F)/2=X(Y+Z)-128w^2+2B(w-4)$.
Consequently $(1-1/R)/2=(A_0t_0-c_0)/(A_0+t_0)^2$.
It suffices to show this is strictly below $1/132$, or equivalently

$$
(A_0-65t_0)^2+132(c_0-32t_0^2)>0.
$$

Either $c_0>32t_0^2$ or $A_0>130t_0$ suffices, the latter by expanding
the square and using $c_0>0$. Here is the partition that supplies them.

1. For $x\ge1$, $t_0\le x+3/2$. The arithmetic–geometric mean gives
   $A_0/64\ge1+2x+2\sqrt{x(1+x)}>1+2x+2(x+1/4)$.
   Multiplying by $64$ beats $130(x+3/2)$ by at least $27$.
2. For $0<x<1$ use
   $2-t_0=((1+x)(2-x)y-x^2)/((1+x)(1+y))$.
   If $y\ge3x^2/5$, then $2-t_0\ge y/[3(1+x)(1+y)]$ since
   $(1+x)(2-x)\ge2$. Hence $32(2-t_0)(2+t_0)>128-c_0$.
3. If $0<x<1$ and $x^2/4\le y<3x^2/5$, the same identity gives
   $t_0\le 2+x^2/[2(1+x)]\le9/4$.
   Now $A_0/64>1+2x+5/(3x)\ge1+\sqrt{40/3}>1+18/5$,
   enough for $A_0>130t_0$.
4. If $0<x<1$ and $y<x^2/4$, then $t_0\le5/2$ while
   $A_0/64>1+2x+4/x\ge7$.

Take $x=33y/32$, $y\downarrow0$, and $\lambda=1/y$ on the surface
or $\lambda=1/y+1$ above it. Then $(A_0,t_0,c_0)\to(130,2,128)$.
This attains the limiting ratio $66/65$ in both cases. The infima of
the slack are therefore $64/65$ on the surface and $129/65$ above it.

### What can the same summaries certify?

The integer bound $\lceil R\rceil$ equals $n_+$ exactly when $S\le0$
and $\tau^2>F$. In particular, it misses every positive definite case.
Yet the integer bound is sharp among unrestricted splits with these
same summaries and $\beta=0$. Here is a construction for every tuple
arising on our cone. Use $\tau_H,F_H$ again and pad with zeros.

* For $F_H<\tau_H^2$, let $d_0=\sqrt{2F_H-\tau_H^2}$. The diagonal
  entries $(\tau_H\pm d_0)/2$ are positive. Take $V_0=\mathrm{diag}(t,0)$
  and $U_0=H-V_0$ for this diagonal representative. Both positive counts
  are two for $H$ and $U_0$.
* For $F_H\ge\tau_H^2$, feasibility gives $F_H\le u^2+t^2$
  because $\mathrm{tr}(U_0V_0)\le0$ and each squared norm is bounded
  by its squared trace. As $d_0$ ranges from zero to $-t$,
  $(\tau_H+d_0)^2+d_0^2$ increases from $\tau_H^2$ to $u^2+t^2$.
  Choose the matching value and take $U_0=\mathrm{diag}(u,0)$,
  $V_0=\mathrm{diag}(t+d_0,-d_0)$. One positive direction suffices.

These real diagonal representatives need not have the AeST entries.
For example $(1,1,4)$ and $(0,3,3)$ share both moments. Inferring the
extra positive direction requires more information, here the signed
minor. Likewise a common velocity scale would require a dynamical
relation between the proposed mechanisms.

## Which equation fixes the Jeans exponent?

In the [flat-gauge tracking reduction, section 5](../../research/aest-response-gate-20261112/derivation.md)
the velocity Hessian is $K=\mathrm{diag}(8a^3,2aBk^2)$, hence
$\det K=16a^4Bk^2$. This gives positivity at $a,B,k>0$. The
[comoving Jeans scaling](../../wave10_covariant_jeans_unification.py)
requires a spatial balance. With $a=(1+z)^{-1}$, a constant quartic
coefficient $L>0$ and matter density $\rho_0a^{-3}$ it is

$$
L(k_J/a)^4=4\pi G\rho_0a^{-3}
\quad\Longrightarrow\quad
[k_J(a)/k_J(1)]^4=a.
$$

The positive root gives $(1+z)^{-1/4}$, with the denominator at
redshift zero. To test necessity, keep $K$ fixed in the pencil
$V-\omega^2 K$ and take $V=\mathrm{diag}(L(a)k^4/a^4-a^{-3},1)$ in
normalised units. The choices $L=1$ and $L=a$ yield $k_J^4=a$ and
$k_J^4=1$. Their velocity determinants agree identically. In contrast,
holding $r_*$ fixed gives $k_*(a)=a\sqrt{r_*}$. Neither calculation
supplies a covariant origin for a late halo dispersion or establishes
early clustering.

## How much information closes the tracking equations?

The [compensated preparations, sections 3–4](../../research/aest-response-gate-20261112/derivation.md)
already distinguish equal density and momentum from equal pressure.
Use that specific linear system with $B=\lambda=1$, $Q_0=1$,
$q=1/(100a^3)$, $1\le a\le2$, $Q=1+q$, $K'=4q$, $r=k^2/a^2>0$,
$C=q/Q$, $W=QK'$. Here $H$ denotes the Hubble rate and $p$ pressure.
At fixed time

$$
\begin{aligned}
\Phi&=-(D+3Hm)/(2r), &\dot\Phi&=-H\Phi+m/2,\\
p&=C(D+rZ), &\dot Z&=(Q-H)Z+(q-3)\chi,\\
\dot D&=-3H(D+p)+3W\dot\Phi-rm, &\dot m&=-3Hm+p+W\Phi.
\end{aligned}
$$

At fixed $D,m$ changing $Z$ changes $\dot m$ by $Cr\,\Delta Z$.
Even at fixed $D,m,p$ changing $\chi$ changes $\dot p$ by
$Cr(q-3)\Delta\chi$. These are obstructions to an instantaneous
deterministic law for all preparations on either reduced state.

**Exact inverse.** The Jacobian of $(D,m,Z,\chi)\mapsto(D,m,p,\dot p)$
has determinant $C^2r^2(q-3)\ne0$. Recover $Z=(p/C-D)/r$, evaluate
$\dot D$ above, then use

$$
\chi=\frac{\dot p-\dot C(D+rZ)-C[\dot D-2HrZ+r(Q-H)Z]}{Cr(q-3)}.
$$

Here $\dot C=-3Hq/Q^2$. The fourth variable is measurable in principle
through the linear metric equations. Replacing $D,m$ in the output by
$\Phi,\dot\Phi$ multiplies the determinant by $-1/(4r)$. The Einstein
trace $p=2[\ddot\Phi+4H\dot\Phi+(2\dot H+3H^2)\Phi]$ then gives
determinant $-C^2r(q-3)/16$ for the first four successive potential
values and derivatives $(\Phi,\dot\Phi,\ddot\Phi,\dddot\Phi)$.
Thus the four-state evolution can be written in these variables with
known time-dependent background. A linear realisation reproducing all
potential histories needs at least four independent initial coordinates
because their derivative data span four dimensions. At $q=0$ the
determinant vanishes. This argument uses no cold continuation through
a singularity.

## Why a crossing needs its own test

The zero of $S_P$ is a degeneracy of an energy form. A material caustic
requires loss of invertibility of a map from labels to positions.
To test the latter exactly, use the ballistic map
$x(\ell,t)=\ell+t\,u(\ell)$ with $u(\ell)=\ell^3/L^2-2\ell$, $L>0$,
and locally uniform initial mass per label around all three preimages.
The first vanishing derivative occurs at $t=1/2$. At $t=1,x=0$ the
labels are $-L,0,L$ with Jacobians $2,-1,2$. The stationary action
$\ell^4/(4L^2)-\ell^2/2$ equals $(\ell^2-L^2)^2/(4L^2)-L^2/4$.
Even minimisation leaves two tied labels there.

The pushed moments $M_j=\sum u^j/|\partial_\ell x|$ satisfy
$(M_0,M_1,M_2)=(2,0,L^2)$. Varying $L$ rules out any single-valued
$M_2=f(M_0,M_1)$ for this family. A single stream gives $M_1^2/M_0=0$.
An entropy selection could change the continuation. The algebra says
nothing about which continuation nonlinear AeST selects. This is the
limit of the obstruction, consistent with the
[caustic stress control](../../research/value-assessment-20261112/closure/research.md).
