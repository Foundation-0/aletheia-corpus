# Rapid remote Navier--Stokes breakdown indistinguishable by finite initial observations

## Abstract

The December 31, 2026 OpenAI unforced Navier--Stokes family reports a smooth compactly supported launch contained in an open $L^\infty$ basin of finite-time single-point breakdown at every positive viscosity. We derive a downstream initial-observation nonidentifiability theorem, conditional on that reported result. Given **any** smooth compactly supported solenoidal reference velocity, any bounded region on which its initial velocity is known exactly, any finite collection of continuous linear initial probes on $H^3$, and any finite list of moments, one can match all of them exactly by another smooth compactly supported solenoidal velocity that breaks down at a unique point arbitrarily far away and arbitrarily soon. The perturbation can be supported entirely outside any prescribed bounded region and made arbitrarily small in any finite list of the subcritical norms $L^p$, $1\le p<3$, and $H^s$, $s<1/2$. The argument uses the source's uniform location/lifespan bounds on its $L^\infty$ basin, parabolic scaling, weak translation, and a finite-dimensional right inverse to impose the exact probe constraints. We do not prove the source's foundational blowup assertion, or claim invisibility to time-dependent measurements.

## 1. Exact primary input and scope

Fix viscosity $\nu>0$ and consider the unforced incompressible Navier--Stokes equations on $\mathbb R^3$:
$$\partial_tu+(u\cdot\nabla)u+\nabla p=\nu\Delta u,\qquad \nabla\cdot u=0.$$
The reported input is OpenAI family 388, Paper IV, *Robust blowup in unforced 3D Navier--Stokes IV: Stability of a self-sustaining cascade*, dated December 28, 2026 and released with the December 31, 2026 repository update. See immutable repository commit [a2bbc6fd79ca59f967fa6599169d1e688ca75185](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185) and actual Theorem 1.1 (Stable first singularities) of the [primary PDF](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-IV-Stability-of-a-self-sustaining-cascade-December-28-2026/paper.pdf).

Precisely, for every prescribed finite moment order $N_0\ge0$, that theorem asserts there is a smooth compactly supported solenoidal $a_*$ with $\int x^\alpha a_*(x)\,dx=0$ for $|\alpha|\le N_0$, and an open ball about $a_*$ in solenoidal $L^\infty$, of some radius $r_\infty>0$. The strong/mild solution for every datum in that ball has a finite maximal bounded mild lifespan $T$ and exactly one first singular site $z$; in the theorem the common bounds are
$$0<m_*\le T\le M_*<\infty,\qquad |z|\le C_*,\qquad |u(t,x)|\le C_*\left(1+\frac1{\sqrt{T-t}+|x-z|}\right). \tag{1}$$
The same source states that the bounded mild lifespan and the strong lifespan agree for $H^3$ data. We use only existence of this open ball and the **uniform bounds over the whole ball**, not a new construction, linearization, or proof of stability.

Paper V of that same family, *Returning profiles and control across viscosities*, Theorems 1.1, 1.3 and Corollary 1.4, supplies arbitrary finite amplitude outcomes, event matching and multi-viscosity preparation under the source's conditions. Its matching of finite linear observations concerns prepared target/event curves, not specifically the initial linear probe constraints on an otherwise exact reference field used below. [Primary PDF](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-V-Returning-profiles-and-control-across-viscosities-December-28-2026/paper.pdf). We do not claim a new result on critical Lorentz growth (Paper IV Corollary 1.2) or on the source's full prescribed-profile construction.

## 2. Statement

Let $C^\infty_{c,\sigma}$ denote real smooth compactly supported divergence-free velocity fields. Let $\ell_1,\ldots,\ell_m$ be any finite list of real continuous linear functionals on the solenoidal $H^3(\mathbb R^3)$ space; complex functionals can be treated by real and imaginary parts. The list may be empty. Let $K\subset\mathbb R^3$ be any bounded initial observation region, $g\in C^\infty_{c,\sigma}$ any reference velocity, $N_0\ge0$ any finite moment order, and $\tau,R>0$ any prescribed time and distance. Choose any finite lists of exponents
$$1\le p_j<3,\qquad s_k<1/2,$$
and a tolerance $\varepsilon>0$.

**Theorem (conditional initial-observation nonidentifiability).** Assuming the reported Paper IV Theorem 1.1 at viscosity $\nu$, there exists $a\in C^\infty_{c,\sigma}$ such that

1. $a=g$ on an open neighborhood of $K\cup \overline{B_R(0)}$; indeed the support of $a-g$ lies entirely outside a prescribed larger bounded open neighborhood.
2. $\ell_i(a)=\ell_i(g)$ for all $i$, and
$$\int_{\mathbb R^3}x^\alpha a(x)\,dx=\int_{\mathbb R^3}x^\alpha g(x)\,dx\quad (|\alpha|\le N_0).$$
3. $\|a-g\|_{L^{p_j}}<\varepsilon$ and $\|a-g\|_{H^{s_k}}<\varepsilon$ for every exponent in the respective finite lists.
4. The unforced strong solution from $a$ has finite lifespan $T(a)<\tau$ and exactly one first singular point $z(a)$, with $|z(a)|>R$.

If $g$ is already a globally regular reference velocity (in particular if $g=0$), then the initial data in (1)--(3) agree with it on every one of the specified initial observations, while their global-regularity outcomes differ. The theorem is exact for any fixed finite observation list and any bounded observation region, not a statement about observing the entire initial field or measurements at later times.

## 3. Finite-dimensional correction outside the observation region

Choose a bounded open set $O$ containing $K\cup\overline{B_R(0)}$ and the support of $g$, with positive room around these bounded sets (one may simply take a sufficiently large ball). We will place the entire perturbation in $\mathbb R^3\setminus\overline O$.

Let $\mathcal V$ denote the vector space of all $b\in C^\infty_{c,\sigma}$ supported in $\mathbb R^3\setminus\overline O$ with moments zero through order $N_0$. It is a real linear space, with no need for topological completeness or dimension assumptions. Define
$$L:\mathcal V\to\mathbb R^m,\qquad L(b)=(\ell_1(b),\ldots,\ell_m(b)).$$
Its image $E=L(\mathcal V)$ is a finite-dimensional real linear subspace. Choose a basis of $E$ and for each basis vector choose a preimage in $\mathcal V$. If $E=\{0\}$ no vectors are required. Linear extension defines a right inverse
$$J:E\to\mathcal V,\qquad L\circ J=I_E.$$
All vectors in the fixed finite basis of preimages are smooth and compactly supported outside $\overline O$, and have the required zero moments. Consequently, for any fixed **finite** collection of norms among $L^\infty$, the selected $L^{p_j}$ and $H^{s_k}$, there is a constant $C_J<\infty$ such that
$$\|J(y)\|_X\le C_J |y|,\qquad y\in E,$$
simultaneously for those norms. This is merely a finite-dimensional linear-combination bound, independent of the later scale and translation. In particular the right inverse is on the actual image $E$ of outside-supported zero-moment fields, so there is no unjustified surjectivity assumption.

## 4. Scaling and translation preserve the moment/probe construction

Choose the source launch $a_*$ corresponding to $N_0$. For a factor $\lambda\ge1$ and a translation vector $b_0$, put
$$A_{\lambda,b_0}(x)=\lambda a_*(\lambda(x-b_0)).$$
The Navier--Stokes parabolic scaling and translation preserve viscosity:
$$u_{\lambda,b_0}(t,x)=\lambda u(\lambda^2t,\lambda(x-b_0))$$
solves the same unforced equation whenever $u$ does (with pressure scaled by $\lambda^2$). The complete zero-moment list is preserved as well. Indeed, changing variables $y=\lambda(x-b_0)$,
$$
\int x^\alpha A_{\lambda,b_0}(x)\,dx
=\lambda^{-2}\int (b_0+y/\lambda)^\alpha a_*(y)\,dy=0
$$
for $|\alpha|\le N_0$, by the binomial expansion and the source's moment vanishing.

For $1\le p<3$,
$$\|A_{\lambda,b_0}\|_p=\lambda^{1-3/p}\|a_*\|_p\longrightarrow0.$$
For $0\le s<1/2$, the Fourier scaling gives, for $\lambda\ge1$,
$$
\|A_{\lambda,b_0}\|_{H^s}^2
=\lambda^{-1}\int(1+\lambda^2|\xi|^2)^s|\widehat{a_*}(\xi)|^2\,d\xi
\le\lambda^{2s-1}\|a_*\|_{H^s}^2\to0,
$$
with the same harmless Fourier normalization on both sides. For $s<0$, the $H^s$ norm is at most the $L^2$ norm, which also tends to zero. These estimates do not depend on translation.

Select $\lambda$ large enough that
$$M_*/\lambda^2<\tau,\qquad
\|g\|_\infty+1<\lambda r_\infty,$$
and all the selected $L^{p_j}$ and $H^{s_k}$ norms of $A_{\lambda,b_0}$ are less than $\varepsilon/2$. These choices use only $\lambda$, not $b_0$.

For this now fixed scale, send $|b_0|\to\infty$, say along a fixed ray. The associated translates of the fixed compactly supported $A_{\lambda,0}$ are weakly null in $H^3$. In fact in the derivative-equivalent $H^3$ inner product with any fixed $H^3$ test function, the finite sum of derivative $L^2$ pairings tends to zero by Cauchy--Schwarz on the translated compact support and the $L^2$ tails of each test derivative. The continuous linear probes therefore satisfy
$$L(A_{\lambda,b_0})\to0.$$
For sufficiently large translations their support is outside $\overline O$; the moment property gives $A_{\lambda,b_0}\in\mathcal V$ and hence $L(A_{\lambda,b_0})\in E$. We may choose one such translation so that simultaneously
$$
|b_0|>R+C_*/\lambda,\qquad
b_1:=-J\!\left(L(A_{\lambda,b_0})\right)
$$
satisfies $\|b_1\|_\infty<1$ and all the selected $L^{p_j}$ and $H^{s_k}$ norms of $b_1$ are less than $\varepsilon/2$. Again, the right-inverse bounds allow these smallness conditions simultaneously.

Define the final datum
$$a=g+A_{\lambda,b_0}+b_1.$$
The correction identities give
$$L(a-g)=L(A_{\lambda,b_0})+L(b_1)=0.$$
All required moments of both perturbation terms vanish. Both are supported outside $\overline O$, so $a=g$ on the entire open set $O$. Their selected small-norm bounds give item (3) of the theorem by the triangle inequality.

## 5. Direct transfer of the source basin: both time and site

It remains to justify the singular time and site rather than assuming a distant velocity component alone determines the dynamics. Inverse scale and translate the **entire** corrected datum:
$$
\widetilde a(y)=\lambda^{-1}a(b_0+y/\lambda)
=a_*(y)+\lambda^{-1}(g+b_1)(b_0+y/\lambda).
$$
It is smooth, compactly supported and solenoidal, and
$$
\|\widetilde a-a_*\|_\infty
\le\lambda^{-1}(\|g\|_\infty+\|b_1\|_\infty)
<r_\infty.
$$
Thus $\widetilde a$ lies in the exact $L^\infty$ basin supplied by the reported theorem, regardless of the size of its $H^3$ perturbation or its support relative to the center. The source says its first strong lifespan $\widetilde T\le M_*$ and unique singular site $\widetilde z$ satisfies $|\widetilde z|\le C_*$. Scale and translate the complete strong solution from $\widetilde a$ back. The parabolic transformation is invertible and maps regular trajectories to regular trajectories; hence maximal lifespans and uniqueness of the first singular point are preserved exactly under this transformation. Consequently
$$
T(a)=\widetilde T/\lambda^2<\tau,\qquad
z(a)=b_0+\widetilde z/\lambda,\qquad
|z(a)|\ge |b_0|-C_*/\lambda>R.
$$
This proves both the rapid and the remote conclusions. In particular the location assertion is based on the source's **uniform** first-site control over the $L^\infty$ ball, not on a finite-speed or spatially decoupled-flow assumption. Incompressible pressure remains nonlocal; no independence of distant fluid motions is asserted or needed.

## 6. Consequences and exact limits

One immediate consequence is that no finite list of such linear initial probes, supplemented by exact knowledge of the initial velocity on any bounded spatial region and a finite number of polynomial moments, determines global regularity, even at the zero reference state. For every such observation fiber through zero, the reported theorem forces the presence of arbitrarily small subcritical-norm data with arbitrarily early remote finite-time singularity. More generally the same indistinguishability holds relative to any smooth compactly supported globally regular reference whose observations are fixed.

For instance, take increasing bounded observed balls, increasing finite lists from a given countable family of $H^3$-continuous linear probes, growing moment orders, $\tau\to0$, $R\to\infty$, and a finite norm list at each stage. The construction produces smooth compactly supported $a_j$ agreeing eventually **exactly** with a fixed $g$ on every fixed compact spatial set and on each fixed probe and moment, while $T(a_j)\to0$ and $|z(a_j)|\to\infty$. By choosing the norm lists and tolerances appropriately, $a_j\to g$ in every $L^p$, $1\le p<3$, and every $H^s$, $s<1/2$: use increasing exponents approaching the threshold and interpolation with the included $L^1$ or $L^2$ norm. In particular there is convergence of the full field in the local smooth topology, and distributional convergence. This is not a claim of convergence in a critical or stronger topology. At small critical norm the usual regularity mechanisms may exclude breakdown; the construction neither overrides them nor claims one can keep a critical norm arbitrarily small by this scaling.

This is a static initial-observability theorem, mathematically conditional on the reported OpenAI Paper IV stable singularity. It does not provide a numerical detection algorithm, establish the foundational singularity construction, imply undetectability from a full time history, or make predictions about real fluid hardware. No Lean formalization of the source's result or of this downstream proof is asserted.
