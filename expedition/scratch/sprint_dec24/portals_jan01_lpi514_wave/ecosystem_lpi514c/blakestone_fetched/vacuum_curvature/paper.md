# Recovering the entire log-periodic curvature waveform from a finite record with unknown endpoint

## Abstract

The December 31, 2026 OpenAI vacuum-collapse family reports an oscillatory curvature law near marked singular emitters and provides a power-accurate estimator for its growth exponent from recorded threshold times. We derive a different downstream observation theorem: the **fundamental scalar log-period** and the **entire normalized waveform modulo phase translation** can be recovered from a finite exact curvature record, without knowing the terminal time, the amplitude, the phase, or the period. The estimator uses a late stopping threshold as an approximate endpoint, the source's exponent estimate, and a robust first-return test using mean-square shift discrepancies on a logarithmically expanding record window. With no knowledge of the record's error exponent, the recovered period and normalized waveform have error $O(e^{-\sqrt{\log Y}})$ at stopping threshold $Y$; a known conservative positive error exponent permits a power rate. This is an observation result for the scalar model, and a conditional consequence of the source's geometric collapse theorem, not a reproof of cosmic censorship failure or an experimental claim.

## 1. Primary source and exact model

OpenAI, *Vacuum gravitational collapse V: Stable attractors and curvature growth in vacuum collapse*, dated December 30, 2026, released December 31 in family 390, [immutable primary PDF at repository commit a2bbc6fd79ca59f967fa6599169d1e688ca75185](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-V-Stable-attractors-and-curvature-growth-in-vacuum-collapse-December-30-2026/paper.pdf), reports in Theorem A(2) a sign-changing periodic scalar curvature profile on the marked null and timelike emitters. The precise reported record law is Eq. (5.9), including Remark 5.2:
$$
K(\rho)=A\rho^{-\nu}[F(\log\rho+B)+O(\rho^\epsilon)],\qquad
\rho=t_*-t,\quad A,\nu,\epsilon>0.\tag{1}
$$
Here $F$ is nonconstant sign-changing periodic $C^1$ (indeed the source has higher regularity) and the profile error is **inside the parentheses**. The finite terminal time $t_*$, amplitude $A$ and phase $B$ may depend on the emitter. The source's Proposition 1.1 estimates the exponent from two opposite-sign threshold times; Theorem 5.5 and Corollary 5.6 provide a power-accurate exponent estimate from more recorded timestamps without a known terminal time or echo period. Theorem 6.3 identifies the intrinsic scalar curvature profile and its least period from the geometric development. These are explicit antecedents. Log-periodic signal detection and lag-covariance methods are also classical; for example P. Yiou, D. Sornette and M. Ghil, *Data-adaptive wavelets and multi-scale singular-spectrum analysis*, Physica D 142 (2000), 254--290, [arXiv:chao-dyn/9810034](https://arxiv.org/abs/chao-dyn/9810034), studies synthetic log-periodic critical-time records among other examples. We make no novelty claim to generic spectral, autocorrelation or log-periodic signal analysis. The result here recovers the least period and full normalized profile from a finite scalar observation record; it is not a first exponent estimator, nor a first geometric intrinsic characterization.

Mathematically we work with any continuous exact scalar record $k(t)$, $t_0\le t<t_*<\infty$, satisfying (1) with a nonconstant periodic real $C^1$ function $F$. Near $t_*$ the error has a uniform bound $C\rho^\epsilon$ as written. It suffices that $F$ is nonconstant, not identically zero, and periodic; sign-changing is supplied by the source. Let $P>0$ be its **least positive period**, which need not be the full geometric echo period (a scalar observable may have a smaller period). Since a nonconstant continuous periodic function has a closed nondense subgroup of periods, such a least period exists. Define its unit-amplitude phase orbit as the subset of continuous one-period functions
$$
\mathcal O_F=\left\{x\mapsto\frac{F(Px+\phi)}{(\int_0^1|F(Py)|^2dy)^{1/2}}:\phi\in\mathbb R\right\}
\subset C([0,1]).
$$
The normalization is independent of phase. The scalar sign is retained; only positive amplitudes and translations are quotiented.

Use large integer $n$ and stopping threshold $Y_n=e^{2n+2}$, as in the source Theorem 5.5. Let $t_n$ be the first time $|k|$ reaches $Y_n$ and $L=\log Y_n$. From the finite timestamp data of source Corollary 5.6 compute a positive exponent estimate $\widehat\nu_n$ satisfying
$$|\widehat\nu_n-\nu|=O(Y_n^{-c_0}) \tag{2}$$
for some record-dependent $c_0>0$ and sufficiently large $n$. To be explicit, choose once a nonnegative Lipschitz function $\psi$ supported on $[0,1]$ and positive inside; take the source's level mesh at most $e^{-\delta n}$ for fixed $\delta>0$, form the weighted-duration Riemann-sum estimate of Theorem 5.5, and take the reciprocal of its estimate of $1/\nu$ (eventually positive). This input is supplied by the source; our additional estimator uses (2) and does not require the unknown constant or exponent $c_0$.

**Theorem (finite-record waveform reconstruction).** In addition to the source's exponent estimate, there is a deterministic finite-data procedure using exact curvature values and timestamps through the stopping event $t_n$ that outputs a period $\widehat P_n>0$ and a continuous unit-$L^2$ waveform $\widehat f_n:[0,1]\to\mathbb R$. For every fixed record as above,
$$
|\widehat P_n-P|=O(e^{-\sqrt L}),\qquad
\inf_{f\in\mathcal O_F}\|\widehat f_n-f\|_\infty=O(e^{-\sqrt L}). \tag{3}
$$
The constants may depend on the record, but no record-dependent input is needed apart from the finite observations. The estimator knows neither $t_*$ nor $P$, and uses neither an assumed initial phase nor an assumed amplitude. If an a priori positive lower bound on the eventual power errors in (1)--(2) and in the proxy estimate (6) below is available, the mesh and threshold can instead be chosen as fixed powers of $Y_n$, giving a power rate in (3). No uniform rate over all collapse basins without such information is claimed.

This theorem is an analysis result for scalar records obeying (1)--(2). Its application to the reported vacuum-collapse emitters is conditional on the source's geometric results. No independent proof of curvature singularity, visibility or censorship failure, and no Lean formalization of those foundations or this reconstruction theorem, is asserted.

## 2. An approximate endpoint and a normalized logarithmic record

By (1) and periodicity, for all late times the running maximum
$$M(t)=\max_{t_0\le v\le t}|k(v)|$$
is comparable to $(t_*-t)^{-\nu}$. Explicitly, on an interval of remaining times $[\rho,e^P\rho]$ there is a point with $|F|$ equal to its positive maximum; the error in (1) is uniformly small there and the powers are comparable. This gives the lower bound. Boundedness of $F$ and of the earlier compact part of the record gives the upper bound. Thus if $t_n$ is the first threshold time, continuity and unboundedness ensure it exists for large $Y_n$, and
$$\delta_n=t_*-t_n\asymp Y_n^{-1/\nu}. \tag{4}$$
The estimator knows $t_n$ but not $\delta_n$.

Construct the log-proxy interval
$$s_{\rm lo}=\frac{L}{4\widehat\nu_n},\qquad
s_{\rm hi}=\frac{L}{2\widehat\nu_n},\qquad H=\sqrt L.$$
Its length is asymptotic to $L/(4\nu)$ and diverges faster than $H$. On this interval define the ideal normalized finite-record function
$$Q_n(s)=e^{-\widehat\nu_n s}\,k(t_n-e^{-s}). \tag{5}$$
The observed times in (5) are before the stopping event and after the starting event for all sufficiently large $n$. The true remaining time for such an observation is $\rho=e^{-s}+\delta_n$. By (2), $s=O(L)$ uniformly in the interval, and
$$
\delta_n e^s=O\!\left(Y_n^{-1/\nu+1/(2\widehat\nu_n)}\right)
=O(Y_n^{-c_1})
$$
for some $c_1>0$. Consequently $\log\rho=-s+O(Y_n^{-c_1})$ uniformly, and $e^{-\widehat\nu_n s}\rho^{-\nu}=1+O(Y_n^{-c_1})+O(LY_n^{-c_0})$. The $C^1$ assumption makes $F$ Lipschitz on the real line; the error $\rho^\epsilon$ in (1) is also uniformly bounded by a negative power of $Y_n$ because the smallest log time is a fixed positive fraction of $L$. Combining these estimates,
$$
\sup_{s_{\rm lo}\le s\le s_{\rm hi}}
|Q_n(s)-A F(B-s)|\le C Y_n^{-c}
\tag{6}
$$
for some $c>0$ depending on the record. In particular, the unknown endpoint has been eliminated to power accuracy on an intermediate portion of the observed history, while retaining its entire oscillatory waveform. Neither derivative control on the error in (1) nor knowledge of $c$ is necessary.

## 3. Obtaining a finite interpolated log record

The ideal function (5) can be approximated by explicitly finite observations. One scheme is to collect the source's finite threshold timestamp list for (2), and record exact scalar values on a uniform proper-time mesh of spacing at most $e^{-L^2}$ from $t_0$ until $t_n$, together with the stopping event itself. The total recording time is finite, so each such list is finite. This unusually fine mesh is a sufficient mathematical construction, not an optimal measurement complexity assertion. It ensures that the log-space samples can be reconstructed retrospectively after $t_n$ and $\widehat\nu_n$ are known. Alternatively, a complete exact history can be subsampled at the desired finite times.

On $[s_{\rm lo},s_{\rm hi}]$ take a uniform log mesh of spacing at most
$$\eta=e^{-2\sqrt L}$$
including both endpoints. For each mesh point $s_j$, use the latest stored physical-time sample at or before $t_n-e^{-s_j}$, and form its curvature value times $e^{-\widehat\nu_n s_j}$. The physical-time shift is at most $e^{-L^2}$, divided by true remaining time of order at least $Y_n^{-c'}$ for a record-dependent fixed $c'>0$; its relative size is therefore negligible compared with every power of $Y_n^{-1}$. Applying (1) to the nearby time and using the Lipschitz bound of $F$ shows that estimate (6), with constants adjusted, holds at every mesh point for these sampled values. Even if the remainder has no derivative bound, its absolute normalized error is still uniformly bounded at both times. Linearly interpolate the mesh values to form a continuous function $\widetilde Q_n$ over the whole interval. From (6) and the Lipschitz constant of the limiting waveform,
$$
\|\widetilde Q_n-AF(B-\cdot)\|_{\infty,[s_{\rm lo},s_{\rm hi}]}
=O(Y_n^{-c}+\eta)=O(\eta).
\tag{7}
$$
For the source exponent estimate it is enough to use its finite timestamp mesh; the extra proper-time samples serve the new waveform reconstruction. All subsequent operations use only these finitely many values and elementary calculations with their piecewise-linear interpolation.

## 4. Detecting the least period by a first approximate return

Let $\mathcal I=[s_{\rm lo},s_{\rm hi}-H]$, whose length tends to infinity. For a candidate shift $0\le a\le H$ define the root mean-square discrepancy
$$E_n(a)=\left(\frac1{|\mathcal I|}\int_{\mathcal I}
|\widetilde Q_n(s+a)-\widetilde Q_n(s)|^2\,ds\right)^{1/2}.\tag{8}$$
The common interval is chosen so that every shifted argument lies in the recorded window. As the interpolant is piecewise linear, the integral at each candidate can be calculated by a finite sum of integrals of quadratic polynomials, partitioning at mesh knots and their shifts. It can also be approximated numerically with any fixed smaller error budget; below we may use exact ideal arithmetic.

The period test uses the finite grid of shifts $a=j\eta$ in $[\kappa,H]$, where
$$\kappa=e^{-\sqrt L/2},\qquad \varepsilon_n=e^{-\sqrt L}.$$
Output the smallest such grid shift with $E_n(a)\le\varepsilon_n$. If no such shift exists, give an arbitrary default until records become sufficiently long. The procedure is deterministic and eventually always finds a candidate.

To prove the key distinction between a genuine period and an arbitrarily small shift, let
$$B_F(a)=\left(\frac1P\int_0^P|F(x+a)-F(x)|^2dx\right)^{1/2}.$$
It is continuous and $P$-periodic; its zeros are exactly the integer multiples of $P$, because the equality of continuous functions follows from zero $L^2$ difference. Moreover
$$\lim_{a\to0}\frac{B_F(a)}{|a|}=\left(\frac1P\int_0^P|F'(x)|^2dx\right)^{1/2}>0$$
by the uniform difference-quotient limit for $C^1$ functions. The same limit at $a=P$ follows by periodicity. Combining these endpoint estimates with compact positivity on the interior gives a constant $c_F>0$ such that
$$B_F(a)\ge c_F\min(a,P-a),\qquad 0\le a\le P.\tag{9}$$
The positive constant depends on the waveform but is not used in the estimator.

The mean square of the true shift discrepancy on $\mathcal I$ is at least the contribution of all full periods therein:
$$
\left(\frac1{|\mathcal I|}\int_{\mathcal I}|A F(B-s-a)-A F(B-s)|^2ds\right)^{1/2}
\ge A\left(1-\frac P{|\mathcal I|}\right)^{1/2}B_F(a).
$$
This lower bound is uniform in $a$; any remainder incomplete period has nonnegative contribution. For large records it is at least $A B_F(a)/\sqrt2$. Reversing the sign of the shift does not change the full-period discrepancy. By (7) and the $L^2$ triangle inequality, the observed $E_n(a)$ differs from the true root mean-square discrepancy by at most $O(\eta)$.

Since $P$ is fixed, eventually $P$ lies strictly inside $[\kappa,H]$. There is a grid candidate in $[P,P+\eta]$. Its true shift discrepancy is $O(\eta)$ by Lipschitz continuity and periodicity, hence its observed discrepancy is $O(\eta)<\varepsilon_n$. This proves existence and $\widehat P_n\le P+\eta$. If $\widehat P_n<P$, use (9), the true-discrepancy lower bound, and the test threshold to obtain
$$\min(\widehat P_n,P-\widehat P_n)\le C(\varepsilon_n+\eta).$$
The lower cutoff $\widehat P_n\ge\kappa$ rules out the small-shift alternative, since $\varepsilon_n/\kappa\to0$. Consequently $P-\widehat P_n=O(\varepsilon_n)$. Together with the upper bound this proves the first assertion of (3). Had a harmonic multiple been selected instead, it would lie beyond the first near-period candidate; selecting the earliest candidate is what identifies the fundamental period.

If the discrepancy integrals are computed only to finite precision, error at most $\eta$ is enough. Testing the computed values at threshold $\varepsilon_n$ leaves identical bounds with $O(\eta)$ margins: the near-$P$ candidate is much smaller than threshold, and any accepted candidate has true discrepancy at most $\varepsilon_n+O(\eta)$. Thus the procedure has a finite numerical implementation on the indicated exact-observation data; no equality oracle is required if one compares a finite-precision numerical approximation with a prescribed threshold.

## 5. Waveform recovery modulo phase and positive amplitude

On the estimated period define the raw waveform
$$\widetilde f_n(x)=\widetilde Q_n(s_{\rm lo}+\widehat P_n(1-x)),\qquad x\in[0,1].$$
The argument is within the interpolation interval for large $n$. The reversal ensures its orientation agrees with the original profile $F$ as a function of increasing log remaining time. By (7), the period bound, and Lipschitz continuity,
$$
\sup_{x\in[0,1]}
|\widetilde f_n(x)-A F(Px+B-s_{\rm lo}-P)|
=O(\eta+|\widehat P_n-P|)=O(\varepsilon_n).
$$
The exact comparison waveform has $L^2([0,1])$ norm $A\|F(P\cdot)\|_2>0$ independent of phase. Thus $\widetilde f_n$ has nonzero norm for all sufficiently large recordings; divide it by that norm to produce $\widehat f_n$ (use a fixed unit waveform as default if zero for earlier recordings). The triangle inequality for norms shows the normalization factor has error $O(\varepsilon_n)$, and boundedness of the comparison waveform yields the second assertion of (3). Every step uses finitely many sample values and piecewise-linear interpolation, including the norm computation.

In particular one can calculate any fixed continuous functional of the unit waveform modulo translation, such as the magnitude of a fixed Fourier coefficient, with the same limiting convergence; Fourier coefficients of the recovered piecewise-linear function are elementary finite integrals. Two fixed records with different least scalar periods or normalized phase orbits are eventually distinguishable on this mathematical test: the phase orbits are compact in $C([0,1])$ by continuity in the phase modulo a period, and disjoint compact orbits have positive distance. This is an eventual separation guarantee for distinct exact limits, not a finite-time decision procedure for equality or a guarantee uniform over all possible profiles.

If a known positive lower bound on the exponent $c$ in (6) is available, choose any fixed $0<\alpha<c/2$ and use instead a mesh $Y_n^{-2\alpha}$, threshold $Y_n^{-\alpha}$ and lower cutoff $Y_n^{-\alpha/2}$. All the inequalities above are unchanged and give a power rate $O(Y_n^{-\alpha})$ for both outputs. The stretched-log choice in the theorem requires no knowledge of that lower bound.

## 6. Physical and mathematical limitation

For the marked emitters reported in family 390 Paper V, the scalar curvature law (1) and exponent-estimation result (2) supply the hypotheses. The profile is recovered up to positive amplitude and translation exactly in the sense of its scalar invariant, and the least scalar period is not automatically the primitive period of the entire spacetime geometry. The record is indexed by the emitter's own proper or affine parameter with exact timestamps and exact curvature readings in fixed units. Although the source's Proposition 1.1 tolerates arbitrary bounded varying gain for the exponent alone, a varying gain can change the waveform; the reconstruction here makes no such robust waveform claim. Nor does it replace the emitter's timestamp by a first-arrival Bondi clock, make a finite detector or noise performance assertion, or rederive visibility and cosmic censorship claims. The signal-processing construction and conditional geometric application are downstream of the source's oscillatory profile theorem and power-accurate exponent measurement.
