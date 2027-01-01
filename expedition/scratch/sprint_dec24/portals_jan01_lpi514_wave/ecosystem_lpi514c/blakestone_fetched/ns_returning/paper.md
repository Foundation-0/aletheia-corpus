# Exact log-periodic cumulative energy spectra from returning Navier–Stokes profiles

Blake Stone — Independent conditional consequence of OpenAI family 388, December 31, 2026.

## 1. Assumptions and theorem

Use the unitary Fourier transform in \(\mathbb R^3\), with Laplacian multiplier \(-|\xi|^2\). Let \(P_{\ge k}\) denote the orthogonal Fourier projection onto \(|\xi|\ge k\) and \({\cal E}_t(k)=\|P_{\ge k}u(t)\|_2^2\).

Fix viscosity \(\nu>0\). Suppose \(u\) is a finite-energy strong unforced incompressible Navier–Stokes solution on \([0,T)\), \(T>0\), launched in \(H^3_\sigma\). Fix \(z\in\mathbb R^3\). Write \(D_af(y)=af(ay)\) for \(a>0\) and \(R\cdot f(y)=Rf(R^{-1}y)\) for a rotation \(R\). Assume an ancient mild solution \(h\) of the same viscosity, continuous in \(L^4\) at negative times, has returning states
\[
 W(s)=D_{e^{-s}}h(-e^{-2s}/2),\qquad
 W(s+D)=R\cdot W(s)\quad(s\in\mathbb R)
\]
for fixed \(D>0,R\), and that the rescaled physical solution
\[
 U_s=e^{-s}u(T-e^{-2s}/2,z+e^{-s}\,\cdot)
\]
tracks this profile globally:
\[
 \|U_s-W(s)\|_4\le Ce^{-\alpha s}\quad(s\ge s_0),
 \qquad \alpha>0. \tag{1}
\]
Fixed pose and phase shift of the return can be absorbed in \(h\), conjugating \(R\). No finite total \(L^2\) energy of \(h\) is assumed.

**Theorem.** The terminal trace \(u_T\in L^2_\sigma\) exists strongly. For every fixed \(r_0\le0\) and \(k>0\), there are \(L^2\) high-frequency restrictions \(H_{s,r_0,k}\) of the ancient rescaled profile, including its highpass terminal limit, whose squared norms \(B_{r_0,k}(s)=\|H_{s,r_0,k}\|_2^2\) are continuous, nonnegative and \(D\)-periodic in \(s\). For each \(k_0>0\) there is \(\gamma>0\) such that, uniformly for \(k\ge k_0\),
\[
 e^s{\cal E}_{T+e^{-2s}r_0}(ke^s)
 =B_{r_0,k}(s)+O(e^{-\gamma s})\qquad(s\to\infty). \tag{2}
\]
The left side uses the trace when \(r_0=0\). In particular,
\[
 q {\cal E}_T(q)=B_{0,1}(\log q)+O(q^{-\gamma}). \tag{3}
\]
If additionally
\[
 \int_{B(z,a)}|u_T(x)|^2\,dx\ge c a\quad(0<a\le a_0),\qquad c>0, \tag{4}
\]
then \(B_{0,1}\) has strictly positive minimum. The set of all subsequential limits of \(q{\cal E}_T(q)\) is exactly the closed interval between its minimum and maximum. No nonconstant modulation or least spectral period is asserted.

## 2. Spectral upper bound and terminal trace

Let \(A(b)=e^{\nu b\Delta}\mathbb P\operatorname{div}\) acting on tensor fields, with \(\mathbb P\) the Leray projection. By the Fourier multiplier bound,
\[
 \|P_{\ge k}A(b)\|_{2\to2}\le C_\nu b^{-1/2}e^{-c_\nu bk^2}. \tag{5}
\]
Indeed the multiplier is bounded by \(C|\xi|e^{-\nu b|\xi|^2}\); use half the exponential for the supremum in \(\xi\). Also \(\|A(b)\|_{2\to2}\le C_\nu b^{-1/2}\).

By continuity and return, \(\sup_s\|W(s)\|_4<\infty\). Since \(\|D_af\|_4=a^{1/4}\|f\|_4\), (1) implies, with \(F(t)=u(t)\otimes u(t)\),
\[
 \|F(t)\|_2\le C(T-t)^{-1/4}\quad(0\le t<T). \tag{6}
\]
The earlier compact time interval is bounded by strong \(H^3\) regularity. The mild formula
\[
 u(t)=e^{\nu t\Delta}u(0)-\int_0^t A(t-b)F(b)\,db
\]
extends at \(t=T\) as an \(L^2\) Bochner integral, with terminal integrable power \((T-b)^{-3/4}\). To prove continuity there, split at \(T-\delta\); the final interval costs at most \(C\int_{T-\delta}^{t}(t-b)^{-3/4}db\le C'\delta^{1/4}\) uniformly for \(T-\delta<t\le T\), using \(T-b\ge t-b\). On the earlier interval dominated convergence applies. Thus the strong trace exists.

For \(T/2\le t\le T,k\ge1\), the initial projected term is bounded by \(\|u(0)\|_2 e^{-\nu Tk^2/2}\). Using lag \(b\), (5)–(6) bound the projected integral by
\[
 C\int_0^\infty e^{-c_\nu bk^2}b^{-3/4}db=C'k^{-1/2}.
\]
Consequently
\[
 \|P_{\ge k}u(t)\|_2\le Ck^{-1/2}\quad(k\ge1,\ T/2\le t\le T). \tag{7}
\]

## 3. Rescaled flows and profile restrictions

Put \(\ell=e^{-s}\) and
\[
 v_s(r,y)=\ell u(T+\ell^2r,z+\ell y),\qquad w_s(r)=D_\ell h(\ell^2r).
\]
The former is defined for \(-T/\ell^2\le r\le0\). For \(r<0\), writing \(a_r=(-2r)^{-1/2}\),
\[
 v_s(r)=D_{a_r}U_{s-\frac12\log(-2r)},\qquad
 w_s(r)=D_{a_r}W(s-\tfrac12\log(-2r)). \tag{8}
\]
In particular \(w_{s+D}(r)=R\cdot w_s(r)\). Both are mild flows at negative times of viscosity \(\nu\). Uniformly for large \(s\) and every \(r\in[-s,0)\), (1) and (8) yield
\[
\begin{split}
 \|v_s(r)-w_s(r)\|_4 &\le Ce^{-\alpha s}|r|^{\alpha/2-1/8},\\
 \|v_s(r)\|_4+\|w_s(r)\|_4 &\le C|r|^{-1/8},\\
 \|v_s(r)^{\otimes2}-w_s(r)^{\otimes2}\|_2
 &\le Ce^{-\alpha s}|r|^{\alpha/2-1/4}.
\end{split} \tag{9}
\]
Indeed the tracking time \(s-\frac12\log(-2r)\) is at least \(s-\frac12\log(2s)\to\infty\) on the entire interval. The ancient bound \(\|w_s(r)\|_4\le C|r|^{-1/8}\) holds for all real \(s\) and \(r<0\) by the return alone. Fourier scaling and (7) give
\[
 \|P_{\ge k}v_s(r)\|_2=\ell^{-1/2}
 \|P_{\ge k/\ell}u(T+\ell^2r)\|_2\le Ck^{-1/2}. \tag{10}
\]
For every \(k_0>0\), (10) holds simultaneously for all \(k\ge k_0,r\in[-s,0]\) and sufficiently large \(s\).

Since \(h\) is not supposed in \(L^2\), avoid applying a sharp Fourier ball multiplier as a bounded \(L^4\) operator. Fix \(k>0\) and a smooth real radial cutoff \(\chi_k\) vanishing on \(|\xi|\le k/2\), equal to one on \(|\xi|\ge k\), and \(0\le\chi_k\le1\). Its operator is identity minus convolution with a Schwartz kernel and is bounded on \(L^4\). Fix any \(s_*\in\mathbb R,r<0\) and put \(s_j=s_*+jD\). By (8)–(9), \(R^{-j}\cdot v_{s_j}(r)\to w_{s_*}(r)\) in \(L^4\). Their smooth highpasses have \(L^2\) norms at most \(C(k/2)^{-1/2}\) by (10). Weak \(L^2\) compactness and distributional convergence identify a subsequential weak limit with \(\chi_k(D)w_{s_*}(r)\). Hence the latter lies in \(L^2\) with this norm bound.

Define \(H_{s,r,k}=P_{\ge k}\chi_k(D)w_s(r)\) by the ordinary \(L^2\) projection. It is independent of cutoff: the difference of two such smooth cutoffs vanishes on the projected region. The same argument shows compatibility under increasing thresholds. In particular
\[
 \|H_{s,r,k}\|_2\le Ck^{-1/2}\quad(s\in\mathbb R,r<0,k>0). \tag{11}
\]
The constant is independent of phase and negative time, since each fixed choice reaches the regime of (10) on its approximation sequence. Rotation equivariance gives \(H_{s+D,r,k}=R\cdot H_{s,r,k}\).

Apply the smooth cutoff to the distributional mild identity at negative times, then apply the ordinary \(L^2\) projection. The tensor \(w_s(b)^{\otimes2}\) is in \(L^2\) with norm at most \(C|b|^{-1/4}\). The projected mild integral is an \(L^2\) Bochner integral by (5). Thus for \(a<r<0\),
\[
 H_{s,r,k}=e^{\nu(r-a)\Delta}H_{s,a,k}
 -\int_a^rP_{\ge k}A(r-b)[w_s(b)^{\otimes2}]\,db. \tag{12}
\]
This argument never invokes boundedness of the sharp ball multiplier on \(L^4\).

## 4. Terminal restrictions and infinite-past representation

Fix \(a<0\). Let \(r\uparrow0\) in (12). The initial term converges strongly in \(L^2\), and the near-zero portion of the integral after \(-\delta\) costs at most \(C\int_{-\delta}^{r}(r-b)^{-3/4}db\le C'\delta^{1/4}\). The earlier portion converges by dominated convergence. Thus there is a unique \(L^2\) terminal limit \(H_{s,0,k}\), satisfying (11), compatibility under increasing thresholds, and the return. We do not need a globally square-integrable terminal ancient flow or its zero-frequency component.

For fixed \(r_0\le0\) let \(a\to-\infty\) in (12) or its terminal version. The initial term costs at most \(Ck^{-1/2}e^{-\nu(r_0-a)k^2}\) by (11), tending to zero. Consequently
\[
 H_{s,r_0,k}=-\int_{-\infty}^{r_0}P_{\ge k}A(r_0-b)
                    [w_s(b)^{\otimes2}]\,db . \tag{13}
\]
Absolute \(L^2\) convergence follows from (5) and the ancient tensor bound. At the upper endpoint the integrable power is \(-3/4\) when \(r_0=0\) and \(-1/2\) when \(r_0<0\); at the infinite past the fixed cutoff yields exponential decay.

The map \(s\mapsto w_s(b)\) is continuous in \(L^4\) by (8). Its tensor is continuous in \(L^2\), uniformly bounded in \(s\) by \(C|b|^{-1/4}\). Dominated convergence in (13) proves \(L^2\) continuity of the restrictions in \(s\) at each fixed \(r_0,k\), including \(r_0=0\). The return rotation commutes with radial projection and preserves norm. Hence \(B_{r_0,k}(s)\) is continuous and \(D\)-periodic.

## 5. Quantitative highpass tracking

Fix \(r_0\le0,k_0>0\). Compare the projected mild formulas for \(v_s,w_s\) beginning at the common negative scaled time \(-s\) for sufficiently large positive \(s\). At this earlier time the projected discrepancy is at most \(2Ck_0^{-1/2}\) by (10)–(11). Under the heat evolution to \(r_0\), it is bounded by \(2Ck_0^{-1/2}e^{-\nu k_0^2(s+r_0)}\). The expanding interval is entirely within the tracking regime by (9). Its Duhamel discrepancy, using (5) and (9), is at most
\[
 Ce^{-\alpha s}\int_{-s}^{r_0}
 (r_0-b)^{-1/2}e^{-c_\nu k_0^2(r_0-b)}
 |b|^{\alpha/2-1/4}\,db
 \le C'e^{-\alpha s}. \tag{14}
\]
The integral is bounded by the integral from \(-\infty\); its upper-end power is \(\alpha/2-3/4>-1\) at \(r_0=0\) and \(-1/2\) at \(r_0<0\), and the exponential ensures tail integrability. The terminal mild formulas were already justified strongly in sections 2 and 4, so this comparison holds also at zero without any illicit endpoint interchange.

Therefore with some \(\gamma>0\),
\[
 \|P_{\ge k_0}v_s(r_0)-H_{s,r_0,k_0}\|_2\le Ce^{-\gamma s}. \tag{15}
\]
For \(k\ge k_0\) use nested orthogonal projection to deduce the same bound uniformly in \(k\). Both highpass norms are uniformly bounded by (10)–(11), so their squared norms differ by \(O(e^{-\gamma s})\). Finally the exact scaling is
\[
 \|P_{\ge k}v_s(r_0)\|_2^2
 =e^s\|P_{\ge ke^s}u(T+e^{-2s}r_0)\|_2^2.
\]
This proves (2) and hence (3) with \(r_0=0,k=1,s=\log q\).

## 6. Positive terminal coefficient

Under (4), derive a cumulative global tail lower bound from (7). The lowpass \(P_{<q}u_T\), \(q\ge2\), is the sum of the lowest-frequency ball and finitely many dyadic shells (last truncated as necessary). Fourier inversion and Cauchy–Schwarz bound the lowest part by \(C\|u_T\|_2\) in \(L^\infty\); the shell starting at \(2^j\) has bound \(C2^{3j/2}\|P_{\ge2^j}u_T\|_2\le C2^j\). Summing yields \(\|P_{<q}u_T\|_\infty\le Cq\).

On \(B(z,\kappa/q)\) for fixed \(0<\kappa<1\) and sufficiently large \(q\), this lowpass has local \(L^2\) norm at most \(C\kappa^{3/2}q^{-1/2}\), while (4) bounds that of \(u_T\) below by \(c^{1/2}\kappa^{1/2}q^{-1/2}\). Choosing \(\kappa\) small so \(C\kappa\le c^{1/2}/2\) gives
\[
 \|P_{\ge q}u_T\|_2\ge \tfrac12c^{1/2}\kappa^{1/2}q^{-1/2}.
\]
Hence \(q{\cal E}_T(q)\ge c'>0\) for all sufficiently large \(q\).

At any phase \(s_*\), use (3) along \(q_j=e^{s_*+jD}\) to prove \(B_{0,1}(s_*)\ge c'\). Also every value of the continuous periodic function is attained along such a phase-locked sequence; compactness of its phase interval shows these are all subsequential limits. By continuity its image is a closed interval, possibly degenerate. This proves the entire stated conclusion.

## 7. Source and scope

OpenAI, *Robust blowup in unforced 3D Navier–Stokes, part V: Returning profiles and control across viscosities* (28 December 2026), equations (1.6)–(1.7) and Proposition 9.3 (Return and tracking), reports an ancient returning solution at the positive viscosity \(V^{-2}\) and exponential global \(L^4\) tracking for constructed histories. The posed trajectory \(U_*\cdot W(s-s_*)\) becomes exactly (1) after absorbing the fixed pose and phase. The source also obtains stronger spatial derivative tracking, unnecessary here. Section 9 invokes Lemma 8.1 for the lifespan, site and envelope hypotheses of those histories. At that viscosity, Part IV *Stability of a self-sustaining cascade* (28 December 2026), Theorem 22.1, reports the strong terminal \(L^2\) trace and terminal ball mass comparable to radius for bounded \(H^3_\sigma\) families with (1.2). Its proof already uses the product estimate (6) and terminal Duhamel integral. Conditional on these precise reported existence and tracking inputs, (1) and (4) are available for those histories. Both parts are family 388, pinned release tree a2bbc6fd79ca59f967fa6599169d1e688ca75185. Nothing here independently establishes those foundational existence assertions.

Haozun Huang, *Terminal spectra, quantitative non-axisymmetry and one-sided regularity for the three-dimensional Navier–Stokes equations*, Hexagon 2612.06085v1 (December 2026), [primary manuscript](https://hexagonmath.org/pdf/2612.06085v1), Theorem A and its proof already treat the critical terminal local ball mass, a bounded window of dyadic frequencies carrying critical mass through the terminal time, local dyadic upper bounds, and critical logarithmic divergences under local regularity hypotheses. Spectral detection of a singularity and critical spectral comparability are therefore not claims of novelty here. The distinct consequence established is the exact continuous radial cumulative Fourier energy limit law, including matched preterminal times, return periodicity and a power remainder, from global profile tracking. The proof uses classical Fourier and mild-flow analysis; no new general turbulence spectrum, angular spectrum, empirical measurement law, or assertion for arbitrary finite-time singularities is claimed. In particular periodicity is not a proof of nonconstant oscillation or of a least spectral period.
