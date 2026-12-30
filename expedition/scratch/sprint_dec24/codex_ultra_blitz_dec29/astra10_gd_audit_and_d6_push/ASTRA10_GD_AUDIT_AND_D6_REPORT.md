# Dimension exponents for randomized first-order stationarity

## 1. Verdict and notation

**SHARPENED_TO_33_17_PLUS** and **GENERALIZED_FARKAS_WALL** in the precise models of §9. I obtain the following Euclidean lower bounds at Lipschitz gradient regularity. An entry with a superscript minus means every fixed strictly smaller exponent. The other new entries include equality.

| Dimension | Draft A | Two depths, round platforms | New lower exponent proved here |
|---|---:|---:|---:|
| 3 | — | 6/5 | 6/5 |
| 4 | (6/5)⁻ | (13/9)⁻ | (3/2)⁻ |
| 5 | (8/5)⁻ | (22/13)⁻ | 921600/534503 > 50/29 |
| 6 | (25/13)⁻ | (33/17)⁻ | **33920000/17279947 > 53/27** |
| 7 and higher | 2 | 2 | 2 |

I do **not** prove exponent 2 at dimension 6. The improvements over 50/29 and 53/27 are small. Their significance is that optimizing a single repeated block shape, even with a different root, can miss feasible exponents. I make no claim of priority or of unrestricted minimax sharpness below the GD rate.

| Draft claim | Audit | Main finding |
|---|---|---|
| A, R85–167 | **AUDIT_REPAIRED** | The stated strict theorem survives. R151 includes a known ancestor under a literal reading. R157 then fails even for one query. Restrict the tested platforms. E6 alone does not give equality in dimension 4. A sharper estimate on the same polynomial does. |
| B, R171–199 | **AUDIT_PASS** for the eight-row relaxation, **AUDIT_REPAIRED** as a family claim | The dual is exact. A terminal block has no outgoing platform transition. The proof needs an internal nonroot block and the stated hit accounting. Equality in the relaxation need not lift to a finite strict tree. |
| C(i), R205–212 | **AUDIT_PASS** with the intrinsic smoothness convention below | Use a fixed positive step at the stated scale and a compact boundaryless domain. |
| C(ii), R214–236 | **AUDIT_REPAIRED** | Specify the initial pole, south offset, chart radii and global transport estimate. A general Christoffel bound does not follow just by differentiating the displayed metric comparison. The sphere permits a direct proof. |

P numbers refer to physical lines in the supplied verbatim text of Zhou, Liu and Suzuki, arXiv:2612.39689v1. R, V and L numbers refer to the supplied report, Python and Lean, respectively. The review uses these four inputs and calculations from first principles. No other draft, prior review or literature priority search was used.

Throughout, write
\[
 n=d-1,\qquad B=n-1,\qquad h=1/n,\quad c=1-h,\qquad
 p=1/(1+\beta),\qquad E(g)=1/(1-g).
\]
Here \(p\in[1/2,1)\) and the GD rate has exponent \(E(p)=1+1/\beta\). A lower exponent \(a\) means \(C_{d,\beta}(\varepsilon,1,1)\ge c'\varepsilon^{-a}\) for all sufficiently small positive accuracies, with constants allowed to depend on fixed parameters and on the chosen strict exponent. The success threshold is at least 1/2 for every instance. Queries give both value and gradient, the output need not have been queried, and success uses a strict gradient inequality (P166–187). The infimum need not be attained in Euclidean space. For general positive \(L,\Delta\), replace accuracy by
\[
 \varepsilon'=\varepsilon (\Delta/L)^{1/(1+\beta)}/\Delta.
\]
Indeed \(f(sx)/\Delta\), \(s=(\Delta/L)^{1/(1+\beta)}\), has gradient multiplier \(s/\Delta\), seminorm multiplier \(s^{1+\beta}/\Delta\) and invertible replies. This proves both directions in Lemma 2 (P1269–1347) and Corollary 8 (P908–921).

## 2. Paper and Theorem A audit

### 2.1 Source map and scale algebra

For clarity the field being audited can be reconstructed as follows. Use absolute time \(t\) and transverse point \(z\). Define \(s(u)=10u^3-15u^4+6u^5\) on the unit interval with constant extensions 0 and 1. Write \(p_{[b]}(u)=u s(u/b)\), \(p_X=p_{[w(X)]}\) and \(d_X(z)=\sqrt{w(X)^2+|z|^2}\). For the draft put \(Z=w^{-1}(d_1(z-C(t)))\). Given the sum of the platform fields \(\Pi\), set
\[
 B_S=t+2p_S(-t)+d_S(z)/512,\qquad
 A=S+2t+2p_S(-t)-2p_S(t-S)-\Pi,
\]
\[
 g_S=B_S-\Pi-(A-Z)_+^3/A^2
     =-S-t+2p_S(t-S)+U+d_S(z)/512 .
\]
The center on each gap is the segment from its prescribed start to its prescribed end, parameterized by the fraction
\[
 \theta/L_e=p_X\big(L_e-p_X(T_e-t-2W)\big)/L_e,
\]
where \(T_e\) is the end time, \(L_e\) is absolute longitudinal displacement and the endpoints are constant outside that gap's motion interval. Concatenate these segments, setting the center to zero before the start and to its last position past the exit. In A the platform at child entrance \(U_k\) is
\[
 \Pi_k=P_k s((b_k-t)/W)\,s(2-(d_D(z-U_k)+p_D(a_k-t))/W).
\]
Section 6 changes the activation front and the global width. Section 8 uses its own inverse width. Unqualified equation numbers in the discussion of the draft refer to P. The numbered displays of the extension are internal to this report.

The following checks distinguish the actual durations from the depth used in a well. This distinction is essential in the extension.

| P lines | R lines | Check or replacement |
|---|---|---|
| 225–339, 2396–2417 | 91–101, 133–143 | Retain (2)–(4), the positive-part cubic and (17). For A the global width is \(w(A)=A^g\), \(g=1-1/\alpha\). No reset of \(Z\) at an interval endpoint. |
| 394–455, 1400–1621 | 36–37, 59–81, 103–120 | Lemma 3 is a sufficient package. Its comparison of waiting and entrance probabilities can be replaced by separately charging the two terms of E4. |
| 1635–1768 | 123–124 | Facts 1–2 use the actual duration at every level. The common leaf lower cutoff must be fixed before sending the root duration to infinity. |
| 539–588, 1772–1935 | 95–97, 123–125 | Facts 3–6 use the next level's displacement, including the wrap from type \(K-1\) to 0. The smooth positive parts in (9) use the containing block's width. |
| 673–732, 1941–2066 | 98–101, 126–129 | Telescope (10) only over platform-bearing nodes. The end in (11) is the end of the outgoing gap of the immediate parent. |
| 2068–2264, 2425–2573 | 133–143 | Facts 10, 12, 14 and Lemma 5 require the sign change discussed in §2.3. |
| 2266–2317, 2329–2376 | 129–131 | Fact 13 and Lemma 4(i) use a platform child. A nonplatform child's entire path need not lie near its entrance on the scale W. Use the translated path instead. |
| 2579–2959 | 145–147 | Facts 15–17 use the direction following the actual center. A partial ancestor can vary outside the well even during a gap with no adjacent platform. |
| 933–991, 2969–3229 | 150–164 | Lemma 9 and Facts 18–20 give the gap estimate. A child interval with hidden substructure also needs independence of the future subtree, §3. |
| 1046–1109, 3234–3459 | 150–155 | Definition 10 and Lemmas 11–12 use a dated candidate simulation. The filtration does not include reaching the pointer. |
| 3465–3731 | 166–167 | Facts 24–26 charge parent or child counts, then average over the hard distribution and rescale. |

For the original paper put \(k=3d-7, r=1-3/k, \eta=k^{-3},t=r+\eta, g_0=1-3/n\). The worst allowed \(g\) for its increasing constraints is \(g_0\). Direct expansion gives
\[
 (2-r)g_0-r^2=-12/(nk^2),\quad
 1-nr(1-t)=-(3d-19)/k^2+nr\eta,\quad
 ng_0-Br^2=-(3d-4)/k^2,\quad 2r-1-g_0=3(d-5)/(nk).
\]
The second expression is below \(-\eta\) since \((3d-19)k\ge d\), the departure cost adds \((1-Br)\eta\le0\) to the third, and the fourth gives the waiting comparison because \(r<t\). At \(d=6\) the stage sign fails. For the one-scale optimization in R76–78, \(\rho\le t,\ \rho t\le\omega\le\rho-h\) imply \(t(1-t)\ge h\). With \(l\) the larger root, E5 bounds \(g\le(t-h)/(2-t)\le l^2/(2-l)\). At \(t=\rho=l\), E4 permits this since \(1/(2-l)\le1-h\) (difference after multiplying by \(2-l\) is \((1-l)^3\)). The wait inequality follows from \(l-l^2/(2-l)\ge h\). E6 is slack when needed for \(n\ge5\) since \(l^2>1/2\). Approach from \(t<l\) with \(\rho<t\) sufficiently close. The supremum in R77 follows. Strict one-scale feasibility fails for \(n\le4\).

### 2.2 Block geometry and all six rows

Use a block headed at time \(a\), duration \(X\). Its level \(m\) has duration \(T=X^{x_m}\), child duration \(T'=X^{x_{m+1}}\), entrance and node-exit scale \(R=X^{\rho_m}\). Write \(D=X^t\) for the next block duration, \(t=x_K\), \(V=X^\nu\), \(\nu=t\rho_0\) in the periodic case. The root and each type-0 node head a block. A child at the boundary carries a platform of radius \(W=20 X^\omega\) and height \(P=X+2(a_k-a)-D\). In (11) use \(d_D,p_D\) there. Keep all draws independent as in (7), including an independent exit at a leaf. Stop when the prospective next duration falls below a fixed \(S_0\). One may instead stop at the beginning of a whole block if its next block would be too small. Then the leaf duration is bounded by a fixed power of \(S_0\), its own exit scale still comes from type 0, and its sole gap uses its own block scales. This latter convention simplifies the proof.

* **E1.** Require \(1=x_0>\cdots>x_K>0\), strictly decreasing \(\rho_m\), \(\rho_m<x_{m+1}\), and \(\nu\le\omega\). With E2 this gives \(R_{m+1}\ll R_m\) even at wrap, \(W\ll R_m\ll T'\). If \(N_c=\lfloor T/(T'+16R)\rfloor\), then \(16N_cR\le T-N_cT'<T'+16(N_c+1)R\). Thus \(8R\le G<16R+T'/(N_c+1)<2T'\). Time lost is at most \(16R/T'+T'/T\). A finite set of strict power margins implies a uniform positive exponent loss in each such error. Reversing the levels, successive inverse powers have ratio at most 1/2 for large \(S_0\), giving total loss below 1/2. Hence \(N=\Theta(S)\) leaves. A leaf itself has gap \(T\ge8R\).
* **E2.** \(n(\rho_m-\omega)>x_m\) pays for the future stage from at most \(T\) pointer positions. It applies even at levels without their own platforms, since a future stage can expose a deeper one.
* **E3.** \(g<\nu\) gives \(w(X)\ll V\). The first-coordinate signs of (7) give \(R\le L_e\le5R,\ |y_e|\le7R\), including the initial gap. With \(s'=30u^2(1-u)^2\le15/8\), \(0\le p'_X\le3,\ |p''_X|\lesssim1/w(X)\). The interpolation (9) is constant at either end, arrives by \(T_e-2W\), has speed at most 63 and acceleration \(O(1/w(X))\). Summing consecutive gap and child displacements gives the prescribed entrances by cancellation. Convexity on gaps and \(3R+4R_{next}\le4R\) inside children prove the excursion bound.
* **E4.** In the outgoing gap at a platform boundary the two required negative exponents are \(t+ng-\rho_{K-1}-B\nu\) and \(t+n(tg-\nu)\). For an interior level the waiting cost is \(x_{m+1}+n(g-\rho_{m+1})<0\) by E2, and replacing one next displacement by the larger current displacement improves the departure cost. See §3 for the conditional argument.
* **E5.** \(2g<\omega+tg\) says \(X/(Ww(D))=o(X^{1-2g})\). This controls the rounded cutoff in (11), including its time derivatives. It is a sufficient analytic row for that rounding, not a universal curvature law.
* **E6.** For \(g<1/2\), \(1/2<\omega+t(1/2-g)\) suffices for the small-gradient argument. Its replacement and the strict endpoint issue are below.

A platform's temporal support \((a_k-2W,b_k)\) lies inside the immediate parent. Two adjacent centers are separated by at least \(2R>4W\). At a fixed time, any strictly lower active platform lies inside its ancestor's interval and spatial plateau since its center lies within \(4V\) of that entrance and its radius is \(o(V)\) or bounded by the next displacement times a constant. Descend through full plateaux whose time intervals contain the point. At the stopping block at most one extra summand is positive. Telescoping gives
\[
 A=X+2(t_{\rm abs}-a)-P s_1s_2
   =D+2(t_{\rm abs}-a_k)+P(1-s_1s_2)
   \ge D/2+P(1-s_1s_2)
\]
when that summand is present, since \(4W=o(D)\). Otherwise \(X\le A\le3X\). Globally \(1\le A\le4S\), and the minimum on the channel tends to infinity with \(S_0\). Inside the well induction starts at \(A\le3S\). If the well is at a time in a platform child's interval, \(d_D(z-U_k)\le w(D)+4w(X)+4V<W\), so both cutoffs are full. Iterate only at block boundaries. This proves the well radius bound on every gap of the block, with \(X\) the block duration even when \(T\ll X\). Before departure the previous platform is full by the same estimate and the time cutoff, so \(A\le3D+2G<7D\). No estimate of the form \(A\le3T\) is needed at a nonplatform level.

### 2.3 Regularity, localization and the endpoint

R136–143 uses a valid inequality. On the unit interval
\[
 1-s=(1-u)^3(1+3u+6u^2),\qquad
 10u^4(1-u)\le 10\cdot4^4/5^5<1.
\]
Thus \((s')^2\le90(1-s)\), including the constant extensions. Each factor deficit is at most the product deficit. The preceding lower bound on \(A\) gives \(|\nabla\Pi|\lesssim\sqrt{XA}/W\). Dividing by \(A^{1-g}\) costs at most a constant times \(X^{1/2-\omega-t(1/2-g)}\) when \(g<1/2\). E6 is precisely sufficient. In fact \(s'\le30(1-s)^{2/3}\), giving the stronger sufficient row
\[
 \omega>g+(1-t)(1/3-g)_+. \tag{E6'}
\]
For \(g\ge1/2\) the paper's E5 estimate also works, since \(X^{1-2g}\lesssim A^{1-2g}\) and \(w(D)\lesssim w(A)\).

At a gap junction both derivatives of each transitioning step vanish at the appropriate cutoff endpoint. The fields are finite sums of globally twice continuously differentiable functions. When a center term varies, only its own gap can contribute derivatives, and \(w(Z)\lesssim w(X)\) in the well there. At a shared endpoint the two accelerations are zero. Consequently \(|\nabla Z|\lesssim Z^{1-g}, |\nabla^2 Z|\lesssim Z^{1-2g}\) inside, by differentiating the smoothed radius, even if the other gap has a different scale. The local support arguments also apply on closed intervals.

Put \(U=A-(A-Z)_+^3/A^2\), \(r=\min(1,Z/A)\). Then \(u=U_A=r^2(3-2r), v=U_Z=3(1-r)^2\), and the two-variable Hessian is \(-6(1-r)(-r,1)^{\otimes2}/A\). In the well \(Z\le U\le3Z\), outside \(U=A\). For \(g<1/2\), E5 bounds the platform Hessian by \(O(S^{1-2g})\), and \(|\nabla A|^2/A\lesssim 1+X/W^2\lesssim S^{1-2g}\). The other quadratic term is at most \(C Z^{2-2g}/A\le C S^{1-2g}\). Thus the full field has gradient at most \(C S^{1-g}\) and Hessian at most \(C S^{1-2g}\). Taking the minimum of twice the first and segment length times the second gives seminorm at most \(C S^{1-(1+\beta)g}\). For \(g\ge1/2\) use the same chain rule with local bounds \(U^{1-g}, U^{1-2g}\), using \(r A^{1-g}\le Z^{1-g}\). The segment argument in §6 applies. There is no summation of Hölder constants over junctions.

R146's statement that no platform varies in an interior gap is too broad. Take a type-0 nonroot block, a time in its initial interior gap and a point with \(d_X(z-U)=3W_{parent}/2\). Its own platform is on its wall, with nonzero spatial derivative. Here the well is absent, and \(\partial_t(g_S-d_S/512)=1\). Inside the well the ancestral cutoffs are full. This fixes the statement. The rest of Facts 15–17 is checked below in a form that covers both constructions.

For feasibility let \(\omega=1-2h-s,\ \rho_m=\omega+h x_m+\mu,\ x_{m+1}=\rho_m+\mu\). The fixed point is \((\omega+2\mu)/c\). First choose small positive \(s\), then \(\mu\ll s\), then large finite \(K\). Indeed at \(\mu=0\) the product at the fixed point is \((c-s)\omega/c<\omega\). The limiting values as the perturbations vanish are \(y=(n-2)/B,\ \nu=\omega=1-2h,\ b_0=c(1-2h)\) for the duration, displacements and maximum width exponent respectively. E4 gives \(g<b_0\) and \(g<c-h\). E5 binds at \(b_0\). At \(d=4\), E6 becomes \(g<1/6\) only. More sharply \(\nu\le\omega,\rho_0>\omega+h,\ t>\omega/c\) imply \(\omega<1-2h,\ t<\omega/(\omega+h)<1/2\) there. Hence \(g=1/6\) actually fails E6 for any such strict tree. E6' has slack even at \(b_0=2/9\), since \(2/9+(1/2)(1/3-2/9)=5/18<1/3\). Thus the original polynomial gives **every exponent below 9/7 in dimension 4**, including 6/5. For \(n\ge4\) E6 when required is slack at the relevant limit. R119's three witnesses pass. A finite witness for 6/5 uses \(K=9,s=10^{-4},\mu=10^{-7}\) and E6'. Strictness and the Hölder cap are independent issues.

## 3. Exact misses and adaptive queries

Here and below, “time-eligible” can use just the deterministic outer support interval. The hit test can overcount some harmless queries. The overcount must still be small.

**Minimal failure of R151–159.** A nonroot platform-bearing node with two children suffices. With the pointer in its first child, choose the time in child 2 and query at the known node entrance. The node's own platform is full there throughout its interval. Counting any active platform as written gives conditional hit probability one, while \((W/R_m)^n\to0\). Candidate bounds must hold for all measurable points, even when a particular algorithm cannot infer this entrance. Also the literal conditional independence assumption of P979 does not suffice for a translated descendant given an arbitrary sigma-field. For independent uniform bits \(u,Y\), revealing \(u\mathbin{\mathrm{xor}}Y\) preserves the marginal of \(u\), yet conditioning further on \(Y\) reveals it. This illustrates the conditional-law error. The dated filtration actually used avoids it.

**Correct tests.** Use P933–948's half-open convention, extending the root's final outgoing gap to infinity. At node \(j\) only test platforms *strictly below* \(j\). During a future child's interval test the well and the spatial supports of time-eligible platforms in that child subtree, including the child. During its outgoing gap test the well and both adjacent platforms if present. On the current child's outgoing connection test the well and only the incoming platform if present. One may test just the outermost eligible descendant platforms within a child interval. Any deeper nonzero summand forces one of these to be full. At most two outermost platforms are eligible at a fixed time, since their intervals are disjoint and the extensions only enter adjacent gaps. The full ancestral path is excluded from the tests. For a gap with no next platform there is no extra ball to test. The last root well itself suffices for success.

**Filtration proof.** Use the independent entrance dates at child starts and independent node-exit dates at node ends, as at P3286–3293. For a target leaf \(\ell\) let \(\mathcal F_\ell\) contain just the seed and draws dated through its start. A stage ending at the next entrance date (node end for the last stage) is determined through that date, including both tests and derivatives. On the initial gap only the first entrance or leaf exit and the known path are needed. This follows from the telescoping center formula, the support windows, and the fact that the well correction and its derivative vanish at equality. Beyond \(S\) the terminal draw is dated at \(S\).

Simulate a scan at pointer \(m<\ell\) from the root. Earlier stages and initial gaps are known by the current child entrance. Descend on the current interval. A leaf \(m\) is known through its end. For a future stage or current connection, evaluate exactly if the ending date is known. Otherwise a future hit counts to the end of the node, and a connection hit counts to the end of the child containing both \(m\) and \(\ell\). Either reaches or passes \(\ell\). Simulate a miss, counting only \(m\). Return background minus the platforms on the node path, plus the subtraction of the current child's platform on a connection, if any. Every retained entrance is known. On an actual miss this is the exact value **and** gradient, even when the preceding platform is partial. For negative time the reply is public. This proves P3320–3362's agreement whenever the real count stays below \(\ell\). Extend the decision maps on impossible transcripts and stop before scanning pointer \(\ell\), using a dummy negative-time query if it is never reached. Induction on earlier scans proves the resulting candidate \(Q_\ell\) agrees whenever the actual pointer reaches \(\ell\), including the output. The event of reaching it has never been conditioned on. This is a coupling by measurable simulation. No martingale stopping theorem is required.

**One-query calculation.** Conditional on \(\mathcal F_\ell\), a future child's entrance draw and *its entire subtree* are fresh. A center inside that interval is \(U_j+u_k+Y(t)\), with \(Y\) determined by the independent subtree. For a fixed candidate time the eligible list is deterministic. Condition on the subtree and translate each tested set, then integrate over \(u_k\). A future outgoing gap uses independent endpoints instead. Given the current entrance, the exit offset and next draw are fresh, since both dates are strictly later than the pointer leaf start. For a fixed number of dimensions the law on an interval times a ball gives a small-ball bound \(C(r/R)^n\) by volume. One can instead use independent rectangular coordinates, of respective scales \(R_i\), to get \(C\prod_i\min(1,r_i/R_i)\) for a box with half widths \(r_i\). Integer grids as at P3207–3229 give the same bounds for radii at least one. They also allow fixing the seed and using finite spaces throughout. This removes measurability concerns about unattainable transcripts.

Before departure the well radius is \(O(w(D))\) at a platform boundary and \(O(w(X))\) otherwise. After departure put \(H=p_X(T_e-t_{\rm abs}-2W)\) with the gap's smoothing convention. If \(\theta>0\) then \(0\le L_e-\theta-H\le w(X)\). Thus the target longitudinal coordinate is determined to within \(O(w(X))\) of the measured coordinate plus the signed deterministic \(H\). This costs \(O(w(X)/R)\). Given both longitudinal coordinates the interpolation fraction is fixed. One transverse vector has coefficient at least 1/2, and its conditional density is bounded by the inverse product of its scales. Conditioning on the other vector proves the transverse bound, also for the constant final extension. For a future stage the departure and waiting radii can both be charged at the full entrance scales since the unknown starting entrance is fresh. For a known entrance the smaller exit displacement only pays in the transverse coordinates after departure. This proves R161's three terms and R163's interior bound with the corrected tests. No summation over future children occurs because the candidate time belongs to at most one stage of this node.

**Counting.** Use the three jumps of P1046–1053. A successful output at \(t>S\) in the final well counts all remaining leaves, by rule 1 or 2, or trivially for a leaf root. Every ordinary scan counts one. Hence
\[
 N\Pr(\mathrm{success})\le q+1+\sum_\ell\Pr(\ell\text{ skipped}).
\]
At a fixed ancestor, rule 1 has at most \(T/S_0\) starting pointers, rule 2 at most \(T'/S_0\). Union bound the joint candidate events, then sum over ancestors, as in P3479–3555. Strict power margins give a convergent reverse geometric sum. We can arrange expected skipped fraction at most \(1/8\) and \((q+1)/N\le1/16\) for \(q\le c'S\) and large \(S\), including the constant-cost exception in §8. Thus success averages at most \(3/16\). Averaging over independent seeds gives a worst instance. This checks Lemmas 9, 11, 12 and Facts 24–25, with stronger adjustable constants.

## 4. Theorem B and the new scale program

### 4.1 Original dual

Normalize all logarithms by the duration of an internal nonroot block. Write \(l\) for its last displacement exponent, \(j,k\) for the parent's last displacement and level time, \(o\) for its incoming platform radius, \(r\) for its own initial displacement, \(m\) for its outgoing platform radius and \(v\) for the next block displacement. The slacks and prices are as follows.

| Nonnegative slack | Price | Source |
|---|---:|---|
| \(l+Bv-ng-t\) | \(h\) | departure after a known entrance |
| \(t-l\) | \(h\) | room for linear motion |
| \(m-v\) | \(c\) | plateau containment |
| \(nr-nm-1\) | \(ch\) | first future-stage bound |
| \(o-r\) | \(c\) | parent plateau |
| \(nj-no-k\) | \(ch\) | parent's last future-stage bound |
| \(k-1\) | \(ch\) | nesting |
| \(1-j\) | \(c\) | parent gap |

The weighted sum of slacks is \(b_0-g\). The common zero is \(l=t=y, m=v=1-2h, r=o=c, k=j=1, g=b_0\). These are the R179–189 prices with signs checked as slacks. E3, waiting, E5, E6 and intermediate rows have zero prices. Dropping them only enlarges the feasible set. Section 2 gives arbitrarily close strict trees for \(n\ge3\) with E6'. Holding the weaker E6 fixed would spoil the claim of tightness in dimension 4. A tree consisting of a root and only terminal child blocks has no row one for any child. With one terminal child there is not even a future stage there. R171–174 needs two consecutive internal transitions or an asymptotic regime with them. V188–223 checks the relaxation, and V262–287's finite search cannot by itself prove infeasibility. L9–28 checks two integer implications and L30–54 checks counting. None of those checks establishes a probability bound.

### 4.2 Exact exponent accounting for the extension

Use base \(S\), and let \(x\) be the log-duration of a block, \(t_m\) its level times with \(t_0=x, t_K=z\). Use \(r_{mi}\) for the log displacements in the \(n\) coordinates. Let \(v_i=r_{Ki}\) be the next block's first displacement. Write \(\omega_i\) for the platform semiaxes in logs, \(M=\max_i\omega_i\), \(m_*=\min_i\omega_i\), and \(q_W=\sum_i\omega_i\). The log-width of a well at depth \(S^x\) is \(F_x\). The following is a linear system in absolute log variables once the tree order, major axes and width segments with fixed slopes are chosen. Strict signs give a sufficient construction. Closed signs give the relaxations used for obstructions. Infinite schedules use these same rows on each finite prefix.

1. At each level choose a longitudinal index \(j\) of maximal displacement. Require \(t_m>t_{m+1}>r_{mj}\), \(r_{mi}>r_{m+1,i}\), \(r_{mi}>M\) for the concrete schedules. Log fanout is \(t_m-t_{m+1}\) by (6). A common waiting exponent \(H_m\) may be chosen with \(M\le H_m<r_{mj}\) at a boundary, and any nonnegative \(H_m<r_{mj}\) elsewhere. We take \(H_m=M\) everywhere. The waiting *duration* is twice the maximum radius, up to fixed factors. The smoothing of motion has log scale \(F_x\).
2. Require \(v_i\le\omega_i,\ F_x<m_*\). Stage cost is nonpositive in the closed system when
\[
 t_m+q_W\le\sum_i r_{mi}.
\]
For general widths use a separate row for every exposed set of log volume \(q\), including the well and both adjacent supports. When all tested axes are dominated by their draw axes the cost uses \(q\) in place of \(q_W\). In general replace the volume difference by the sum of positive part coordinate gains. Our schedules satisfy strict dominance. A time wait at a nonplatform level creates no platform of that radius.
3. For each gap let \(f_m\) be the log-radius after departure and \(b_m\) the log-radius during waiting. The exact costs of the two small-ball estimates in §3 require
\[
 t_{m+1}+n b_m < \sum_i r_{m+1,i},\qquad
 t_{m+1}+n f_m < r_{mj}+\sum_{i\ne j} r_{m+1,i}.
\]
At a platform boundary include the incoming-plate row \(t_{m+1}+q_W<\sum_i r_{mi}\), already implied by stage. Here \(f_m=F_x\) and \(b_m=F_x\) except that \(b_{K-1}=F_z\). For the original product-ball law choose the same scale for all coordinates.
4. The necessary smoothness floor for a compact depth-\(S^x\) signal at global seminorm budget \(S^{1-(1+\beta)g}\) is
\[
 F_x\ge g-p(1-x).
\]
Integrate the gradient from a support boundary where the signal and its gradient vanish, or compare to a public continuation with the same budget. This is a restriction on full-depth bumps, not every possible oracle. Normalize \(F_1=g\le p\). In our implementation \(F_x=\max(ax,g-p(1-x))\) with \(1/6<a\le g\le p\). For fixed ratios in the construction this is a piecewise affine profile. Equivalently prescribe sampled values with slopes in \([a,p]\) on ordered depths, then use the two explicit affine branches for the witnesses. Optimizing both a relative ratio and its product with an unknown exponent without lifting to absolute logs would be bilinear. No such product occurs in the dual rows.
5. Our rounded cutoff uses \(2M-x<F_z\) and \(F_x<m_*\). These suffice in place of E5–E6. They have zero price in the dual. For the original rounding, E5 is \(2F_x<\omega+F_z\) in a round block, together with the corresponding platform-gradient test.

The program counts actual depth at every level. One cannot freely substitute a narrower well as though the depth were \(S^{t_m}\) on a level with no height subtraction. Nor can one switch profiles discontinuously at a junction. For example, with the same \(A>1\) and two distinct pure powers, take a transverse distance strictly between \(\sqrt{A^{2g_1}-1}\) and \(\sqrt{A^{2g_2}-1}\) at a constant-center junction. One cubic correction is zero and the other strictly negative. This would not even be continuous. Section 6 uses a single global inverse profile. The LP specifies sufficient exponents for the stated estimates. It is not an equivalence between arbitrary nonconvex functions and a linear program.

## 5. Theorem A+ and explicit schedules

For \(n\ge3\) set \(y=(n-2)/B\). Consider two choices of limiting first displacements, one short and \(B\) long.

| Geometry | \(u\) | \(v\) | \(T=Bv/n\) | \(b=Ty\) |
|---|---:|---:|---:|---:|
| Round | \(c\) | \(c\) | \(c^2\) | \(b_0\) |
| Ellipsoid | \(y\) | \(1-y/B\) | \((B-y)/n\) | \((B-1-y^2)/n\) |

Both satisfy \(u+Bv=B\). For \(p>b\) put
\[
 x=\frac p{p+T-b},\qquad G=Tx,\qquad
 \alpha_{\rm two}(d,\beta)=\frac{p+T-b}{p+T-b-pT}.
\]
Then \(G-p(1-x)=bx\), \(y<x<1\), \(b<G<p\). The two-depth construction proves every exponent below \(E(G)\). For \(p=b\) it proves every exponent below \(E(p)\). For \(p<b\) the GD exponent \(E(p)\) itself is achieved. The ellipsoid construction further gives the following **inclusive** closed form for \(n\ge4,\ p>b\), with the ellipsoid values of \(T,b\):
\[
 \boxed{\displaystyle \alpha^{**}(d,\beta)=
 \left(1-\frac{pT}{p+T-b}-\frac{p-b}{64n^3}\right)^{-1}.} \tag{1}
\]
For \(n=3\) use the strict ellipsoid formula, for \(n=2\) use §8. These are proved rates. Only the round supremum and the threshold described in §9 have matching obstructions here.

### 5.1 Filling an entire block

Normalize a block duration exponent to one. Write \(D\) in this subsection for the *ratio of log-durations* at the next block. Its normalized first displacements are \((U,V,\ldots,V)\). The current platform exponents are \(DU,DV\), the platform volume exponent \(q=D(U+BV)\). Write the current first displacements as \((i,j,\ldots,j)\), \(D<i\le j<1\). All schedules below satisfy
\[
 i+Bj>1+q,\quad q<BD,\quad
 w<DU,\quad nw<BDV,\quad D+nf<q,\quad 2DV-1<f<w, \tag{2}
\]
where \(w,f\) are the current and next log-widths in these units. In the root take \(i=j=(1+BD)/n+\lambda\) with small positive \(\lambda\). Start the next level at \(t=j+(1-j)/8\). Until \(t-D<\lambda D/2\), use
\[
 s=D+(t-D)/B,\quad
 r=D+(i-D)(t-D)/2,\quad
 t_{next}=D+3(t-D)/(2B).
\]
Here \(s\) is long and \(r\) short. For round blocks take \(r=s\). Use a long longitudinal axis. At the final level take all displacements \(D-\lambda D/(4n)\) and move longitudinally along the short axis. Choose \(\lambda\) small enough for the margins in (2), in particular \(BD-q\ge\lambda D\) and \(BDV-nw>\lambda D/(4n)\).

Indeed \((1-j)/8<(B-1)(j-D)\) and \(i-D\le2/B\) for the schedules below, directly by substitution, so the displacements decrease strictly. Each intermediate displacement sum is at least \(BD+t\), and the last sum is \(nD-\lambda D/4>q+t\). The next duration exceeds every displacement. Interior wait follows from the next stage row and \(nw<q\), and departure improves it. At the boundary use (2) and the last longitudinal displacement. All displacements exceed \(DV\) for sufficiently small perturbations. This proves feasibility with finitely many actual levels. In particular setting a limiting final level equal to the next duration is unnecessary.

### 5.2 The two-depth schedule and the GD case

Perturb \(u+Bv=B\) to \(B-e\) by subtracting \(e\) from the short coordinate in the ellipsoid case, or \(e/n\) from every coordinate in the round case. Use these first displacements for every nonroot block and ratio \(y-2e\) repeatedly. The first stage slack is positive because \((B-e)(1-y+2e)>1\). Take root ratio \(x\), \(a=b-4e, g=G-5e\) when \(p>b\), and \(e\downarrow0\). The profile is on its lower branch at the next block and all smaller depths. The two pairs \((w,f)\) in (2) are \((g,ax)\) and \((a,a(y-2e))\). The limiting connection bounds are equalities. The perturbations lose at most \(3e\) in \(TD\) and at most \(3e\) in \(uD\), while \(u\ge T\). The wait slack per next duration tends to \(B-1-nb>0\). Rounding follows from \(1+T-2v\ge0\) and
\[
 1-(2v-b)x=x[(1+T-2v)+(T-b)(1/p-1)]>0.
\]
At \(y\) it has strict slack as well. Take \(\lambda=e\) for these schedules. When \(p=b\), just use the repeated body starting at the root with \(g=a=b-4e\). For \(p<b\) take \(a=g=p\) in the repeated body at the smallest qualifying dimension. There \(p\ge (B-1)(B-2)/B^2\) by the preceding dimension's round threshold. Even with the larger ellipsoid \(v\),
\[
 1-2vy+y(B-1)(B-2)/B^2=1/B^2.
\]
This checks the rounding condition for that dimension. Extend to higher dimensions by ignoring the additional coordinates as in P3708–3731. Section 10 instead uses full-dimensional charts on the sphere.

### 5.3 One extra transition

For the ellipsoid case in (1) put
\[
 e=(p-b)/(16n^2),\quad \lambda=e/20,\quad
 g=G+e/(4n),\quad F=b+e/(4nx),\quad a=b-(2n+2)e,
\]
\[
 r=y-e,\quad z=y-(2n+1)e,\quad d_0=y-2e,\qquad
 u_1=y-9e/10,\quad u_2=y-2ne,\quad v_i=(B-\lambda-u_i)/B.
\]
Use four block specifications, repeating the last. In this table the exponents are local to the current block.

| Block | Own first pair | Ratio \(D\) | Next first pair | \((w,f)\) |
|---|---|---:|---|---|
| root | root rule | \(x\) | \((u_1,v_1)\) | \((g,xF)\) |
| first child | \((u_1,v_1)\) | \(r\) | \((u_2,v_2)\) | \((F,ra)\) |
| second child | \((u_2,v_2)\) | \(z\) | \((r,v)\) | \((a,za)\) |
| tail | \((r,v)\) | \(d_0\) | \((r,v)\) | \((a,d_0a)\) |

Here are details of the margins, so the argument need not extrapolate a numerical sweep.

* \(p-b<3/n\), \(e<3/(16n^3)\), \(x>y\ge2/3\), \(y-T=(n-3)/(nB)>(2n+2)e\). Hence \(a>1/6\), all short sides strictly fit, and \(F<g<p\) since \(g-p(1-x)=xF\) and \(F<p\). Also \(F-p(1-r)<ar\) since \(1/(4nx)+(2n+2)r<16n^2(1-r)\). Thus the same two-branch profile gives every displayed width.
* The total first displacements at the two exceptional children are \(B-\lambda\), at the tail \(B-e\). First-stage feasibility follows from \((B-\lambda)(1-r)>1\), \(z<r\) and the tail inequality in §5.2. In the root the departure allowance increases from \(Tx\) by \(17ex/(20n)>e/(4n)\). In the next block it is \(r[T+(2n-1/20)e/n]\), exceeding \(F\) since \(r(2-1/(20n))-T>1/(4nx)\) using \(r\ge2/3-e, T<1\). The remaining allowances are at least \(Tz>a\). These margins also cover the tiny final displacement loss in §5.1.
* Waiting has slack since \(B-1-nb=y^2\) and \(n(F-b)+e<y^2\). For root rounding \(1+T-2v=(n-3)/(nB^2)>2(v_1-v)\). For all remaining rows start with the slack at \(y\) of at least \(1/B^2\) from §5.2. The loss is at most \((2n+2+4n/B)e<1/B^2\). Shrinking the duration ratio only helps, since \(2V-a>0\). This proves (2) throughout.

At \(\beta=1\) explicit rational witnesses are as follows. The remaining coordinates and each intermediate level are specified by the formulas above and stored as cleared integers in Lean.

| d | \(g\) | \(a\) | root ratio | level counts |
|---|---:|---:|---:|---|
| 4, §5.2 | 1997/6000 | 156/625 | 2/3 | 31, 35 |
| 5, §5.3 | 387097/921600 | 443/1152 | 18/25 | 16, 17, 17, 17 |
| 6, §5.3 | 16640053/33920000 | 3897/8000 | 40/53 | 14, 15, 15, 15 |

The first gives \(6000/4003>13/9\). The two others prove the exact entries in §1.

## 6. Smooth realization of A+

### 6.1 Motion, plateaux and one width function

Return to physical unscaled durations \(S,X,D\), with \(D\) the child-block duration. Use (6) with \(R\) the maximum displacement scale. In the chosen longitudinal coordinate use the signed interval \([R,2R]\) of (7). In every other coordinate use an independent uniform interval \([-R_i/n,R_i/n]\), where \(R_i\) is that coordinate's scale. The exit draw is the extra last draw. Orientation may change at a level. Every coordinate of a child exit is \(O(R_{next,i})\), so the alternating signs, longitudinal length, norm and speed estimates of §2 still hold. Induct coordinate by coordinate to obtain excursion \(\le4R_i\). The scalar \(L_e\) and the fraction traveled use only the two longitudinal coordinates. Even if the child uses a different longitudinal axis, its exit law is still a product with the stated marginal scales.

Take platform semiaxes \(W_i=C_d V_i\), where \(V_i\) are the child-block displacements and \(C_d=100\sqrt n\). Write \(W_- =\min W_i,\ W_+=\max W_i\). A displacement with coordinates bounded by \(4V_i\) has scaled norm at most 1/25. Later platforms and well radii add \(o(1)\) in this norm. Use waiting time \(2W_+\) and motion smoothing \(w(X)\) throughout a block. The support proof, telescope and bounds from §2 carry over with these constants. The stage price is the ellipsoid volume divided by the volume of the entrance box, up to fixed constants. For interior stages the topmost time-eligible platforms are always of the current block’s outgoing shape. At a block boundary a future child’s own shape contains its descendants. One must use the same fixed set of semiaxes for a given platform throughout its lifetime. The short axis at the last gap leaves all \(B\) long random transverse coordinates available in §3. This is where the improvement enters.

For \(n\ge3\) set
\[
 w(A)=A^a+S^{g-p}A^p,\quad
 \rho=\sqrt{w(1)^2+|z-C(t)|^2},\qquad Z=w^{-1}(\rho).
\]
Use this same width in the background smoothing at \(S\), in (4) and in gap smoothing. A pure power suffices if \(a=g=p\). Then \(w(S)\asymp S^g\), \(a\le A w'(A)/w(A)\le p\), \(|w''(A)|\lesssim w(A)/A^2\). For \(1\le A\le4S\),
\[
 A/w(A)^{1+\beta}\le H:=S^{1-(1+\beta)g}.
\]
The switches in §5 give the correct sizes with at most a factor two from adding the branches. In the tail the lower branch dominates uniformly, even at bounded depth. The shape depends on the public size parameter and the pointwise depth, without an oracle-visible level switch.

### 6.2 Rounding the activation front

Replacing a ball by an ellipsoid in (11) without rechecking the inner rounding can cost a factor of the aspect ratio. Use the following different cutoff. Write \(s_6\) for the normalized integral of \(u^5(1-u)^5\) from 0 to the input, extended constantly outside \([0,1]\). It satisfies \(|s_6'|\lesssim(1-s_6)^{5/6}\). The positive-part smoothers for motion and time still use the original quintic, with their subscript here denoting a **length**. Put
\[
 q=p_{[W_+/8]}(a_k-t)/W_+,\quad
 h=z-U_k,\quad R_h=|\operatorname{diag}(1/W_i)h|,\quad
 k_0=w(D)/W_+,\quad k(q)=k_0+|\sin(\pi q)|^5/1000,
\]
\[
 L_h=\sqrt{R_h^2+k(q)^2},\qquad
 \Pi_k=P_k s_6((b_k-t)/W_+)\,s_6(2-q-L_h). \tag{3}
\]
Only time before arrival has \(q>0\). The waiting interval, spatial support \(R_h<2\), full-height inner region, zero derivatives on constant pieces and the bound \(A\ge D/2+P_k(1-s_1s_2)\) follow just as before. At \(q=0\), \(k=k_0=o(1)\). At \(t\le a_k-2W_+\) the platform is zero. The factor \(|\sin|^5\) is \(C^4\) and \(|k'|\le5\pi/1000<1/32\).

Here are uniform derivative estimates, including the small denominators in (3). In normalized spatial variables and \(q\), the first derivatives of \(L_h\) are bounded and the second derivatives are \(O(1+1/L_h)\). In the transition, write \(\delta=\operatorname{dist}(q+L_h,\{1,2\})\). Then \(s_6'(2-q-L_h)\asymp\delta^5\). Since \(\operatorname{dist}(q,\mathbb Z)^5\lesssim|\sin\pi q|^5\) and the distance to the integers is 1-Lipschitz,
\[
 \delta^5\lesssim |\sin\pi q|^5+L_h^5\lesssim L_h
\]
there. This cancels the singular second derivative. Restoring dimensions, the time smoother has second derivative \(O(W_+^{-2})\) after division by \(W_+\). Thus
\[
 |\nabla^2\Pi|\lesssim X/W_-^2,\qquad
 |\nabla\Pi|\lesssim (X/W_-)(A/X)^{5/6}
      =o(A/w(A)).
\]
For the last step the ratio is bounded by \(C(w(X)/W_-)(A/X)^{a-1/6}\) for \(A\le X\), and by \(Cw(X)/W_-\) up to \(3X\). The strict inequalities give uniform smallness as the minimum duration grows. At most one platform has nonzero derivatives at each point. The Hessian estimate is \(O(H w(A)^{\beta-1})\) because \(A\le3X, w(X)\ll W_-\) and \(X/w(X)^2\le H w(X)^{\beta-1}\). This estimate uses the actual stopping block, which could be an ancestor of the block whose time gap contains the point.

### 6.3 Full Hessian and Hölder interpolation

In the well, \(\rho\le Cw(X)\) on a gap of the block by plateau induction. Hence \(|C''|\lesssim1/\rho\) and \(|\nabla^2\rho|\lesssim1/\rho\). Differentiating the inverse gives
\[
 |\nabla Z|\lesssim Z/w(Z),\qquad
 |\nabla^2 Z|\lesssim Z/w(Z)^2.
\]
The exterior has constant center. The background and the remaining terms of (4) have bounded gradients and Hessians \(O(1/w(S))\), so \(|\nabla A|\lesssim A/w(A)\) and \(|\nabla^2 A|\lesssim H w(A)^{\beta-1}\). From the cubic derivatives in §2,
\[
 |\nabla U|+|\nabla g_S|\lesssim U/w(U),\qquad
 |\nabla^2 g_S|\lesssim H w(U)^{\beta-1}. \tag{4}
\]
Indeed inside, \(r|\nabla A|\lesssim Z/w(Z)\) and the outer-product term is at most \(C Z^2/(A w(Z)^2)\). Also \(w(U)\asymp w(Z)\) there. Outside the cubic has zero two-jet at the interface and \(U=A\). The remaining terms of (17) obey the same bounds. There is no loss for \(\beta<1\) on the smaller-width side.

Consequently \(w(U)\) is uniformly Lipschitz, with constant \(K\ge1\), and the gradient is bounded by \(CH w(U)^\beta\). Let \(M\) be the maximum of \(w(U)\) along a segment of length \(l\). For \(l\le M/(2K)\) its minimum is at least \(M/2\), so the gradient difference is at most \(CHl M^{\beta-1}\le CHl^\beta\). Otherwise use the endpoint gradients. This proves \([\nabla g_S]_\beta\lesssim H\). The argument integrates the full field across every junction. From (17), \(Z(0)=1\), \(U(0)\le3\), \(U\ge1\) and the positive-part error at most \(w(S)=o(S)\) give \(g_S(0)-\inf g_S\le3S\) for large \(S\).

## 7. No spurious small gradients

For both constructions set \(F=g_S-d_S(z)/512\), \(\mathcal D=\partial_t+C'\cdot\nabla_z\). During the channel \(\mathcal DZ=0\) exactly. If \(|\nabla F|\le1/256\), then \(\sqrt{1+63^2}<64\) gives
\[
 3/4\le u(2-\mathcal D\Pi)\le5/4. \tag{5}
\]
Since \(u\le3(Z/A)^2\), \(|\mathcal DA|\lesssim A/w(A)\), this forces \(Z\gtrsim\sqrt{Aw(A)}\to\infty\). If outside, \(u=1\). Inside, radial differentiation gives \(|\nabla_z Z|\gtrsim Z/w(Z)\to\infty\) and \(u|\nabla_z\Pi|=o(Z/w(Z))\). Thus \(v=o(1)\) by the spatial equation, and \(1-u\le v\) implies \(u>3/4\). In particular
\[
 1/3<\mathcal D\Pi\le5/4.
\]
There must be a unique varying platform.

* **During or after its child.** At fixed position \(\partial_t\Pi\le0\). Outside the well \(\partial_t F\ge1\). Inside, the child interval forces a full platform, leaving only its outgoing gap. In scaled spatial coordinates \(h'=\operatorname{diag}(1/W_i)h\) differs from the traveled displacement by less than 1/2 in norm, from the exit excursion and well bound. A nonzero spatial cutoff derivative requires \(|h'|>1/2\). Then \(h'\) has positive dot product with the traveled displacement. Motion is in that same direction with nonnegative speed, hence \(\mathcal D\Pi\le0\). This includes a zero time speed and the case when only the falling cutoff varies.
* **Before the child.** The center has arrived and stopped. The falling cutoff is one and \(\mathcal D\Pi=\partial_t\Pi\). Both \(-\nabla_z\Pi\) and \(\nabla_z Z\) have nonnegative dot product, since the first is a nonnegative multiple of a positive diagonal matrix applied to \(h\), and the second is radial. Therefore \(|\nabla_z F|\ge u|\nabla_z\Pi|\). For the draft, \(u>3/4\) implies \(Z>A/2\ge D/4\) and \(|h|\ge w(D)/8\). Its (11) then gives \(\partial_t\Pi\le3\sqrt{65}|\nabla_z\Pi|\le27|\nabla_z\Pi|\), contradicting (5) since \(1/108>1/256\).

For (3), the same lower bound on \(|h|\) holds by the slope limit \(p\le1\) and \(w(D)\to\infty\). Thus \(R_h\ge k_0/8\). If \(R_h\ge k(q)\), then \(L_h/R_h\le\sqrt2\). Otherwise \(L_h\le\sqrt2 k(q)=o(1)+\sqrt2/1000\) as an upper bound. A transition forces \(q>1/2\), where \(|q'|=1/W_+\). Since \(|\partial_q L_h|\le1/32\), (5) and \(P_k\asymp X\) imply \(s_6'(2-q-L_h)\lesssim W_+/X\). The Lipschitz bound on \(k\) now gives
\[
 k(q)\le k(q+L_h)+L_h/32
       \le k_0+C W_+/X+\sqrt2 k(q)/32.
\]
The rounding row \(W_+^2/X=o(w(D))\) implies \(k(q)\le2k_0\) for sufficiently large cutoffs. Hence \(L_h/R_h\le\sqrt{257}<17\). Here \(|q'|=1/W_+\), while in the first case it is at most \(3/W_+\). The spatial derivative of \(L_h\) has norm at least \(R_h/(W_+ L_h)\). In either case \(\partial_t\Pi\le 24|\nabla_z\Pi|\). Consequently \(\mathcal D\Pi\le32|\nabla_z F|\le1/8\), impossible. This explains the need for the rounding row. A Hessian bound by itself would not prove this step.

Outside the channel the same proof as P2910–2959 works. At negative time the center is zero. For \(|z|\le w(S)/4\) the width slope bound gives \(Z/A\le1/4+o(1)\), whence \(\partial_t g_S\le-1+6(Z/A)^2<-1/2\). Otherwise the outward radial contribution alone is at least \(1/(512\sqrt{17})\). For \(t>S\), outside the well or beyond \(S+w(S)\), \(\partial_t g_S=1\). Subtracting the \(1/512\) perturbation on the channel establishes Lemma 6 with \(\delta=1/4096\). The exit well is the only possible small-gradient set.

Finally take \(f(x)=c_0 g_S(S^g x)/S\), with \(S=(c_0\delta/\varepsilon)^{E(g)}\). This uses \(S^g\) even when the smooth width is a sum. Equation (4) and §6.3 give a constant normalized smoothness and gap, both at most one after reducing \(c_0\). The gradient multiplier is exactly \(\varepsilon/\delta\). This proves Fact 26 and the asserted lower rates by §3.

## 8. Dimension three, including the endpoint

Here \(n=2\) and the repeated strict round body has \(b_0=0\). Take
\[
 x=p/(p+1/4),\qquad g=x/4=p(1-x),\quad D=S^x,\quad
 Z=1+D\big[(1+|z-C|^2)^{1/(2p)}-1\big],\quad
 w(A)=(1+(A-1)/D)^p.
\]
Thus \(w(S)\asymp D^{1/4}, w(D)\asymp1, H=D\). There is exactly one platform transition. Use round platforms of radius \(C_d\sqrt D\). Until the transition use the following root levels, with common well smoothing \(w(S)\). Write the current duration as \(D Y\). Fix a sufficiently large number \(M\). For \(Y>M\) use \(R=D Y^{5/8}\) and next duration \(D Y^{3/4}\). At the first \(Y\le M\), necessarily \(M^{3/4}<Y\le M\) for large \(S\), use \(R=D/128\) and child duration \(D\). Only the latter children carry platforms. Their first displacements are \(\sqrt D\) and their first child duration is \(D^{2/3}\). Below this use a platform-free tree with \(R=T^{13/20}\), next duration \(T^{4/5}\), stopping at the usual fixed cutoff. The first displacement inside \(D^{2/3}\) has exponent \(13/30<1/2\) relative to \(D\). For the entire platform-free tree use smoothing \(w(D)\) and constant waiting length, say \(2w(D)\). All these gaps are under the depth \(D\) plateau in the well.

The earlier root levels lose at most \(16Y^{-1/8}+Y^{-1/4}\) of time per level. The sum can be made arbitrarily small by increasing \(M\) since backward powers grow by \(4/3\). The last level loses at most \(1/8+M^{-3/4}\). The lower tree has strict losses as in §2. Hence \(N=\Theta(S)\). The stage prices multiplied by node duration above the transition are \(O(Y^{-1/4})\), with an \(O_M(1)\) last price. Interior connections are dominated by the next stage price. At the last gap the two known-entrance prices multiplied by \(D\) are
\[
 O(D w(D)^2/D)=O(1),\qquad
 O(D w(S)^2/((D/128)\sqrt D))=O(1).
\]
The first stage price inside \(D\) is \(O(D w(D)^2/D)\), then prices decay as \(T^{-3/10}\). Each constant cost is paid a bounded number of times. The sums are multiplied by \(1/S_0\) from the actual pointer counts. Choose \(M\) first, then \(S_0\) large. All constants in these small-ball estimates are independent of \(S_0\). This is why an equality of powers at these specific levels is permissible.

For completeness, the analytic changes with this bounded inner radius are as follows. The minimum depth on the channel is \(D/2\). At such depths the profile is comparable to \((A/D)^p\). In (3), \(W_+^2/S=O(D/S)=o(w(D))\) and the platform gradient estimate uses exponent \(p>1/6\) on \([D/2,4S]\). Direct differentiation gives \(|\nabla Z|\lesssim(D+Z)/w(Z)\) and \(|\nabla^2 Z|\lesssim(D+Z)/w(Z)^2\) in the well. Indeed \(1+|z-C|^2=w(Z)^2\) and the gap acceleration is \(O(1/w(Z))\) there. Replace \(U\) in the numerators of (4) by \(D+U\). Since \((D+U)/w(U)^{1+\beta}\lesssim D\), \(w'(U)\lesssim w(U)/(D+U)\) and \(D+Z\lesssim A\) inside, the same segment proof applies. In (5) we still have \(Z\gtrsim\sqrt A\). For \(Z\le D\) and large \(Z\), \(|\nabla_z Z|\gtrsim\sqrt{DZ}\) by the explicit formula, and for \(Z\ge D\) it is \(\gtrsim Z/w(Z)\). Thus in both cases it dominates \(u|\nabla\Pi|\) and grows without bound. Before arrival \(Z>D/4\) gives \(|h|^2\ge1/4-1/D\), hence \(|h|\ge w(D)/8\). The negative-time ratio is at most \(1/4+o(1)\) directly. These checks prove §7 also here. The resulting exponent is \((4p+1)/(3p+1)\), in particular **6/5 at \(\beta=1\)**.

## 9. Generalized Farkas obstructions and attempted escapes

### 9.1 Which family is being bounded

I bound the exponents certified by the local-support, single-pointer hit estimates. A general no-go theorem about all adaptive-query proofs would require additional hypotheses. The following conditions suffice for the obstruction. They can be imposed on a chain in a tree without requiring periodicity.

* In absolute \(S\)-logs, a block of duration exponent \(x_i\) has an incoming static platform with semiaxis exponents \(\omega_{ij}\), log-volume \(A_i=\sum_j\omega_{ij}\), and minimum axis exponent \(a_i\). Use \(x_0=1\) at the root, with no incoming platform there. Exposed inner and outer regions have comparable axes up to subpower factors. The next platforms lie inside the current one. At a future stage, some fixed candidate time sees an unknown plateau of full volume order, and its support counts as a hit. For random offsets this can equivalently hold in expectation at one such time.
* The first stage estimate charges \(S^{x_i+o(1)}\) positions. The last stage charges at least \(S^{x_{i+1}-o(1)}\), and the candidate centers and exposed sets there range over diameter \(O(S^{x_{i+1}+o(1)})\) conditional on the known node entrance. A known child's connection charges \(S^{x_{i+1}+o(1)}\) positions. These are the full-density powers, with a worst-case one-point price at each level. Unequal fanouts, unequal intermediate levels and bounded losses in total leaf density are allowed whenever these rows apply. They follow from (6) and the deterministic scale plans here. Unary nodes with no future test must be contracted or treated separately.
* A connection escapes its known static platform at bounded speed in a window of duration at most child order. In an outer shell clear of other platforms it carries a full block-depth compact signal. Its detectable ball has log radius \(f_i\ge g-p(1-x_i)\). This is automatic for the full-depth wells here. Even for variable profiles the smoothness floor follows by integrating twice in the Hölder sense as in §4.2, provided the public continuation obeys the same smoothness budget. It is enough that the ball contain an inner ball of that order, so thinner anisotropic wells alone cannot avoid this test. The escape reaches past a fixed outer dilate, with the detectable scale fitting in the minimum axis. The shell must lie in the known-connection test. These are substantive conditions on a putative extension.

Here is a volume proof of the necessary rows for this model, independent of the straight-line parametrization. Given a candidate sigma-field, integrate the conditional hit probability over a box containing the possible exposed sets. The integral is their expected volume. Thus some point has probability at least the volume ratio. First-stage tests within a known plateau give \(A_{i+1}\le A_i-x_i\). Last-stage tests have enclosing log-volume at most \(n x_{i+1}\), or more sharply \(a_i+B x_{i+1}\), by projecting on the shortest parent direction. Subtract at least \(x_{i+1}\) for the charge. The same proof works in rotated coordinates, given the parent shape. Hence
\[
 A_i\le B x_i,\qquad A_{i+1}\le A_i-x_i,\qquad
 A_{i+1}\le a_i+(B-1)x_{i+1}. \tag{6}
\]
For a connection the scaled ellipsoidal radius has speed \(O(S^{-a_{i+1}+o(1)})\). Crossing a shell of fixed scaled thickness takes at least \(S^{a_{i+1}-o(1)}\) time. Integrate the ball volumes over this time and divide by the enclosing space-time volume \(S^{A_{i+1}+x_{i+1}+o(1)}\). Multiplication by the connection charge yields
\[
 n f_i\le A_{i+1}-a_{i+1}. \tag{7}
\]
A gap of smaller exponent only strengthens this. This derives the algebraic restriction without assuming independent transverse coordinates or a specific time law. A conditional optimizing point can also be approximated by a countable dense grid of slightly smaller balls. The reasoning bounds uniform small-ball estimates. A single point with elevated probability is not by itself an algorithm for finding a stationary point.

### 9.2 Round B+, exact supremum with variable widths

In the round case let \(t=x_1\), let \(v,z\) be the first and second incoming radii in logs, and \(f=f_1\). The root floor is \(f_0\ge g\). With \(l,k\) the two departure scales and \(j=x_2\), use the nonnegative slacks
\[
 Bv+l-ng-t,\quad t-l,\quad Bt-nv,\quad
 Bz+k-nf-j,\quad j-k,\quad nv-t-nz,\quad f-g+p(1-t).
\]
For the shell argument simply take \(l=t,k=j\). For the straight gap retain both variables. The third row is itself the sum of last-stage, nesting and gap rows. Thus \(g\le c v\le Tt\) and \(g\le f+p(1-t)\le b_0 t+p(1-t)\), with \(T=c^2\). For \(p\ge b_0\) set \(u=(p-b_0)/(p+T-b_0)\), \(e=1-u\). The seven prices are
\[
 (u/n,\ u/n,\ c/n,\ e/n,\ e/n,\ ec/n,\ e).
\]
Their sum against the slacks is \(pT/(p+T-b_0)-g\). Equality in the relaxation uses \(t=x, v=cx,z=(1-2h)x,j=k=yx,l=x, f=b_0 x\). In a platform-free terminal tree the same second bound holds when the width is fixed at its full block-depth value and the tree reaches bounded scales. In that case \(f\le0\) or a last bounded-scale stage would have unbounded hit cost. For \(n=2\) the zero second scale is exactly this terminal case. For \(p<b_0\) the elementary cap \(g\le p\) binds. Sections 5–8 and dimension lifting establish the round rate in the regimes specified there. For a literal round certificate far above the qualifying dimension one can also run the same round block in the desired dimension using the original rounding and pure \(w(A)=A^p\), for which R108–110 and §2 apply when \(p<b_0\).

At \(d=6,p=1/2\), the old obstruction was \(1/2-12/25=1/50\). The new round obstruction is \(1/2-16/33=1/66\). In dimension 5 the corresponding new shortfall is \(1/2-9/22=1/11\). The sharper dual is valid with arbitrary width choices above the floor. A universal claim that 33/17 bounds ellipsoids is false by §5.

### 9.3 Ellipsoidal B+, sharp GD threshold in the closed model

For \(i\ge1\) put \(y=(B-1)/B\), \(m=1-y/B\) and
\[
 \Phi_i=m[(B-1)x_i-A_{i+1}]+y[Bx_{i+1}-A_{i+1}]\ge0.
\]
Nonnegativity follows from (6). Set \(H=A_{i+1}, J=A_{i+2}, a=a_{i+1}\). Direct expansion gives the following Farkas identity with \(nb=B-1-y^2\):
\[
 nb x_i-n f_i+\Phi_{i+1}-\Phi_i
 =(H-a-n f_i)+(a+(B-1)x_{i+2}-J)
      + y^2(H-x_{i+1}-J)\ge0. \tag{8}
\]
Each added term is an actual constraint, and the weights are nonnegative. If \(g=p\), the Hölder floor forces \(f_i\ge p x_i\). At positive block exponents a terminal platform-free tree is then impossible under the last-stage charge. Moreover \(A_{i+1}\le y A_i\) by (6), and \(x_i\le A_i\) along a continuing chain, so \(\Phi_i\to0\). For a finite model with subpower terminal scales use the same sum up to the last complete pair and let the boundary terms tend to zero, or take limits on successive finite prefixes. If \(x_1\) could tend to zero, (7) at the root would force \(g=0\). Summing (8) now gives \(p\le b\). Equality in the closed homogeneous rows occurs at \(x_{i+1}=y x_i, A_i=B x_i, a_i=y x_i\) and \(f_i=b x_i\). This is the limiting ellipsoid schedule. Strict sufficiency holds for \(p<b\). I have not converted equality \(p=b\) into a no-loss GD lower bound.

In dimension 6 the residual shortfall for this GD test is \(1/2-39/80=1/80\). In dimension 5 it is \(1/2-7/18=1/9\). The threshold obstruction does **not** say \(g\le b\) below the cap, since \(f_i\) can then be less than \(g x_i\). Equation (1) is a counterexample to that inference. The exact subcap supremum over arbitrary sequences of ellipsoids remains open.

A quantitative finite certificate is also possible. Assume the model rows hold through the first 32 nonroot transitions and the two following block bounds, or admit a zero extension satisfying those rows. Since \(A_1\le B\) and \(x_i\le A_i\), \(\Phi_{33}\le 2B^2 y^{32}\). The root has \(x_1\ge ng/B\). Summing (8) for \(1\le i\le32\) and using \(f_i\ge p x_i-(p-g)\) gives, for \(p>b\),
\[
 \frac{n^2}{B}(p-b)g\le 32n(p-g)+2B^2 y^{32}.
\]
At \(p=1/2\) this already forces \(g<2499/5000\) in dimensions 5 and 6, hence \(E(g)<5000/2501\). This additional estimate is deliberately weaker than the exact round bound. It shows a positive separation even for the specified varying-ellipsoid chains. The two rational implications are checked in Lean as prefixD5 and prefixD6.

### 9.4 Structural tests and limits

* Random tilts, bends and branching paths still cross the shell. The volume proof works path by path, then averages. Extra branches cannot reduce the volume of the one escaping branch. Local branching with changed charges must rederive (6).
* Flattening **platforms** works. A round volume has equally long directions. A shorter escape direction allows more volume in the other directions at fixed total volume, as quantified by (7). Anisotropic cross sections of the well itself still contain the smoothness ball. The rounding in (3) avoids the derivative cost of a fixed inner smoothing at the wrong scale.
* Random waiting, dependence on older draws and staggered departure times inside the same child-order window give the same integrated shell bound. If a window has longer exponent, the cost changes. Likewise an intermittently visible or moving plateau can fail the stage-volume premise. Conditioning on extra history without proving a new candidate coupling does not justify treating those offsets as fresh.
* Splitting a jump into several static plateaux with intermediate depths is covered when each full-depth crossing and stage charge still obeys (6)–(7). A mechanism with no full-depth shell, a different progress rule, or highly sparse leaf charges is outside the theorem. No algebraic identity above rules out such a mechanism.

## 10. Theorem C

### 10.1 Fixed closed manifolds

Take a compact smooth boundaryless Riemannian manifold with the value and tangent-gradient oracle. Assume the gradient difference after parallel transport along minimizing geodesics is at most \(L\,\mathrm{dist}^\beta\), at least within a uniform positive normal radius. Compactness gives positive injectivity radius, and small metric balls have volume bounded below by a constant times the radius to the power \(d\) by finitely many coordinate comparisons. A maximal separated set thus gives an \(N\)-point net of mesh \(r\le C_M N^{-1/d}\). A continuous objective attains its global minimum and differentiability without boundary makes its gradient zero there. Along a unit minimizing geodesic integrate the gradient difference to get best sampled gap \(\le Lr^{1+\beta}/(1+\beta)\). No assumption about knowing the minimizer is needed.

If the gradient norm is at least \(\varepsilon\), take a step of **fixed length** \(s=(\varepsilon/(2L))^{1/\beta}\) in the negative unit gradient direction via the exponential map. For small accuracy this is shorter than the injectivity and smoothness radii. Integration gives decrease at least \(s\varepsilon-Ls^{1+\beta}/(1+\beta)\ge s\varepsilon/2\). Merely bounding step length from above (R209) would allow zero. The total including a final test is
\[
 N+1+C N^{-(1+\beta)/d}\varepsilon^{-(1+\beta)/\beta}.
\]
Balance powers and round up to obtain \(O_M(\varepsilon^{-E(p)d/(d+1+\beta)})\) for fixed smoothness, giving \(2d/(d+2)\) at \(\beta=1\). If a boundary is allowed the interval with \(f(t)=t\) already breaks the zero-gradient inference. If “changes the answer in every dimension” at R212 means a strict advantage over the GD guarantee, it holds. A strict separation from *Euclidean minimax* in every dimension does not follow, for example from the one-dimensional logarithmic bound quoted at P133–142.

### 10.2 Round sphere, antipodal gluing

Take the prescribed initial point to be the north pole, by an isometry if necessary. An arbitrary starting point after the construction would not have the same gap guarantee. Use geodesic radial distance from that pole. Let \(s=(\Delta/L)^p,\ \lambda=s/S^g,\ F_0=c_0\Delta/S\), and now choose \(S=(c_0\delta/\varepsilon')^{E(g)}\). Then \(F_0/\lambda=\varepsilon/\delta\) and \(R=10\lambda S=10c_0\delta\Delta/\varepsilon\). Choose \(c_1\) so that \(\Delta\le c_1\rho\varepsilon\) implies \(2R\le\rho/4\). Use the full-dimensional unscaled hard field in each cap, with independent draws. For R214's range one can always use the draft construction directly. The argument also works for the new full-dimensional schedules with \(p\ge b\). Where a lower dimension already certifies GD and \(p<b\) in the desired dimension, use the draft's full-dimensional construction if \(p<b_0\), or the full-dimensional repeated ellipsoid body if \(b_0\le p<b\). The rounding condition in the latter case follows from §5.2's bound. No flat extra coordinate is needed on the sphere.

Let \(r=|(t,z)|\) in unscaled coordinates and use a smooth nonincreasing \(\chi(r/S)\), one through 5 and zero from 10. Define \(G=\chi g_S+(1-\chi)2r\). On the annulus,
\[
 g_S\le B_S\le |t|+(|z|+w(S))/512<2r.
\]
Hence the cutoff-derivative term points outward. All center excursions, plateau radii and well widths are \(o(S)\). There are no platforms in this annulus. If \(|t|\ge r/2\), then \(|t|\ge 5S/2\) and the center is constant with \(\partial_t g_S=\operatorname{sign}t\) by (4) and (17), even in the tube. The signed time component after gluing is at least one. If \(|t|<r/2\), then \(|z|>0.86r\) and the field is public. Its radial derivative is at least
\[
 -w(S)/r+|z|^2/(512r\sqrt{w(S)^2+|z|^2})>1/600>\delta
\]
for large \(S\). The only possible negative time contribution comes from \(-w(S)<t<0\). Convex mixing and the outward cutoff term preserve the bound. Thus there is no annular ring. The gradient seminorm stays \(O(H)\). In a slightly larger annulus \(|g_S-2r|=O(S)\), \(|\nabla g_S|\lesssim S^{1-g}\) and cutoff derivatives have scales \(S^{-1},S^{-2}\). For pairs at distance below \(S\) use the product rule and \(S^{1-g-\beta}\le H\). For farther pairs use the sup gradient. This gives a global Euclidean estimate for the glued profile, including cap edges.

Writing \(r_N,r_S\) for physical radial distances, use the following **values**:
\[
 \begin{cases}
 F_0 G_N(\exp_N^{-1}(x)/\lambda) & r_N\le R,\\
 2F_0 r_N/\lambda & r_N,r_S\ge R,\\
 2F_0\pi\rho/\lambda-F_0 G_S(\exp_S^{-1}(x)/\lambda) & r_S\le R .
 \end{cases}
\]
In the last line \(G_S\) means the independent southern copy. Since \(r_N+r_S=\pi\rho\), both joins have matching jets. The equatorial gradient norm is exactly \(2F_0/\lambda\), including on the equator itself. Two positive radial profiles joined symmetrically would instead force a zero derivative for a differentiable symmetric join. Simply negating the southern copy without the constant would mismatch values by \(2F_0\pi\rho/\lambda\). The band is nonnegative and the southern cap is positive by \(G_S\le20S+O(w(S))\) on its chart and the size restriction. The glued northern profile is bounded below by \(-2S-2w(S)\) before scaling. The north value gives initial gap at most \(3c_0\Delta\).

### 10.3 Metric and parallel transport

In a normal chart within injectivity radius and \(q=\sqrt\kappa r\le1\), the metric as quadratic forms lies between \((1-q^2/3)I\) and \((1+2q^2/5)I\) when sectional curvature is bounded in absolute value by \(\kappa\). To check the comparison, take a perpendicular Jacobi field with unit initial derivative and zero initial value in a parallel frame. Its norm satisfies \(j''\ge-\kappa j\) where positive by Cauchy–Schwarz and the Jacobi equation. Variation of constants against the nonnegative sine kernel gives \(j(r)\ge\sin(q)/\sqrt\kappa\) up to a first zero, excluding one in this range. The integral equation gives \(j(r)\le r+\kappa\int_0^r(r-t)j(t)dt\), whose iteration gives the hyperbolic sine upper bound. Divide by \(r\), square and use radial orthogonality. The lower Taylor bound is \(1-q^2/6\) before squaring. The upper is \(1+(20/19)q^2/6\) by a positive series of ratio at most \(1/20\) after the first correction. This proves the constants including the flat limit. The comparison concerns quadratic forms, not off-diagonal entries.

On the round sphere the tangential coefficient is exactly \((\sin(r/\rho)/(r/\rho))^2\) and the radial coefficient is one. Thus a chart covector's intrinsic norm is at least its Euclidean norm. Differentiating the explicit radial projection formula gives \(|\partial g|+|\Gamma|\le C r/\rho^2\), using \(|1-(\sin u/u)^2|\le C u^2\) to absorb derivatives of the radial projection. Bounds on eigenvalues alone would not justify differentiating an inequality. In physical units let \(M_0=C F_0 S^{1-g}/\lambda\) bound the gradient. The Euclidean seminorm on a doubled chart is at most \(C F_0 H/\lambda^{1+\beta}=C c_0 L\), and \(M_0/R^\beta\lesssim c_0 L\) because \(S^{1-g-\beta}\le H\). For a minimizing arc of length \(l<R/4\) touching the cap, the arc stays in the doubled chart. In coordinates a parallel unit vector changes by at most \(C R l/\rho^2\), by the parallel transport equation and uniform metric comparison. Pair it with the differential at both ends. The added seminorm is at most \(C M_0 R^{2-\beta}/\rho^2\lesssim c_0 L(R/\rho)^2\). For short arcs entirely in the band the radial distance Hessian has tangential eigenvalue \(\cot(r_N/\rho)/\rho\) by differentiating the polar metric. This is bounded in magnitude by \(C/R\), enough for the same global \(O(c_0 L)\) budget. Longer arcs use \(2M_0/l^\beta\). This also treats antipodal pairs for any minimizing transport. Choose \(c_0\) small once.

A cap query is simulated by one Euclidean query with known cutoff, offset, sign and metric conversion. The rest is public. Condition on an entire independent opposite instance, simulate its queries for free and map an output outside the target cap to a fixed failing point. The §3 bound is then at most \(3/16\) for each pole. A union bound gives \(3/8<1/2\). Thus R215 follows for sufficiently small \(\varepsilon'\). At fixed \(\rho,L,\Delta\), using the smaller budget \(c_1\rho\varepsilon\) gives exponent \(\alpha/(1+\beta)\) in \(L\rho^\beta/\varepsilon\). This lower bound does not match C(i) in general. R232's regimes describe applicability, not a proved minimax transition.

Finally a closed connected manifold with only two nondegenerate critical points has just a minimum and maximum. Small Morse neighborhoods are balls, and the normalized gradient flow identifies the regular region between their boundaries with a product. Gluing two balls along a sphere homeomorphism gives a topological sphere by radial extension. For \(SO(3)\) the unit quaternion double cover gives fundamental group of order two. The fibration \(SO(k)\to SO(k+1)\to S^k\) preserves this group for \(k\ge3\) by the vanishing of the first two homotopy groups of those spheres. Thus \(SO(n),n\ge3\) is not such a sphere. This argument does not exclude two complicated critical **regions**, or a construction hiding more critical points. R235–236 is appropriately conditional.

## 11. Comparisons and critical dimensions

For all \(0<\beta<1\), use the following table with \(p=1/(1+\beta)\). It also describes the Lipschitz case by setting \(p=1/2\). In columns headed by a pair \((T,b)\) the value of the pair specifies a formula, as follows.

* For \(p<b\) take \(E(p)\) inclusive. For \(p=b\) take \(E(p)^-\).
* For \(p>b\) use \(E(pT/(p+T-b))^-\) in the round column and in the dimension-four ellipsoid entry. In the remaining ellipsoid entries use **(1)** inclusive. Dimension three is stated separately.
* For draft A, a listed strict threshold \(a^-\) means use the smaller of that threshold and the GD cap, including the cap only if strictly smaller. The paper column refers specifically to Theorem 7, so a dash does not discount the older planar result at P147–153. The planar result is quoted there for Lipschitz gradients. No extension of that result to the other regularities is assumed.

| d | P Theorem 7 | R Theorem A | Round \((T,b)\) | Best here, ellipsoid \((T,b)\) or direct |
|---|---:|---:|---:|---:|
| 3 | — | — | \((4p+1)/(3p+1)\) | \((4p+1)/(3p+1)\) |
| 4 | — | \((6/5)^-\) | \((4/9,2/9)\) | \((1/2,1/4)\) |
| 5 | — | \((8/5)^-\) | \((9/16,3/8)\) | \((7/12,7/18)\) |
| 6 | — | \((25/13)^-\) | \((16/25,12/25)\) | \((13/20,39/80)\) |
| 7 | 2 | \((9/4)^-\) | \((25/36,5/9)\) | \((7/10,14/25)\) |
| 8 | \(\min(7/3,E(p))\) | \((49/19)^-\) | \((36/49,30/49)\) | \((31/42,155/252)\) |

Some numerical regimes, keeping the exponents rational. The closed-manifold upper exponent at any regularity is \(E(p)d/(d+1+\beta)\), and the sphere transfer at a fixed positive gap budget gives the indicated Euclidean lower exponent divided by \(1+\beta\).

| d | Euclidean here, \(\beta=1\) | Here, \(\beta=2/3\) | Here, \(\beta=1/2\) | Closed upper, \(\beta=1\) |
|---|---:|---:|---:|---:|
| 3 | 6/5 | 17/14 | 11/9 | 6/5 |
| 4 | (3/2)⁻ | (17/11)⁻ | (11/7)⁻ | 4/3 |
| 5 | 921600/534503 | 52715520/29488483 | 2285568/1253221 | 10/7 |
| 6 | 33920000/17279947 | 39040000/19071451 | 382080000/182391443 | 3/2 |
| 7 | 2 | 12787200/5529563 | 15681600/6609479 | 14/9 |
| 8 | 2 | 5/2 | 1100848896/414890213 | 8/5 |

The sufficient dimension for GD optimality is the first \(d\ge7\) with \(p<(B-1-y^2)/n\). The inequality is strict. The paper gives \(\lceil4+3/\beta\rceil\). The draft uses \(p<b_0\). For example \(\beta=31/39\) gives \(p=39/70\), strictly between \(5/9\) and \(14/25\), moving the certified dimension from 8 to 7 even relative to the draft. At \(\beta=2/3\) the paper gives 9 and both strengthened schedules give 8. At \(\beta=2/5\) the paper gives 12 and both give 11. At \(\beta=1\) all give 7. These are upper bounds on the true least dimension. The GD upper rate follows by the same one-step integration as §10.1 using the initial gap alone.

## 12. Reproduction and evidence

All runs were CPU-only with an empty CUDA visibility variable. The three commands below were each run three times with Python 3.14.8. Every stdout was byte-compared against the first run. The retained copy is [verify_output.txt](verify_output.txt).

| Mode | Runs | Exit each | stderr bytes each | SHA-256 of stdout each |
|---|---:|---:|---:|---|
| `python3 -I -B verify_gd_audit_and_push.py` | 3 | 0 | 0 | `d1ebb314ef826f5843bb2d85c316581dec6066fddfb255491d6e26e8d973289c` |
| `python3 -I -O -B verify_gd_audit_and_push.py` | 3 | 0 | 0 | `d1ebb314ef826f5843bb2d85c316581dec6066fddfb255491d6e26e8d973289c` |
| `python3 -I -B -W error verify_gd_audit_and_push.py` | 3 | 0 | 0 | `d1ebb314ef826f5843bb2d85c316581dec6066fddfb255491d6e26e8d973289c` |

The independent [verifier](verify_gd_audit_and_push.py) reports **36,716 checks and 40 rejected mutations**. The count includes its own source-tree checks and finite enumerations. It uses integer and Fraction arithmetic, checks that every true division starts with an explicit Fraction, and has no removable assertions. It checks the paper's worst smoothness exponent for dimensions 7 through 121, the draft's explicit witnesses, all rows of the constructed schedules, coefficient-wise dual identities and limiting points, multiple regularities for dimensions 3 through 15, polynomial and comparison inequalities, finite conditional small-ball examples, and date/jump invariants on ragged trees. The negative controls include all eight missing draft prices, a sign change, inflated GD targets, the weaker E6 endpoint, a too-wide exit, invalid smoothing and invalid oracle dependencies, and a zero equator slope. The full list appears in stdout. The former V440–455 identities alone did not certify the proposed construction.

The [Lean source](GdLowerBoundAuditPlus.lean) imports only Init. A direct single-threaded check using the installed Lean 4.37.1 binary, `lean -j 1 GdLowerBoundAuditPlus.lean`, exited 0 with no diagnostics on the final file. Its 90 theorem declarations include integer-denominator primal checks, the unrestricted integer implications of the fixed-dimension B and B+ rows, the axis potential inequalities and the two prefix implications. Python verifies the explicit nonnegative multipliers. The Lean implications use Presburger arithmetic, and the finite tables reduce by kernel decision. The original L file was reviewed as text. Neither a Lake build nor a separate Lean checker was run.

**Limits of verification.** The analytic realization, infinite-family limiting arguments, adaptive probability proof and manifold arguments are written mathematics. Neither the finite verifier nor the Lean declarations constitute machine proofs of those arguments. In particular a successful mutation suite cannot establish a minimax lower bound. The constructions beyond the supplied draft are independent results of this review and warrant independent mathematical scrutiny.

### File integrity

[SHA256SUMS](SHA256SUMS) contains the final report, verifier, Lean source and retained stdout hashes. Run `sha256sum -c SHA256SUMS` in this directory. A separate manifest avoids a self-referential digest.

| File | SHA-256 |
|---|---|
| verify_gd_audit_and_push.py | `80c92773866368957354ace798a38e6905477fc7b70cd9cfecb37a62281a634b` |
| GdLowerBoundAuditPlus.lean | `f79f41a7aec097fd76f5ec970b2f7a45d54c95888458f48a4cba010189240478` |
| Supplied R | `ecfc0b5020d721f3a81fbd0f93e060afd5cc6d3c808d6748d675e1640ba17a78` |
| Supplied V | `e94220006f4a4477d872cb4a241f1307acd3db44e987dccdbbe59baf885de0e6` |
| Supplied L | `0175d5dc07b9512ede98aad70703c27892b7d006608bbe395de1d2d6d7cb3aa6` |
| Supplied P | `379d5251efe3385f02f0ce56de49bbcc16e081b9818c69654fd2e41c1ae3478d` |
