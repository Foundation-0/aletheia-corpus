# PASS_WITH_FIXES

**Theorem A holds unconditionally for every real \(t<\alpha\).** Both strict signs occur infinitely often. This closes the gap in #3904. Theorem B's radius and both nonreal boundary singularities hold. Theorem C's polynomial recurrence and residue certificate hold for every \(n\ge0\). There is no unresolved analytic or algebraic gap in those three conclusions.

**Two mathematical statements require correction before release.** L5 excludes zero on too many sheets. Section 5 claims dominance on too large a parameter set. Neither claim enters A. A restricted L5 proved below suffices for B. The patch also binds certificate acceptance to the reported scope.

## Scope and source alignment

Bare file references identify the frozen snapshot. R, P, V, I and M denote `CANDIDATE_REPORT.md`, `PRIOR_ART_CONJECTURES.md`, `verify_conjectures_exact.py`, `independent_recheck.py` and `mutate_conjectures_exact.py` respectively. Both documents and all four requested executable sources were read in full. The snapshot manifest was pinned and all 18 entries checked. The independent verifier uses no code or polynomial table from those files. Blinding here concerns implementation independence after reading the designated sources.

* [Hagihara v2, pp. 1, 7–8](https://arxiv.org/pdf/2611.10920v2#page=7) starts \(\mathbb N\) at zero, defines positivity strictly, and asks Example 3.7 for **real algebraic** \(t\) in \((-1,0)\). The displayed sum is exactly
  \[
  f(n,t)=\sum_{k=0}^{\lfloor n/2\rfloor} t^k {2n-k\choose n+k}{n\choose k}.
  \]
  The unique negative root of \(p=t^3-24t^2+3t+1\) is the paper's \(\alpha\). The limits of the recurrence coefficients in descending shift order are \(-(t^2-22t+1)/(4t)\), \((11t^2-11t+2)/(2t)\), \((4t-1)t/4\). Thus \(\chi\) in R:44–46 equals \(4t\) times the monic characteristic polynomial. The paper expresses an expectation for \(t<\alpha\) and suggests searching for a nonpositive term. [Example 6.2, pp. 18–19](https://arxiv.org/pdf/2611.10920v2#page=18) reports positivity at equality. I verified the attribution and Appendix B recurrence without redoing the paper's endpoint positivity algorithm.
* [Issue #3904](https://github.com/1337isnot1337/solved-conjectures/issues/3904) has the same sum, includes index 0 in its worked example, quotes \(-0.150645\) approximately and gives \(\beta=-200065405507/2^{40}\), 611 intervals and an open gap. It does **not** print the cubic. The cubic appears in Hagihara and [Davis v2, §§1–3](https://doi.org/10.5281/zenodo.24941466). The issue was open with zero comments at inspection. The interval count is prior context. A requires no subdivision and I did not rerun those 611 certificates.
* A includes transcendental parameters and \(t\le-1\). Infinitely many of each strict sign imply infinitely many changes after deleting zeros. Adjacent opposite signs without deletion and positivity throughout \((\alpha,0)\) are separate questions.

## Mathematical audit

### L1–L4

**L1 passes (R:40,53–56).** Choosing \(k\) copies of \(ty^2\) in \((1+y+ty^2)^n\) leaves \((1+y)^{2n-k}\). For \(2k\le n\) the desired coefficient is \({2n-k\choose n-2k}={2n-k\choose n+k}\). Beyond that the requested degree is negative, equivalently the lower binomial index exceeds the upper one. For \(n=0,1\) the answers are 1 and 2. Exact expansion in \(\mathbb Z[t]\) agreed for every \(0\le n\le40\), including a sum extended through \(k=n\).

**L2 passes (R:47–49,58–61).** Work first over \(\mathbb Q[t]\). Since \(\phi(0)=1\) identically, \(w=z\phi(w)=z+O(z^2)\) is unique, \(w/z\) is a unit and \(H=\log\phi\) is defined formally. For \(m\ge1\) Lagrange–Bürmann gives
\[
 m[z^m]H(w)=[y^{m-1}]\phi'\phi^{m-1}=[y^m]\phi^m.
\]
Thus \(F=1+z(\log(w/z))'=zw'/w\), with constant term 1. Implicit differentiation gives \(F=(1-z\phi'(w))^{-1}=\phi(w)/(-g(w))\). Both denominators have constant term 1. For each fixed real \(t\), \(\partial_w(w-z\phi(w))=1\) at the origin gives a holomorphic germ and positive radius. I computed \([z^m]w=[y^{m-1}]\phi^m/m\) through 41, checked the implicit equation to that order and all three forms of L2 through 40. There is no shift loss.

**L3 passes (R:63–66,77–78).** Both sides expand to
\[
 (1+t)^3-27t^2(1+t)w^2-54t^3w^3.
\]
Put \(L=1+t+3tw,\ M=1+t-6tw\). Always \(g(0)=-1\).

* For \(-1<t<\alpha\), \(M>0\). The decreasing \(L\) crosses zero at \(w_*=-(1+t)/(3t)>0\). Even there the maximum \(p/(27t^2)\) is strictly negative. It tends to \(0^-\) at \(\alpha^-\) and to \(-1\) at \(-1^+\).
* At \(-1\), \(L=-3w,\ M=6w\). Both vanish at zero and \(g=-1-2w^3\).
* Below \(-1\), \(L<0\) and \(M\) changes from negative to positive at \((1+t)/(6t)>0\). The product alone no longer gives the upper bound. Directly \(g=-1+(1+t)w^2+2tw^3\le-1\). Substitution \(t=-1-s\) also gives negative nonzero coefficients with strictly negative constant. No division uses \(t=0\).

**L4 passes (R:68–75).** The derivative \(3t^2-48t+3\) is positive for \(t\le0\), with \(p(-1)=-27,\ p(0)=1\). Monicity and constant 1 leave only \(\pm1\) as rational candidates, both excluded. The cubic is irreducible. Positive rescaling of successive negative remainders gives the Sturm chain \(p,p',14t-1,1\). Independent 64-step bisection returned
\[
 \ell=-694723988058456011/2^{62},\qquad r=-2778895952233824043/2^{64}.
\]
Variations at \(-\infty,-1,\beta,\ell,r,0\) are \(3,3,3,3,2,2\). The width is \(2^{-64}\), with \(p(\ell)<0<p(r)\) and \(-1<\beta<\ell\). The quote differs by less than \(10^{-6}\). The root begins \(-0.15064425142615\ldots\) and rounds to \(-0.150644\) at six decimal places.

### L5 and the convergence circle

**L5 needs a restricted quantifier (R:80–88).** Exact polynomial Sylvester determinants give
\[
 \operatorname{disc}_y g=4p,\qquad
 \operatorname{disc}_\lambda\chi=16p^3,\qquad
 \operatorname{disc}_w(z\phi(w)-w)=z^4\chi(1/z).
\]
I also obtained \(\operatorname{disc}_y(\phi-\lambda y)=\chi\), \(\operatorname{Res}_y(g,\phi-\lambda y)=-t\chi\) and \(\operatorname{disc}_y\phi=t^2(1-4t)\). Exact division of \(y^3\chi(\phi/y)\) by \(g\) gives a degree-six cofactor with 16 terms. For \(t<\alpha\), \(16p^3<0,\ \chi(0)=t^2(1-4t)>0,\ 4t<0\). The sole real root \(\lambda_0\) is positive. The other two are a nonreal conjugate pair, and no root is zero.

At a finite **nonzero** point off the three reciprocals, the leading coefficient is nonzero and all cubic roots are finite and simple. They give disjoint local holomorphic graphs. On a connected overlap a selected branch must stay on one graph. Since \(P(z,0)=z\), \(w\ne0\), and the implicit equation gives \(\phi(w)\ne0\). A zero of \(g\) forces a critical value by the cofactor identity, also directly by \(\partial_w P=z\phi'-1\). Thus the quotient is regular. At critical points \(g(0)=-1\) and simplicity of \(\phi\)'s roots exclude numerator cancellation.

At zero the principal germ is regular. In the coordinate \(v=1/w\), however,
\[
 z=\frac{v^2}{t+(1+t)v+2v^2+v^3},\qquad
 F=-\frac12-\frac{1+t}{4t}v+O(v^2).
\]
The map has ramification index two there. At \(t=-1/2\) even the linear term of \(F\) is nonzero. These sheets are reachable by continuation since the sphere in the \(w\) coordinate with the finite preimages of exceptional values deleted is path connected. The finite nonzero restriction fixes L5.

### Theorem A

**Step 1 passes (R:104–111).** On the Taylor disc of \(F\), \((F-1)/z\) is removable at 0 and has a single-valued primitive vanishing there. Exponentiating and multiplying by \(z\) gives the original germ by L2 and its normalization. The identity theorem propagates \(w=z\phi(w)\) throughout that disc. If \(F\) were entire, this would hold on the plane. For \(|z|\ge1\) divide by \(tz\ne0\). The remaining coefficient moduli are bounded by \(|1+t|/|t|,3/|t|,1/|t|\). Cauchy's bound adds 1 to their maximum. Continuity supplies the bound on the closed unit disc. Liouville contradicts \(w'(0)=1\). Thus \(0<R<\infty\).

**Step 2 passes (R:94–102,113–120).** Since \(1-4t>1\), the positive root is \(y_\phi=(-1-\sqrt{1-4t})/(2t)\). Both the other quadratic root and the linear root are negative. On \([0,y_\phi)\), \(\phi>0,\ h=w/\phi,\ h'=-g/\phi^2>0\). The endpoint limits are 0 and \(+\infty\). The inverse \(\psi\) is real analytic with \(\psi'=1/h'(\psi)>0\), including an extension across 0. It admits a holomorphic extension near every finite nonnegative point. The reconstructed \(w\) is real on the real interval by its real germ and conjugation. Local uniqueness at 0 then real analytic uniqueness gives \(w=\psi\) on \([0,R)\). The cross-product \(-Fg(w)=\phi(w)\) holds throughout the disc by the identity theorem. Choose \(0<\varepsilon<R\) small enough for the local inverse at \(R\) and both nonvanishings. Its quotient agrees with \(F\) on the left real subinterval, hence throughout the convex overlap. This proves regularity across \(R\).

**Step 3 passes (R:122–127).** Eventual nonnegativity gives a nonnegative-coefficient series on subtracting its finite prefix. A polynomial preserves the finite radius and regularity at \(R\). Pringsheim's theorem contradicts Step 2. Under the separate hypothesis of eventual nonpositivity apply exactly this argument to \(-F\) with its own cutoff. An eventually zero tail would already contradict Step 1. Thus both strict sign sets are infinite. No use of L5, root dominance, or Conjecture 3.3 occurs here.

### Theorem B

**Pass with the corrected L5 (R:129–148).** Some point on the finite convergence circle must be singular. Otherwise local extensions about every circle point glue on overlaps meeting the disc and compactness gives a larger Taylor disc. The only positive candidate, if on that circle, would be \(R\), already regular. At every positive discriminant value the selected root \(\psi\) is simple since \(g(\psi)<0\). The collision involves the other two roots. This covers a real reciprocal of smaller, equal or larger modulus than the nonreal pair. A nonreal candidate must therefore be singular on the Taylor branch. A holomorphic extension at its conjugate would reflect to one at that point. Both are singular and
\[
 R=1/|\lambda_\pm|,\qquad \limsup |f(n,t)|^{1/n}=|\lambda_\pm|
\]
by Cauchy–Hadamard. A strictly smaller or greater finite radius would leave no possible singular boundary point.

The rounded radius and positive reciprocal at \(-1/2\) and the magnitude of the angle at \(-151/1000\) passed rational interval checks. At \(\alpha\), \(g\) has a double positive zero \(\tau\) with \(\phi(\tau)>0\), so \(h-h(\tau)\) has order three. The other critical value is separate since a cubic fiber cannot contain both a triple and a distinct multiple point. Near this parameter the discriminant product formula, simplicity of \(p\)'s zero, and separation from the third root imply \(|\operatorname{Im}\lambda_\pm|\asymp(\alpha-t)^{3/2}\). The coalesced root is positive, giving the same order for the angle. This alone yields no uniform first-negative asymptotic. For \(\alpha<t<0\) the maximum in L3 becomes positive, giving two positive critical points. The first precedes \(y_\phi\) since \(1+w_*+tw_*^2=1+(2-t)w_*/3>0\).

### Theorem C

**Recurrence and differential certificate pass (R:150–169).** I determined the lower three \(n\)-coefficients of each \(a_j\) by nine integer specializations, each a 12-equation fraction-free solve with the prescribed \(n^3\) normalization. Forward differences interpolated in \(t\). This only proposes polynomials. The global proof comes from the ensuing identities. The four term counts are 20, 24, 24 and 16. I recovered \(Q\) successively from powers of \(y\) starting at zero, with diagonal \(i-n-3\), requiring exact polynomial division at every step. The result has degree six. I verified in the full polynomial ring
\[
 \sum_{j=0}^3 a_j\phi^j y^{3-j}
   =yQ'\phi+(n+1)yQ\phi'-(n+3)Q\phi .
\]
Multiplication by \(\phi^n y^{-n-4}\) produces the derivative of \(Q\phi^{n+1}y^{-n-3}\). The only possible source of a \(y^{-1}\) term in a derivative would be the constant term, killed by differentiation. On the left the residue is precisely \(\sum a_j f(n+j,t)\). There is **no rational summand denominator in this proof**. The divisors used during discovery are gone. At \(\alpha\) all four degrees drop to two. I checked the normalized full recurrence against [Appendix B, p. 23](https://arxiv.org/pdf/2611.10920v2#page=23) by cross-multiplication and reduction modulo \(p\), and checked the specialized limiting ratios. For \(t<\alpha\), the leading coefficient in \(n\) of \(a_3\) is \(8tp\ne0\). Individual zero steps are possible, as detailed below.

**Independent finite-difference proof (`independent_audit_hagihara.py:431–476`).** Write \(T(n,k)\) for the summand and \((a)_j\) for a rising factorial. Put
\[
 S=(n+1-k,n+1+k,n+1-2k),\quad D=\prod_{s\in S}(s)_3,\quad
 H=\sum_{j=0}^3 a_j(n+1)_j(2n-k+1)_{2j}\prod_{s\in S}(s+j)_{3-j}.
\]
The product runs over three positions, retaining multiplicities. Set \(B=T/D\). Factorial cancellation gives \(LT=BH\) with \(L=\sum_j a_j E_n^j\). Define
\[
 A=t(n+3-k)(n+3-2k)(n+2-2k),\qquad C=k(2n-k+1)(n+3+k).
\]
Then \(B(k+1)/B(k)=A(k)/C(k+1)\). Starting at \(X=0\), for \(i=6,5,\ldots,0\), add to \(X\) the term
\[
 k^i [k^{i+3}]\{H-AX(k+1)+CX(k)\}/(1-4t).
\]
The leading multiplier is \(1-4t\). All divisions are exact in the polynomial ring. The resulting 284-term polynomial satisfies \(H=AX(k+1)-CX(k)\) identically. Hence \(LT=\Delta_k(G)\) with \(G=B C X\), or rational certificate \(CX/D\) over \(\mathbb Q(n,k,t)\). Substitution \(n=2k+r\) makes every factor in \(D\) strictly positive for integers \(k,r\ge0\), also certified by the positive constant and nonnegative coefficients. The resulting polynomial identity has no exceptional \(t=1/4\).

The original upper index \(\lfloor n/2\rfloor\) is **not** the last index for the shifted sum. \(D\) vanishes at the very next index. Extend \(T(n+j,k)\) by zero off its support and sum through \(K=\lfloor(n+3)/2\rfloor\). At the bottom \(G(0)=0\). For \(1\le k\le K\) use
\[
 G(k)=\frac{t^k n!(2n-k+1)!\,X(k)}
 {(k-1)!(n+3-k)!(n+2+k)!(n+3-2k)!}.
\]
For \(n\ge1\), \(K\le2n\), and the corresponding common factor
\(B=t^k n!(2n-k)!/[k!(n+3-k)!(n+3+k)!(n+3-2k)!]\)
is defined through \(K\). For a shift outside its support the product starting at \(n+1-2k+j\) contains zero, so \(BH\) still represents the shifted sum. At \(K\) one of the last two factors of \(A\) vanishes according to parity. Thus \(G(K+1)=0\), with the last difference equal to \(-G(K)\). For \(n=0\), \(K=1\) and \(B(0,1)\) itself is undefined. The cancelled formula for \(G(1)\) is finite. The check at \(k=0\) gives \(LT(0,0)=G(1)\), and the already proved residue recurrence at zero gives \(LT(0,1)=-G(1)\). An additional direct check in \(\mathbb Z[t]\) covered all 502 extended summands for \(0\le n\le40\), including both \(n=0\) cases.

### Exact witnesses

All 11 terminal sums were independently computed by binary splitting the consecutive summand ratios with initial value \({2N\choose N}\). For \(t=r/b\), a separate computation stepped \(b^{\lfloor m/2\rfloor} f(m,t)\) using the proved recurrence, cubic forward differences and exact divisions. Each leading coefficient was nonzero on every used step. All **111,317** prefix terms were strictly positive, all 11 endpoints strictly negative, and the two computations agreed at each endpoint. The six certificate rationals matched exactly. For \(-1/2\) the first eight scaled values are \(1,2,10,25,118,248,802,275\), then \(-10954\), giving \(-5477/8\).

| Parameter | First negative index | Source of index |
|---|---:|---|
| \(-1/2\) | 8 | Issue and certificate |
| \(-1/4\) | 27 | Issue |
| \(-1/5\) | 65 | Issue |
| \(-1/6\) | 311 | Issue |
| \(-17/100\) | 237 | Certificate |
| \(-33/200\) | 365 | Certificate |
| \(-4/25\) | 682 | Issue and certificate |
| \(-31/200\) | 2,114 | Certificate |
| \(-153/1000\) | 5,290 | Certificate |
| \(-19/125\) | 12,103 | Issue |
| \(-151/1000\) | 90,115 | Issue |

The four large scaled-integer digest prefixes and digit counts on p. 3 of [Davis v2](https://doi.org/10.5281/zenodo.24941466) matched. For the longest prefix the final signed integer has 185,234 digits in absolute value. The summary contains SHA-256 of both signed scaled decimal integers and reduced rational strings, with no terminating newline. Davis describes a guessed recurrence for the two longest prefixes on p. 4. The polynomial proof here removes that dependency.

## Findings

Blocking means the unchanged report should not be released with the indicated claim. Neither blocker invalidates the sign theorem.

### Blocking

* **B1 — Sheet quantifier.** `CANDIDATE_REPORT.md:83–88` excludes zero for every continuation based on analyticity of one germ. The local \(v\) expansion above is a counterexample. Restrict L5 to finite nonzero points and identify the Taylor branch separately.
* **B2 — Dominance.** `CANDIDATE_REPORT.md:167–170` infers a globally dominant nonreal pair from the discriminant. Put \(s=-t,\ B=s^2+22s+1,\ C=22s^2+22s+4,\ d^3=s(4s+1)/4\) with \(d>0\). Vieta gives \(\lambda_0|\lambda_\pm|^2=d^3\), and \(\chi(d)=d(Bd-C)\). At \(s=1000\), \(B^3s(4s+1)-4C^3=4228210664504635609776744>0\). Thus \(\lambda_0>d>|\lambda_\pm|\). In particular the real reciprocal really can lie inside the Taylor disc. For \(0<s\le1\), \(d<4/3<C/B\), since \(3C-4B=62s^2-22s+8>0\). Hence in the paper interval below \(\alpha\) the nonreal pair does dominate. The patch supplies the comparison and confines the claim.

### Non-blocking

* **N1 — Source scope.** `CANDIDATE_REPORT.md:17–24,33–36,237–241` and `PRIOR_ART_CONJECTURES.md:10–23` omit the paper's algebraic-input qualification in the summary, overstate decidability above \(\alpha\), or risk conflating a prediction with a conditional proof. [Theorem 1.3](https://arxiv.org/pdf/2611.10920v2#page=3) has an exceptional hyperplane. [Conjecture 3.3](https://arxiv.org/pdf/2611.10920v2#page=6) includes \(0\notin Q(\mathbb N)\) and concerns existence of a robustly ultimately positive solution. \(P,Q\) there are rational functions. The omission does not restrict A.
* **N2 — Numerical and asymptotic caveats.** `CANDIDATE_REPORT.md:142–148` gives \(1.8771\) for the endpoint saddle. Exact interval arithmetic gives \(1.879385<\tau<1.879386\). The reported angle is a magnitude. The angle's order has the local justification above. No coefficient crossover estimate was proved in the snapshot.
* **N3 — Recurrence interpretation.** `CANDIDATE_REPORT.md:152–169` and `verify_conjectures_exact.py:476–479,574–584` give a polynomial identity, not a universally invertible step. At \(n=0\) the factor \(4t^3-75t^2+6t+4\) changes sign between \(-1/5\) and \(-17/100\). The witness loop does guard division. The \(n^3\) comparison alone is inconclusive at \(\alpha\).
* **N4 — Release binding.** `verify_conjectures_exact.py:409–423,480–483,537–548,585–588` accepts true coarser brackets through width \(2^{-60}\), a lower cutoff and reduced witness sets. The detailed log states what ran. Its generic final acceptance alone does not certify the printed bracket, degree 36 or six cases. See `evidence/probes.plain.json:658–697`. The frozen bytes do meet every one of those claims. The patch intentionally makes this a release-specific contract.
* **N5 — Format differences.** `independent_recheck.py:148–168,524–544,648–653` compared with `verify_conjectures_exact.py:237–259,361–363,416–418,481–482,537–549`. I accepted unsorted terms, a repeated witness and an extra empty zero coefficient of \(Q\), while V rejected them. At cutoff 12 the decisions reversed. Their exponent and length limits differ, and I checks only the lower endpoint's quote distance. See `evidence/policies.plain.json:1–114`. These are policy differences with no false mathematical identity accepted.
* **N6 — Mutation coverage.** `CANDIDATE_REPORT.md:207–219` says 23 polynomials. `mutate_conjectures_exact.py:36–48,102–155` enumerates \(8+4+7=19\), giving 228 polynomial mutants. At `mutate_conjectures_exact.py:207–210,244–254` the later negative duplicates a parameter. `candidate_repro/mutations.stdout:13,275,335,347` shows early rejections including the duplicate. The original suite counts any Reject. My replacement at \(-1/2\) has the correct \(f(9)=-17005/4\) and reaches the prefix check at 8 (`evidence/probes.plain.json:651–656`).
* **N7 — Runner and input errors.** `run_R4.sh:3–10,23–33` records a failure flag but exits with the final `cat` status. Its last-line sanitization is lossy, and it never demands a success marker. `mutate_conjectures_exact.py:20,227–259` hardcodes a shared temporary parent. `verify_conjectures_exact.py:89–103,592–601` reads before checking length, ignores excess arguments and reports a missing path as an internal crash. See `evidence/probes.plain.json:698–713`. The patch checks run status, output equality and terminal messages, uses local private scratch space, bounds reads, and rejects input errors.
* **N8 — Scope of automated evidence.** `CANDIDATE_REPORT.md:51–61,199–205,223–233` overstates universal coverage. `verify_conjectures_exact.py:388–400,480–534` checks identities and bounded series, leaving some sign deductions and general coefficient arguments to mathematics. `independent_recheck.py:8–12,558–572` uses \(d+1\) points in C04, sufficient despite the header's \(d+2\) wording. The ASTs are syntax checks, and authorship or original blinding cannot be established from a file hash.

