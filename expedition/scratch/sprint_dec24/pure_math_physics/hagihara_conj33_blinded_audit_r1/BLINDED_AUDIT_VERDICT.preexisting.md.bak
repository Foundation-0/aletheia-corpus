# Blinded audit of Hagihara Conjecture 3.3, case (II-2)

**Verdict — PASS_WITH_FIXES** · **Novelty — N1_provisional** · 30 December 2026

Theorem 1 and the necessity direction of Corollary 2 survive the audit. Together with Hagihara's sufficiency theorem they settle the full **(II-2)** slice for real rational functions with the stipulated domain and nonvanishing. This is unconditional in the mathematical sense. Priority remains provisional. Corollary 3 is valid in its stated partial range. Corollary 4 has the advertised halting criterion **on real-algebraic inputs**. The snapshot needs corrections to that scope, a renewal inequality and the verification claims.

The read-only snapshot is unchanged. [The patch](candidate_hardening.patch) applies at its root with `patch -p1` and includes a refreshed manifest. The [independent verifier](independent_audit_conj33.py) reads only the certificate and its own source. It uses no candidate implementation. I examined the report, claims, certificate and execution setup before building it and reviewed the candidate checker implementations for the adversarial tests. This was code-independent verification with access to the claims and data.

## Findings and disposition

Line numbers below refer to the **original** `CONJECTURES_WAVE2_REPORT.md` unless another file is named. B labels denote corrections required before relying on the indicated claim. None defeats the necessity theorem.

| ID | Finding | Disposition |
|---|---|---|
| B1 | L49–53, 256–262 leave the procedure's input representation unrestricted. The standing domain is real rational functions. | State the real-algebraic input convention, the successful branch's certificate and the exceptional subspace separately. |
| B2 | L193–204 silently reuse K, subtract a prefix that can include negative pre-tail terms, allow all positive ε in a lower bound raised to the nth power and describe a growth rate ambiguously. | Correct the prefix and parameter ranges and use an nth-root rate. The strict contradiction persists. |
| B3 | A changed version or case passes `independent_recheck.py`. Both checkers accept fewer than six runs. `verify_wave2_exact.py` also accepts internally consistent replacements for fixed examples and constants. | Pin the statement and experiment inputs, preserve independent recomputation of outputs and verify the external manifest. |
| B4 | A 5,000-digit rational triggers a traceback in the rechecker. A missing file triggers one in the main verifier, which also ignores an extra argument. Several sizes in the latter have only lower bounds. | Bound input sizes and protocol values before expensive checks, reject bad invocation cleanly and require reduced representations. |
| N1 | L85, 240–243, 337–344, 375–383 overstate several boundary descriptions. | Correct the cancellation explanation, the comparison with −A, the p₂ = 0 exceptions and the description of uncovered parameters. |
| N2 | L56–57, 348–359 overstate what the scripts certify. Finite tests alone cannot establish the analytic claims. | Delimit the machine checks. This audit gives a symbolic determinant and general finite summation derivation as well as the analytic proof below. |
| N3 | The source reports a gap and the search found no matching published resolution. Classical tools and some subcases predate the candidate. | Retain `N1_provisional` for the criterion as applied here and the full (II-2) necessity statement. No claim of priority for each ingredient or each corollary. |

## Source alignment

I used the [versioned arXiv record](https://arxiv.org/abs/2611.10920v2) and [24-page v2 PDF](https://arxiv.org/pdf/2611.10920v2), revised 23 December 2026. Some search mirrors serve v1, with a different recurrence number and conjecture range.

* [Pages 1–2](https://arxiv.org/pdf/2611.10920v2#page=2) use $\mathbb N=\{0,1,\ldots\}$ and strict $f(n)>0$ at every or eventually every index. Use the all-index recurrence with no coefficient poles there. Thm 1.2 gives the positive-root equivalence under a Poincaré limit, unique simple nonzero dominant root and nonvanishing bottom coefficient. Its robustness definition concerns small changes of initial values, allowing the positivity starting time to depend on the perturbation. The candidate uses that definition. The simple-root premise generally fails here.
* [Pages 4–5, §§2.1–2.3](https://arxiv.org/pdf/2611.10920v2#page=4) give (5) with both coefficients evaluated at $n$. For $d\in\mathbb N$, $U\succeq_d T$ means $U>T-Mx^{-d}$ eventually for some $M>0$. The strict lower relation $U\prec_d T$ excludes $U-T=O(x^{-d})$ and requires $U<T$ eventually. For rational functions these are complementary. The missing positivity qualifier on M in L74 does not change the existential test since M can be increased. Inequality (6) means $\kappa\succeq_3-1/4-1/(16x^2)$.
* [Thm 3.1 and Conj 3.3, pp. 5–6](https://arxiv.org/pdf/2611.10920v2#page=5) require $0\notin Q(\mathbb N)$ and, in the conjecture, $-1/3-1/(9x^2)\preceq_3 P\prec_2 1-2/x$. Theorem 3.1 gives sufficiency. Condition (I) concerns $\lim P\ge1$ and cannot intervene in (II-2). The conjecture asks for necessity of (II) in the indicated strip. Both strip inequalities are automatic when $p_0=-1/3,p_1>0$.
* [Page 6](https://arxiv.org/pdf/2611.10920v2#page=6) limits Thm 3.4 to $P\prec_3 0$ satisfying (6) with $\kappa=P$. It even tests ordinary ultimate positivity there. Thm 3.5 is an existence/sharpness result with $p_0>-1/3$. Neither gives (II-2). [Page 18](https://arxiv.org/pdf/2611.10920v2#page=18) explicitly says “we failed to show the necessity of Theorem 3.1 in case (II-2)” after explaining the obstruction to constructing such P. This is evidence about the author's construction.
* [Thm 3.6, p. 7](https://arxiv.org/pdf/2611.10920v2#page=7), [Procedure 1 and Lemma 5.2, pp. 8–10](https://arxiv.org/pdf/2611.10920v2#page=8) give the input and halting conditions used below. The exceptional space is allowed to have any dimension at most two.

Here is the complete threshold cross-check for $P=\sum_{j=0}^3p_jx^{-j}+O(x^{-4})$ in the strip. The test is $Q\succeq_d R_P$.

| Branch | d | $R_P$ |
|---|---:|---|
| II-1, $p_0>-1/3$ | 3 | $u^3-u^2-p_0u-p_1u/x-[p_2u+(u+p_0+p_1)^2/(4\sqrt{1+3p_0})]/x^2$, $u=(1+\sqrt{1+3p_0})/3$ |
| II-2, $p_0=-1/3,\ p_1>0$ | 2 | $1/27-p_1/(3x)$ |
| II-3, $p_0=-1/3,\ p_1=0$ | 4 | $1/27-p_2/(3x^2)-c/x^3$, $c=(p_2+p_3)/3+2r/27$, $r=((1+9p_2)/3)^{3/2}$ |

In particular the last coefficient of $c$ in the paper is $2(1+9p_2)^{3/2}/(81\sqrt3)$. The report's normalization agrees.

## Detailed proof audit

### L65–105 — operator and tail hypotheses

Multiplying (5) by $3^{n+3}$ gives $g_{n+3}=3g_{n+2}+9P_ng_{n+1}+27Q_ng_n$. Subtract $3g_{n+2}-3g_{n+1}+g_n$. This leaves $B_ng_{n+1}+(27Q_n-1)g_n=A_ng_n+B_n\Delta g_n$ for $B=9P+3,\ A=B+27Q-1$. Cancellation of the second difference holds for any P,Q. The limiting characteristic polynomial is $(\lambda-1/3)^3$ specifically at $(-1/3,1/27)$.

With $D_n=\Delta g_n$, $b_n=B_{n-1}$ and $V_n=\Delta^2g_n-b_ng_n$ for $n\ge1$, subtraction gives

$$
\Delta V_n=\Delta^3g_n-B_ng_{n+1}+B_{n-1}g_n
          =(27Q_n-1+B_{n-1})g_n=-a_ng_n.
$$

Thus $a_n+b_n=1-27Q_n$. Only B shifts. Replacing $b_n$ with $B_n$ in V generally leaves an uncancelled $g_{n+1}$ term. No $P(-1)$ is needed. The transition on $(g,D,V)^t$ has rows $(1,1,0),(b_n,1,1),(-a_n,0,1)$ and determinant $1-a_n-b_n=27Q_n$. Advance the tail start past the index needed for $b\ge0$, and past all pre-positive values. Then $a>0$, $b\le\Lambda a$ for $\Lambda=1/K$, and $a_n\ge K/n^2$.

### L107–133 — Lemma B, including endpoints

For arbitrary signed data set
$$
U(t)=\begin{pmatrix}1&t&t(t-1)/2\\0&1&t\\0&0&1\end{pmatrix},
\quad X_{k+1}=U(1)X_k+(0,b_k,-a_k)^t g_k.
$$
Direct multiplication gives $U(0)=I,\ U(t)U(v)=U(t+v)$. Multiplying the recursion by $U(n-k-1)$ and telescoping gives the free term $g_s+(n-s)D_s+\binom{n-s}{2}V_s$ and impulse weight
$$
(n-1-k)b_k-\tfrac12(n-1-k)(n-2-k)a_k.
$$
The $k=n-1$ term vanishes. At $k=n-2$ the weight is $b_k$. These two endpoints distinguish the correct kernel from an index-shifted one.

If $V_s<0$, the free term $p(n)$ tends to $-\infty$. For $d=\lceil2\Lambda\rceil+2$ and $k\le n-d-1$, $n-2-k\ge d-1>2\Lambda$, so the weight is nonpositive. Once $n\ge s+d$, at most $d-1$ other weights remain, each at most $d b_k$. Multiplication by $g_k>0$ preserves the bound. Since the tail supremum $\beta_n=\sup_{k\ge n-d}b_k$ tends to zero, choose $n_2$ with $p(n)<0$ and $d^2\beta_n\le1/2$ thereafter. With $M=\max_{s\le k\le n_2}g_k>0$, induction gives $g_n\le p(n)+M/2<M$ for $n>n_2$, since every window index precedes n. The same bound becomes negative. This contradiction works even when K is arbitrarily small and the required starting index very large. Hence $V\ge0$ and strict decrease actually forces $V>0$.

### L135–169 — shape, summation by parts and sign

The finite total $\sum a_kg_k=V_N-\lim V$ follows by telescoping. Now $\Delta D=V+bg>0$. If $D_j>0$, then $g_k\ge(k-j)D_j$ for $k\ge j$ and the total dominates a divergent harmonic tail. Equality $D_j=0$ would give $D_{j+1}>0$. Thus $D<0$, $g\downarrow G\ge0$, and $D\uparrow0$ since a strictly negative limit would force negative g. In particular
$-D_j=\sum_{i\ge j}\Delta^2g_i$ and $0<\Delta^2g_j\le-D_j\le g_j$. A positive limit of V would contradict this finite sum. Hence $V_i=\sum_{k\ge i}a_kg_k$.

The same matrix telescope run backward, with $t=M-n>0$, yields the exact finite identity
$$
g_n=g_M-tD_M+\frac{t(t+1)}2V_M
 +\sum_{i=n}^{M-1}(i-n+1)b_i g_i
 +\sum_{k=n}^{M-1}\frac{(k-n+1)(k-n+2)}2 a_k g_k.
$$
For the infinite identity use $g_n-G=\sum_{j\ge n}(-D_j)$ and the tails above. All summands are nonnegative. Counting occurrences gives $i-n+1$ for $b_i g_i$ and $w(k-n)$ for $a_k g_k$, where $w(m)=(m+1)(m+2)/2$. This avoids assuming that the weighted boundary terms vanish merely because $D_M,V_M\to0$. If $G>0$, the second sum dominates $GK\sum_{k\ge n}w(k-n)/k^2=\infty$. Hence $G=0$.

Keeping $b_n g_n$, $a_n g_n$ and $3a_{n+1}g_{n+1}$ gives $27Q_ng_n\ge3a_{n+1}g_{n+1}>0$. Thus every ultimately positive solution forces eventual **strictly positive** Q. Eventual negative Q precludes every ultimately positive solution. The zero sequence is still a solution of the homogeneous recurrence and is never strictly positive.


### L171–220 — Casoratian and all limits

Three independent solutions give independent initial triples. Rescaling multiplies the initial determinant by $1\cdot3\cdot9=27$. On shifting the columns of W, the new third column is a linear combination of the old columns. Only $27Q_n$ times the old first column survives, with the positive sign of a three-cycle. Hence
$$
W(n+1)=27Q_nW(n),\qquad
0<|W(N)|\prod_{k=N}^{n-1}|27Q_k|=|W(n)|\le6\prod_{i=1}^3g_i(n).
$$
The bottom coefficient must never vanish, including before the common tail N. A negative factor flips the sign. The upper bound follows term by term from the six permutations and rowwise decrease. Rational Q has an extended limit, and $27Q_n=1-a_n-b_n<1$ eventually.

* **Negative limit or negative tail, including $-\infty$.** The one-step inequality already contradicts positivity.
* **Zero limit from above.** Here $a_{k+1}\to1$. The per-step upper factor for each $g_i$ is $9Q_k/a_{k+1}$. Divide the cubed bound by the volume factor to get $27Q_k^2/a_{k+1}^3$. This tends to zero and is eventually at most $1/2$. A positive constant $|W(N)|$ cannot be bounded by a constant times this vanishing product.
* **Interior limit $0<q_0<1/27$.** Write $K_0=1-27q_0$. Choose $0<h<K_0$ and $L\ge N$ with $a_k\ge h$ for all $k\ge L$. For $1<s<(1-h^{1/3})^{-1}$, the sum $h\sum w(m)s^{-m}=h(1-1/s)^{-3}$ exceeds one, by multiplying the series by $(1-y)^3$ or counting triples of nonnegative integers. Truncate at J with sum at least $1+\delta$. Put $u_j=s^jg_j$, $S_M=\sum_{L\le j\le M}u_j$, $C_J=\sum_{L\le j<L+J}u_j$. Every shifted summation interval $[L+m,M+m]$, $0\le m\le J$, contains $[L+J,M]$ for $M\ge L+J$. Thus $S_M\ge(1+\delta)(S_M-C_J)$ and $\delta S_M\le(1+\delta)C_J$. This gives $g_i(n)=O(s^{-n})$ for each i. **B2** matters because the prefix in L198, if read from zero, includes terms with unrestricted signs. For $0<\epsilon<27q_0$ the determinant is at least $c_\epsilon(27q_0-\epsilon)^n$ eventually. Larger ε can give a false statement on even n. Take nth roots first, then $\epsilon\downarrow0$, s up to its endpoint, $h\uparrow K_0$. This forces $27q_0\le(1-K_0^{1/3})^3$, impossible since $1-z^3-(1-z)^3=3z(1-z)>0$ for $z=K_0^{1/3}\in(0,1)$. On the f scale, $\mu=(1-K_0^{1/3})/3$ is the positive real root and the conjugate pair has squared modulus $q_0/\mu>\mu^2$. For a nonsingular fundamental matrix $|W_f(n)|^{1/n}\to q_0$. A fixed multiple of $q_0^n$ need not describe the size. For example factors $Q_k=q_0(k+1)/(k+2)$ give an extra $1/(n+1)$.
* **Threshold $q_0=1/27$.** On $n\le k\le2n$, $a_k\ge K/(4n^2)$ and $g_k\ge g_{2n}$. The sum of weights is $(n+1)(n+2)(n+3)/6\ge n^3/6$, so $g_{2n}\le24g_n/(Kn)$. For each $M>0$ choose integer $n_0\ge\max(N,24\cdot2^M/K)$. On $[2^jn_0,2^{j+1}n_0)$, $g_n\le2^{-jM}g_{n_0}=O(n^{-M})$. Rationality gives $0<a_k+b_k=1-27Q_k\le C/k$ eventually. Enlarge N so $C/k\le1/2$ and use $\log(1-t)\ge-2t$ on that interval. The product is at least $c n^{-2C}$, contradicting the upper bound $O(n^{-3M})$ for $3M>2C$. This is one point where general convergent sequences need extra justification.

Every spanning subset in dimension three contains a basis if its span is full. Thus the span of the ultimately positive solutions has dimension at most two. A proper linear subspace has empty interior. Conversely three independent ultimately positive solutions would already generate an open cone by positive linear combinations on their common tail. The argument concerns the span of a cone. It makes no assertion that positivity is closed under subtraction.

### L222–243 — Corollary 2 and an independent check of sufficiency

For a nonzero rational difference $Q-R$, write its leading term as $c x^{-e}$, where $e=\deg(\mathrm{den})-\deg(\mathrm{num})\in\mathbb Z$. Its eventual sign is the sign of c. Failure of $\succeq_d$ occurs exactly for $c<0,\ e<d$. This includes growth to $-\infty$ and a negative constant gap. Infinite sign oscillations and nonintegral e cannot occur. The zero difference passes. Finite prefix sign changes of Q do not affect this test.

For (II-2) the only $0<e<2$ is 1. Thus failure gives $27(Q-R_P)\le-\kappa/x$ eventually, for some $\kappa>0$. With $E(x)=x^2(P+1/3-p_1/x)=O(1)$,
$$
1-27R_P(x)-B(x-1)
=\frac{-9p_1(x-1)-9xE(x-1)}{x(x-1)^2}.
$$
Hence $a_n\ge\kappa/(2n)$ eventually, $B_n\to0$ from above, and $0<b_n\le10p_1/n$ eventually. The proposed $K=\min(\kappa/(20p_1),\kappa/2)$ works without any uniformity in the data. A negative $-\epsilon/x$ gap fails for arbitrarily small fixed $\epsilon>0$. Every $O(x^{-2})$ gap passes, however negative its second coefficient. A term $-x^{-3/2}$ would spoil the claimed domination of $b_n$ by $a_n$ and illustrates why rationality matters.

**Second derivation of the successful branch.** This check specializes the scaled-difference method from [Hagihara §§4–5](https://arxiv.org/pdf/2611.10920v2#page=8). It also verifies sufficiency directly for arbitrary real coefficients. On the success side $A_n\ge-C/n^2$ for some $C>0$. Choose a fixed $c>C/(9p_1)$, $H_n=g_{n+1}-(1+c/n)g_n$, $J_n=H_{n+1}-H_n$. Eliminating the next two g terms gives
$$
J_{n+1}=\left(1-\frac c{n+2}\right)J_n
+\left(B_n+\frac{c(2-c)}{(n+1)(n+2)}\right)H_n
+\left(A_n+\frac{cB_n}{n}-\frac{c(c-1)(c-2)}{n(n+1)(n+2)}\right)g_n.
$$
The three coefficients are eventually positive by $B_n=9p_1/n+O(n^{-2})$. Thus $g,H,J>0$ propagate. At a large fixed index these three coordinates are an invertible triangular transform of three consecutive g terms. Pulling this open orthant back to initial data is legitimate because every $Q_n\ne0$. This gives a nonempty open set of ultimately positive solutions. The verifier checks the cleared polynomial identity with symbolic $n,c,B,27Q,g,H,J$.

**A versus a.** E3 refutes the bare sign test $A<0$. For rational P under (i), either $B\equiv0$ or $B(x)\sim Cx^{-j}$ with $j\ge1$ and $C>0$. Then $B(n)-B(n-1)=O(n^{-j-1})=o(b_n)$. Consequently the quantitative condition using $-A$ in place of a is equivalent up to shrinking K. The shift is essential for the exact identity and for a pure sign comparison. It does not invalidate this quantitative variant.

### L245–254, 337–346 — Corollary 3

The extra eventual sign assumption gives $p_2\ge0$, $0\le b_n\le C/n^2$ for some $C\ge1$, and $B(n)-B(n-1)=-18p_2/n^3+O(n^{-4})$. With $T=1/27-p_2/(3x^2)$ we have $A=27(Q-T)+O(x^{-3})$. Failure of $Q\succeq_3 T$ has a negative leading term with $e\le2$. Thus $A_n\le-\kappa/n^2$ eventually and $a_n=-A_n+B(n)-B(n-1)\ge\kappa/(2n^2)$. Use $K=\kappa/(2C)$. When $Q-T\sim-\epsilon/x^2$ the exact limiting ratio is
$$
\frac{a_n}{\max(b_n,n^{-2})}\longrightarrow
\frac{27\epsilon}{\max(9p_2,1)}>0.
$$
There is no minimum size of ε. A zero second-order gap with an adverse cubic term is outside the claim.

For the full paper threshold,
$A=27(Q-R_P)-(9p_2+2r)/x^3+O(x^{-4})$.
Hence the unshifted comparison in V09 is correct. At $Q=R_P+O(x^{-4})$, $x^3a(x)\to2r-9p_2$, agreeing with $c'=9p_2+2r$ precisely at $p_2=0$. The shifted coefficient even vanishes at $p_2=2/9$, as seen from $4(1+9p_2)^3-27(9p_2)^2=(9p_2-2)^2(36p_2+1)$. At cubic order the uniform obstruction is $a=O(n^{-3})$. The statement that $b/a$ must be unbounded fails for $P\equiv-1/3$, where $b=0$. Also $P=-1/3-(x+1)^{-3}$ has $p_2=0$ and fails the eventual sign assumption while remaining in the strip. The caveats about (II-1) likewise require examination of the lower coefficients when $p_0=-1/4$ or $0$.

### L256–262 — Corollary 4

Take coefficients in $(\overline{\mathbb Q}\cap\mathbb R)(x)$ and initial values in $(\overline{\mathbb Q}\cap\mathbb R)^3$. The comparison is decidable by polynomial arithmetic and real-algebraic sign tests. We have $P\succ_2-1/3$ while (6) fails by the constant term. If the Q test passes, [Thm 3.6(2)](https://arxiv.org/pdf/2611.10920v2#page=7) applies, using Procedure 1, certificate (8) and the parameters of Lemma 5.2. The source takes the space of bounded normalized solutions in (9). If it fails, use the real span H of all ultimately positive initial triples, of dimension at most two by Theorem 1. Every everywhere-positive solution starts in H. Searching from $n=0$ for $f(n)\le0$ therefore halts exactly for
$$
\neg\mathrm{positive}\quad\Longleftrightarrow\quad
(v\notin H)\ \lor\ \neg\mathrm{positive}.
$$
This is the precise disjunction in the paper. Membership in H need never be decided. In particular a positive input in H can run forever. There is no general algorithmic claim for unspecified real numbers. B1 has no bearing on the real-coefficient equivalence of Corollary 2.


## L264–360 — exact recheck and adversarial evidence

The submitted `CLAIMS_SPEC.md` separates algebraic data from proof. [The independent JSON](independent_audit_conj33.json) records the checks. The standard-library implementation reconstructs the entire typed object, including the six initial triples and all polynomials, and compares every field recursively. Prime factorization of monomial labels supplies independent sparse polynomial arithmetic. The two-sided matrix law proves the finite weights for arbitrary length. Extra checks iterate formal feedback through 10 steps and 13 exact rational systems through 67 steps. The series check uses the identically zero third difference of w and its three initial convolution coefficients, with finite checks through degree 400. The rate polynomial, remainder numerators, shifted cubic coefficient and Casoratian identity were compared symbolically. None of this serves as a machine proof of Tonelli, convergence, asymptotic comparison or priority.

### Exact witnesses

All examples have $P=-1/3+1/(x+1)$, $p_1=1$ and $b_n=9/n$. The denominators are positive for $n\ge0$ in the input recurrences. The Q numerators have no nonnegative integer zeros. The first two roots are $53/2,53/18$, and the third discriminant is 85. The independent code tests integer divisors of the constant coefficients as well.

| Example | $a_n$ | Limit of $x(Q-R_P)$ | Outcome |
|---|---|---:|---|
| E1 | $(36n-9)/(n(2n+1))$ | $-2/3$ | fails |
| E2 | $(-108n-9)/(n(18n+1))$ | $2/9$ | passes |
| E3 | $(-8n-9)/(n(n+1)^2)$ | $0$ | passes, $x^2(Q-R_P)\to8/27$ and $A=-1/(x+1)^2$ |

For E1, $a-b=18(n-1)/(n(2n+1))$ and $a-1/n^2=(36n^2-11n-1)/(n^2(2n+1))$. In $m=n-1$ the reduced primitive numerator lists are $[0,1]$ and $[24,61,36]$. The denominators are positive for $n\ge1$, giving $\Lambda=K=1$, including equality in the first comparison at $n=1$.

An integer fundamental matrix with common row denominators evaluates all 300 terms per orbit and checks the full sign-change arrays, counting transitions to or from zero. A dash below denotes null.

| Initial triple | Changes | Negative terms | First negative V during positive prefix from 1 | First subsequent negative g |
|---|---:|---:|---:|---:|
| (1,1,1) | 30 | 148 | 1 | 3 |
| (1,0,0) | 31 | 148 | — | — |
| (0,1,0) | 33 | 148 | 1 | 6 |
| (0,0,1) | 31 | 149 | — | — |
| (1,2,3) | 30 | 149 | 1 | 6 |
| (3,−1,2) | 32 | 151 | — | — |

Total changes are 187. The g-scale unit Casoratian starts at 27 and all 297 updates $0\le n\le296$ hold, with exactly 27 sign flips at $n=0,\ldots,26$. I separately extended the six trajectories to index 6000 by [integer rescaling](e1_prefix.py). The [observed final nine gaps](e1_prefix.json) for each are 27 or 28. This checks the numerical observation at L284. The phase heuristic and the outcome of any preexisting float run are outside the proof.

### Boundary probes

* For $t=x+10^8$, $d=1,2$ the code takes $B=9p/t^d$, $27Q=1-9p/t^d+27c/t^e+27h/t^{d+1}$, $1\le e\le d+1$. It compares with the **unshifted** target in x and computes $b=B(x-1)$. A uniform absolute bound gives $Q>0$ on all of $\mathbb N$. Parameters include $p=10^{-18},1/9,2/9,10^6$, $c=0,\pm10^{-28},\pm1$, and $h=0,\pm10^5$. Leading coefficients after clearing positive denominators decide the eventual inequalities. All 24 failures among 120 II-2 cases and all 48 among 180 II-3 cases satisfied both lower bounds. All complementary controls were consistent.
* For $t=n+s$, $b=L/t^d,\ a=\epsilon/t^d$, use $B(x)=L/(x+s+1)^d$ and $27Q=1-(L+\epsilon)/(x+s)^d$. Choose $s>L+\epsilon$. For $n\ge s$ one can take $K=\epsilon/\max(1,L,2^d)$. This family includes $L=0$ and ratios as small as $10^{-27}$. Of 120 exact initial-state trials, 40 stayed positive through index 110 despite negative V after the first step. The kernel proof excludes perpetual positivity on that same tail. Fourteen further cases cover negative, divergent, vanishing and interior limits.
* For a check against overclaiming, take $B=1/(x+10)$ and $27Q=1-(1-\rho)^3-\rho B$ with $\rho=1/100,1/2,99/100$. Then $Q>0$, $a\to(1-\rho)^3>0$ and $g_n=\rho^n$ is everywhere positive. Failure of the II-2 comparison is compatible with individual positive solutions. Conversely $B=9/(x+10),\ 27Q=1-B$ admits $g=1$ and passes the quasi-order test.

### Integrity, arithmetic and adversarial probes

The [original integrity log](runs/integrity.txt) covers all ten files. The SHA-256 digest of the original manifest is `43ed53651ef0b2b63b20cca92085fe0d3c01473aca39d8f8578b4b42bec076af`. The final patched manifest is `5a4e62d16f9717247100b2297178dff2ed0d27f92a04b9f45e209b19a12a27a5`. The unchanged certificate digest is `ddf932de05e311d1cbf0a6818ae96f3f462df9bf5b13a059cf6e6f30f614c710`. Rebuilding via the untrusted builder on a writable copy reproduced the exact bytes.

On Python 3.14.8 the original [shell report](runs/original_R4.json) and [final patched shell report](runs/final_R4.json) were each byte-identical to the supplied R4.json. All nine runs per copy returned 0 with empty stderr. The [independent mode comparison](audit_R4.json) additionally compares actual stdout bytes for all four scripts in all three modes. An independent negative control with the leading B coefficient changed from 9 to 8 was rejected under optimization. Independent output SHA-256 is `55ad632b685798add1acfeb09ba67cfcba356cf0ca337a1b6b211bce7aefcd6b`. The original and patched versions each produced 12 main checks, 103 rechecks and 681 of 681 killed mutants with zero harness crashes. The separate historical 25 corruptions mentioned at L334 have no bundled transcript.

The [probe suite](adversarial_probe_conj33.py) uses subprocesses against writable copies. The AST inspection of both candidate checkers, the mutation harness and the new verifier found zero float/complex literals, inexact constructors tested, true divisions, bare asserts and unmanaged opens. Rational validation uses `re.fullmatch`. The builder alone has `num / den` at L172 with Fraction operands. This is exact, and the builder is outside the trusted replay. Deliberately malformed strings in the mutation harness include float syntax. AST checking covers the executable arithmetic of the inspected files, with no claim about internal Python library objects. Source mutations with an assert, float literal or division in unused code were rejected even under `-O`.

| CLI suite | Valid controls | Unexpected accepts | Unclean errors | Expected clean rejections observed |
|---|---:|---:|---:|---:|
| [Original](adversarial_probe_conj33.json) main | 3 | 8 | 1 | 48 |
| Original recheck | 3 | 16 | 1 | 40 |
| [Patched](adversarial_probe_patched.json) main | 3 | 0 | 0 | 57 |
| Patched recheck | 3 | 0 | 0 | 57 |

Counts are per 60 cases. The policy here is fixed-snapshot reproduction. Stronger test depths, equivalent objects, or updated valid examples can pass mathematical consistency checks while failing that policy.

* Both originals correctly rejected terminal newlines in rational strings, sign or whitespace tricks, Unicode digits, booleans used as integers, integers used as flags, decoded duplicate keys, lone or malformed surrogates, raw invalid UTF-8, noninteger numbers and ordinary wrong coefficients. A **valid** surrogate pair in a changed role was accepted only by the original rechecker. This is a missing role check.
* `independent_recheck.py` L914, 926–945, 966, 985–1007 and 1491ff validate types but leave the target, roles, protocol metadata or run selection flexible. The wrong v1 and II-3 labels both reported 103 checks. Replacing all six runs with one zero triple and its exact statistics reported 78 checks. It also accepted reordering of polynomial terms and a common factor $x-1$ in E2's P. Rational-function equivalence after cancellation explains the latter. It fails the fixed coefficient representation.
* `verify_wave2_exact.py` L687–699, 867–919 and 1043–1077 allow higher depths, a different E2 with $Q=(18x-26)/(486x+27)$, its corresponding a and limit $5/18$, and $K=1/2$ with primitive list $[51,124,72]$. These are consistent alternative witnesses. Both scripts accepted deleting two runs, scaling an initial triple, padding a primitive list and inserting a removable factor in a closed form. These acceptances weaken reproducibility. No incorrect polynomial identity was accepted in these tests.
* The patch keeps the independent derivations and adds checks on fixed parameters, example inputs, reduced fractions, roles, ordered runs and bounded parsing. The protocol accepts JSON reformatting and equivalent key escapes. Neither math checker authenticates the accompanying prose. The audit wrapper separately pins the manifest and checks all listed bytes. It tests changing the report alone and changing its manifest entry as well. The digest must be trusted independently of the copy.


## L361–385 and PRIOR_ART_WAVE2 — novelty review

**N1_provisional** under the snapshot's bounded-search definition. The specific contribution supported here is the use of the shifted decreasing functional, bounded positive kernel window and volume comparison to prove necessity in **all** of (II-2), especially $\lim Q=1/27$ with a strictly adverse $x^{-1}$ coefficient. I found no published theorem or prior claim in the sources checked that already supplies this result. No inference of absolute priority follows.

I searched by identifier, author, title, “Conjecture 3.3”, “robustly ultimately positive”, multiple dominant roots, holonomic positivity, Kneser/property A, third-order oscillation, quasi-adjoints, negative middle terms and the named authors. Web and scholarly searches were supplemented by public issue queries limited to the cited project. [Issue 3904](https://github.com/1337isnot1337/solved-conjectures/issues/3904) concerns witnesses for Example 3.7. Queries for Hagihara and the arXiv ID each returned that issue. A generic conjecture-number search also returned unrelated issues. The unrelated problem triage in PRIOR_ART is immaterial to the present priority assessment.

| Source checked | Relevance and limit |
|---|---|
| [Hagihara v2, pp. 3, 5–7, 18](https://arxiv.org/pdf/2611.10920v2#page=6) | Supplies sufficiency, the definition, an earlier exceptional-space argument and the conjectured extension. The case split and threshold are already in this paper. The author identifies the missing implication. |
| [Cecchi, Došlá and Marini, 1997](https://doi.org/10.1007/BF01783478) | Classical properties A and B and Kneser behavior for differential equations. The discrete shifted three-step recurrence and its coefficient test would require a separate derivation. |
| [Parhi and Tripathy, 2002, §§2–3](https://www.researchgate.net/publication/233135338_On_the_Behaviour_of_Solutions_of_a_Class_of_Third_Order_Difference_Equations) | Their convention is $(r_n,q_n,p_n)=(-1,-P_n,-Q_n)$. At the hard boundary the signs are $(-,+,-)$. The variable-coefficient Thms 3.1–3.2 use $p_n>0$, 3.4 uses all negative, 3.5 uses $r_n>0$. A constant-coefficient classification cannot resolve a splitting of order $1/n$. |
| [Parhi and Panda, 2008, §§3–4](https://emis.de/ft/45723) and [Parhi, 2011, abstract](https://doi.org/10.1016/j.camwa.2011.09.029) | The all-oscillation criteria and special reduction (15) give different hypotheses or conclusions. Equation (15) admits the constant solution. In the normalized f equation that would require $P+Q=0$, which fails near the triple root. The 2011 abstract describes sufficient conditions for nonoscillation of all solutions. I could not check that full text. |
| [Došlá and Kobza, 2006, (E), (1.1), Cor. 4.5](https://doi.org/10.1155/ADE/2006/65652) and [their 2004 paper](https://faculty.kfupm.edu.sa/math/akca/papers/dosla.pdf) | Positive nested quasi-differences with shifted zeroth-order terms, Kneser solutions, adjoints and oscillatory bases are close precedents. Equation (1.1) also records Smith's related shifted trinomial. There is no demonstrated reduction here giving the full threshold and span assertion. A basis with two oscillatory vectors alone cannot preclude a different, entirely positive basis. |
| [Smith, 1992, equation (E)](https://doi.org/10.1216/rmjm/1181072673) | Uses a shifted $\Delta U_{n+2}$ and $U_{n+2}$, sign and divergent-sum conditions, and an energy argument. Existence of an oscillatory solution is weaker than the needed obstruction. |
| [Benoit, Joldes and Mezzarobba, §3.1, Thm 3.3](https://marc.mezzarobba.net/ecrits/BenoitJoldesMezzarobba_UnifApprox_v2_2017.pdf#page=12) | General Birkhoff–Trjitzinsky theory gives asymptotic bases. Extracting the particular branches, applying them to initial-data positivity and treating ties would still require work. Formal asymptotics in PRIOR_ART are heuristic evidence only. |

A simple illustration of the basis distinction is the span of $2^n,(-1)^n,(-1/2)^n$. Adding the first vector to each of the last two produces three independent ultimately positive vectors. Also, for eventual $Q<0$ the exclusion of a positive tail follows directly from a second-order comparison. Indeed $P<-1/4-\eta$ eventually for some $\eta>0$. Positive ratios $r_n=f_{n+1}/f_n$ would obey $r_{n+2}\le1-(1/4+\eta)/r_{n+1}$, hence eventually $0<r_n<1$ and $r_{n+2}-r_{n+1}\le-\eta$. This arm alone warrants no strong novelty claim. Corollary 4 is a short consequence anticipated on p. 7. Older works cited indirectly, particularly Smith's 1988 quasi-adjoint paper, were not exhaustively inspected. Search coverage, unindexed work and alternative transformations remain limitations.

## Reproduction

From the designated working directory, use Bash and Python 3.14.8 for direct comparison to the supplied transcripts. The commands below use fresh directories under this workspace. Running the candidate shell script rewrites the copy's R4.json, so let it finish before checking the copied manifest.

```bash
set -eu
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
W="$PWD"
export TMPDIR="$W"
S=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hagihara_conj33_blinded_r1
D=$(mktemp -d "$W/replay.XXXXXXXX")
(cd "$S" && sha256sum -c SHA256SUMS && sha256sum SHA256SUMS)
cp -R "$S" "$D/base"
cp -R "$S" "$D/fixed"
chmod -R u+w "$D/base" "$D/fixed"
patch --batch --fuzz=0 -p1 -d "$D/fixed" < candidate_hardening.patch
for k in base fixed
do
  (cd "$D/$k" && sha256sum -c SHA256SUMS)
  bash "$D/$k/run_R4.sh" > "$D/$k.json" 2> "$D/$k.err"
  test ! -s "$D/$k.err"
  cmp "$S/R4.json" "$D/$k.json"
  (cd "$D/$k" && sha256sum -c SHA256SUMS)
done
python3 -I -B -W error "$D/base/build_cert.py" "$D/built.json"
cmp "$D/built.json" "$S/cert/wave2_certificate.json"
python3 -I -B independent_audit_conj33.py "$D/base/cert/wave2_certificate.json" > "$D/independent.json"
cmp "$D/independent.json" independent_audit_conj33.json
python3 -I -B adversarial_probe_conj33.py "$D/base" --r4 > "$D/parity.json"
cmp "$D/parity.json" audit_R4.json
python3 -I -B adversarial_probe_conj33.py "$D/base" > "$D/original_probes.json"
python3 -I -B adversarial_probe_conj33.py "$D/fixed" --strict > "$D/fixed_probes.json"
python3 -I -B -W error e1_prefix.py > "$D/extended.json"
cmp "$D/extended.json" e1_prefix.json
```

The wrapper's `--r4` mode also writes `independent_audit_conj33.json` and compares the three byte streams per script. Default probe mode records original anomalies without failing for their presence. Strict mode requires clean results. The patch SHA-256 is `7de6c1c4f8d7e365d54516f1888edea6f404851af19f61428ce011baa2633a0b`. The finite artifacts are reproducibility evidence. The mathematical conclusion rests on the proof above.

