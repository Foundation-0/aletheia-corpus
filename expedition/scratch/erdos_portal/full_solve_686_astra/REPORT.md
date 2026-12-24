# Erdős #686 • square multipliers and the case 4

**Status on 18 December 2026 — PARTIAL_UNSOLVED.**

Put \(F_k(t)=\prod_{i=1}^k(t+i)\). The question is whether every integer \(N\ge2\) admits
\(F_k(m)=N F_k(n)\) with integers \(n\ge0,\ k\ge2,\ m\ge n+k\).

## What is proved here

Suppose \(N=4\) has a representation. Put \(X=2m+k+1,\ Y=2n+k+1,\ D=m-n\).

* **At every length**, \(D\) must have at least two distinct prime factors. The proof is in [Gap.md](Gap.md), with its [valuation lemmas](odd/PrimePowers.md) and [large-length estimate](odd/Sharper.md). It uses a finite test of harmonic sums modulo powers of each candidate prime. There is no bound on \(m,n,k\) in this conclusion.
* **Every even length from 2 through 200 is impossible**, with no size restriction on the blocks.
* **For all lengths 2 through 200**, one must have \(Y>2^{1024}\). At odd lengths in this range every factor of both blocks must itself have at least two distinct prime divisors. Indeed, [PrimePowers.md](odd/PrimePowers.md) shows that any prime-power factor would give \(n+k<50(k-1)^2 32^{k-1}\), hence \(Y<2^{1024}\) for \(k\le200\). A factor 1 is already impossible by the lower bound on \(Y\).
* Separately, for any fixed even \(k\ge4\), a polynomial identity \(F_k(M)=T^2F_k(L)\ne0\) over \(\mathbb C[t]\) cannot have nonconstant polynomial \(T\). For every fixed \(k\ge3\) a nonconstant monomial multiplier is impossible. See [Polynomial.md](square/Polynomial.md). These results concern families of identities, leaving individual integer points open.

The proofs of the first three statements use the exact finite computations below. The appendices are reproduced in full below. Their notation is local to each proof. These results neither exclude 4 at all lengths nor give a construction for every square.

The reason prime powers can be handled at unbounded lengths is that if \(D=p^r\) is large, a unique factor of the lower block absorbs almost the entire power of \(p\). Its location relative to the two ends determines a difference of harmonic sums. The size of the ratio predicts the sum of the two distances, and the equation modulo powers of \(p\) restricts their base-\(p\) digits. The resulting list of possible digit prefixes becomes empty at a finite depth. Appendix A proves that the test covers all prime powers.

## 1. Prior art and starting point

The [teorth data](https://github.com/teorth/erdosproblems/blob/d8fd724e7fc0a9a1712ab776acab1f4743a0c26a/data/problems.yaml) at local commit `d8fd724` mark 686 open. I retrieved the [problem](https://www.erdosproblems.com/686), [discussion](https://www.erdosproblems.com/forum/thread/686) and [claims](https://www.erdosproblems.com/forum/thread/686/proof-claims) directly on 18 December 2026. The thread contained 37 comments, zero proof claims and zero expositions. Copies are in [evidence](evidence/). Checks of [humanfia/math](https://github.com/humanfia/math/tree/c037b16badc8e16c837b85910d387ff23b7449fc/erdos), [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/efb850ac97d80e895b3fca0b049ac4c741463e55) and [0thernes](https://github.com/0thernes), including the [research archive](https://github.com/0thernes/0thernes-research-archive/tree/858d82db19fe60556b0f1f3e5678366b8719a351) and [mega-atlas](https://github.com/0thernes/unsolved-problems-mega-atlas/tree/fb559fb04b38191077a479342708c0f78d616719), found no complete solution of the positive-factor problem. This is a dated search result, with no claim of exhaustive coverage of all literature. The [negative-index proposal](https://github.com/neelsomani/gpt-erdos/blob/main/data/solutions/686/candidate_solution.md) uses inadmissible factors.

I used the [prior brief](../../BRIEF_full_solve_686_opus.md), [prior directory](../full_solve_686/) and the corresponding local survey and discussion records. The [nonsquare Pell argument](https://github.com/google-deepmind/formal-conjectures/pull/2398) and the square \(k=2\) divisor test from the prior investigation leave the squares as the issue. The identities \(F_3(25)=9F_3(11)\) and \(F_3(13)=16F_3(4)\) prevent treating failure at length two as final. For 4 at length two, \((2Y-X)(2Y+X)=3\) is impossible. See also the [three-term study](https://isitsolved.com/journal/2611.00572/three-term-products-in-erdos-686-realize-only-two-square). The estimates below do not require its conclusions.

The even-length approach builds on the centered square-root argument in the discussion by Vjeko Kovač and IRAMBONA and the prior session's explicit certificates. The earlier [length-18 run](../full_solve_686/evenk/run_k18.log) was interrupted. The new enumeration works in logarithmically many ranges of the denominator. For context, Yi Yu's [superpolynomial gap preprint](https://aixiv.online/abs/2612.01971) would exclude polynomially bounded gaps for sufficiently large lengths at each fixed ratio. The proof here needs explicit estimates at specified lengths and does not invoke that preprint.

## 2. Centered estimates

Take \(N=4\), write \(\alpha=4^{1/k}\), \(w=(k-1)^2\), and let \(u_i=(2i-k-1)^2\) for \(1\le i\le k\). Pairing the offsets of opposite sign gives
\[
 16=\prod_{i=1}^k\frac{X^2-u_i}{Y^2-u_i}.
\]
The quotient increases in \(u_i\), and at least one \(u_i>0\). Therefore
\[
 X^k<4Y^k,\qquad
 16(Y^2-w)^k\le (X^2-w)^k.
\]
Since \(X-Y\ge2k\) and \((1+2/k)^k\ge4\) by the first three binomial terms, \(Y>k^2\).

Put
\[
 C=\frac{k^2-1}{6}(\alpha-\alpha^{-1}),\qquad E=Y(\alpha Y-X).
\]
We will use the narrow interval
\[
 C\le E\le\frac C{1-w/Y^2}<k/2,\qquad E-C<2k^3/Y^2. \tag{1}
\]

For the lower bound let \(\theta=(\alpha^2Y^2-X^2)/(\alpha^2-1)\), so \(0<\theta\le w\). Put \(c=1-\alpha^{-2}\). Taking logarithms of the product after dividing each factor by \(\alpha^2\) gives
\[
 0=\sum_i\log\!\left(1+\frac{c(u_i-\theta)}{Y^2-u_i}\right)
 = c\sum_i(u_i-\theta)\int_0^1
 \frac{dt}{Y^2-u_i+tc(u_i-\theta)}.
\]
The positive integral weights increase with \(u_i\). Thus \(\theta\) is a weighted mean at least as large as the ordinary mean \((k^2-1)/3\), by summing \((u_i-u_j)(w_i-w_j)\ge0\) for the weights \(w_i\). Now \(E=(\alpha^2-1)\theta/(\alpha+X/Y)\ge C\).

For the upper bound, factoring out \(X^2/Y^2\) in each quotient gives
\[
 2k\log(\alpha Y/X)
 =\sum_i\log\!\left(1+\frac{u_i(1-Y^2/X^2)}{Y^2-u_i}\right)
 \le\frac{k(k^2-1)(1-\alpha^{-2})}{3(Y^2-w)} .
\]
Apply \(1-z\le-\log z\) at \(z=X/(\alpha Y)\). This proves \(E\le C/(1-w/Y^2)\). Convexity of \(4^t-4^{-t}\) on \([0,1/2]\) gives \(\alpha-\alpha^{-1}\le3/k\) by the chord bound. Since \(w/Y^2<1/k^2\), the strict upper bound follows. Also \(E-C\le E w/Y^2<2k^3/Y^2\).

## 3. Why the finite height suffices at even lengths

Let \(k=2h\le200\) and \(H(Z)=\prod_{j=1,3,\ldots,k-1}(Z^2-j^2)\). Then \(H(X)=4H(Y)\), with both values positive. At infinity write
\[
 \sqrt{H(Z)}=Z^h\sum_{r\ge0}a_rZ^{-2r},
 \qquad P(Z)=2^h\sum_{2r\le h} a_rZ^{h-2r}.
\]
The square root is positive for \(Z>k\). We have \(4^r a_r\in\mathbb Z\), since \(4^r\binom{1/2}{r}=(-1)^{r-1}2\binom{2r-2}{r-1}/r\) for \(r\ge1\), twice a signed Catalan number. Thus \(P\) has integer coefficients. Moreover \(\sum_r |a_r|k^{-2r}\le2^h\), by multiplying the absolute coefficient sums of the individual square roots. Each is at most 2 by the signs of the expansion of \(\sqrt{1-t}\) for \(0\le t<1\).

For \(Z\ge 2^{1024}\), the omitted powers start at \(2r=h+1\) or \(h+2\), so
\[
 |P(Z)-2^h\sqrt{H(Z)}|\le4^h k^{h+2}/Z<2^{-8}
\]
using \(h\le100\) and \(k<256\). If \(Y\ge2^{1024}\), the integer \(P(X)-2P(Y)\) must vanish.

Now \(R=P^2-4^h H\) is nonzero since \(H\) has simple roots. Its degree \(e\) is at most \(h-1\) by the omitted powers, and every exponent is even. The sum of the absolute coefficients of \(P\) is at most \(4^h k^h\) by the same absolute sum bound. That of \(H\) is at most \((2k^2)^h\). Thus the sum for \(R\) is at most \(2(4k)^{2h}\). If \(r_e\) is its leading coefficient then \(|r_e|\ge1\) and
\[
 |R(Z)/Z^e-r_e|\le2(4k)^{2h}/Z^2<1/4
\]
throughout the stated range, including the constant case. Consequently
\[
 |R(X)/R(Y)|\le(5/3)(X/Y)^e<10/3,
\]
since \(\alpha^h=2\). This contradicts \(R(X)=4R(Y)\). The estimates are uniform over the stated finite range of lengths.

## 4. Exact finite enumeration

Set \(B=2^{1024}\). Both programs test \(2\le k\le200,\ k^2<Y\le B\), including nonprimitive pairs. They enforce \(X\equiv Y\equiv k+1\bmod2\) and \(X\ge Y+2k\) before accepting any witness. All roots used in bounds are isolated by integer powers. For a scale \(M\), the stored \(L\) satisfies \(L^k\le4M^k<(L+1)^k\).

### A. Scaled lattice enumeration

[oracle_a.py](oracle_a.py) takes \(M=2^{2176}\) and writes \(z=LY-MX\). The pairs \((Y,z)\) run through the lattice with basis \((1,L-M),(0,M)\). Put
\[
 J=\left\lfloor\frac{(k^2-1)(L^2-M^2)}{6L}\right\rfloor.
\]
Then \(J\le MC<J+1+k^2\) since the derivative of \((k^2-1)(x-1/x)/6\) is less than \(k^2\) for \(x\ge1\). Also \(0\le ME-Yz<B^2\) by the choice of the root bracket.

On \(H=2^i\le Y<2H\), (1) implies
\[
 A=J-1-B^2\ \le Yz\le\
 U=J+k^2+2+\left\lfloor2k^3M/H^2\right\rfloor .
\]
The program checks \(A>0\). Thus it suffices to enumerate the rectangle \(\lfloor A/(2H)\rfloor\le z\le\lfloor U/H\rfloor\) with the stated \(Y\) bounds, intersecting the end intervals with \(k^2<Y\le B\).

For speed, the program reduces a basis by signed swaps and integer shears. These preserve the lattice. For the resulting columns \((a,b),(c,d)\) it checks \(a>0,\ ad-bc=M\). For a point with coefficients \(u,v\), \(vM=az-bY\), so the corners of the rectangle bound \(v\). For each integer \(v\), the two coordinate intervals give integer lower and upper bounds on \(u\) by division, reversing inequalities when \(b<0\) and checking the constant coordinate separately when \(b=0\). This covers every point regardless of the quality of reduction. Recheck the product interval, recover \(X=(LY-z)/M\), and test the original equation by pairing opposite factors.

The [A log](validation/a_base.log) counts 2,344,788 points after testing the parity of \(Y\). Six satisfy the narrow product interval. Two also pass the second parity and disjointness tests, namely \((k,m,n)=(8,71,59),(172,35043,34761)\). Both fail the full product test.

### B. Continued fractions and modular products

[oracle_b.py](oracle_b.py) handles \(k=2\) directly and takes \(M=2^{2112}\) thereafter. For consecutive convergents \(r/s,p/q\) of \(L/M\), let \(q'=h q+s\) be the next denominator. Use the cell \(q\le Y<q'\). The code checks that the cells cover the required interval without a gap. The Euclidean recurrence gives \(e=ps-rq=\pm1\) and \(|p-qL/M|\le1/q'\). Indeed \(L/M=(pt+r)/(qt+s)\) with the next complete quotient \(t\ge h\).

Write \(j=pY-qX\). Since \(0\le(\alpha-L/M)qY<2^{-64}\), inequality (1) gives
\[
 -1-2^{-64}<j<1+kq/(2Y).
\]
Thus \(-1\le j\le\lceil k/2\rceil\), and for \(j\ge2\) one has \(2(j-1)\lfloor Y/q\rfloor\le k-1\). Every possible point has the exact form
\[
 (X,Y)=a(p,q)+e j(r,s).
\]
Here \(a=e(sX-rY)\). The required parities determine \(a,j\) modulo 2. For each \(j\), the cell, the global range and the floor bound determine an interval of possible \(a\). B first tests the product equality modulo 65521 using a residue table. Division by two in recovering the offsets is valid modulo this odd integer. It then evaluates the full ordinary products for every survivor.

The [B log](validation/b_base.log) records 117,468 cells, 3,355,253 candidates, 59 full checks and zero solutions. The differing intermediate counts are expected because the two programs enumerate different supersets.

## 5. Verification and scope

Run the following commands from this directory.

```bash
bash run_checks.sh
bash run_gap.sh
cd lean
lake build
lake env leanchecker --fresh -v Strip
```

The Python pairs use no shared implementation code. The scripts enforce a timeout on each invocation and compare output byte for byte under `-I -B`, `-I -O -B` and `-I -B -W error`. See the [height parity record](validation/parity.txt) and [gap parity record](validation/gap-parity.txt). There are 42 and 57 negative controls for the height checks, and 145 and 44 residue mutations for the harmonic checks. The total is 288 per mode. These are tests of the implementations. The justification of completeness comes from the mathematical reductions.

[Strip.lean](lean/Strip.lean) defines the consecutive product recursively. For arbitrary \(k\ge2\) and admissible offsets, it proves \(X^k<NY^k\) and \(N^2(Y^2-w)^k\le(X^2-w)^k\) from the ratio equation. It also proves \(Y>k^2\) for 4. Lean 4.37.1 [built](lean/build.log) and [replayed](lean/replay.log) these reductions with only the standard axioms and zero proof placeholders. The logarithmic estimates, polynomial expansions, prime-power argument and computational exclusions are outside this formalization.

## 6. What remains

The gap proof uses that one prime power accounts for all of \(D\), which bounds a coefficient in its harmonic congruence. For a general \(D\), different primes can select different indices, and the remaining cofactor invalidates that bound. The square-root expansion also has a length-dependent cutoff and has half-integral exponents for odd \(k\). For instance, the arguments here leave \(k=5,\ Y>2^{1024}\) and gaps with at least two prime divisors unsettled. They also leave lengths above 200 with such gaps. The polynomial obstruction does not cover variable-length constructions. No unrestricted counterexample or construction for all squares follows.

---

## Appendix A • No prime-power gap at any length for the multiplier 4

Write \(F(t)=\prod_{i=1}^k(t+i)\). Let \(k\ge2\), \(m,n\ge0\) be integers with \(D=m-n\ge k\), and \(F(m)=4F(n)\). Write \(\lambda=\log4\), so \(4/3<\lambda<7/5\) by the series in §6.

**Theorem.** The integer \(D\) has at least two distinct prime divisors.

### 1. Gap estimates

The geometric mean of the factor ratios lies strictly between their extremes, so
\(n+1<D/(e^{\lambda/k}-1)<n+k\).
Since \(1/x-1\le1/(e^x-1)<1/x\) for \(x>0\), for \(k\ge201\) this gives
\(n+1>D(k/\lambda-1)-k>7Dk/10\).

We claim
\[
 F(n)\,k!/\operatorname{lcm}(1,\ldots,k)
 \quad\Bigm|\quad\prod_{|t|<k}(D+t).
\]
For each prime power \(p^b,\ b\ge1\), let \(A,B,C\) count its multiples in the lower block, upper block and the difference interval on the right. Taking differences yields \(C\ge A+B-1\) if both counts are positive. Otherwise the same holds since \(|A-B|\le1\). Sum up to the highest exponent \(E\) occurring in either block for this prime, or 0 if absent. This gives at least \(v_pF(n)+v_pF(m)-E\) on the right. In the block attaining \(E\), subtract one at each of the \(E\) levels. The remainder is at least \(\sum_{p^b\le k}(\lfloor k/p^b\rfloor-1)\). The other block has valuation at least \(v_pF(n)\). This proves divisibility.

The right side is at most \(D^{2k-1}\) by pairing. Use \(\operatorname{lcm}(1,\ldots,k)\le4^k\) (see [PrimePowers.md](odd/PrimePowers.md)), \(k!\ge(k/e)^k\) by integration, and \(e<11/4\) by its series. Thus
\[
 D^{2k-1}>\left(\frac{7Dk^2}{40e}\right)^k,\qquad D>k^2/16. \tag{1}
\]
For \(k\ge10^9\) we also use \(D>11k^2/100\) from [Sharper.md](odd/Sharper.md) for two specific triples.

### 2. The distinguished index

Suppose \(D=p^r\), \(r\ge1\). For \(k=2\) use the direct exclusion. For \(3\le k\le200\), [PrimePowers.md](odd/PrimePowers.md) gives \(D<9k(k-1)\). Then \(n+1<Dk/\lambda\) puts \(2n+k+1<2^{1024}\), excluded by the search in [REPORT.md](REPORT.md). Henceforth \(k\ge201\).

Set
\[
 \ell=\lfloor\log_p(k-1)\rfloor,\quad T=p^\ell,\quad Q=D/T,\quad
 c=v_p(4),\quad s=v_p(3),\quad w=p^{c-s}.
\]
Then \(T<k\le pT\) and \(D>3T\), so \(r-s>\ell\). Some \(z=n+i\) has valuation at least \(r-s\). Otherwise every ratio \(1+D/(n+j)\) is 1 modulo \(p^{s+1}\), contradicting their product 4. The index is unique since \(p^{r-s}>k-1\). All congruences of rationals use the valuation of the difference.

Write \(z=uD\) with \(u\) rational. For \(j\ne i\), \(v_p(n+j)=v_p(j-i)\le\ell\), so
\[
 R=\prod_{j\ne i}(1+D/(n+j))\equiv1\pmod Q,\qquad 3u-1=4u(1-1/R).
\]
Since \(v_p(u)\ge-s\) and its denominator is a power of \(p\), this gives
\(3u-1=a w Q\) for an integer \(a\). In particular \(u\) is integral for \(p\ne3\). From §1, \(|u-1/(e^{\lambda/k}-1)|<k/D<16/k\). Hence
\[
 2k<3u-1<9k/4. \tag{2}
\]
Indeed the lower estimate is \(3k/\lambda-4-48/k\), and the upper is \(3k/\lambda-1+48/k\). Thus \(a>0\). More precisely,
\[
 |k-\lambda(u+1/2)|<25/k. \tag{3}
\]
For \(0<x<1\), we have \(0\le1/(e^x-1)-1/x+1/2\le x/2\). Its numerator over \(2x(e^x-1)\) is \((x-2)e^x+x+2=\sum_{j\ge3}(j-2)x^j/j!\), between 0 and \(x^2(e^x-1)\) coefficientwise. Take \(x=\lambda/k\) and use \(\lambda(16+\lambda/2)<25\).

### 3. A harmonic congruence

Put \(b=r-\ell-s>0\) and \(H_n=\sum_{j=1}^n1/j\), with \(H_0=0\). We claim
\[
 T(H_{k-i}-H_{i-1})\equiv3aw/4\pmod {p^b}. \tag{4}
\]
Indeed, for a nonzero offset \(v=j-i\), we have \(v_p(z/v)\ge b\), and \(T/v\) is integral at \(p\). Therefore
\[
 \frac{1-1/R}{Q}\equiv
 \sum_{j\ne i}\frac{T}{z+j-i}
 \equiv T(H_{k-i}-H_{i-1})\pmod{p^b}.
\]
The first congruence follows by multiplying the factors of \(R\) modulo \(Q^2\) and using \(R\equiv1\bmod Q\). The left side times \(4u/w\) is \(a\). Since \(3u=1+awQ\), this multiplier is congruent to the unit \(4/(3w)\) modulo \(p^b\), including at 2 and 3. This proves (4).

For \(1\le h\le\min(b,\ell+1)\) let \(V=p^{\ell-h+1}\) and put
\[
 l_h=\lfloor(i-1)/V\rfloor,\qquad t_h=\lfloor(k-i)/V\rfloor.
\]
Only multiples of \(V\) contribute to (4) modulo \(p^h\). Consequently
\[
 p^{h-1}(H_{t_h}-H_{l_h})\equiv3aw/4\pmod{p^h}. \tag{5}
\]
Both indices are below \(p^h\). From one level to the next, each index acquires one new base-\(p\) digit on the right, starting with two zeros at level 0.

### 4. Finitely many triples

Write \(j=r-2\ell,\ g=p^j=D/T^2\), so \(Q=gT\). By (1) and (2),
\[
 g>1/16,\qquad a^2w^2g=(3u-1)^2/D<81,\qquad
 2<awg<9p/4. \tag{6}
\]
Thus \(-3\le j\le9,\ 1\le a\le108\), using \(1/3\le w\le4\). For \(p\ne3\), \(3\mid1+awQ\) forces \(3\nmid a\) and if \(p\equiv1\bmod3\) then \(a\equiv2\bmod3\).

In fact \(p\le79\). Otherwise \(p\ge83,\ w=1\), and (6) forces \(j=0\). Hence \(T=Q>k/4\) by (1), and \(3\le a\le8\) by (2). In (5) take \(h=1\). Since \(l_1+t_1\le3\),
\[
 9a\equiv12(H_{t_1}-H_{l_1})\in\{0,\pm6,\pm12,\pm18,\pm22\}\pmod p.
\]
The positive difference is at most 94. For even \(a\) it is even and too small for an even multiple of \(p\). For odd \(a\) it is at most 85, with 83 absent (for \(a=7\) this would require \(-20\)). This excludes every \(p\ge83\).

### 5. Handling unbounded exponents

For \(\ell<76\) each triple has only finitely many \(D=T^2g\) and \(z=D(1+awgT)/3\) to test. Discard nonintegral anchors \(z\). Use (3) to list lengths and test \(z-k\le n\le z-1\) with \(n\ge0\).

For \(\ell\ge76\), put \(K=\lambda awg/3\). Since \(u+1/2=awgT/3+5/6\), (3) gives
\[
 |k/T-K|<3/p^{76},\qquad |(k-1)/T-K|<3/p^{76}. \tag{7}
\]
Drop triples inconsistent with \(1<k/T\le p\). In the two cases \((p,j,a)=(11,1,2),(3,-1,40)\), direct substitution gives
\(g<(11/100)(K-3/p^{76})^2\), contrary to §1 since \(k>T\ge2^{76}\). The remaining cases use (5). Here \(b=\ell+j-s\ge72\), so all levels through 55 are valid.

At each level, try the \(p\) possible next digits of each index, retaining only pairs satisfying (5) and the following sum test. The sum \(l_h+t_h\) is either \(\lfloor(k-1)/V\rfloor\) or one less. The same assertion holds with \(k/V\), because the two original remainders sum to at most \(2V-2\). In both versions bound the floor by multiplying (7) by \(p^{h-1}\) and rounding down at both endpoints. Every genuine solution therefore has a surviving pair at **every** level. The two calculations below exhaust the pairs by level 53. This proves the theorem, conditional only on the stated finite arithmetic checks, which are included and have been run.

### 6. Reproducing the finite checks

Both programs enclose \(\log4=4\sum_{i\ge1,\ i\ {\rm odd}}1/(i3^i)\) by truncation before an odd index \(J\), adding \(5/3^J\) for the upper bound by geometric comparison.

* [gap_a.py](gap_a.py) uses \(J=601\) and the mod-3 filters in §4. It finds 171 triples, with 13 small-exponent length cases after (1)–(3). It checks all offsets by the centered inequalities of [REPORT.md](REPORT.md). For large exponents 9 triples are removed before the digit tests. Of the remaining 162 trees, the last becomes empty at level 53.
* [gap_b.py](gap_b.py) uses \(J=513\), retaining 258 triples initially. It replaces \(25/k\) by \(100/k\) in (3) and checks 79 small-exponent cases by exact binary search, using strict decrease of \(F(n+D)/F(n)\) in \(n\). For the unbounded range it removes 10 by (7), 84 by testing divisibility of \(1+awQ\) by 3 for both exponent parities, and 2 by the sharper gap inequality. It also finds 162 trees and maximum extinction level 53, attained by \((3,0,13)\).

For clarity, neither implementation needs to sum \(p^{55}\) terms. Write \(S_p(x)=\sum_{1\le v\le x,\ p\nmid v}1/v\). Then
\[
 p^{h-1}H_x=p^{h-2}H_{\lfloor x/p\rfloor}+p^{h-1}S_p(x).
\]
At level 1 the first term vanishes. To compute \(S_p(x)\) modulo \(p^d\), use
\[
 (pq+r)^{-1}\equiv\sum_{i=0}^{d-1}(-p)^i q^i r^{-1-i}\pmod{p^d},
 \quad 1\le r<p.
\]
Sum full blocks and evaluate the last partial block directly. A uses \(d=56-h\). The sum over \(B\) full blocks agrees modulo \(p^d\) with an integer-valued polynomial in \(B\) of degree at most \(d\), by the displayed formula with integer inverse representatives. Its values on \(0,\ldots,d\) suffice by Newton forward differences in the basis \(\binom Bj\), which requires no modular division. B uses \(d=55\) throughout and obtains each power sum over \(q=0,\ldots,B-1\) by summing \((q+1)^{i+1}-q^{i+1}\) and solving over the integers. Both accumulate the result modulo \(p^{55}\) and test the required lower digits.

Run `bash run_gap.sh` in this directory. See [A's log](validation/gap_a_base.log), [B's log](validation/gap_b_base.log) and [parity checks](validation/gap-parity.txt).

### Where the proof stops

For a general gap \(D=p^r v\) with \(p\nmid v\), the distinguished factor need not be divisible by \(v\). Thus \(u=z/D\) can have other denominator primes. The bounded integer \(a\) in §2 no longer follows, and the finite enumeration in §4 does not cover arbitrary \(v\).


---

## Appendix B • Prime powers in a putative representation of 4

Let \(k\ge3\), \(n\ge0\), \(D=m-n\ge k\), and suppose
\[
 F(m)=4F(n),\qquad F(t)=\prod_{i=1}^k(t+i).
\]
Write \(Y=n+k\), \(L=\operatorname{lcm}(1,\dots,k-1)\),
\(b_i=\binom{k-1}{i-1}\), and \(B=\max_i b_i\).
For a prime \(p\), put \(\ell=v_p(L)\), \(T=p^\ell\),
\(c=v_p(4)\), and \(s=v_p(3)\).
All congruences of rationals below are in the localization at \(p\), so denominators prime to \(p\) are invertible.

We use
\[
 Y>\frac D{4^{1/k}-1}>\frac{5D}{3},
 \quad n+1>\frac{2D}{3},
 \quad n+1>\frac{2Y}{5},
 \quad n+1<\frac{Dk}{\log 4}.
\]
Indeed the geometric mean of the factors \(1+D/(n+i)\) is strictly between the extremes, \((8/5)^3>4\), and \(e^t-1>t\) for \(t>0\). The middle bounds use \(k\le D\). In particular \(1<(m+i)/(n+j)<4\) for all indices.

### The gap

For every exact prime power \(P=p^r\parallel D\), \(r\ge1\), we have
\[
 \boxed{P^2<3 k D\,p^{s-c} T\le9k(k-1)D.}
\]
Thus a prime power gap is below \(9k(k-1)\). If its prime exceeds \(k\), the gap must be prime and below \(3k\), since \((k+1)^2>3k\).

For \(P\le p^s T\) the first bound follows from \(p^{s+c}T\le4(k-1)<3kD\). Otherwise some \(z=n+i\) has \(v_p(z)\ge r-s\), since if all valuations were smaller then every factor \(1+D/(n+j)\) would be 1 modulo \(p^{s+1}\), contrary to \(v_p(4-1)=s\). This index is unique because \(r-s>\ell\) and the indices differ by at most \(k-1\). For every other index the valuation equals \(v_p(j-i)\le\ell\). The product \(R\) of the other factors is therefore 1 modulo \(p^{r-\ell}\). Now
\[
 3z-D=4z(1-1/R),\qquad v_p(3z-D)\ge c+2r-s-\ell .
\]
The size estimates give \(0<3z-D<3Dk/\log4+2D<3kD\), using \(\log 4>4/3\) and \(k\ge3\). The logarithm bound follows by integrating the strict tangent-line lower bound for \(1/x\) at \(3/2\) over \([1,2]\) and doubling. This proves the claim.

### Divisibility at pairs of factors

For \(u=m+i,\ v=n+j,\ g=\gcd(u,v)\), set
\[
 Q=b_j u-(-1)^{j-i}4 b_i v,\qquad h=\gcd(b_j,4 b_i).
\]
Then \(g^2\mid L Q/h\). Indeed define
\[
 R_i(u)=\prod_{a\ne i,\ 1\le a\le k}\left(1+\frac{u}{a-i}\right).
\]
The equation becomes \(b_j u R_i(u)=(-1)^{j-i}4b_i v R_j(v)\). For \(e=v_p(g)>\ell\), both products are 1 modulo \(p^{e-\ell}\), so after division by \(h\) the difference \(Q/h\) vanishes modulo \(p^{2e-\ell}\). If \(e\le\ell\), use \(g\mid Q/h\).

For odd \(k\) and \(i=j=(k+1)/2\), pairing opposite indices improves this to
\[
 g^3\mid \operatorname{lcm}(1,\dots,(k-1)/2)^2 (u-4v).
\]
The paired factors are \(1-u^2/a^2\) for \(1\le a\le(k-1)/2\), and similarly for \(v\). This doubles the exponent of approximation in the preceding argument using the shorter lcm.

Even when \(Q=0\), there is a bound
\[
 g\le 5(k-1)L^2 B .
\]
Write \(u=ag,v=bg\) in lowest ratio. Then \(1<a/b=4b_i/b_j<4\), so \(b_i<b_j\), \(a\le4B\), \(b\le B\). With \(H_t=\sum_{r=1}^t 1/r\) and \(H_0=0\), define \(A_i=H_{k-i}-H_{i-1}\). By symmetry and strict monotonicity toward the center, \(b_i<b_j\) implies \(|A_i|>|A_j|\). Thus \(C=a A_i-b A_j\ne0\). As \(R_i(ag)=R_j(bg)\), expansion to first order gives \(g C\equiv0\pmod{p^{2(e-\ell)}}\) whenever \(e>\ell\). Hence \(g\mid L^2 C\), also valid at \(e\le\ell\) as \(LC\) is integral. Taking absolute values proves the bound.

### Prime powers in both blocks

For any prime \(p\), choose \(i,j\) attaining the largest valuations \(V=v_p(m+i)\), \(W=v_p(n+j)\) in their respective blocks. Put \(E=\max(V,W)\) and \(P=p^E\). Then
\[
 \boxed{P^2<32(k-1)^2 B Y\quad\text{or}\quad
 P\le 20(k-1)^2 L^2 B.}
\]
The second option is needed here only for \(Q=0\).

Indeed \(v_p F(m)\) lies between \(V+v_p((k-1)!)-\ell\) and \(V+v_p((k-1)!)\). At each exponent \(a\le V\) the number of multiples of \(p^a\) is at most \(1+\lfloor(k-1)/p^a\rfloor\) and at least \(\lfloor(k-1)/p^a\rfloor\), with the upper value attained for \(a>\ell\). Also \(p^{V+1}>k\). The same argument for \(W\) gives \(|V-W|\le\ell+c\). Thus \(P\le4(k-1)g\), sufficient when \(Q=0\).

If \(\min(V,W)\le\ell\) then \(P\le4(k-1)^2\), sufficient since \(B\ge k-1\) and \(Y>k\). Otherwise the two products \(R_i,R_j\) are units, so
\[
 V+v_p(b_j)=W+c+v_p(b_i)\ge E.
\]
Consequently \(v_p Q\ge E+\min(V,W)-\ell\ge 2E-2\ell-c\). For nonzero \(Q\) use \(P^2\le p^{2\ell+c}|Q|\), \(p^{2\ell+c}\le4(k-1)^2\), and \(|Q|<8BY\).

In particular, **if any single factor is a prime power**, \(P>2Y/5\) at its prime, hence
\[
 Y<50(k-1)^2 L^2 B\le50(k-1)^2\,32^{k-1}.
\]
Here \(L\ge2\), \(B\le 2^{k-1}\), and \(\operatorname{lcm}(1,\dots,t)\le4^t\). For the last bound induct on \(t\) starting at 1. The lcm divides \(\binom{t}{\lfloor t/2\rfloor}\operatorname{lcm}(1,\dots,\lceil t/2\rceil)\), since for any prime power in \((\lceil t/2\rceil,t]\) its prime divides the binomial coefficient by the factorial valuation formula and the previous power is at most \(\lceil t/2\rceil\). The binomial is at most \(2^t\) for even \(t\) and \(2^{t-1}\) for odd \(t\).

### Specialization to length five

Here \(Y>3D\) since \((4/3)^5>4\), hence \(1<u/v<2\) since \(D+4<3D-4\). The positive slopes for \(Q=0\) from \((b_i)=(1,4,6,4,1)\) are \(2/3,4,24\), all impossible. Thus every prime power in either block satisfies \(P^2<2304Y\), using \(|Q|<36Y\), \(p^{2\ell+c}\le64\), and \(P\le64\) in the small valuation case. For \(p\ge5\), \(P^2<36Y\) follows since \(\ell=c=0\). Also \(g^2<432Y\) for every pair, and at the center \(g^3<12(n+3)\).

These restrictions leave open the case in which the gap and both blocks have sufficiently distributed prime factors.


---

## Appendix C • A quadratic lower bound for the gap

Suppose \(k\ge 10^9\), \(n\ge0\), \(D=m-n\ge k\) are integers and
\[
  F(m)=4F(n),\qquad F(t)=\prod_{i=1}^k(t+i).
\]
Then
\[
 \boxed{D>\frac{23}{200}k^2.}
\]
The proof uses a divisibility statement valid for every integral ratio. All logarithms are natural.

### 1. Divisibility across a centered interval

Write \(L(x)=\operatorname{lcm}\{j\in\mathbb Z:1\le j\le x\}\), setting an empty lcm to 1. Whenever \(F(n)\mid F(m)\) and \(D\ge k\), one has
\[
 \binom{n+k}{k}\ \bigm|\ L(2k-1)\binom{D+k-1}{2k-1}. \tag{1}
\]
Fix a prime \(p\) and write \(\ell=\lfloor\log_p(2k-1)\rfloor\).
For \(q=p^a\), \(a\ge1\), let \(A_a,B_a,C_a\) count multiples of \(q\) in the three intervals
\[
 [n+1,n+k],\quad [m+1,m+k],\quad [D-k+1,D+k-1],
\]
respectively. An interval of length \(s\) in integers has either \(\lfloor s/q\rfloor\) or \(\lfloor s/q\rfloor+1\) multiples. Thus the contributions for \(a\le\ell\) to the valuations of each of \(F(n)/k!\) and \(F(m)/k!\) are at most \(\ell\).

For \(a>\ell\), both \(A_a,B_a\) are indicators, nonincreasing in \(a\). If both equal 1, the difference of the two multiples lies in the third interval, so \(C_a=1\). Consequently
\[
 \min\Big\{\sum_{a>\ell} A_a,\sum_{a>\ell} B_a\Big\}
 =\sum_{a>\ell}\min(A_a,B_a)\le\sum_{a>\ell}C_a .
\]
The valuation of \(F(n)/k!\) is the smaller of the two full valuations by divisibility. It is therefore at most \(\ell+\sum_{a>\ell}C_a\). The first summand is \(v_p L(2k-1)\). The second is bounded by the valuation of the binomial on the right of (1), because its high levels contribute exactly this sum and its lower levels contribute nonnegatively. This proves (1).

### 2. An elementary lcm bound

We prove
\[
 \log L(x)\le \frac{277}{250}x\qquad (x\ge 10^9). \tag{2}
\]
For clarity, the numerical inequalities needed below are
\[
 \log 2<\frac{347}{500},\qquad \log 3<\frac{11}{10},\qquad
 5<\exp(161/100)<\frac{501}{100}.
\]
They follow by rational arithmetic. With \(S_h(u)=\sum_{j=0}^h u^j/j!\), one has
\[
 S_5(347/500)>2,\qquad S_5(11/10)>3,\qquad
 5<S_8(161/100)< S_8(161/100)+
 \frac{(161/100)^9}{9!}\frac1{1-161/1000}<501/100.
\]
The last upper bound includes the entire tail by geometric comparison.

For \(t\ge1\), set
\[
 U(t)=\log\frac{\lfloor t\rfloor!\,\lfloor t/30\rfloor!}
 {\lfloor t/2\rfloor!\,\lfloor t/3\rfloor!\,\lfloor t/5\rfloor!}.
\]
The contribution of \(q=p^a\) to this logarithm is \(w(t/q)\log p\), with
\[
 w(z)=\lfloor z\rfloor+\lfloor z/30\rfloor-
 \lfloor z/2\rfloor-\lfloor z/3\rfloor-\lfloor z/5\rfloor.
\]
This is periodic with period 30. On \([0,30)\) it equals 1 when
\(\lfloor z\rfloor\in\{1,2,3,4,5,7,8,9,11,13,14,17,19,23,29\}\)
and 0 otherwise, by substitution. Thus it is nonnegative and equals 1 on \([1,6)\). Counting all prime powers in \((t/6,t]\) gives
\[
 \log L(t)-\log L(t/6)\le U(t).
\]

Write \(f(u)=u\log u-u\) for \(u>0\). For \(0<u\le t\), integral comparison gives
\[
 f(u)-\log t\le \log(\lfloor u\rfloor!)\le f(u)+1+\log t .
\]
For \(u<1\) use \(-1\le f(u)\le0\). For \(u\ge1\) put \(r=\lfloor u\rfloor\). The integral of \(\log v\) from 1 to \(r\) lies between \(\log(r!)-\log r\) and \(\log(r!)\), and its extension to \(u\) adds at most \(\log t\). Substituting into the factorial ratio gives
\[
 U(t)\le ct+2+5\log t,\qquad
 c=\frac{14\log 2+9\log 3+5\log 5}{30}<\frac{4611}{5000}.
\]
Here the \(t\log t\) and linear terms independent of the denominators cancel since \(1+1/30=1/2+1/3+1/5\).

Sum at \(t=x,x/6,x/6^2,\dots\) while \(t\ge1\). There are at most \(1+\log x\) terms since \(6>e\). This gives
\[
 \log L(x)\le \frac65 cx+(1+\log x)(2+5\log x).
\]
For \(x\ge10^9\), \(\log x\le x^{1/4}\) by checking the left endpoint using the displayed logarithm bounds and differentiating the difference. Hence the error is at most \(14\sqrt x<x/1000\). Now \((6/5)(4611/5000)+1/1000<277/250\), proving (2).

### 3. Comparing sizes

Every ratio \(1+D/(n+i)\) is at least \(1+D/(n+k)\), with strict inequality for \(i<k\). Therefore
\[
 n+k>\frac D{4^{1/k}-1}\ge D\left(\frac k{\log 4}-1\right),
\]
where the second inequality uses \(e^{-u}\ge1-u\) with \(u=(\log 4)/k\). Thus
\[
 n+1>Dk\left(\frac{250}{347}-\frac2k\right)>\frac{18}{25}Dk
\]
by \(D\ge k\) and \(k\ge10^9\). On the other hand
\[
 \frac{(D+k-1)!}{(D-k)!}
 =D\prod_{j=1}^{k-1}(D^2-j^2)\le D^{2k-1}.
\]
Using \((r/e)^r\le r!\le er(r/e)^r\) from integral comparison at integers, (1) and (2) now give
\[
 \frac{((18/25)eD)^k}{ek}
 <\binom{n+k}{k}
 \le \exp\left(\frac{277}{125}k\right)\frac{2k}{D}
 \left(\frac{eD}{2k}\right)^{2k}.
\]
Bounding \(2k/D\le2\), taking \(k\)-th roots and rearranging yields
\[
 \frac{D}{k^2}>\frac{72/25}{\exp(402/125)(2ek)^{1/k}}.
\]
Finally \(\exp(201/125)=\exp(161/100)/\exp(1/500)<(501/100)/(501/500)=5\), so \(\exp(402/125)<25\). The binomial theorem gives \((1001/1000)^k\ge k(k-1)/(2\cdot10^6)>2ek\), using \(e<3\) from the exponential series. Therefore
\[
 \frac{D}{k^2}>\frac{72000}{625625}>\frac{23}{200}
\]
as claimed.


---

## Appendix D • Polynomial obstructions for the square case

Let \(F_k(z)=\prod_{j=1}^k(z+j)\). The following concern exact identities over
\(\mathbb C[t]\). They impose no upper bound on individual integer solutions.

**Theorem.** Suppose \(M,L,B\in\mathbb C[t]\), \(B\) nonconstant, and
\[
F_k(M)=B F_k(L)\ne 0.
\]
Then the following restrictions hold.

1. For \(k\ge 3\), the multiplier \(B\) cannot be a polynomial \(k\)-th power. In particular it cannot be a monomial \(ct^b\) with \(b>0\).
2. For even \(k\ge4\), the multiplier \(B\) cannot be any polynomial square.

**Common setup.** Write \(X=M+(k+1)/2\), \(Y=L+(k+1)/2\), and
\[
f(z)=F_k(z-(k+1)/2)=z^k+c_2z^{k-2}+\cdots,\qquad c_2=-k(k^2-1)/24.
\]
The coefficient follows by pairing the opposite centered roots, or by taking minus half their sum of squares. Write \(r=\deg X\), \(s=\deg Y\), taking \(s=0\) for constant \(Y\), including zero. Then
\(\deg B=k(r-s)=kd\) with \(d>0\). A root of \(B\) of multiplicity \(u\) forces \(X'\) to vanish there to order at least \(u-1\). In fact \(f(X)\) must vanish to order at least \(u\), and the roots of \(f\) are simple.

**Part 1.** If \(B=A^k\), then \(\deg A=d\). The preceding multiplicity estimate gives
\[
r-1\ge (k-1)d,\qquad s\ge(k-2)d+1>d.
\]
Here a root of \(A\) of multiplicity \(v\ge1\) accounts for at least \(kv-1\ge(k-1)v\) zeros of \(X'\) with multiplicity.
The degree of \(X^k-(AY)^k\) is at most \(kr-2s\), by the equation and the vanishing coefficient of \(z^{k-1}\) in \(f\).
The leading coefficients of \(X\) and \(AY\) have ratio \(\zeta\) with \(\zeta^k=1\).
In the factorization into the \(k\) factors \(X-\xi AY\) for \(\xi^k=1\),
the \(k-1\) factors with \(\xi\ne\zeta\) each have degree \(r\).
Thus \(X-\zeta AY\) would have degree at most \(r-2s=d-s<0\) unless it vanished identically.
But substituting \(X=\zeta AY\) leaves \(-c_2 A^k Y^{k-2}\) as the unique highest-degree term in
\(f(X)-A^k f(Y)\) after cancellation of the leading powers, since \(s>0\) and \(r>s\). This is impossible.
A monomial \(ct^b\) would have \(b=kd\), so it is a \(k\)-th power over \(\mathbb C\).

**Part 2.** Write \(k=2h\), \(h\ge2\), and \(B=T^2\). Then \(\deg T=hd\).
The same multiplicity estimate gives \(T\mid X'\), so
\[
s\ge (h-1)d+1.
\]
Let \(S(z)\) be the formal Laurent expansion of \(\sqrt{f(z)}\) at infinity with leading term \(z^h\).
It is obtained by the binomial expansion of \(z^h(1+(f(z)/z^{2h}-1))^{1/2}\).
Since \(f\) is even, all exponents in \(S\) are congruent to \(h\) modulo 2.
Let \(G\) be its polynomial part. The negative-power tail is nonzero, since \(f\) has simple roots.
Thus
\[
G(z)-S(z)=a z^{-j}+O(z^{-j-2}),\qquad a\ne0,\quad j\ge1,
\]
where \(j\equiv h\pmod 2\). Here \(O(t^v)\) denotes terms of degree at most \(v\) in the formal Laurent series.
We may compose with \(X,Y\) since they have positive degree. The equality of squares gives
\(S(X)=T S(Y)\) after possibly changing the sign of \(T\).
Consequently the polynomial \(D=G(X)-T G(Y)\) satisfies
\[
D=aX^{-j}-a T Y^{-j}+O(t^{-(j+2)r})+O(t^{hd-(j+2)s}).
\]
If \(j\ge 2\), the unique leading term on the right is \(-aT Y^{-j}\), of degree
\(hd-js\le hd-2s\le (2-h)d-2<0\). This contradicts polynomiality.

If \(j=1\), parity gives odd \(h\ge3\). Multiply by \(Y\) and cancel the second term to obtain
\[
Y D+aT=aY/X+O(t^{s-3r})+O(t^{hd-2s}).
\]
The first term has degree \(-d\). The two error bounds have strictly smaller degree, since
\(s-3r<-d\) and \(hd-2s\le(2-h)d-2<-d\).
Again a polynomial has a nonzero leading term of negative degree, a contradiction. This completes the proof.

**Implications.** The conclusions also preclude fixed-length formulas using rational functions over \(\mathbb Q\) for the starts and the indicated multiplier or its root, if these expressions must take integer values and satisfy the equation for infinitely many integer inputs with nonzero products. Indeed, division writes any such rational function as a rational polynomial plus a proper fraction tending to zero as the input grows in absolute value. The polynomial values at integers have a fixed common denominator, so the proper fraction must vanish on all sufficiently large inputs in that infinite set. It therefore vanishes identically. Likewise an identity holding on infinitely many inputs holds as a polynomial identity.

For odd \(k\ge3\), a general square multiplier \(T^2\) only forces \(d\) even by degrees and \(s\ge(k/2-1)d+1\) by \(T\mid X'\). The argument above does not eliminate all such squares. Neither part excludes isolated representations, variable lengths, or constructions outside these polynomial hypotheses.

