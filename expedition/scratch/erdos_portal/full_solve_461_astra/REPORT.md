# Erdős #461 — what a counterexample would have to avoid

**Status on 18 December 2026 — PARTIAL_UNSOLVED.** I have neither a uniform linear lower bound nor a sequence giving a sublinear upper bound. The strongest restrictions obtained here are Theorems 2 and 3. They hold for arbitrarily large starts. They are written proofs, with no claim of priority.

## Statement and results

Use the [official convention](https://www.erdosproblems.com/461)
\[
 s_t(m)=\prod_{p<t}p^{v_p(m)},\quad I=\{1,\dots,t\},\quad
 f(n,t)=\#\{s_t(n+i):i\in I\},\quad F(t)=\min_{n\ge0}f(n,t).
\]
Here \(p,q\) denote primes unless otherwise specified. The question is whether \(F(t)\gg t\) for all positive integer \(t\). At \(t=0\) the interval is empty. The alternative cutoff \(p\le t\) changes one entry at most, and can only refine the equality partition. Only prime \(t\) can change anything, and only one position is divisible by it.

1. **Near the threshold.** For fixed \(0<\epsilon,\theta<1\), uniformly in \(n\), a positive proportion of the block has even its part supported on primes below \(t^\theta\) at least \(t^{1-\epsilon}\). Theorem 1 gives an explicit lower density.
2. **One affine expression.** Fix \(0<x\le 1/100\) and \(\eta>0\). Put \(\delta=x/10^6\). If some coprime integers \(1\le a\le t^\delta,\ |b|\le t^{1+\delta}\) satisfy
\[
 \sum_{t^x\le p\le t^{2x},\ p\mid an-b}1/p\ge\eta,
\]
then \(f(n,t)\gg_{x,\eta}t\). All other prime residues and higher powers are arbitrary.
3. **Many possible centers.** Put \(B=[t^{0.4991},t^{0.4992}]\). For any \(C\subset\{0,\ldots,t\}\) with \(|C|\le t^{0.0001}\), if
\[
   \sum_{p\in B:\ \exists r\in C,\ p\mid n+r}1/p\ge\eta>0,
\]
then \(f(n,t)\gg_\eta t\). On a sequence with \(f/t\to0\), the supremum of this sum over all such sets must tend to zero.

All decimal exponents and constants denote exact rationals. It suffices to prove these bounds for sufficiently large \(t\), since \(f\ge1\) otherwise.

## Preliminary checks

The local file `../problems.yaml` at line 8697 and [teorth's current data](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml) list the problem as open. The [discussion](https://www.erdosproblems.com/forum/thread/461) showed eight comments and the [claim tab](https://www.erdosproblems.com/forum/thread/461/proof-claims) showed zero claims. Saasom was marked as working on it. The page showed zero proof expositions. The [September upper bound](https://www.erdosproblems.com/forum/thread/461#post-8948) gives limsup at most \(1-\log 2\). This rules out a half-bound but leaves the question open. The original reference is Erdős and Graham (1980), p. 92, with a reported lower bound of order \(t/\log t\).

No complete solution was located in the checked public sources. These included [humanfia/math](https://github.com/humanfia/math/tree/c037b16badc8e16c837b85910d387ff23b7449fc/erdos), [0thernes](https://github.com/0thernes/0thernes-research-archive), the [1337isnot1337 archive before removal from the active tree](https://github.com/1337isnot1337/solved-conjectures/tree/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/bounty-session-2026-11-21/erdos461), and [Öztaş's partial formalization](https://delphi.science/r/palomar/PALOMAR-2026-12-08-000022). In particular the 1337 archive discusses polynomial heights, near agreement with rational shifts, two centers, typical starts and concentration of the largest prime progressions. Its single-center result assumes agreement except for bounded reciprocal mass across a long range of primes. Theorem 2 only assumes positive reciprocal mass inside one band. These searches cannot exclude unindexed work.

I read the Opus brief, the local problem evidence, the prior exact search and its table [exact_2_56.log](../full_solve_461/exact/exact_2_56.log), the larger heuristic runs and [the prior Lean lemmas](../full_solve_461/lean/Erdos461Lemmas.lean). For orientation the earlier log records \(F(47)=23,F(56)=28\). I did not recertify those minima. Neither the finite minima nor the old native computation is an input to the proofs.

## The threshold and the sieve

Write \(n+i=su\) with \(s=s_t(n+i)\). Then all prime factors of \(u\) are at least \(t\), or strictly greater under the inclusive convention. Conversely this factorization with smooth \(s\) characterizes the value. Repeated values at distinct sites have gap \(s|u-v|\ge2s\) for \(t\ge3\), by oddness. In particular every value at least \(t/2\) occurs once. For fixed \(c>0\), the number of positions with \(s\ge ct\) is at most \((1+1/c)f\). Conversely,
\[
 f\le ct+\#\{i:s_t(n+i)\ge ct\}.
\]
Thus \(f/t\to0\) is equivalent to \(s_t(n+i)/t\to0\) in probability for uniform \(i\).

For multiplicities \(N_s\), the exact loss is \(t-f=\sum_s(N_s-1)_+\). A one-dimensional upper sieve for rough cofactors gives bounds on the scale \((t/s)/\log(t/s)\) for large \(t/s\). Summing that majorant to \(t/K\) for fixed large \(K\) costs order \(t\log(\log t/\log K)\), by integration. Also \((t-1)!\mid\prod_i s_t(n+i)\) by counting each prime power. That only bounds a logarithmic sum from below. A few sites can have arbitrarily large individual valuations, and even after capping powers a site can collect many different primes. A prime above the cutoff supplied by a large-prime-divisor theorem belongs to the cofactor. It does not by itself distinguish smooth parts. Finally CRT realizes arbitrary choices of residues at distinct primes, but at each prime the entire progression of hits is fixed together.

### Elementary estimates used below

We use \(\sum_{p\le z}\log p/p=\log z+O(1)\). To recall the proof, the primes in \((m,2m]\) divide \(\binom{2m}{m}\le 4^m\), so dyadic summation gives \(\sum_{p\le z}\log p=O(z)\). The sum of \(\log p\) over all powers \(p^j\le z\) is also \(O(z)\) since the higher powers contribute \(O(\sqrt z\log z)\). Expand \(\log(\lfloor z\rfloor!)=z\log z+O(z)\) by prime powers, replace floors by their arguments at cost \(O(z)\), divide by \(z\), and note that \(\sum_p\log p/(p(p-1))<\infty\). Partial summation yields
\[
 \sum_{p\le z}\frac{\log^2p}{p}=\tfrac12\log^2 z+O(\log z),\qquad
 \sum_{t^u\le p\le t^v}\frac1p=\log(v/u)+o(1)
\]
for fixed \(0<u<v\). For a set of primes with bounded reciprocal sum \(L\) and minimum tending to infinity, the sum of reciprocals of products of \(j\) distinct members is \(L^j/j!+o(1)\) for fixed \(j\). Expand the power and bound the repeated terms using \(\sum p^{-2}=o(1)\).

## Theorem 1. A uniform lower density below the threshold

Take \(0<\epsilon\le1/2\), shrinking it if necessary. Choose an integer \(k\ge\max(2/\epsilon,1/\theta)\) and take primes in
\[
 [t^{(1-\epsilon)/k},t^{(1-\epsilon/2)/k}).
\]
Let \(H\) count these primes dividing a uniformly chosen integer in the block. For \(j=k,k+1\) the factorial moment \(\mathbb E\binom Hj\) equals the sum over distinct \(j\)-fold products \(d\) of \(1/d+O(1/t)\). There are at most \(t^{(1-\epsilon/2)j/k}=o(t)\) products. Thus with \(\lambda=\log((1-\epsilon/2)/(1-\epsilon))<1\),
\[
 \Pr(H=k)\ \ge\ \mathbb E\left[\binom Hk-(k+1)\binom H{k+1}\right]
 = (1-\lambda)\lambda^k/k!+o(1).
\]
The pointwise inequality follows by comparing consecutive binomial coefficients. Every such integer has the required part at least \(t^{1-\epsilon}\). A value this large can still occur \(O(t^\epsilon)\) times. The lower density also deteriorates as \(\epsilon\) tends to zero.

The scale of this estimate for very small \(\theta\) can be specified sharply on a logarithmic scale. For fixed \(0<\epsilon<1\) let \(D_\theta\) be the liminf as \(t\to\infty\) of the minimum proportion in Theorem 1. Then
\[
 \log D_\theta=-(1-\epsilon+o(1))\frac{\log(1/\theta)}{\theta}
 \quad(\theta\downarrow0).
\]
For the lower bound replace \(1-\epsilon/2\) in the prime interval by \(1-\epsilon+\nu/2\), and take \(k=\lceil(1-\epsilon+\nu)/\theta\rceil\) for arbitrarily small fixed \(\nu>0\) with \(\nu<\min(\epsilon,1-\epsilon)\). The same argument gives \(\log D_\theta\ge-k\log k+O_\nu(k)\). For the upper bound take \(n=0,\ z=t^\theta,\ y=\log(1/\theta)/\log z\). Write \(s_z(m)^y\) as a sum over divisors with multiplicative coefficients \(c(p^j)=p^{jy}-p^{(j-1)y}\) for \(p<z,\ j\ge1\), zero at other prime powers. Positivity gives an average at most
\[
 \prod_{p<z}\frac{1-1/p}{1-p^{y-1}}.
\]
For fixed \(\theta\) and large \(t\), \(y\le1/4\). The logarithm is at most \(\sum_{p<z}(p^y-1)/p+O(1)=O(1/\theta)\) by convexity on \(0\le\log p/\log z\le1\). Markov's inequality gives the desired upper bound after division by \(t^{(1-\epsilon)y}\). Let \(\nu\) decrease to zero in the lower bound.

## Theorem 2. Positive reciprocal mass on one band

Assume the affine hypothesis in the statement, and put \(A=an-b\). We count rows where a large product \(d\) divides both \(A\) and \(ai+b\). Then \(d\mid n+i\). The key is that the same \(a,b\) work for every \(d\), so one can average over a much larger set of candidate \(d\)'s and make an error saving a fixed power of \(t\).

### Selecting the products

Partition the exponent interval \([x,2x]\) into finitely many pieces of width at most \(x^2/20\). Some piece with midpoint \(z\) has aligned reciprocal mass bounded below in terms of \(x,\eta\). Let \(\mathcal D\) consist of the products of \(k=\lfloor1/z\rfloor-1\) distinct primes in this piece dividing \(A\). The elementary estimates give \(\sum_{\mathcal D}1/d\gg_{x,\eta}1\), uniformly over the finitely many choices. Since \(z\le1-kz<2z\) and the error in the exponent of a product is at most \(x/40\), we have
\[
 t^{1-4.1x}\le d\le t^{1-0.9x},\qquad
 t^{0.9x}\le T=t/d\le t^{4.1x}.
\]
No prime of \(d\) divides \(a\). The rows with \(d\mid ai+b\) correspond to
\[
 m=(ai+b)/d,\qquad b/d<m\le (at+b)/d,\qquad m\equiv b d^{-1}\pmod a .
\]
For \(a=1\) the congruence imposes no restriction. This is a progression of \(T+O(1)\) integers of step \(a\), with \((m,a)=1\). For actual \(d\in\mathcal D\) write \(V=(n+i)/d\). The \(V\)'s are consecutive positive integers, and
\[
 m=aV-A/d,\qquad A+dm=a(n+i).
\]
For \(ai+b\ne0\), each \(i\) occurs for only \(O_x(1)\) different \(d\)'s, since \(0<|ai+b|\le2t^{1+\delta}\) has at most \((2+\delta)/x\) distinct prime factors at least \(t^x\). We shall exclude \(m=0\).

Put \(y=t^{x/100}\). Call a prime \(q\) available if \(q\nmid aA\). There are two cases.

### Case A. Many available primes

Suppose the available primes in \(y<q\le t^{5x}\) have reciprocal sum at least \(1/1000\). Split this exponent range into successive intervals \([u,2u]\) starting at \(x/100\), truncating the last and assigning each endpoint only once. Some interval has reciprocal sum bounded below. Take \(\mathcal R\) to consist of the products of \(\ell=\lceil5x/u\rceil\) distinct available primes there. The final possible lower endpoint is \(2.56x\). Thus
\[
 t^{5x}\le R\le t^{16x},\qquad \sum_{R\in\mathcal R}1/R\gg1.
\]
In fact \(2u\ell\le10x+2u\). None of these primes divides any \(d\in\mathcal D\).

**Averaging over \(d\).** Partition the full range of \(d\) into multiplicative blocks \([D,D(1+t^{-2\delta}))\), extending the last block to full size. Split each block into reduced residue classes modulo \(a\). A class has \(J\gg D t^{-3\delta}\) members. In the class choose a common progression \(\mathcal M\) of step \(a\) with \(M=\lfloor t/(4D)\rfloor\) terms satisfying the displayed conditions on \(m\) for every \(d\) in it. Indeed the endpoints move by at most \(2t^{1-\delta}/D\) each, while the length is at least \(at/(2D)\) for large \(t\). The residue condition is constant.

For *all* integers \(d\) in the class, without imposing \(d\mid A\), put
\[
 H(d,m)=\sum_{R\in\mathcal R}1_{R\mid A+dm},\qquad
 X(d)=\sum_{\mathcal M} H(d,m),\qquad
 Y(d)=\sum_{\mathcal M} H(d,m)^2 .
\]
We prove \(X\gg M,\ Y\ll M\) outside a proportion \(O_x(t^{-x/100})\) of the class. Either sum \(Z=X,Y\) has the form
\[
 Z(d)=\sum_{m\in\mathcal M}\sum_L c_L1_{L\mid A+dm}.
\]
For \(X\) use \(R\)'s and coefficient 1. For \(Y\) collect the least common multiples of ordered pairs \(R,S\). Each \(L\le t^{32x}\) has at most \(2\ell\) distinct primes, all greater than \(y\), with \(c_L=O_\ell(1)\). We have
\[
 S_0=\sum_L c_L/L=O_x(1),\qquad
 \sum_{L,L'}\frac{c_Lc_{L'}}{[L,L']}=O_x(1).
\]
Indeed each union of at most \(4\ell\) eligible primes has boundedly many representations and the prime reciprocal sum is bounded. Here brackets denote the least common multiple. For \(X\), \(S_0\gg1\).

The congruence for \(d\) has probability \(1/L+O(1/J)\) if \((m,L)=1\) and zero otherwise. At most \(2\ell(M/y+1)\) values of \(m\) fail coprimality for each \(L\). Thus for uniform \(d\) in the class
\[
 \mathbb E(Z/M)=S_0+O_x(y^{-1}+M^{-1}+t^{32x}/J).
\]
For two congruences with \(g=(L,L')\), compatibility requires \(m\equiv m'\pmod g\), since \(A\) is a unit and hence any solution \(d\) is a unit modulo \(g\). At most \(M^2/g+M\) pairs have this property. Each compatible pair has probability at most \(1/[L,L']+O(1/J)\). Therefore
\[
 \mathbb E[(Z/M)^2]\le S_0^2+O_x(M^{-1}+t^{64x}/J).
\]
As \(64x\le0.64,\ D\ge t^{1-4.1x}\) and \(M\gg t^{0.9x}\), both variances are \(O_x(t^{-x/100})\). Chebyshev gives the assertion.

The exceptional integers have total reciprocal sum \(O_x(t^{-x/100}\log t)=o(1)\) over the blocks, by comparing each weight with \(1/D\) inside its block. Thus the remaining actual \(d\)'s retain positive reciprocal mass. By Cauchy–Schwarz, for each one at least \(X^2/Y\gg M\) values of \(m\) have a hit. At those sites \(m\ne0\) and \(dR\mid n+i\) with \(dR>t\). These prime factors are all below \(t\). Summing over \(d\) and using bounded overlap gives \(\gg t\) sites with singleton labels.

### Case B. Few available primes

Suppose the available reciprocal sum in the preceding range is less than \(1/1000\). Fix any \(d\in\mathcal D\), and use its entire progression of \(T+O(1)\) terms. We show that at least a fixed positive fraction have \(s_t(n+i)\gg t\).

**Small primes.** Write \(\operatorname{rad}_y(w)=\prod_{q\le y,\ q\mid w}q\) for nonzero integers \(w\). There is an absolute \(K\ge1\) such that on at least \(1/100\) of the rows,
\[
 m\ne0,\qquad \operatorname{rad}_y(V)\ \ge\ K^{-1}\operatorname{rad}_y(m).
\]
Primes dividing \(a\) cannot divide \(m\). For \(q\le y\) coprime to \(a\) dividing \(A\), the two tests agree since \(q\nmid d\). For the remaining primes the two roots in \(V\bmod q\) are distinct.

Fix a sufficiently large absolute \(P_0\). If the available primes in \((P_0,y]\) have reciprocal sum less than \(1/10\), exclude the rows where one divides \(m\), costing at most \(1/10+O(y/T)\). Take \(K=\prod_{q\le P_0}q\) to cover the rest. Otherwise select the largest available primes up to \(y\) in descending order until a set \(U\) with reciprocal sum in \([1/10,11/100]\) is reached. For \(p\in U\) condition on \(p\mid V\). Then \(p\nmid m\). Set
\[
 W_p=\sum_{q<p,\ q\ {\rm available}}(\log q)(1_{q\mid V}-1_{q\mid m}).
\]
In the conditional progression each other available prime has two distinct roots, and at any two distinct primes all pairs of roots have the CRT frequencies with absolute error \(O(p/T)\). Thus
\[
 |\mathbb E W_p|\ll y^2\log y/T=o(1),\qquad
 \mathbb E W_p^2\le 2\sum_{q<p}\log^2 q/q+O(y^3\log^2 y/T).
\]
The last expression is at most \(1.1\log^2 p\) for \(P_0\) and then \(t\) large enough. The one-sided variance inequality gives \(\Pr(W_p\ge-\log p)\ge0.4\). Indeed for centered \(Z\) of variance \(v\) and \(h>0\), applying Markov to \((Z-v/h)^2\) bounds \(\Pr(Z\le-h)\) by \(v/(v+h^2)\).

Discard a conditional proportion at most \(0.11+o(1)\) for any larger available prime up to \(y\) dividing \(m\), and at most \(0.11+o(1)\) for any other member of \(U\) dividing \(V\). The latter makes the surviving sets disjoint. The gain of \(\log p\) covers the small-prime deficit on the survivors. At least \(0.15\) of the conditional rows survive for each \(p\). Summation yields more than \(1/100\) of all rows, even after removing a possible zero of \(m\).

**Larger primes and powers.** For \(y<q\le T\) all factors of \(m\) at primes dividing \(A\) divide \(V\) at least once, except possibly \(q\mid d\). In fact the exact exception is \(q\nmid A/d\). Remove the rows hit in \(m\) by any available prime in this range or any prime of \(d\). This costs at most \(1/1000+o(1)\) by counting residue classes, since \(k\) is fixed, \(T\le t^{4.1x}\) and \(\pi(T)=O(T/\log T)\).

For \(m\ne0\) its prime powers up to \(T\) contribute on average at least
\[
 \sum_{q^j\le T,\ q\nmid a}\frac{\log q}{q^j}-O(1)
 \ \ge\ \log T-\log a-O(1).
\]
This counts each level \(q^j\mid m\) separately. Rounding and removing a zero cost \(O(1)\) by the prime-power sum estimate. The inequality follows already from first powers. Here averages are divided by the full row count, giving a zero row weight zero. As \(|m|\le 2Tt^\delta\), the proportion with a prime factor \(>T\) is at most
\[
 \frac{2\delta\log t+O(1)}{\log T}<1/1000
\]
for large \(t\). Also the mean of \(\log(|m|/\operatorname{rad}(|m|))\) on nonzero rows is bounded absolutely. The main sum is bounded by \(\sum_q\log q/(q(q-1))\) and the rounding error is \(O(\sqrt{2Tt^\delta}\log^2(2Tt^\delta)/T)=o(1)\). Hence removing fewer than \(1/1000\) of the rows suffices to bound this loss by an absolute constant. Finally remove \(|m|<T/1000\), costing at most \(2/1000+o(1)\).

A positive proportion remains. At each such row \(s_t(V)\gg |m|\gg T\), so \(s_t(n+i)=d\,s_t(V)\gg t\). Summing over \(\mathcal D\) with the bounded overlap already proved and using the threshold criterion proves Theorem 2.

## Theorem 3. A growing number of centers

Argue by contradiction. Suppose \(t\to\infty,\ f/t\to0\), with at least the stated mass \(\eta\) covered by the sets \(C\). Assign each covered prime \(p\) to one such \(r=r_p\). Define two further disjoint prime intervals
\[
 B_0=[t^{0.0001},t^{0.000100002}],\qquad
 B_1=[t^{0.00022},t^{0.00023}].
\]
Let \(\mathcal E\) consist of all products \(e\) of \(h=4990\) distinct primes of \(B_0\). Thus
\[
 t^{0.499}\le e\le t^{0.49900998},\qquad
 \sum_{\mathcal E}1/e\longrightarrow \frac{(\log(1.00002))^h}{h!}>0.
\]
The small constant is immaterial. By Theorem 2 with \(a=1,b=-r,x=0.0001\),
\[
 \sup_{0\le r\le t}\sum_{q\in B_0,\ q\mid n+r}1/q=o(1).
\]
Consequently the \(e\)'s sharing a prime with \(n+r_p\) have reciprocal mass \(o(1)\) uniformly in \(p\), by summing first on a shared prime. The remaining pairs \((e,p)\) have \(\sum 1/(ep)\gg_\eta1\).

The proof will produce \(\gg t/(ep)\) singleton positions divisible by \(ep\) for almost all these pairs, where divisibility of a position means divisibility of \(n+i\). We first control how often exceptional positions could be counted.

### Accounting for overlap

For uniform \(i\) let \(H_0,H_B\) count the divisors of \(n+i\) that are primes in \(B_0,B\), respectively, and \(Z=\binom{H_0}h\). Then
\[
 \mathbb E H_B^2=O(1),\qquad \mathbb E H_0^{2h+1}=O(1).
\]
Indeed any product of at most two distinct primes of \(B\), or of at most \(2h+1\) distinct primes of \(B_0\), is at most \(t\), since \(2(0.4992)<1\) and \(9981(0.000100002)<1\). Its divisibility probability is at most twice its reciprocal. Expand the moments, grouping equal primes. The reciprocal prime sums are bounded.

Write \(E=\{i:s_t(n+i)>t\}\). Then \(|E|/t\to0\) by uniqueness, so \(\mathbb E[1_E Z^2]=o(1)\), by splitting at \(H_0=L\) and bounding the two parts by \(L^{2h}|E|/t\) and \(O(1/L)\). Cauchy–Schwarz now yields
\[
 \mathbb E[1_E Z H_B]=o(1). \tag{1}
\]
This controls every pair \((e,p)\) under consideration, with no bound on the number of distinct centers at a single site.

### An elementary inverse-residue estimate

Take a dyadic block \(P\le u<2P\) contained in \(B\), with \(P\) an integer power of 2. Here \(u\) ranges over **all integers** coprime to a fixed \(e\in\mathcal E\). Fix an integer \(A\) coprime to \(e\), and let \(v=v(u)\) be the representative of \(A/u\) modulo \(e\) in \([0,e)\). For any \(Q\) coprime to \(e\), and any residues \(c,d\pmod Q\), we claim
\[
 \Pr(u\equiv c,\ v\equiv d\bmod Q)=Q^{-2}+O(t^{-0.12}). \tag{2}
\]
All implied constants may depend on the fixed \(h\).

Here is a proof to keep the cancellation estimate explicit. Write \({\rm e}_l(w)=\exp(2\pi\mathrm i w/l)\) and
\[
 S(a,b;l)=\sum_{x\bmod l,\ (x,l)=1}{\rm e}_l(ax+bx^{-1}).
\]
For prime \(l\), orthogonality shows that \(\sum_{a,b\bmod l}|S(a,b;l)|^4\) equals \(l^2\) times the number of ordered quadruples of nonzero residues with equal pair sums and equal pair sums of inverses. If the common sum is zero there are at most \(l^2\) choices. Otherwise the common inverse sum determines the product given the sum, leaving at most two possibilities for the second ordered pair after the first is chosen. Thus the fourth-moment sum is at most \(3l^4\). Each nonzero parameter pair has \(l-1\) distinct pairs \((aw,b/w)\) with identical sum, by change of variable. Therefore \(|S(a,b;l)|\le 2l^{3/4}\) unless both parameters vanish. By CRT and squarefreeness,
\[
 |S(a,b;e)|\le 2^h e^{3/4}(a,b,e)^{1/4}.
\]

Let \(U,V\) now denote the integer progressions in \([P,2P),[0,e)\) with residues \(c,d\bmod Q\), of lengths \(U_0,V_0\). Define \(\widehat U(j)=\sum_{u\in U}{\rm e}_e(-ju)\), and similarly for \(V\). Fourier inversion counts the desired pairs by
\[
 e^{-2}\sum_{j,k\bmod e}\widehat U(j)\widehat V(k)S(j,kA;e).
\]
The constant term is \(\varphi(e)U_0V_0/e^2\). For any \(b\mid e\),
\[
 \sum_{j\ne0\bmod e,\ b\mid j}|\widehat U(j)|\ll(e/b)\log(2e)
\]
by the geometric-series estimate, since multiplication by \(Q\) permutes residues modulo \(e/b\). The same holds for \(V\). Majorize \((j,k,e)^{1/4}\) by \(\sum_{b\mid e,\ b\mid j,\ b\mid k} b^{1/4}\). The terms with both frequencies nonzero are \(O_h(e^{3/4}\log^2(2e))\) after division by \(e^2\), and those with one zero frequency are \(O_h(e^{3/4}(U_0+V_0)\log(2e)/e)\). Divide by the number \(P\varphi(e)/e+O(2^h)\gg P\) of eligible integers and use \(U_0=P/Q+O(1), V_0=e/Q+O(1)\). Since \(P\ge e\ge t^{0.499}\), the error is \(O_h(e^{-1/4}\log^2(2e))=O(t^{-0.12})\), proving (2).

### Forcing a product beyond the interval length

Fix \(e,r,P\) as above with \((e,n+r)=1\). Let \(\sigma=1\) if \(r\le t/2\), and \(-1\) otherwise. Use (2) with \(A=-\sigma(n+r)\). Put
\[
 M=\lfloor t/(16Pe)\rfloor,\qquad
 i_j=r+\sigma u(v+ej),\qquad M\le j<2M .
\]
Since \(M\gg t^{0.00179}\) and \(0<u(v+ej)<4PeM\le t/4\), these are distinct positions in \(I\). Always \(e\mid n+i_j\). If \(u=p\) is an assigned prime with \(p\mid n+r\), then also \(p\mid n+i_j\).

Count \(q\in B_1\) satisfying \(q\nmid u\) and \(q\mid n+i_j\), and call the result \(H_j\). For \(9\le b\le18\) set
\[
 Z_b=M^{-1}\sum_{M\le j<2M}\binom{H_j}b.
\]
We claim that outside \(O(Pt^{-0.00022})\) integers \(u\) in the eligible block, \(Z_9\gg1\) and every \(Z_b\ll1\).

First calculate expectations as if \((u,v)\) were independent uniform residues at each \(q\), independently between primes. The probability of a hit at \(j\) is \(w_q=(1-1/q)/q\). For a hit at both \(j,j'\) the probability is \(w_q1_{q\mid j-j'}\), since \(e\) and the allowed \(u\)'s are units. It follows that
\[
 \mathbb E Z_b\to \frac{(\log(23/22))^b}{b!},\qquad
 \operatorname{Var} Z_b=O(t^{-0.00022}+M^{-1}).
\]
For the variance expand in pairs of \(b\)-element sets. Disjoint sets give zero covariance. For nonempty intersection with prime product \(g\), the joint probability averaged over the pair of indices is at most
\((1/g+1/M)\prod_{q\ {\rm in\ union}}w_q\).
The sum of these products over the pairs is bounded by the bounded reciprocal mass and the bounded number of representations of a union. Also \(g\ge t^{0.00022}\).

These estimates transfer to the actual distribution on \(u\). Each term of either moment depends on residues modulo a product \(Q\) of at most 36 primes, so \(Q\le t^{0.00828}\), coprime to \(e\). Its error by (2) is \(O(Q^2t^{-0.12})\). There are at most \(O(t^{0.00828})\) choices of the prime sets per pair of indices, and the index sums are normalized averages. Total error is \(O(t^{-0.09})\). Chebyshev's inequality proves the claim.

The identity expressing \(\binom H9^2\) as a nonnegative linear combination of \(\binom Hb\) for \(9\le b\le18\) counts pairs of 9-subsets by their union. Thus Cauchy–Schwarz shows that \(\gg M\) indices have \(H_j\ge9\) for each nonexceptional \(u\). For an assigned prime \(p=u\) this forces \(s_t(n+i_j)>t\), since the disjoint prime sets give exponent at least
\[
 0.499+0.4991+9(0.00022)=1.00008.
\]

### Summation

Discard the at most two incomplete dyadic blocks at the ends of \(B\), of total prime reciprocal weight \(O(1/\log t)\) by the elementary prime estimate. For each \(e,P\) the union of exceptional sets over \(r\in C\) with \((e,n+r)=1\) has size \(O(Pt^{-0.00012})\). Its reciprocal weight summed over dyadic blocks is \(O(t^{-0.00012}\log t)=o(1)\), uniformly in \(e\). The retained assigned pairs still have \(\sum 1/(ep)\gg_\eta1\). Each contributes \(\gg t/(ep)\) incidences in \(E\), contradicting (1). This proves Theorem 3.

## The remaining uniform question

The quantifier on the center in (2) is decisive. With one \(r\) fixed, the bound on bad choices of the integer \(u\) is \(O(Pt^{-0.00022})\) for each \(e\). For an arbitrary CRT start, one can take \(r_p\) to be the least nonnegative residue of \(-n\bmod p\) for every prime \(p\in B\). There can be order \(P/\log P\) different choices in a block. Summing the exceptional-set bound over that many choices is useless. In (2), taking \(A=-\sigma(n+r_u)\) to depend on \(u\) would also invalidate the Fourier calculation. The same issue in Theorem 2 arises if \(b\) varies with \(d\).

Here is a precise sufficient next estimate. Suppose the reciprocal sums in Theorem 2 go to zero uniformly over its allowed \(a,b\) for each fixed \(x\). For every \(p\) in the full dyadic blocks of \(B\), choose its least residue \(r_p\) as above. Keep the pairs with \((e,n+r_p)=1\). Define \(G(e,p)\) to be the fraction of the \(M\) indices in the last proof with \(H_j\ge9\), using \(u=p,r=r_p\). It would suffice to show that
\[
 \sum_{e,p}\frac{G(e,p)}{ep}
\]
cannot tend to zero on any such sequence. Indeed the left side is bounded above by an absolute constant times the expectation in (1), since \(M\gg t/(ep)\). Theorem 2 already disposes of any counterexample sequence failing the premise after passage to a subsequence. The assertion about \(G\) is **unproved**. Theorem 3 gives the estimate for the covered pairs using their assigned representatives, which need not be least residues.

For a check on scope, \(n=t^3\) passes both necessary restrictions for a putative counterexample. Each \(an-b\) in Theorem 2 is a nonzero integer of size at most \(t^4\) for large \(t\), so the relevant sum is at most \(4t^{-x}/x\). In Theorem 3 each \(n+r\) has at most \(4/0.4991\) prime factors of the designated sizes, yielding a sum \(O(t^{0.0001-0.4991})\) even over all the allowed centers. Such polynomial heights are addressed by [separate prior work](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/bounty-session-2026-11-21/erdos461/polynomial-height.md). The restrictions alone supply no construction of sublinear growth.

## Verification scope

The [Lean source](lean/Sieve461.lean) proves the finite inequality behind Theorem 1 for a list of pairwise coprime moduli and any positive label function preserving their divisibility. See [the exact statement](lean/README.md). The build and fresh replay succeeded with zero proof holes and only standard axioms. Specializing the hypotheses to the smooth component, the analytic limits, and Theorems 2 and 3 are outside the Lean proof.

Two independent integer programs check the arithmetic of \(X,Y\) in Case A. The [direct program](oracle_direct.py) tests each divisibility. The [CRT program](oracle_crt.py) collects unions of prime sets and computes intersections of residue classes in the progression index by floor counts. For each \(j=0,\ldots,31\), both return \(j,\sum X,\sum Y,\sum X^2,\sum Y^2\) over the \(d\)-progression. The parameters vary the signs, step, moduli, degree and progression lengths. Each checker rejects 32 altered moment tuples, one per case. These are finite checks of identities. They cannot establish an asymptotic theorem.

Run the following from this directory.

```sh
./replay.sh
cd lean
lake build
lake env leanchecker --fresh Sieve461
```

The [replay script](replay.sh) runs the Python programs with 45-second limits under all three requested flag combinations. All six outputs match byte for byte. The [base output](logs/direct_base.txt) has SHA-256 `ef6eefa834a0c1edea26649ac9b067722b68bda481db76abad9fd065776c4eb8`. The Python source audit found zero floating-point literals or conversions, zero true division operations and zero bare assertions. No Python bytecode cache files were produced. The [build log](lean/build.log) and [fresh-check log](lean/leanchecker.log) record the Lean results.
