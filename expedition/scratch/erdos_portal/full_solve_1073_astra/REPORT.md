# Erdős #1073 — composite divisors of factorials plus one

**Partial resolution, 18 December 2026.** I cannot prove or disprove the proposed subpower bound. I obtain an unconditional upper bound of order $x/\log x$, an exact reduction to semiprimes with a polynomial size restriction, and two matching complete enumerations through $10^{12}$. In particular a global bound $O(x^{1/2})$ does **not** follow just from the range of the witness. I have no proof of $O(x^c)$ for any fixed $c<1$.

## Statement and status

The [live problem](https://www.erdosproblems.com/1073) asks whether $A(x)\le x^{o(1)}$, with
\[
 A(x)=\#\{u<x:\ u\text{ composite},\quad u\mid n!+1\text{ for some }n\}.
\]
We use $n\ge1$. Permitting zero makes no difference since $0!+1=2$. Integer cutoffs suffice by rounding a real cutoff upwards and using the bound at half the desired exponent. Write $F_n=n!+1$, and let $U$ be the set counted without the cutoff. Use $P^-,P^+$ for the smallest and largest prime factors, and $\Omega$ for prime factor count with multiplicity. All logarithms in estimates are natural.

The [teorth registry](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml#L19291-L19305) says **open**. The problem, discussion and claims pages had zero comments, proof claims and expositions when retrieved. No full proof was located in [humanfia/math](https://github.com/humanfia/math/tree/main/erdos), [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures), or the [0thernes account](https://github.com/0thernes?tab=repositories). That last check covered the names and descriptions of 195 repositories, selected trees and indexed searches. A [subdirectory pass](status/subtrees.json) recovered all 120,443 paths of the initially truncated open-math-agents tree. The matching proof assumes a bound that remains to be proved. See [audit and scope](status/README.md) and [HTTP and tree metadata](status/metadata.json). These checks cannot rule out an unindexed solution.

The [July working report](https://www.erdosproblemaday.com/report/1073) gives a density bound of order $x/\log\log x$. Bhav Jain's [December 13 preprint](https://zenodo.org/records/25141004) already gives the stronger $O(x/\sqrt{\log x\,\log\log x})$, a complete $10^{12}$ list and a heuristic against the conjecture. Both logarithms are inside the square root in [the paper source](https://github.com/BhavJain07/open-problems-results/blob/main/results/erdos-1073/paper/main.tex). The bound below improves that order. I make no priority claim.

Earlier reductions in open-math-agents separate [Wilson and other squarefree semiprimes](https://github.com/0thernes/open-math-agents/blob/480c335ac5c68105c151e2b5664104e475baa8d5/reductions/Erdos1073.erdos_1073.R1.H1.R1.lean) and [reduce the complement to squares and triples](https://github.com/0thernes/open-math-agents/blob/480c335ac5c68105c151e2b5664104e475baa8d5/reductions/Erdos1073.erdos_1073.R1.H2.R1.lean). The triangle estimate below eliminates the separate triple hypothesis and preserves the exponent of convergence.

## Main results

Write $B(x)$ for the part of $A(x)$ with $\Omega(u)=2$, **including squares**. For fixed natural $K$, let $B_K(x)$ count only those semiprimes having at least one witness $n$ with $u\le n^K$. Then
\[
\boxed{ A(x)=x^{o(1)}
 \ \Longleftrightarrow\ B(x)=x^{o(1)}
 \ \Longleftrightarrow\ \forall K,\ B_K(x)\le x^{o(1)}. }
\]
Here and below subpower means an eventual upper bound by $x^\varepsilon$ for each $\varepsilon>0$, with a threshold allowed to depend on $K$. In fact the Dirichlet series of $U$ and its semiprimes converge at **exactly the same positive real exponents**, including the endpoint. This gives the same upper growth exponent for both counts. [Lean proof](lean/Dirichlet.lean) · [Polynomial restriction](lean/Scale.lean) · [Detailed proof](methods/semiprime-exponent.md)

With $L=\log x$ and $\ell=\log L$, the strongest unconditional estimates from this investigation are
\[
 \boxed{ A(x)\le \log(8/5)\frac{x}{L}
                 + O\!\left(\frac{x\ell}{L^2}\right),\qquad
          A(x)-B(x)\ll \frac{x\ell^2}{L^3}. }
\]
The first is an upper bound, with no assertion that the constant is optimal. The detailed [analytic proof](methods/upper.md) uses the prime number theorem for the constant. **The asymptotic refinements are paper proofs.** A separate [elementary argument](methods/log-bound.md) establishes the order bound with the explicit constant $2+8\cdot10^6 e^{30}$ for every integer $x\ge2$, fully formalized in [Upper.lean](lean/Upper.lean). The finite estimates underlying the sharper results are also formalized. See the verification scope below.

## Why semiprimes suffice

A prime $p\mid u\mid F_n$ must exceed $n$, since otherwise it divides $n!$. For composite $u$,
\[
 (n+1)^2\le (P^-(u))^2\le u,\qquad
 (n+1)^{\Omega(u)}\le u,\qquad u\le F_n .
\]
Every composite divisor of a member of $U$ is again in $U$. For integer $x\ge2$, put $r=\lfloor\sqrt{x-1}\rfloor$. We have an exact **union**
\[
 A(x)=\left|\bigcup_{1\le n<r}\{d<x:\ d\text{ composite},\ d\mid F_n\}\right|.
\]
Summing the cardinalities counts incidences and gives an upper bound. Equality would require uniqueness of the witness for every counted modulus. The ceiling on $\Omega$ only restricts the length of a product. For example, $n=18$ alone has 41 different qualifying moduli below $10^{12}$.

For the reverse implication from semiprimes, fix $s>0$, and suppose $M=\sum_{b\in U,\,\Omega(b)=2} b^{-s}<\infty$. Index a symmetric array by primes and set
\[
 a_{ij}=\mathbf1_{ij\in U}(ij)^{-s/2}.
\]
The sum of squares of its entries is at most $2M$. Every qualifying triple $ijk$ contributes its weight to $\sum a_{ij}a_{jk}a_{ki}$. Repeated indices are allowed. Two applications of Cauchy–Schwarz bound this sum by $(2M)^{3/2}$. The converse that every triangle has a common witness is unnecessary.

Choose $N$ such that the semiprime tail over $b\ge N$ has mass at most $1/2$. A modulus with a witness $n\le N$ lies below $N!+2$. For any other modulus with at least four factors, remove two factors. Their product $b$ is at least $N$, and the remaining cofactor is composite and still in $U$. Thus the partial mass $D(X)$ below $X$ satisfies
\[
 D(X)\le \sum_{1\le u\le N!+1}u^{-s}+M+(2M)^{3/2}+\tfrac12D(X).
\]
This uniform bound proves convergence. Inclusion gives the converse. Finiteness for every $s>0$ is equivalent to the subpower estimate, by summing over dyadic ranges in one direction and bounding counts by weighted sums in the other. The Lean proof uses the rank of each member in increasing order for the first direction.

Finally $\omega(F_n)\le n$ for $n\ge1$, since $(n+1)^{\omega(F_n)}\le F_n\le(n+1)^n$. For each $s>0$ choose $K$ with $Ks\ge4$. Semiprimes lacking a witness with $u\le n^K$ have total mass at most
\[
 \sum_{n\ge1} n^2 n^{-Ks}\le \sum_{n\ge1} n^{-2}.
\]
This proves the last equivalence. A disproof therefore requires polynomially many **distinct semiprimes** along a subsequence in at least one fixed polynomial window. Higher products cannot furnish a counterexample on their own.


## Upper bounds and where they stop

**Small indices.** Rankin's inequality gives, for $0<s\le1$,
\[
 \#\{d<x:\exists n\in[1,N],\ d\mid F_n\}
 \le N x^s \exp\!\left(\frac{N^{1-s}}{1-2^{-s}}\right).
\]
One expands the finite Euler product over primes dividing each $F_n$, bounds their number by $n$ and uses $p\ge n+1$. This includes primes and 1. Taking $N\le L^b$, $b\ge1$, and $s=1-1/(2b)$ gives at most $N x^{1-1/(2b)} e^{4\sqrt L}$, a genuine fixed power saving for this range. At $N\le L$, taking any fixed $s>0$ arbitrarily small gives $x^{o(1)}$. For semiprimes alone, $n\le x^\theta$ gives $O(x^{3\theta})$ by the $n^2$ estimate. These arguments do not give a subpower bound for all $n$.

**Large indices.** If $n\ge x^{1/3}$, only semiprimes can occur. For each prime $p$, write $W(p)=\{1\le n<p:p\mid F_n\}$. The [fixed-gap estimate](status/gaps.md) and [block counting argument](lean/Average.lean) yield
\[
 \sum_{P\le p<2P}|W(p)|\le
 2P(\lfloor 2P/H\rfloor+1)+10H^4\le 256P^{8/5}
\]
for $P\ge2$ integral and the last inequality with $H=\lceil P^{2/5}\rceil$. In each length-$H$ block discard the first and last visits. For each interior visit $n$ with neighboring gaps $a,b$, cancellation gives two polynomial equations modulo $p$,
\[
 \prod_{i=0}^{a-1}(n-i)=1,\qquad \prod_{j=1}^b(n+j)=1 .
\]
Gaps are at least two. The two polynomials after subtracting 1 have no common complex root. Each distinct center gives a factor of $p$ in their integer resultant, whose absolute value is at most $H^{10H^2}$. Thus each gap pair costs at most $10H^2$ centers over all these primes.

At a given visit there are at most $n$ possible cofactor primes. [Average.global_semiprimes](lean/Average.lean) proves that even **without any bound on the other prime**, the number of qualifying semiprimes having a prime factor at most $Y$ is at most $1024Y^{13/5}$. In particular there is a power saving for $P^-(u)\le x^{5/13-\delta}$, $\delta>0$. Take $Y=x^{5/13}/L$ and bound the remainder by all pairs $Y<p\le\sqrt x$, $p\le q<x/p$. Partial summation with the prime number theorem gives the leading constant
\[
 \int_{5/13}^{1/2}\frac{dt}{t(1-t)}=\log(8/5).
\]
The error and the contribution of higher products are proved in [the analytic note](methods/upper.md). Its three-prime estimate uses the fact that common primes at $n<m$ divide $(n+1)\cdots m-1$, where 1 is subtracted from the entire product. Cauchy–Schwarz on short intervals bounds the third moment of the number of available primes. This saves a power on the range $\Omega\ge3$ and $P^+/P^-\ge x^\delta$ for fixed $\delta>0$. When factors are closer together, the small reciprocal sum of primes in the resulting intervals gives the logarithmic saving.

**Why the remaining range matters.** A single index with $n^{1-o(1)}$ distinct primes of size $O(n)$ dividing $F_n$ would already furnish $n^{2-o(1)}$ different semiprimes below $O(n^2)$. The size bound on $F_n$ and the roughness constraint allow that many small primes. For an explicit illustration replace $F_{P-1}$ by the product of all primes in $[P,2P)$, whose logarithm is $O(P)$. It meets those size and roughness inequalities for large $P$ and supplies order $P^2/\log^2 P$ pairs. This is a limitation of the inequalities, with no claim that such a configuration occurs for the actual factorial. Even a uniform constant upper bound for visits per prime would allow one index with many primes.

A sufficient **additional hypothesis** for $A(x)\le x^{1/2+o(1)}$ is that for every fixed $K$, the number of prime divisors of $F_n$ below $n^K+1$ is $n^{o(1)}$ uniformly as $n\to\infty$. Then $B_K(x)\le x^{1/2+o(1)}$ by summing over indices. For each $s>1/2$ choose $Ks\ge4$ and use the same tail and Dirichlet transfer. This hypothesis is necessary for a subpower result by taking pairs at any one index, but does not by itself give the required joint rarity over the indices.

I derived no such estimate from GRH, abc or Elliott–Halberstam. Bounds for prime counts in progressions leave a factorial target that changes with the prime. In $n!+1=F_n$, the usual abc inequality supplies a lower bound on the radical of $n!F_n$, compatible with many distinct prime factors of $F_n$. The [factorial exponential-sum literature](https://arxiv.org/abs/math/0403424) concerns individual moduli and related averages. For example additive orthogonality for $m=pq$ produces a main term $(p-1)/m$ for the number of visits below $p$. Even an error of size $\sqrt p$ per modulus swamps this main term. A useful argument would need cancellation across moduli or extra arithmetic structure. The failure of these applications says nothing about what those conjectures could imply by other methods.


## Lower bounds and candidate families

For a prime $p\ge5$, $F_{p-1}$ is composite with least prime $p$, by Wilson and $F_{p-1}>p$. Let $W_0(x)$ count such primes with $F_{p-1}<x$. Then $A(x)\ge W_0(x)\sim \log x/(\log\log x)^2$ by Stirling and the prime number theorem. In fact Liouville's result, quoted by [Erdős and Stewart, p. 516](https://www.renyi.hu/~p_erdos/1976-27.pdf), gives a distinct second prime for every $p>5$. Thus one may count squarefree semiprimes for these primes as well, at the cost of omitting 5. Choosing one divisor per prime here does not justify adding the two lower bounds, because the chosen product can be the entire factorial value.

Here are two additional contributions from [reflection](status/families.md). For $p=n+j+1$ prime we have
\[
 p\mid F_n \quad\Longleftrightarrow\quad j!\equiv(-1)^j\pmod p.
\]
* Take odd integers $5\le j\le J$ with $J<j!-j$. If $F_j$ is composite, use $F_j$. If it is prime, reflect with $p=F_j$ and use $F_{j!-j}$, a proper multiple of $p$. All output indices are odd, the two ranges are disjoint and both maps are injective on their branches. If $(J!)!+1<x$, the number of these inputs can therefore be **added** to $W_0(x)$. The odd reflection idea is already in Erdős and Stewart. This finite inequality quantifies it.
* There are unboundedly many even $n\equiv2\bmod 6$ with $n+1$ composite for which there are primes $p,q\equiv2\bmod 3$ with $pq\mid F_n$. They may coincide. Choose large $j\equiv2\bmod6$, take a prime $p\equiv2\bmod3$ in $j!-1$, and set $n=p-1-j$. Reflection works because $j$ is even. Since $p>j$ divides $F_n$, the indices are unbounded. The cofactor $F_n/p$ is $2\bmod3$ once $n\ge3$, so it supplies $q$. Neither construction places both primes at polynomial size in $n$.

For $p<q$ prime, a hit for $pq$ is exactly $W(p)\cap W(q)\ne\varnothing$. For $p=q$ one needs $p^2\mid F_n$, and a Wilson prime accounts only for the case $n=p-1$. Two tempting linear families, $q=3n+1$ and $q=4n+1$, are impossible by [finite-field power sums](methods/elementary-exclusions.md). If $q=2n+1$ then squaring the factorial congruence and applying reflection forces $n$ odd, so $n+1$ cannot also be a prime above 2.

A particularly direct sufficient criterion for a **negative** answer is polynomially many primes $p\le Y$ along an unbounded sequence of $Y$, each admitting a prime $p<q<p^2$ with
\[
 (q-p)!\equiv1\pmod q.
\]
Indeed $q-p$ is even for odd primes, and reflection at $q$ gives $q\mid F_{p-1}$ while Wilson supplies $p$. Products are below $Y^3$ and distinct by the least prime. This follows quantitatively from the inherited `pair_count_le`. There is no proof here that sufficiently many such primes exist. Fixed gaps cannot work indefinitely because $q$ divides the fixed nonzero integer $(q-p)!-1$.

## Exact census

The [prior inventory](prior_inventory.txt) records all 46 files, including intermediate data, binaries and build products. I read both briefs and the #1073 dossier, inspected the prior source, controls and logs, and parsed the tables. Its last complete census had 11,602 moduli below $10^{11}$. The interrupted $10^{12}$ hit file has only 14,418 records, all present in the new sweep. The prior build log showed a successful Lean build, but its checker log was empty. No completed parity log was present. The prior heuristic code is a random-residue model, with no separate proved exponential-sum estimate in the directory.

Both new searches enumerated **all** $(u,n)$ with $u<10^{12}$. They agree byte for byte, including the indices, with each other and with [Jain's previously published list](https://github.com/BhavJain07/open-problems-results/blob/main/results/erdos-1073/data/u_1e12.txt). Exactly 39 terms have a prime factor at least $355{,}000{,}000$, where Jain reports incomplete coverage by the second search. The full independent comparison here includes all 39. There are 23,071 distinct indices. Each of the 29,985 moduli in this finite range has exactly one witness.

| Strict cutoff | $A(x)$ | Semiprimes incl. squares | $\Omega=3$ | $\Omega\ge4$ |
|---:|---:|---:|---:|---:|
| $10^4$ | 28 | 28 | 0 | 0 |
| $10^5$ | 60 | 51 | 9 | 0 |
| $10^6$ | 131 | 113 | 16 | 2 |
| $10^7$ | 290 | 264 | 21 | 5 |
| $10^8$ | 719 | 689 | 23 | 7 |
| $10^9$ | 1,837 | 1,793 | 37 | 7 |
| $10^{10}$ | 4,562 | 4,490 | 64 | 8 |
| $10^{11}$ | 11,602 | 11,476 | 118 | 8 |
| $10^{12}$ | 29,985 | 29,765 | 208 | 12 |

Of the semiprimes, 29,758 are squarefree. The seven squares have $(p,n)$ equal to $(5,4),(11,5),(13,12),(47,23),(71,7),(563,562),(613,229)$. Only 5, 13 and 563 occur here at $p-1$. For $p\le q$, disjointly prioritizing $n=p-1$, then $2n+1=p$, then $2n+1=q$, the semiprime counts are 12,568, 3,109, 1,292 and 12,796 outside those three cases. Exactly 9,460 have $q<2p$. The largest witness is 995,118. For $5\le p\le10^4$ prime, 618 of 1,227 primes yield at least one partner in $(p,p^2)$ at $n=p-1$, giving 876 pairs. This test is complete because $pq<p^3\le10^{12}$. See [structure.log](data/structure.log) and its [exact analysis script](data/structure.py).

The old [OEIS file](../full_solve_1073/ext_oeis/b256519.txt) agrees term by term on 4,562 values of [A256519](https://oeis.org/A256519). At $10^{11}$ the prior empirical model gave 11,046.0 against 11,602 observed. It weights candidate cofactors $m$ by $|W(p)|/m$ for least prime $p$, a prediction for incidences with uncontrolled correlations. Jain's [corrected heuristic](https://aixiv.online/abs/2612.04324) predicts $(16+2\sqrt2)\sqrt x/\log^2 x$, which would make the answer negative. The deterministic Wilson and half-factorial cases motivate the corrections. The finite census cannot decide the asymptotic question.

### How much of the census lies in the polynomial windows?

At $X=10^{12}$, only 1,457 semiprimes fall outside the first nonempty window $u\le n^3$. The window with $K=2$ is empty by $(n+1)^2\le u$. For the data below, a Wilson pair means $n+1$ equals the least prime. The power test uses exact integers.

| $K$ | $B_K(X)$ | Distinct witnesses | Wilson pairs | Squares |
|---:|---:|---:|---:|---:|
| 3 | 28,308 | 22,473 | 12,306 | 6 |
| 4 | 29,499 | 22,995 | 12,523 | 6 |
| 5 | 29,676 | 23,051 | 12,556 | 7 |
| 6 | 29,728 | 23,065 | 12,563 | 7 |
| 8 | 29,760 | 23,069 | 12,568 | 7 |
| 10 | 29,765 | 23,071 | 12,568 | 7 |

For example, $537913\cdot1000357$ at $n=17$ requires $K=10$. No larger exponent is needed in this census. This finite observation cannot replace the quantifier over all fixed $K$ in the reduction.

## Verification and reproduction

**Arithmetic.** The two programs start with the cutoff alone and share no source code or prime tables. [Oracle A](compute/prime.cpp) bounds each prime by $q(n+1)<x$, iterates factorial residues forward, lifts to prime powers, and [combines multisets](compute/combine.py) by index. [Oracle B](compute/reflected.c) scans Wilson tails backwards up to $\lfloor\sqrt{x-1}\rfloor$, builds the small cofactors and attaches the single possible larger prime using a separate segmented sieve and chunked integer products. A [third check](compute/direct.cpp) tries every permissible index modulo each reported composite. It checks the soundness of every row and the completeness of the indices for each reported modulus. Completeness of the modulus list rests on the two exhaustive searches. See [algorithm proofs, overflow bounds and run details](compute/README.md).

* [Oracle A list](compute/pairs_1e12.txt) and [Oracle B list](compute/reflected_1e12.txt) have SHA-256 `2c8ccdcf7fc248f08dd45b47b1bd58d76d6f2258cfb5c7625a048e181a05f320`.
* [Negative controls](compute/audit.log) passed **39/39**. These include 34 direct rejections and five tests of missing rows against the two reference sets. The [small boundary checks](compute/boundaries.log) passed for 167 cutoffs.
* [R4 parity](compute/parity.log) passed **3/3**. There was one full search per independent algorithm at $10^{12}$. Each of the three modes regenerated both searches at $10^{10}$ and compared to the full prefix. Each also regenerated the full list from the prime certificate, compared both full lists, checked the full moduli directly and replayed the controls. The computational core uses integers throughout, with no bare assertions and no bytecode caches.
* [Offline verification](verify.sh) checks the saved hashes, comparisons, classification parity, source constraints and Lean results. Run it from this directory. The three longer commands below regenerate the searches, the parity checks and the kernel replay if desired.

```bash
timeout -k 5 300 bash verify.sh
timeout -k 5 3900 bash compute/run.sh
timeout -k 5 1800 bash compute/parity.sh
timeout -k 5 2800 bash lean/replay.sh
```

**Lean 4.33.1.** `lake build` and `lake env leanchecker --fresh -v Astra1073` both returned **0**. The placeholder scan found zero `sorry` or `admit` tokens. The printed theorem dependencies use only `propext`, `Classical.choice` and `Quot.sound`. The [entry module](lean/Astra1073.lean) imports the entire local development, including the adapted [prior module](lean/Erdos1073Partial.lean). There are 17 modules and 2,986 source lines. Lake uses the pinned Mathlib release and the existing local package cache. [Source hashes](lean/sources.sha256) identify the files for [the build](lean/build.log) and [fresh replay](lean/results.log). The [offline verification log](verification.log) records the final checks.

| Checked statement | Lean declaration or file |
|---|---|
| Witness bound, Wilson lower count, reflection and pair criterion | [Erdos1073Partial](lean/Erdos1073Partial.lean) |
| Same exponents of Dirichlet convergence for $U$ and its pairs, and equivalent subpower bounds | [Astra.mass_iff and Astra.erdos1073_iff](lean/Dirichlet.lean) |
| Equivalence with all fixed polynomial windows | [Astra.polynomial_iff](lean/Scale.lean) |
| Explicit $x/\log x$ bound | [Astra.global_upper](lean/Upper.lean) |
| Initial segments and polylogarithmic indices | [Astra.rankin_segment and Astra.rankin_polylog](lean/Rankin.lean) |
| Fixed gap pairs and cutoffs on one prime factor | [Gaps.sum_centers](lean/Gaps.lean) and [Average.global_semiprimes](lean/Average.lean) |
| Finite cubic and three-block estimates | [Incidence.cubic and Incidence.triples](lean/Incidence.lean) |
| Odd-index additive lower bound and even pairs outside the Wilson indices | [OddFamily.combined_lower and OddFamily.even_pair](lean/OddFamily.lean) |
| Thirds and quarters exclusions | [Astra.thirds_excluded](lean/Exclusions.lean) and [Astra.quarters_excluded](lean/Quarters.lean) |

**Limits of verification.** Some arguments still lack a Lean formalization. The prime number theorem and Stirling asymptotics, the final dyadic summations and concentrated-factor argument for the sharper upper estimates, the alternative Euler product proof and the conditional discussions are on paper. The two searches and measured counts have independent computational verification outside Lean. The formal statements neither assume nor prove a solution to #1073. The outstanding question is whether, for some fixed $K\ge3$ and some $\delta>0$, arbitrarily large $x$ admit at least $x^\delta$ different semiprimes $pq<x$ with $pq\mid n!+1$ and $pq\le n^K$ for some common $n$. An affirmative answer to that question would disprove the proposed bound. A negative answer would prove it.
