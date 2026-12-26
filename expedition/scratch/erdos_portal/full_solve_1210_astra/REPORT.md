# Erdős #1210 — prime covers, fluctuations and an exact finite bound

**18 December 2026 · Open · Partial results**

I did not obtain an absolute bound for all centers or an unbounded sequence of excesses. The closest uniform estimate proved here is
\[
 \boxed{M(n)\le F(n)\le 2\log\log n+O(1).}
\]
The coefficient needed is 1. Even an estimate with coefficient \(1+o(1)\) would require control of the additive error. The main advances in this investigation are a quantitative exceptional-set estimate, a secondary term for the mean, an exact obstruction to fixed prime prices, and an independently checked bound through ten million. The analytic arguments are research proofs for review. The [verification section](#verification) identifies exactly what has been checked in Lean.

## Problem and status audit

For an integer \(n\ge2\), put
\[
 M(n)=\max_{A\subseteq\{1,\ldots,n-1\},\ \gcd(a,b)=1\ (a\ne b)}
       \sum_{a\in A}\frac1{n-a},
 \qquad S(n)=\sum_{p<n,\ p\ \mathrm{prime}}\frac1p .
\]
The [live question](https://www.erdosproblems.com/1210) asks whether \(\sup_n(M(n)-S(n))<\infty\). The value 1 belongs to every optimum, and \(n=1\) has no terms. The earlier 1977 question about primes *above* a center is distinct. The [discussion](https://www.erdosproblems.com/forum/thread/1210) has three posts. The [claim tab](https://www.erdosproblems.com/forum/thread/1210/proof-claims) has zero claims and the page has zero expositions. The direct captures and [hashes](evidence/live.sha256) are in evidence/. The [teorth registry](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml#L22973-L22989) marks the problem open. [Formal Conjectures PR 3809](https://github.com/google-deepmind/formal-conjectures/pull/3809) adds statements.

The [GitHub audit](evidence/github/README.md) gives source IDs, paths, query scope and limitations. No resolution surfaced in [Humanfia](https://github.com/humanfia/math/tree/main/erdos), [1337isnot1337](https://github.com/1337isnot1337/solved-conjectures) or [0thernes](https://github.com/0thernes/unsolved-mathematics). The first two are searches for prior art. The 0thernes mirror also records an open status. Absence from the inspected records does not rule out a proof elsewhere.

### Starting point

I read the earlier brief, both dossier formats and the prior run's source, evidence, claim lists, scan output and Lean logs. [prior.sha256](prior.sha256) inventories its 39 regular files relative to the original directory, including generated build artifacts. The old run had made an exact optimizer through 1500, prepared an upper-bound claim through 100000, and recorded exploratory scans through a million. Its final checker log was empty. Its C text parser limits the numerator field for EXACT to 63 characters, below several positive inputs. The old checks are therefore not assumed to have passed. The [original Lean module](lean/Erdos1210Partial.lean) is reused with narrowed imports. The new oracles use separate implementations and verify bounds by feasible prices, without relying on exhaustive optimization at all centers.

[Bado](https://www.researchgate.net/publication/405212040_A_Dyadic-Farey_Reduction_for_an_Erdos_Problem_on_Pairwise_Coprime_Sets) discusses distance windows. [Li v2](https://arxiv.org/abs/2606.17955) proves average and almost-all estimates and a \(2+\varepsilon\) pointwise coefficient. The [working report](https://www.erdosproblemaday.com/report/1210) gives support compression and exact values through 1000. A [separate computation](https://github.com/arhancanli/quantavane-erdos-results) reports exact results through 1794. I found no full solution and make no priority claim for the results below.

## Results at a glance

Let \(b=e^{-\gamma}\), \(d=n-a\), \(P^-(1)=\infty\). Let \(L(n)\) be the sum over the **strict self-rough** distances, those with \(P^-(n-d)>d\). They give a feasible integer packing. Let \(F\) denote the fractional prime-capacity optimum, including 1, and \(U\) the first-hit upper bound, obtained by paying once for the largest weight at each least prime factor and separately for 1.

| Result | Scope and proof |
|---|---|
| \(M\le F\le U\le2\log\log n+O(1)\) | Uniform. [Endpoint sieve proof](analysis_upper/Tails.md#1-deterministic-estimates) |
| \(\#\{N<n\le2N:U(n)>S(n)\}\ll N\exp(-c(\log N)^{(1-b)/(2-b)})\) | Absolute \(c>0\). [Block variance and high moments](analysis_upper/Tails.md) |
| \(\sum_{N<n\le2N}\lvert W(n)-b\log\log N\rvert^r\ll_r N\) | Every fixed \(r>0\), for \(L\le W\le U\). At \(r=2,\ W=L\) this gives [Li (4.3)](https://arxiv.org/pdf/2606.17955v2#page=10). |
| \(\sum_{n\le N} W(n)=bN\log\log N+c_WN+o(N)\) | \(W=M,F\). [Constants, limiting law and proof](MeanAndGap.md). In particular \(c_F>c_M\). |
| \(M(n)\ge b\log\log n+(1-b)\log\log\log n-O(1)\) | Infinitely often by [averaging primorial multiples](analysis_lower/Fluctuation.md). |
| \(M(n)\le F(n)\le S(n)+1\) | Every \(2\le n\le10^7\), equality exactly at \(2,3,4,6\). [Two independent calculations](verify/README.md). |

## What the dual argument does and where it stops

For every prime \(p<n\) a nonnegative price \(y_p\) must cover each column \(2\le a<n\) by
\(\sum_{p\mid a}y_p\ge1/(n-a)\). The empty support needs its own term \(1/(n-1)\). Pricing in descending prime order and paying only the residual at the smallest prime gives a feasible cover \(T\le U\) for every \(n\). [Prices.md](Prices.md) gives the recursion, the exact primal-dual slack formula and its consequences.

One obstruction is exact. If each baseline price \(1/p\) must be retained, the **minimum** additional cost, even allowing arbitrary joint charges over all supports, is
\[
 E(n)=\sum_{2\le a<n}
 \left(\frac1{n-a}-\sum_{p\mid a}\frac1p\right)_+ .
\]
All positive deficits have disjoint supports, so no increase can help two of them. Paying each deficit on its least factor meets this lower bound. In mean this costs \(b\log\log N+O(1)\) extra. In fact any fixed nonnegative baseline profile of total mass \(O(1+\log\log N)\) up to \(N\) needs this same mean positive increase. A successful proof must permit substantial redistribution. The argument does not preclude \(n\)-dependent prices of small total cost.

At the other extreme, prime-only columns already require the shifted-prime sum. Charging small factors cheaply leaves the following analytic gap. The selected distances with least prime at most \(d/(2\log d)\) cost \(O(1)\) in total. Sifting the others on a window of length \(x\) gives an upper count \(2x/\log x+O(x\log\log x/\log^2x)\). The error integrates to a constant. The leading coefficient contributes twice the target. As the [forum discussion](https://www.erdosproblems.com/forum/thread/1210#post-5296) points out, substituting \(\pi(x)+O(x/\log^2 x)\) as a routine window bound would imply an unresolved short-interval prime inequality. The proof here does not use that substitution.

The quantitative improvement for almost all centers comes from taking second moments **within** blocks \(T<\log d\le2T\). For a pair the normalized local product is a nonnegative divisor expansion \(\sum_{q\mid h}c_q\) in the gap \(h\) with \(\sum c_q/q=1\). The cumulative excess is nonpositive by the floor inequality. Decreasing harmonic weights retain the sign. Taking square roots of the errors before summing blocks avoids any need for a pair asymptotic in the fixed-power tail, whose total is deterministically bounded. Higher moments on the shorter distances give the stated exceptional-set estimate. Even that bound permits infinitely many exceptional centers.

## Lower constructions and the integrality gap

The prefix of distances through \(Y<n\) has a sharp extremum **relative to \(L_Y\)**. For \(W=M,F\),
\[
 0\le W_Y-L_Y\le\sum_{p\le Y}\frac1{p+(n\bmod p)}
                \le\sum_{p\le Y}\frac1p .
\]
Equality with the last sum holds exactly when \(\prod_{p\le Y}p\mid n\). At these centers adjoin every \(n-p\), \(p\le Y\), to the full self-rough set. Each new element has least factor exactly \(p\). All selected distances satisfy \(P^-(n-d)\ge d\), which ensures coprimality. This disproves \(M=L+O(1)\). The primorial required to realize this gain grows too quickly for it to refute the original inequality.

The premium \(W_Y-L_Y\) increases in \(Y\) and is periodic in \(n\) at every fixed \(Y\). Its limiting random-residue version \(G_W\) gives \(c_W=c_L+\mathbb E G_W\) with explicit \(c_L\). [MeanAndGap.md](MeanAndGap.md) proves convergence on the integers, computes the triple-logarithmic tail of the limiting premium, and gives the exact support of the limiting law of \(F-M\). A limiting law for \(M-b\log\log n\) remains a separate question.

In particular [the exact primal and dual certificates](gap/README.md) give
\[
 F(1328)-M(1328)=\frac{25376786565731}{9318778155326520}>0 .
\]
Three columns \(1309,1323,1326\) form a triangle of conflicts with no prime common to all. The root assigns each coefficient \(1/2\). Splitting on 1326 gives two integral optima certified by matching prices. The gap persists within any fixed tolerance on a set of positive lower density. There is also an explicit sequence \(n=1328+\prod_{p\le T}p\) with liminf gap at least the displayed value. Neither conclusion implies an unbounded packing defect relative to \(S\).

The two remaining estimates concern different terms in the identity
\[
 M(n)-S(n)=\big(F(n)-S(n)\big)-\big(F(n)-M(n)\big).
\]
Uniformly bounding the first bracket above would suffice. Conversely a fractional excess alone could be lost on rounding. The first bracket has the exceptional-set estimate above. The second has a limiting law, and a uniform bound on it remains unproved.

## Exact finite result

For every \(2\le n\le 10^7\) outside the following seven centers, the two independent checks give the **strict** upper bound \(F(n)-S(n)<479/500\). At each listed center \(F(n)=M(n)\).

| Center | Exact common defect |
|---|---|
| \(2,3,4,6\) | \(1\) |
| \(204\) | \(79238096535390154478342194618765038722392907207825438/81727606403062853596766096017766921944452742445065375\) |
| \(10\) | \(61/63\) |
| \(84\) | \(103220637765368/107696803003075\) |

The [witness file](verify/leaders) lists all seven integer sets. An event sweep and an independent block calculation left the same [281 centers](verify/shortlist.a) for tighter pricing. On these, both checkers verify every original column. The calculation supplies bounds throughout the range and exact values at the listed centers. It does not compute \(M(n)\) exactly at every other center. The equality examples show any constant valid for all \(n\ge2\) must be at least 1.

## Verification

* [Oracle specification](verify/README.md), [R4 log](verify/replay.log), [period checks](verify/periods.log), [gap generator replay](verify/generator.log). Both implementations use integers and rational numbers. Three modes agreed byte for byte on the decisions. Each rejected 115 negative controls per mode. The compiled scans were run with time limits, including the address and undefined-behavior sanitizer builds. The 480480 exact prefix values also agree, giving \(\mathbb E G_M\ge4342506239/10821610800\).
* [Lean 4 umbrella](lean/Final1210.lean), [build and axiom printout](lean/build.log), [kernel result](lean/results.log), [checker log](lean/checker.log). The package pins Lean and Mathlib v4.33.1. Its local package symlink uses the same dependency cache as the original run. The prerequisites are that cache or an equivalent Lake installation of the manifest dependencies. The modules contain no placeholders, new axioms or native-decision shortcuts.
* **Formal scope is partial.** The following table separates the checked results from the analytic and computational work. The final umbrella imports the entire local development, including the earlier elementary lemmas. The original target statement is absent from the proved conclusions.

| Lean source | Checked content |
|---|---|
| [Erdos1210Partial](lean/Erdos1210Partial.lean), [Primorial](lean/Primorial.lean) | Strict and weak rough constructions, first-hit bound, small-factor charge, exact primorial gain and its unboundedness over \(L\) |
| [Dual](lean/Dual.lean), [Premium](lean/Premium.lean) | Weak duality and slack, recursive prices, positive deficits, matching lower and upper bounds for required price increases |
| [Prefix](lean/Prefix.lean), [PrefixMax](lean/PrefixMax.lean), [Tail](lean/Tail.lean) | Integer optimum over distance prefixes, periodicity, monotonicity, sharp equality criterion, tail decomposition with arbitrary cutoffs |
| [Fractional](lean/Fractional.lean) | Rational capacities, periodicity, restriction, extension, excess and tail control for feasible vectors |
| [Factors](lean/Factors.lean), [Covariance](lean/Covariance.lean) | Normalized product expansion, signed off-diagonal bound and finite variance inequality with explicit count-discrepancy hypotheses |
| [Mean](lean/Mean.lean) | Period means, convergence given a vanishing mean tail and transfer of an assumed reference expansion to the integer optimum |

The uniform analytic sieve estimates, high moments, limiting distributions, asymptotic constants, lower fluctuation, and infinite gap transfer are paper arguments. In particular the hypotheses of the Lean mean-transfer and variance lemmas are discharged analytically in the notes. The numerical certificates and range are checked externally. **A Lean proof of every analytical step and of the finite scan was not completed.**

To reproduce from this directory, use the following commands. They recompute the numerical range, the periodic averages, the simplex witnesses, and the Lean replay.

~~~sh
timeout -k 5 900 bash verify/replay.sh
timeout -k 5 570 bash verify/periods.sh
timeout -k 5 210 bash verify/generator.sh
timeout -k 5 2400 bash lean/replay.sh
~~~

## Remaining problem

For \(B_A(m)=\#\{a\in A:n-a\le m\}\), put \(N=n-1\). Telescoping \(1/d=1/N+\sum_{m=d}^{N-1}1/(m(m+1))\) shows that the missing upper bound is precisely
\[
 \sup_{n,A}\sum_{m=1}^{N-1}\frac{B_A(m)-\pi(m)}{m(m+1)}<\infty .
\]
The endpoint term \((B_A(N)-\pi(N))/N\) has absolute value at most 1. The signed sum permits compensation across scales. The variance proof gives that compensation for most centers. A proof for every center, or a family with unbounded positive signed sum, is still missing.
