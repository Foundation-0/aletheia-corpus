# Erdős–Selfridge #647 · Astra follow-up

**Partial result, 18 December 2026. The existence question remains open in this investigation.** I found neither a verified barrier above 24 nor a proof excluding all such integers. The strongest analytic conclusion concerns how far a growing divisor sieve can go. There are also unconditional exclusions of infinite families checked in Lean and a separate finite search of 4,096 families of congruences.

## The question and the prior work

Write $\tau(m)$ for the number of positive divisors. The [problem page](https://www.erdosproblems.com/647) asks for some $n>24$ with
$$
 F(n)=\max_{1\le k<n}(\tau(n-k)-k)\le2.
$$
I call such an $n$ a barrier. Equality is allowed. The [live forum](https://www.erdosproblems.com/forum/thread/647) displayed 18 comments and zero proof claims. The [GPU search](https://github.com/veljjanoski/erdos647) reports an exclusion to $10^{22}$. For different verification scopes see the [kernel certificate to $10^9$](https://arxiv.org/abs/2608.17880) and [reported Lean result to $10^{13}$](https://www.erdosproblems.com/forum/thread/647#post-9284). I read the earlier brief, receipt and [report](../full_solve_647/REPORT.md) before the new work. The previous two windows were left out of the search below. No external search bound is needed to prove the new results on their stated domains.

The analytic comparison most relevant here is [Kenny Choi's proof notes, pp. 2–13](https://github.com/debussie/erdos647-small-values/blob/main/Proof.pdf). They already give an $X\exp(-c\sqrt{\log X})$ upper bound for barriers. The [Yi Yu preprint abstract](https://aixiv.online/abs/2612.01337) gives stretched exponential bounds at higher heights. See also [Cinna Davis and OpenAI Codex on typical divisor heights](https://itsdavis.com/solved-conjectures/results/erdos-barrier-heights/). Typical behavior alone does not decide pointwise existence. I found no complete solution in the sources checked. This is a targeted check, with no claim of priority or exhaustive literature coverage.

## 1. Sharp exponential order for truncated tests

Put $L=\log X$, $B=\exp(Y)$, and let $\tau_B(m)$ count *all* divisors of $m$ whose prime factors are at most $B$. This equals the divisor count of the entire $B$-smooth part of $m$, with full multiplicities. Use natural logarithms.

For some absolute $c,C,\eta>0$, uniformly for sufficiently large $Y\le c\sqrt L$, the following two bounds hold in $(X,2X]$.

* **Upper.** At most $O(Xe^{-\eta Y})$ integers pass even the test $\tau(d)\le k+2$ for every $1\le k<n$ and every squarefree $d\mid n-k$ with $d\le B$.
* **Lower.** At least $Xe^{-CY}$ integers pass $2\tau_B(n-k)\le k+2$ at **every** shift, and also $2\tau(n-k)\le k$ at every shift $k>L^3$ with $k<n$, yet have $\tau(n-1)\ge4$.

In particular the number of false positives for the paired test using divisors up to $B$ is $X\exp(-\Theta(Y))$ in this range. The inequalities go in the required directions because every divisor through $B$ is $B$-smooth, and if $d\le B$ all divisors of $d$ are in the pool. The construction even bounds twice the count when some complements would overlap. The doubled smooth count is a deliberately strong sufficient condition for passing these tests. It need not be a necessary condition for a true barrier when the entire shifted integer is smooth.

At $Y=c\sqrt L$, the lower bound is still $X^{1-o(1)}$. The matching exponent is for **truncated tests**. The lower bound for these tests implies no lower bound for true barriers.

**Proofs.** [AP.md](sieve/AP.md) proves the upper bound. It adapts Choi's method, with a contour estimate for the truncated polynomials. Their degrees bound the product of the primes needed at a detected shift. This supplies a single squarefree divisor of bounded size certifying the violation. The proof also counts multiple distinct violations and treats arithmetic progressions.

[Endpoint.md](sieve/Endpoint.md) proves the lower bound. The main issue is transferring a very small probability from independent prime residues to actual integers. For a specified record of prime factors, a block sieve gives relative error. In expanding over failed shifts, stop on each branch as soon as the cumulative product of hits becomes too large. The first crossing is charged only to the preceding failures and the shift that crosses. Summing over every possible continuation would lose the estimate. A tilt by the hit product to power $1/Y$ bounds this charge. Conditional divisor moments then control the omitted primes and the entire tail of true shifts. A [simpler proof below the endpoint](obstruction/Growing.md) needs only two ordinary Bonferroni truncations.

### Requiring a genuine prime at the first shift

[Prime.md](sieve/Prime.md) proves a further variant. For some absolute $c_1,C_1>0$, set $Y=c_1 L^{1/4}$. At least $Xe^{-C_1Y}/L$ integers satisfy the same smooth inequalities and true tail **and have $n-1$ prime**, but fail at $k=2$. The proof uses the prime number theorem in progressions with the possible exceptional character retained and a Selberg upper sieve for additional divisibilities. It imposes a prime factor $q>B$ of $n-2$ to guarantee the failure.

This locates a concrete limitation of adding the first primality condition to a growing sieve. Requiring both of the first two true shifts on the forced grid would already require simultaneous primality of $n/2-1$ and $n-1$. Infinitely many such pairs would imply infinitely many Sophie Germain primes. The original problem asks for just **one** example, so this implication gives no impossibility result.

### Bound for genuine barriers in chosen progressions

One convenient consequence of [AP.md](sieve/AP.md) is uniform over the starting point of any positive progression of $N$ terms with step at most $\exp((\log N)^D)$ for fixed $D>0$. Write $l=\log N$. Fix $A\ge0$ and $T=l^{\log 2}\exp(A\sqrt{\log l})$. Except for $O_{A,D}(N\exp(-\eta\sqrt l))$ terms, each term $n$ has at least $\eta\sqrt l$ distinct shifts $k\ge T$, $k<n$ admitting
$$
 d\mid n-k,\quad d\text{ squarefree},\quad d\le\exp(C\sqrt l),\quad \tau(d)>k+T .
$$
Constants here may depend on $A,D$. This supplies an upper bound for genuine barriers on a wide range of CRT progressions, and the proof gives a second estimate for larger $T$. The exceptional count can grow without bound.

## 2. Infinite families excluded in Lean

The [Lean source](lean/Obstruction647.lean), [theorem guide](lean/README.md) and [replay log](lean/build.log) are self-contained apart from Lean 4.37.1 and its Init library. For a barrier $n>24$ the file proves $360360\mid n$ and primality of $n/k-1$ for each
$$
 k\in\{1,2,3,4,6,12\}.
$$
This recovers known necessary conditions. In particular residues 2 and 8 modulo 12 cannot work. For these six $k$, the formalized consequences exclude $n=ka^t$ for $t\ge2$ and $n=k(a^t-b^t+1)$ for $a>b\ge0$, $t\ge3$. For $t=2$ the difference result assumes $a\ge b+2$.

There is also a result with an unbounded shift. For $0<k<a-b$ and $r\ge0$ let $D_r=a^{3^r}-b^{3^r}$. Then
$$
 \tau(kD_r)\ge 2^{r+1}\tau(k).
$$
Indeed $kD_i\mid kD_{i+1}$ and $(kD_i)^2<kD_{i+1}$, so complementary divisors double the count at each stage, starting from $k^2<kD_0$. Thus $n=k(D_r+1)$ is impossible whenever $2^{r+1}\tau(k)>k+2$. This does not supply such a chain for arbitrary large $n$.

## 3. Exact targeted search above the prior window

The search excluded **all 2,910,205,825 integers** satisfying
$$
 10^{22}+10^{15}<n\le10^{30},\qquad
 360360\mid n,\qquad
 \prod_{17\le p\le61,\ p\ {\rm prime}}p\mid n(n+2).
$$
By the Lean reduction this excludes barriers in that range with the displayed prime product condition even if the multiple-of-360360 requirement is omitted. It gives **no contiguous exclusion up to $10^{30}$**.

The prime product condition chooses either 0 or $-2$ independently at each of 12 primes. It includes the prior construction at cutoff 61 after dropping its extra prime-power conditions. The choices avoid hitting any of the 13 shifts below at these primes, since neither $k$ nor $k+2$ there has such a prime factor. There are 4,096 distinct classes modulo $1,407,460,576,312,883,651,799,240$.

Let $W=360360$. For $k\mid W$, $k\le24$, the list with $4\tau(k)>k+2$ is
$$
 1,2,3,4,5,6,8,9,10,12,18,20,24.
$$
For a prime $67\le p\le2003$, if $n=k\bmod p$, then $kp\mid n-k$. Throughout the search $n-k>(kp)^2$. Complementary divisors give $\tau(n-k)\ge2\tau(kp)=4\tau(k)>k+2$, proving the strikes. No valuation-one assumption is needed.

* [oracle_lanes.py](oracle_lanes.py) lifts the classes prime by prime, strikes progressions in byte arrays, strips the full part supported on primes through 13 and uses base-2 Fermat failures.
* [oracle_bits.py](oracle_bits.py) splits the prime product into complementary divisors, solves one congruence per split, intersects periodic bit masks, strips only primes in the shift and uses a base-3 strong probable-prime test for composite witnesses.

Both use exact integers, with disjoint implementation code. A probable-prime pass never proves primality here. A certified composite contributes at least four divisors if nonsquare and at least three if square. The tests multiply this bound by the exact contribution of the removed prime powers. An unresolved candidate would cause a nonzero exit.

Both programs left 1,199,744 integers after the progression strikes. The SHA-256 of the sorted list in decimal with LF after each entry was `0329896ab0c47f8669b0fcf4795b477800e155bf041062d3d465811d76d0603a`. The first proven refutation **on the displayed list after sieving** had these counts.

| Shift | Count |
|---:|---:|
|1|960,036|
|2|191,848|
|3|38,155|
|4|7,771|
|5|1,568|
|6|298|
|8|59|
|9|8|
|12|1|

One integer among the post-sieve candidates reached shift 12 on the list. Its true first failure is at 11, which was outside the list.
$$
 n=176131537700074724313493267320,\qquad
 (\tau(n-k))_{k=1}^{12}=(2,4,4,6,4,8,8,10,8,8,16,48).
$$
In particular $n-11=11\cdot103\cdot8836269601\cdot17592933406005473$ has 16 divisors, exceeding 13. No depth record is claimed for the initial grid, since the strike step can exclude a number using a later shift.

[prime_proofs.json](prime_proofs.json) includes the 12 factorizations and 98 recursive primality certificates above 2. [verify_orders.py](verify_orders.py) works bottom-up, proving that the recorded base has order $p-1$ modulo $p$ and multiplying valuation counts. [verify_lucas.py](verify_lucas.py) recurses from the claimed factors, uses a separate modular powering routine and gcd conditions, and constructs the actual divisor sets. Full order implies primality since the unit group has size at most $p-1$, with equality only for primes. [make_certificate.py](make_certificate.py) uses GNU factor for discovery only. Verification is independent of its output quality.

## 4. Reproduction and scope

The three modes were isolated Python with bytecode disabled, the same with optimization, and the same with warnings promoted to errors. Logs in this directory agree byte-for-byte within each implementation, and all result rows agree across independent implementations. The two searches rejected 97 and 60 invalid local objections, including equality and prime squares. The certificate checkers rejected 110 mutations each, giving **377/377** negative checks in each mode. [audit.py](audit.py) compares the saved logs, inspects Python syntax, checks cache absence and inspects the Lean receipt. Its [output](audit.log) records 3/3 parity. Run from this directory.

```sh
timeout -k 5 15 python3 -IB audit.py
timeout -k 5 4200 bash replay.sh
(cd lean && timeout -k 5 420 bash verify.sh)
```

The search replay overwrites the run logs. All helpers used bounded foreground runs under GNU timeout with a five-second kill grace. The two prior intervals were excluded by construction. The Lean build and `leanchecker --fresh -v Obstruction647` both returned 0. The nine audited declarations use only the standard axioms listed in the log, with no proof placeholders. The finite enumeration, primality certificate and analytic arguments are outside that Lean replay. The analytical bounds are written proofs subject to mathematical review. Neither the finite exclusion nor their exceptional-set estimates remove all possible barriers.
