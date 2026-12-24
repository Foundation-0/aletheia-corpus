# Erdős problem 1142 — a sharp finite divisor bound and the limit of an order sieve

**18 December 2026 · Partial result · Both questions remain open in this investigation.**

The [official problem](https://www.erdosproblems.com/1142) uses $1<2^k<n$. Write $P(n)$ for the property that every such $n-2^k$ is prime. Thus $k$ begins at 1. We consider $n>2$ as in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1142.lean). Allowing $n=1,2$ gives vacuous cases. Including $k=0$ would change the question since for instance $105-1=104$.

## Main findings

**Finite theorem with an optimal cutoff.** Put
\[
 U=1427247692705959883748679905783539173905809534
  =2^{150}+2690393936334044037523062910 .
\]
For $2<n\le U$ the complete list satisfying $P(n)$ is
\[
                 4,\quad7,\quad15,\quad21,\quad45,\quad75,\quad105 .
\]
For **every** $105<n\le U$, at least one permitted difference has a proper prime divisor at most **509**. The cutoff 509 is necessary even if one stops at $2^{150}$. The proof is computational, with two separate exhaustive algorithms and no dependence on earlier numerical searches. The [Lean proof](lean/README.md) covers the list through $2^{77}$ and the optimality witness, along with general results valid for arbitrarily large $n$.

**Binary restriction with no size cutoff.** For a putative solution above 105 with at most eight ones in binary, there must be exactly eight. Its bit positions modulo 180 belong to one of [21 patterns up to rotation](digits/rotation.txt), and $2^{90}+1$ divides it. The [proof](digits/PROOF.md) actually applies to the weight of the positive representative modulo $2^{180}-1$. The earlier [seven-one argument](https://github.com/1337isnot1337/solved-conjectures/blob/50e6b5bd4b9aacc528f4ae57948d7333b4664e89/research/erdos-1142-105-problem/cyclic-digits.md) motivated this extension.

**Asymptotic estimate and obstruction.** Let $E(X)=\#\{2<n\le X:P(n)\}$, $A=\prod_{p\text{ prime}}(1-1/(p(p-1)))$ and $\beta=\log 2-A$. Use natural logarithms. The paper arguments in [ANALYTIC.md](ANALYTIC.md) give
\[
 E(X)\ \le\ X^{1-A/\log 2}
 \exp\!\left[-\left(\frac{\sqrt{\beta}}{\log 2}+o(1)\right)
                \frac{\log X}{\sqrt{\log\log X}}\right].
\]
Fix $0<a<\sqrt{\beta/2}$. For each sufficiently large $K$, even using **all odd primes** with
\[
                 \operatorname{ord}_p(2)\le K\exp(a\sqrt{\log K})
\]
and testing every permitted exponent leaves exponentially many odd $n$ in $(2^K,2^{K+1})$ for which $n-2$ is composite. These examples can have every allowed difference squarefree, the differences pairwise coprime, and only $O_a(\log K)$ prime differences. The stronger result for orders, which also covers primes larger than the cutoff, is proved in [ORDER.md](ORDER.md).

These analytic deductions use the recent external [ERH result for Dedekind zeta functions and primitive Dirichlet characters](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md). [Andrew Sutherland's check](https://math.mit.edu/~drew/erh/) reports successful replay and comparison to the target statements. I did not rebuild that external formalization. The deductions here are paper proofs and have not undergone formal verification. If the external result is set aside, read the displayed asymptotic and growing-order obstruction as consequences of ERH. The finite results, fixed-prime obstruction and [classical estimate in Section 7](ANALYTIC.md#7-classical-comparison-and-the-remaining-issue) are independent of that input.

## Statement and prior work

I read the target entries in the [Markdown](../WAVE2_FULL_SOLVE_TARGETS.md#L336-L363) and [JSON](../WAVE2_FULL_SOLVE_TARGETS.json) dossiers. The [live forum](https://www.erdosproblems.com/forum/thread/1142) had five comments and no proof claim. The [teorth registry](https://github.com/teorth/erdosproblems/blob/18cb92a53c57916bdff8621190fd6ef642ac58e7/data/problems.yaml#L21692-L21708) listed #1142 as open. I found no full resolution in humanfia/math, 1337isnot1337/solved-conjectures or 0thernes. The [prior-art audit](PRIOR.md) records the sources and search limitations, including partial results on the [1337 research branch](https://github.com/1337isnot1337/solved-conjectures/issues/1208). The search cannot rule out unindexed work.

The [Bruns forum post](https://www.erdosproblems.com/forum/thread/1142#post-6361) reported the interval $2^{120}<n<2^{128}$. A [July working report](https://www.erdosproblemaday.com/report/1142) covered a short interval starting at $2^{128}$. All blocks below are checked from scratch. I make no priority claim.

## 1. The arithmetic obstruction

If $k\ge1$, $2^k<n$ and $p>1$ divides $n-2^k$, then $P(n)$ implies $n-2^k=p$. For $p=3,n=7,k=2$ this equality occurs. A difference equal to 1 also fails primality, though it supplies no prime divisor. When $n>4$ is even, $n-2$ is composite.

For an odd prime $p$ let $h_p=\operatorname{ord}_p(2)$. Every member of $\langle2\rangle$ has a representative $2^j$ with $1\le j\le h_p$, including residue 1. Therefore
\[
 P(n),\quad n>2^{h_p}+p
       \quad\Longrightarrow\quad n\bmod p\notin\langle2\rangle .
\]
If $h_p=p-1$, this forces $p\mid n$. The strict guard is essential. See also [Uchiyama and Yorinaga](https://www.math.okayama-u.ac.jp/mjou/mjou1-46/mjou_pdf/mjou_19/mjou_19_129.pdf). The [Lean source](lean/Powers1142.lean) proves the equality exception, parity, the orbit statement and its product consequence.

### Why no fixed family of primes can settle the problem

Let $S$ be any finite prime set. Set $F=\prod_{p\in S,\ p>2}p$. Every $n=F(2m+1)$ avoids every divisibility test from $S$ at every permitted exponent. For odd $p\mid F$, $n-2^k\equiv-2^k\not\equiv0\bmod p$. The difference is odd, so 2 cannot divide it either. There are arbitrarily large such $n$. They can even be made definite failures by imposing $n\equiv2\bmod q$ for one new odd prime $q\nmid F$ and taking $n>q+2$, using the Chinese remainder theorem.

For fixed $S$ the exact proportion avoiding the entire orbits of the odd primes among odd integers is
\[
               \prod_{p\in S,\ p>2}(1-h_p/p)>0.
\]
This follows by counting residue classes modulo $2F$. Fermat, Mersenne and primitive prime divisors of $2^j-1$ are subject to precisely this obstruction. A bounded order cutoff is itself finite because every prime of order at most $D$ divides $\prod_{j\le D}(2^j-1)$.

[Hough's minimum-modulus theorem](https://annals.math.princeton.edu/2015/181-1/p06) bounds the least modulus in a covering system with distinct moduli. Here one hit in the exponent suffices to reject an integer, and each prime excludes several classes of the integer. For fixed $n$, the exponent class modulo $h_p$ exists only when $n\bmod p$ belongs to the subgroup. The multiples just exhibited have no such class for any of the chosen primes. Hough's theorem supplies no missing hit.

## 2. The exact interval calculation

### Reducing to consecutive odd multiples

Both programs first classify $3\le n\le 69632=2^{16}+4096$ and verify the stronger assertion that for every $105<n\le69632$ some permitted difference has a proper divisor at most 251. Program A uses trial division. Program B uses the sieve of Eratosthenes. A composite divisor also gives a prime divisor no larger than itself.

The remaining blocks are
\[
                 2^h+4096<n\le 2^{h+1}+4096,\qquad 16\le h\le149.
\]
Only exponents $1,\ldots,h$ are needed for rejection. Every difference used exceeds 4096, so any prime in the computation that divides it is proper. Define
\[
 M=\prod_{\substack{3\le p\le h+1\\p\ \mathrm{prime}\\h_p=p-1}}p,
 \qquad s=2M,\qquad b=M+s\left\lfloor\frac{2^h+4096+M}{s}\right\rfloor .
\]
Even integers were handled by 2. Every odd $n$ not divisible by $M$ has a rejecting prime at most $h+1\le150$. The remaining numbers are exactly
\[
 n=b+sx,\qquad 0\le x<N,\qquad
 N=1+\left\lfloor\frac{2^{h+1}+4096-b}{s}\right\rfloor.
\]
Here $b$ is the first odd multiple strictly above the lower boundary. Each of the 134 rows has $N>0$.

For odd $q\le4096$ prime and $q\nmid M$, the forbidden residues of $x\bmod q$ are
\[
                 (2^j-b)s^{-1}\pmod q,\qquad 1\le j\le h .
\]
The inverse exists. Exactly $\min(h,h_q)$ residues are forbidden. Take the primes through 251 first, ordered by increasing allowed fraction $(q-\min(h,h_q))/q$, breaking ties by increasing $q$. Use the larger primes in numerical order. A change of variable to $m=n/M$ preserves these fractions since $s/M=2$ is a unit for every such prime.

The [raw census](census.txt) has columns $h,M,b,N,C_{28},C_{251},p_*,x_*$. Here $C_{28}$ is the number left after 28 of the ordered non-forced primes. $C_{251}$ is the number left after all of them through 251. Among the latter, $p_*$ is the largest of their least hitting primes, and $x_*$ is the first index attaining it. Both are zero if this set is empty. Any integer still left at the end of the prime list aborts the program. Both implementations produced the same complete rows.

| $h$ | $N$ | $C_{28}$ | $C_{251}$ | $p_*$ |
|---:|---:|---:|---:|---:|
| 120 | 1325785002126806 | 27664 | 4051 | 443 |
| 128 | 339400960544462155 | 317120 | 46377 | 421 |
| 135 | 331628419463291266 | 854816 | 185689 | 499 |
| 147 | 9772302202313964214 | 11681272 | 3372774 | 467 |
| 149 | 262343683283596355 | 12089415 | 4359051 | 509 |
| **All 134 blocks** | **23919323322179211460** | **77565920** | **23224303** | **509 maximum** |

The last row of the census has
\[
\begin{aligned}
 M&=1360093441970822785143323835,\\
 b&=713623846352979942554386673877180979524566685,\\
 b+2MN&=1427247692705959883748679905783539173905809535.
\end{aligned}
\]
The direct block computation ends at $2^{150}+4096$. The last row's forced-prime argument remains valid for every larger integer. No further odd multiple of $M$ occurs before $b+2MN$, proving the extension through $U=b+2MN-1$. This argument asserts nothing about the next multiple.

### Why the two algorithms are exhaustive

**[A, additive CRT](oracle_a.cpp).** For some $d\le8$ take the first $d$ filters and let $B$ be the product of their primes. For each $q\mid B$, form the CRT basis element equal to 1 modulo $q$ and 0 modulo every other factor. Partition the primes into two sets. In each set enumerate all sums of basis elements times their respective allowed $x$-residues, reduced modulo $B$. Call the sorted lists $L,R$. CRT gives a one-to-one parametrization of eligible classes by pairs $(l,r)$. Every eligible index has exactly one expression
\[
 x=l+r+jB,\quad -1\le j\le\lfloor(N-1)/B\rfloor,\quad 0\le x<N.
\]
The possible negative carry comes from $l+r<2B$. For a group of up to 512 right entries, only left entries in
\[
        [-jB-\max r,\ N-jB-\min r)
\]
can participate. For each of the next 20 primes $q$, the bit at position $i$ in row $a$ of its table says whether $a+r_i+jB\bmod q$ is allowed. The row is selected by $a=l\bmod q$. Intersect the bit masks and test all remaining bits after removing padding and checking the exact range. Direct remainder tests complete the sieve. For $N<10^6$ the program uses direct filtering throughout.

**[B, lifting the actual cofactor](oracle_b.c).** This implementation uses the odd $m=n/M$ directly, with endpoints $l_0$ and $r_0$ found by binary long division. Its forbidden residues are $2^j M^{-1}\bmod q$. The modulus $H$ is twice the product of a chosen initial group of $d\le8$ primes. Write $H=PQ$ with $(P,Q)=1$ and $2\mid P$. Write
\[
 m=y-z,\qquad y\equiv0\bmod P,\quad z\equiv0\bmod Q,\quad 0\le z<H.
\]
For each odd $m$, the conditions $z\equiv-m\bmod P$, $z\equiv0\bmod Q$ determine one $z$, necessarily odd, and then one $y$. For primes dividing $Q$ test $y$, and for odd primes dividing $P$ test $-z$. Each list is built by repeated lifting. To introduce a new prime $q$ append the current period's translates by $j$ periods for $0\le j<q$, keeping only allowed residues. Each old entry must have exactly the prescribed number of valid lifts since the current period is invertible modulo $q$. Copy the $y$ periods into $[l_0,r_0+H)$.

For each group of up to 512 increasing $y$ values, a compatible $z$ lies in $[\min y-r_0,\max y-l_0]$. The test table for a prime is constructed by transposing 64-by-64 Boolean arrays giving the allowed values of $y-z$. Intersect tables through filter 28 and check each remaining pair against the exact endpoints before counting or testing the remaining primes. Short ranges with $r_0-l_0<12000000$ are checked directly.

**Arithmetic and independence.** A uses GMP for block endpoints and signed 128-bit arithmetic for carries. It computes the orbits by doubling, builds the masks with byte lookups on this host and has a portable scalar mask path. B uses 128-bit cofactor arithmetic, a separate decimal multiplication for output, modular exponentiation, order reduction by trial factors and bit matrix transposes. Its two sides include parity in the modulus. The moduli, list sizes and range checks are bounded in the sources. For example A has $B\le2^{61}$, $l+r<2B$ and $N+B<2^{64}$. B checks the product of the first moduli against the unsigned 64-bit limit before multiplying. Its largest cofactor fits 66 bits. The per-row counts fit 64 bits, and the grand totals are computed as Python integers. The native searches read only the requested range of $h$, share no source, input tables or helper routines, and never use the expected census to choose which cases to visit. Their cost estimates select a split only. Neither search needs a probable-prime test.

### The lower bound for the prime cutoff

For the last block, $x_*=122046601492693978$ gives
\[
 w=1045613410963058963507212293575857690341297945,\qquad
 2^{149}<w<2^{150}.
\]
In this case
\[
 w-2^{149}=509\cdot652238830275204367343947561593536585756237 .
\]
For each $1\le k<149$, $\gcd(w-2^k,509!)=1$, and $\gcd(w-2^{149},508!)=1$. The [Lean proof of the witness](lean/Lower1142.lean) verifies these equalities and primality of 509. In particular the **only** pair $(k,p)$ with $1<2^k<w$, $2\le p\le509$ and $p\mid w-2^k$ is $(149,509)$, even allowing composite $p$. This proves sharpness of the uniform bound on the size of the divisor. It also shows why dropping the top exponent throughout a dyadic search could lose a decisive hit.

## 3. What prevents the argument from reaching all integers

The [problem page](https://www.erdosproblems.com/1142) records Vaughan's upper bound
\[
 E(X)\ll X\exp\!\left(-c\,\log X
             \frac{\log\log\log X}{\log\log X}\right)
\]
for an absolute $c>0$. This is a density estimate. It permits infinitely many exceptions. In a block with $K$ exponents, removing the forced product $M_{K-1}$ leaves a multiplier interval of length about $H=2^K/M_{K-1}$. Already the prime number theorem in progressions shows that $\log M_{K-1}\le(1/2+o(1))K$, since 2 can be primitive only for odd primes congruent to 3 or 5 modulo 8. In particular $H$ grows exponentially. With the quantitative Artin theorem one gets $\log H=(\beta+o(1))K$.

[The analytic proof](ANALYTIC.md) uses that an initial segment of powers has a multiplicative character expansion with sum of absolute coefficients $O(\log p)$. It compares a smoothed sum over multipliers with the independent residue model. A square of a centered polynomial in divisibility indicators bounds the survivor indicator above. Multiplication by one minus the number of hits gives a lower bound. Truncating by the sum of the costs $\log^+(p/K)+4\log\log K$ controls the character expansion even for moduli much larger than $H$. At budget $tK$ the logarithm of the optimal denominator for that square is $(2\sqrt t+o(1))K/\sqrt{\log K}$. The error estimate used here certifies $t<\beta/4$. The resulting upper bound still grows exponentially in $K$.

The [order refinement](ORDER.md) addresses the distinction between a full orbit and the first $K$ powers. For the latter, all orders through $z=K\exp(a\sqrt{\log K})$ together still miss
\[
       \exp\big(\beta K-(a+o(1))K/\sqrt{\log K}\big)
\]
integers in the middle half of each sufficiently large dyadic block even after requiring $n-2$ composite, pairwise coprimality, squarefreeness and at most $C_a\log K$ prime differences. This statement uses the external input specified above. It includes the order tests coming from every prime factor of every $2^j-1$ with $j\le z$. In particular the fact that the product of primitive-root primes eventually exceeds $n$ if the order cutoff is raised far enough does not solve the problem. A subgroup hit may first occur beyond the available exponents.

A precise remaining problem is to make the sieve pointwise after all these obstructions. For example, for $2^K<n<2^{K+1}$ define $S_K(y)$ to be the odd $n$ in this interval with $n-2^K>1$ and with no prime $p\le y$ dividing any $n-2^k$ **properly**, $1\le k\le K$. Then
\[
    S_K(\lfloor\sqrt{2^{K+1}}\rfloor)
     =\{n\in(2^K,2^{K+1}):P(n)\}\qquad(K\ge3).
\]
This follows from the least-prime-factor bound for composites. The reduced interval $n-2^K>1$ disposes of the only possible unit difference. The growing-order construction shows that even a very extensive collection of tests below that level can leave many false positives. The equality at the square-root level is a reformulation and supplies no proof of emptiness. The finite computation rules out every $n$ through $U$. No uniform proof for the remaining range and no example beyond 105 were obtained.

## 4. Verification and reproduction

Run from the directory containing this report. The native programs use GCC with OpenMP and GNU 128-bit integer support. Program A also needs GMP and its C++ bindings. They were run on x86-64 with GCC 16.2.1. The Python checks use only the standard library. The local Lean development uses Lean and Mathlib 4.33.1.

~~~bash
export PYTHONDONTWRITEBYTECODE=1
./replay.sh
timeout -k 5 200 python3 -I -B verify.py
./digits/run.sh
(cd lean && ./verify.sh && ./verify_lower.sh)
~~~

* [replay.sh](replay.sh) builds the two search programs, runs them in the foreground under individual timeouts with a five-second kill grace, and requires exact byte equality to the saved census. To repeat the three native runs set the environment variable OMP_NUM_THREADS successively to 8, 10 and 7. The logs for [8](native.log), [10](native10.log) and [7](native7.log) agree on the [A](trace_a.txt) and [B](trace_b.txt) transcripts. Each has SHA-256 **0af7e5b274722f1f72c81bb1b585f274055b43096533dd294b7492d37c3348ce**.
* [certificate.json](certificate.json) contains the rows, endpoints, totals and sharpness witness. [check_a.py](check_a.py) and [check_b.py](check_b.py) independently verify them against their respective transcripts, including recomputation of the primitive primes, exact range endpoints and recorded extremal cases. They use factorial gcds and direct residue checks respectively. A transcript check alone is insufficient to prove exhaustiveness. Running the two native programs regenerates that evidence.
* [verify.py](verify.py) exercises both checkers in isolated Python with bytecode disabled, with optimization, and with warnings treated as errors. The [log](verification.log) records three-way equality of exit codes, stdout and stderr. All 48 distinct mutations were rejected by both checkers in all three modes, giving 288 explicit rejections. Timeouts and crashes are failures. The driver also scans the core sources for floating-point use and bare assertions and checks for bytecode caches.
* The [digit enumeration](digits/PROOF.md) uses direct enumeration at period 180 and a separate period-60 lift. Both agree on every listed rotation. The [digit log](digits/verify.log) records parity in the three Python modes.
* The [Lean instructions](lean/README.md) detail the exact scope. The [classification module](lean/Powers1142.lean) and [witness module](lean/Lower1142.lean) passed fresh Lean kernel replay with exit code 0 in both [checker logs](lean/checker.log) and [witness logs](lean/lower_checker.log). Their [15](lean/axioms.log) and [7](lean/lower_axioms.log) audited theorems use only subsets of the standard axioms. There are no proof placeholders or native decision shortcuts. Lean verifies neither the entire upper bound through $U$ nor the analytic arguments.

**Confidence.** High for the exact finite theorem, with independent implementations and partial kernel verification. The analytic deductions need further mathematical scrutiny, especially their use of recent external results. None of these checks decides whether the solution set is finite.

