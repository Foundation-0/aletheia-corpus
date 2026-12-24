# Erdős problem 850 — equal prime supports at three consecutive positions

18 December 2026 · **Partial results. The existence question remains unresolved.**

I found no witness and no proof excluding all positive pairs. The strongest computational result here is

\[
 \boxed{\text{If }1\le x<y\text{ is a solution, then }x>1{,}000{,}000.}
\]

There is **no bound on \(y\)** in this calculation. The proof uses finitely many congruences on the exponents for each smaller start. The main unrestricted results are a lower bound of six distinct support primes, a joint inequality on exponent growth, and a sharp degree bound for polynomial constructions with one-way containment. None of these depends on an abc estimate.

## Problem and prior art

I read the #850 entries in the [Markdown dossier](../WAVE2_FULL_SOLVE_TARGETS.md) and [JSON dossier](../WAVE2_FULL_SOLVE_TARGETS.json). I retrieved the [problem](https://www.erdosproblems.com/850), [thread](https://www.erdosproblems.com/forum/thread/850), [discussion](https://www.erdosproblems.com/forum/discuss/850) and [claims page](https://www.erdosproblems.com/forum/thread/850/proof-claims) directly. The four HTML captures are in [sources](sources/). The literal statement uses “integers”. [Bloom's reply 3438](https://www.erdosproblems.com/forum/thread/850#post-3438) explicitly specifies positivity. Somani's posts 3437 and 3439 raise and acknowledge the convention. Tao's post 3463 notes the formalization. The page reported four comments, zero proof claims and zero proof expositions.

Writing \(P(n)\) for the set of primes dividing \(n\) and \(\operatorname{rad}(n)=\prod_{p\in P(n)}p\), with empty product 1, the question is exactly
\[
 \exists\,x,y\in\mathbb Z,\quad 1\le x<y,\qquad
 \forall i\in\{0,1,2\},\quad P(x+i)=P(y+i).
\]
Each equality is equivalent to equality of radicals. Ordering the integers uses symmetry. The absolute-length conjecture with an unspecified block size is a separate question.

The [repository audit](PRIOR.md) found no complete resolution in teorth/erdosproblems, humanfia/math, 1337isnot1337/solved-conjectures, 0thernes or the formal-conjectures entries checked. The public search cannot exclude unindexed work. In particular, the [research branch of solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/e5e20a37dff36cd8bd57eb29dbaa24e94d9a3bb6/research/erdos-woods) contains substantive partial arguments on square classes, growth and support characters. These are credited in the proofs below. I make no general priority claim.

For comparison, [Chowdhury](https://github.com/saajidchowdhury/erdos-850) reports exclusion through \(y=5{,}876{,}736{,}000{,}002\), and through \(x=1{,}455{,}010{,}000{,}000\) subject to \(y\le10^{38}\). A [separate draft at research.muzz.in](https://research.muzz.in/erdos-woods/) reports a census through \(y=10^{16}\). I did not rerun these searches. Their numerical bounds are not premises of the new computation. The regions differ because a bound on the smaller integer paired with unrestricted partner height is a different quantifier.

## Unconditional results

### 1. Excluding a million starts at every partner height

The [proof and algorithm](SIEVE.md) use two facts. Every support prime divides \(y-x\). Also, if two aligned ratios are rational squares then the two starts coincide, by a fundamental-solution argument for Pell equations. Write each ratio as a product of its support primes raised to unknown **signed** exponents. At primes from another column that product has to be 1 modulo the prime. At auxiliary primes outside the support the three such products have to yield the same residue of \(y-x\). The proof follows every compatible residue, retaining new linear congruences on exponents along each branch.

Of 1,000,000 starts, 227,932 have a support of size at most one and 694,077 force two squares using the support congruences directly. The remaining 77,991 require auxiliary primes. No branch remains unresolved. The records at 103,923 and 165,487 needed characters of additional orders 433 and 23, respectively. Neither a lift from small \(y\) nor any heuristic about the likelihood of a match enters this proof.

### 2. Six support primes and a classification of the limiting outer pairs

The [classification](FIVE.md) shows
\[
 \omega(y-x)\ge \omega(x(x+1)(x+2))\ge6.
\]
Thus the common radical is at least \(2\cdot3\cdot5\cdot7\cdot11\cdot13=30030\). Each support has size at least two. The difficulty is that for even starts the outer columns both contain 2. Even in that case their union must contain at least **three odd primes**. The proof resolves the parity case left in the [earlier handoff](https://github.com/1337isnot1337/solved-conjectures/blob/e5e20a37dff36cd8bd57eb29dbaa24e94d9a3bb6/research/erdos-woods/handoff-worker-27.md).

Specifically, suppose those two columns each have just one odd prime. Write the starts as \(2u,2v\), oriented by parity if \(u,v\) have opposite parity. In that case Zsigmondy's and Ljunggren's theorems leave precisely \((u,v)=(6,27),(48,27),(24,9),(80,5),(242,11)\) with \(u\) even. Each gives coprime middle entries greater than one. The same-parity case reduces to the two-position power family. Both oracles check the five exceptions arithmetically. The completeness of the classification is proved in prose.

### 3. Joint growth and the common gap

Let \(k_i\) be the least integer with \(y+i\mid(x+i)^{k_i}\). By [the joint inequality](GROWTH.md),
\[
 \prod_{i=0}^2 (2(y+i))^{1/k_i}\le \gcd(x,2)(y-x),\qquad
 \frac1{k_0}+\frac1{k_1}+\frac1{k_2}<1.
\]
Consequently one can order the positions so that at three **distinct** primes the respective upper exponents are strictly more than three times, twice, and once the lower exponents. The first two conclusions extend the estimates for three terms in [the earlier growth note](https://github.com/1337isnot1337/solved-conjectures/blob/e5e20a37dff36cd8bd57eb29dbaa24e94d9a3bb6/research/erdos-woods/valuation-growth.md). If two positions already divide the second and third powers of their lower terms respectively, the remaining position must have an exponent growing by a factor strictly exceeding six.

[Further valuation restrictions](VALUATIONS.md) give exact congruences for the numerators and denominators of the three ratios, a restriction on adjacent integral quotients using Scott–Styer, and a cyclotomic obstruction when the middle ratio is a power of two. They apply under the hypotheses stated there. In particular no general divisibility \(x+i\mid y+i\) has been assumed.

### 4. What polynomial identities can achieve

[The polynomial argument](POLYNOMIALS.md) proves that for distinct integer polynomials \(f,g\) with \(\deg g=d>0\), infinitely many positive specializations with \(P(g+i)\subseteq P(f+i)\) for all three shifts require \(\deg f\ge2d\). This degree bound is sharp for one direction. It follows by counting exceptional roots and applying the effective two-variable unit equation theorem. With equality of supports even a sparse infinite sequence is impossible for any fixed nonconstant polynomial pair. An isolated specialization remains possible in principle.

## Why the known routes stop

* The classical pair \((2,8)\) fails at \((4,10)\). More generally \(x=2^r-2,\ y=x(x+2)\) for \(r\ge2\) fails there because \(x+2\) is a power of two and \(y+2\) is twice an odd integer greater than 1. Makowski's pair \((75,1215)\) fails at \((77,1217)\), which are coprime. These two-position matches serve as controls.
* Write \(R=\operatorname{rad}(y(y+1)(y+2))\). We have \(R\mid y-x\), hence \(R<y\). The primitive sum \(1+y(y+2)=(y+1)^2\) therefore has right side strictly greater than the square of its radical. [Shorey–Tijdeman, Theorem 9.1](https://arxiv.org/pdf/1612.05438#page=13) rule this out assuming Baker's explicit abc conjecture. That premise is not used here.
* Even granting the threshold in [the December 2026 effective abc preprint, Theorem A](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf), setting \(\varepsilon=1\) gives only \((y+1)^2\le\operatorname{tow}_6(2\cdot10^{15})\), where \(\operatorname{tow}_0(t)=t\) and \(\operatorname{tow}_{j+1}(t)=2^{\operatorname{tow}_j(t)}\). This follows because the other term in its maximum is \(R^2\). The threshold is far beyond the certificates. I did not verify the preprint's proof. I also examined [the powerful-progression estimate](https://github.com/openai/math/blob/main/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf) and [bounds for full integers](https://github.com/openai/math/blob/main/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf). Equal supports allow primes occurring just once. The simple-prime product bound of the former, Theorem 1.2(ii), has exponent \(5/3-\sqrt{5/2}<1\) and by itself falls short of \(R\ge y\).
* The sieve depends on the three factorizations at the start. Neither the number of congruences needed nor their ability to force two squares has been controlled uniformly over all starts. Even an algorithm guaranteed to decide each fixed start would still require a global reduction.

## Verification and replay

The [Lean companion](Lean/README.md) describes the exact statements. [Lean 4.37.1](Lean/version.log) checked gap divisibility, the radical reduction and the unconditional exponent jumps, including both starting parities. The [fresh kernel replay](Lean/checker.log) returned 0, and the [axiom check](Lean/axioms.log) shows only standard axioms. The threshold lemma has an explicit hypothesis. The modular computation, the six-prime classification, the joint reciprocal inequality and the polynomial theorem are outside the formalization.

The two exact-integer oracles use a common certificate format and **no shared implementation code**. A updates a translated lattice of exponent vectors. B constructs prime-power characters and eliminates equations in the dual module. Each checks every branch and reconstructs the factor sets. A rejects 37 malformed records and B rejects 32 per run, with additional arithmetic tests of the classical and outer pairs. [The audit](validation/parity.txt) records interpreter parity and file digests. The controls are repeated in each run and counted once per checker. The Python modes are isolated with bytecode disabled, plus optimized and warnings-as-errors variants.

To reproduce from this directory, run the following commands. The shell scripts impose individual timeouts. Certificate generation is unnecessary for verification.

```bash
timeout -k 5 710 bash Lean/replay.sh
timeout -k 5 7300 bash parity.sh
```

To regenerate a single line, for example, run `timeout -k 5 60 python -I -B checks/a.py build 103923 103923`. The two final parameters are inclusive endpoints. The verifier treats recorded splits as suggestions and derives all mathematical consequences itself. During discovery the initial long generation job reached its time limit. The remaining intervals were generated separately with overlap checked, and the two extended records were generated with additional moduli. The final proof covers both contiguous half-million intervals, each checked in full.

**Remaining question.** No argument here excludes every pair with \(10^6<x<y\) and at least six distinct support primes. No positive witness is known from this investigation.
