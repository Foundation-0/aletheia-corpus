## Three values of the binomial gcd in Erdős 700(a)

Write $f(n)=\min_{1<k\le n/2}\gcd(n,\binom nk)$ and let $P(n)$ be the largest prime factor of $n$.

The prime triples $41,43,47$ and $101,103,107$ have the same gaps. In the first case the least binomial gcd is the middle prime. In the second it is the product of the two smaller primes.

Let $p<q<r$ be primes, $d=q-p$, $h=r-q$ and $e=r-p$. Throughout $e^2<p$, the exact equality criterion is

$$
f(pqr)=pq\quad\Longleftrightarrow\quad d<h,\quad h(2h-1)<r,\quad e(e+d-1)<p.
$$

If either of the first two conditions fails, $f(pqr)=p$. If only the third fails, $f(pqr)=q$. Each cutoff comes from asking which two prime factors can be absent from the same binomial coefficient. The proof gives an index for every failure of equality.

The [earlier gap formula](https://www.erdosproblemaday.com/day/700-gcd-binomial) treats $10e^2<p$. [Tresmontant](https://www.erdosproblemaday.com/submission/yzwb6a) proved equality for increasing gaps under $2e^2<p$. All three values occur for increasing gaps in the wider range.

## The first five-prime examples

Among products of five distinct primes attaining $f(n)=n/P(n)$, the least product is $21630=2\cdot3\cdot5\cdot7\cdot103$. The least possible largest prime is $37$, attained only at $48174=2\cdot3\cdot7\cdot31\cdot37$.

All nine proposed examples in [forum post 58](https://www.erdosproblems.com/forum/thread/700#post-58) give strict inequality. The first already fails at $k=30$, since $\gcd(2310,\binom{2310}{30})=154<210$.

## Scope and checks

Both results refine [part (a)](https://www.erdosproblems.com/700). [Yoshiharu Onishi](https://github.com/yoshiyoyoyo44/erdos700/tree/675bb7a082106356cf01c1623672a3cec49d19ca) previously proved the general equality criteria and fixed-cofactor density theorem. The study includes independent proofs with the definitions and set equality statements from `FormalConjectures/ErdosProblems/700.lean`. Part (c) remains open.

Lean 4.36.0 with Mathlib. Four modules, 36 public theorems and 113 private lemmas. The verification script checks every public theorem’s dependencies and both forms of kernel replay. Independent integer checks cover 496 prime triples, all 820 five-prime products in the two ranges, the 818 exclusion witnesses and both complete equality rows. Three runs give byte-identical output.
