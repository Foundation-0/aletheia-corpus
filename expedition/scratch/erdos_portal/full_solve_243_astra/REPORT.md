# Erdős problem 243 — further obstructions to an infinite rational orbit

**STATUS=PARTIAL_UNSOLVED** · 18 December 2026

There is no unconditional proof or counterexample here. The main result is a sufficient condition that permits unbounded positive numerator jumps, arbitrary downward jumps, and arbitrarily frequent reversals. A second result describes how much of the height increase sparse exceptions to the condition would have to carry. The proofs are linked below. There is no claim of priority.

## Exact question and prior-art check

Given strictly increasing positive integers $a_n$, assume $a_{n+1}/a_n^2\to1$ and $\sum_{n\ge1}1/a_n\in\mathbb Q$. Must $a_{n+1}=a_n^2-a_n+1$ eventually? This is the [live statement](https://www.erdosproblems.com/243). The limit is two-sided. It imposes no rate, sign, summability, or regularity condition on the errors.

I found no complete solution or active solution claim in the specified checks. This negative search result is limited to the accessible material.

- The [local teorth entry](sources/teorth-243.yaml) at [d8fd724](https://github.com/teorth/erdosproblems/blob/d8fd724e7fc0a9a1712ab776acab1f4743a0c26a/data/problems.yaml#L4510-L4526) lists the problem as open. The [problem page](sources/www.erdosproblems.com_243.html), [full discussion](sources/www.erdosproblems.com_forum_thread_243.html), and [claims page](sources/claims.html) were fetched directly. All eight [forum posts](https://www.erdosproblems.com/forum/thread/243) were read, including replies. The [claims tab](https://www.erdosproblems.com/forum/thread/243/proof-claims) showed zero claims.
- The [humanfia/math index](https://github.com/humanfia/math/blob/c037b16badc8e16c837b85910d387ff23b7449fc/README.md) and indexed repository, branch, and issue searches produced no relevant resolution. For [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/issues/234#issuecomment-7335421732) the claim was released. The [research handoff](https://github.com/1337isnot1337/solved-conjectures/blob/734945a95ab4e6595afb7a172b0f3d309f714f33/research/erdos-graham-reciprocal-sum/worker15-handoff.md) explicitly leaves the integer seed problem open.
- The public [0thernes repositories](https://github.com/0thernes?tab=repositories), [research archive index](https://github.com/0thernes/0thernes-research-archive/blob/main/README.md), and [Lean statement](https://github.com/0thernes/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/243.lean) gave no solution. The search covered indexes and targeted content. Other commits may contain unindexed material. [Çıracıoğlu's rate variants](https://github.com/erenciracioglu-dotcom/erdos-243-rate-variants) and [Jongsma's December project](https://github.com/dionyziuz/erdos243-palomar) also describe partial results.

The starting materials were the [prior brief](../../BRIEF_full_solve_243_opus.md), [receipt](../../full_solve_243_receipt.txt), and [prior report](../full_solve_243/PROOF_AND_STATUS.md). The previous small-start survey and the previous Lean argument on consecutive unit rises were not repeated.

## Coordinates and the remaining target

Write the rational sum as $P/Q$, $D_n=Q\prod_{j<n}a_j$, $C_n=D_n\sum_{j\ge n}1/a_j$, $G_n=\gcd(C_n,D_n)$ and $p_n/q_n=C_n/D_n$ in lowest terms. Put
$$
 d_n=C_{n+1}-C_n,\qquad w_n=\max(d_n,0),\qquad r_n=C_{n+1}/C_n .
$$
Use the [Koizumi reduction](https://arxiv.org/abs/2504.05933), [Tao's formulation](https://www.erdosproblems.com/forum/thread/243#post-438), and [Cook's bounded-rise result](https://www.erdosproblems.com/forum/thread/243#post-8971) as prior results. On a late tail,
$$
 \Delta_n=p_na_n-q_n=p_n-e_n,\quad
 d_n=-G_n e_n,\quad
 (p_{n+1},q_{n+1})=(\Delta_n,q_na_n)/\gcd(\Delta_n,q_na_n)
$$
where $e_n$ is the centered residue of $q_n$ modulo $p_n$. Also $C_{n+1}=a_n C_n-D_n$, $D_{n+1}=a_n D_n$.

A counterexample requires $r_n\to1$, $d_n\ne0$ eventually, $p_n\to\infty$, $\log C_n=o(n)$ and unbounded $w_n$. The decisive small quantity is $e_n/p_n=-d_n/C_n$. The suggested $\Delta_n=o(a_n^2)$ alone is far too weak, since already $\Delta_n\sim p_n\le C_n=\exp(o(n))$ on a counterexample. A prescribed list of jumps constrains the seed at every step.

## Results of this investigation

1. **Unbounded rises.** [Theorem 1 and proof](RISES.md) show that the conclusion holds if, for some fixed $0<A<5/2$,
   $$
   w_n=O\big((\log(2+C_n))^A\big),\qquad w_{n+1}-w_n\le B
   $$
   eventually for some constant $B$. Here $B$ bounds increases in the size of a positive jump. The jump itself can grow. The proof uses earlier denominator primes to limit constant runs, then counts possible starting heights for a fixed number of changes by simultaneous quadratic residue tests. The [related variable-length sieve](height/RiseSieve.md) treats larger jumps under additional restrictions.
2. **Sparse exceptions.** Fix the constants in those bounds. [Section 5](RISES.md#5-how-much-must-sparse-exceptions-cover) shows that on any counterexample, at arbitrarily large scales $X$, the height intervals crossed by violating upward steps, extended by $(\log X)^9$ at each end, cover $X-o(X)$ integer points of $[X,2X)$. If only $o(X/(\log X)^9)$ such steps meet that interval at all large scales, their actual intervals already cover $X-o(X)$ points along those scales.
3. **Variation.** [Theorem 2](VARIATION.md) gives unconditional necessary inequalities on the maximum jump magnitude, the number of constant runs, and repetitions of a signed value. In particular any counterexample has
   $$
   \limsup_{n\to\infty}\frac{\log(1+\sum_{j<n}|d_{j+1}-d_j|)}{\log n}\ge 2/3 .
   $$
4. **Nonintegral orders.** [Theorem 3](DRIFT.md) proves irrationality whenever $\alpha>1$ is nonintegral and
   $$
   a_n^2/a_{n+1}=1+\alpha/n+o(n^{-\alpha}\log\log n).
   $$
   The proof finds a long stretch of bounded positive residues of the jumps, even when the jumps themselves grow as a high power.
5. **Telescoping constructions.** The [rational map argument](construct/FINITELIBRARY.md) rules out a counterexample obtained by switching among finitely many rational recursions $x_{n+1}=F_n(x_n)$ with $a_n=R_n(x_n)$, where the rational observations have bounded degree and logarithmic coefficient height $o(\log a_n)$. It gives extensions to varying polynomial rules. The critical values of the forced quadratic maps are used to reduce such a construction to a four-height identity.
6. **Reduced numerators.** The [backward congruence argument](padic/backward.md) extends the forced equal-step calculation from the [earlier bound eight](https://github.com/1337isnot1337/solved-conjectures/blob/734945a95ab4e6595afb7a172b0f3d309f714f33/research/erdos-graham-reciprocal-sum/forcing-local-strides.md) to 80. If late increases of $p_n$ are bounded by 80, a counterexample would have arbitrarily long constant-step increasing stretches. With a bound of three, there must be arbitrarily long stretches of step three with $3\mid q_n$. This does not prove termination under either reduced-numerator bound.

## Why an integer seed is still missing

For a candidate height profile the exact formula for successive multipliers is
$$
 a_{n+1}=\frac{C_na_n^2+C_{n+2}}{C_{n+1}}-a_n .
$$
Thus fixing a terminal height and working backwards requires exact square roots and divisibility at every earlier step. In the forward direction one positive integer $a_0$ after reindexing must make **all** the quotients integral. For instance, if $C_{n+1}/C_n\to1$, all ratios lie in $(1/2,3/2)$ after discarding a prefix, and such a seed $a_0\ge6$ exists, then $a_{n+1}\ge(2/3)a_n^2-a_n\ge a_n^2/2$. The identity $D_n=C_na_n-C_{n+1}$ gives $D_{n+1}=a_n D_n$ and $C_n/D_n=1/(a_n-r_n)\to0$. Hence the reciprocal series telescopes to $C_0/D_0$ with the required growth ratio. Eventual nonzero jumps would give a counterexample.

The [prior integer-seed construction](https://github.com/1337isnot1337/solved-conjectures/blob/734945a95ab4e6595afb7a172b0f3d309f714f33/research/erdos-graham-reciprocal-sum/no-integer-seed.md) exhibits the danger in taking a limit of compatible finite constructions. Profinite consistency can coexist with the absence of any integer seed. I did not obtain an integer seed or a proof excluding every one. In particular the original limit leaves open the possibility that infrequent jumps carry essentially all the increase, or that the jumps fluctuate too rapidly for the counting argument.

## Verification scope

The [two exact Python oracles](verify/README.md) tested 72 positive records and rejected 72 negative controls. The [three-mode parity log](verify/parity.log) covers the local residue tests and the four-height identity. The [Lean module](padic/Backward.lean) verifies the finite graph calculation, switch pattern, and scaled obstruction modulo 157 with standard axioms only. Both [build](padic/build.log) and [fresh replay](padic/leanchecker.log) returned zero. The general congruence, analytic, and asymptotic arguments are paper proofs. No finite verification establishes the original infinite assertion.
