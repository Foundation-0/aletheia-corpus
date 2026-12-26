# LPI-161 Strike 2A · Three exact checks

**Main result.** The seven words of math0 #185 support an exact algebraic witness for the six-form obstruction. The old rational witness left a gap of about (1.93\times10^{-17}) to the method optimum. The gap in that relaxation is zero. The resulting upper endpoint for the actual lower limit can be printed more tightly. The underlying upper-bound argument is unchanged.

| Candidate | Failed premise | Verified replacement |
|---|---|---|
| FB-02 | Equal factors of order four and a universal tropical dual | Norm order **nine**, split **9 and 0**. A deficient column certifies failure of prescribed min-plus targets. |
| FB-13 | A prime Euler product with a smooth stationary point | A crossing of two rational functions, with **all six** inequalities saturated in the relaxation. |
| FB-15 | Degree 16 for the one-degree sine and a reliable historical final digit | Degree **48**, **40** nested sexagesimal cells and **68** decimal places. The unit sine's tenth digit is **18**. |

## Source boundary and Law 4

I checked ranks 2, 13 and 15 in [the audit](../../lpi160_false_bedrock_audit/FALSE_BEDROCK_CANDIDATES.json) against the surrounding [ledger](../../../cartography/PI_IDEAS_LEDGER.md) entries at 613, 1009, 254 and 456. Rank 13 also mentions #1082. The requested verification concerns #311.

* [E5](../../math_to_math_convergence_weave/WHY_PEEL_EMERGENCES.md) and its [probe](../../math_to_math_convergence_weave/probe_emergences.py) gave the congruence through eight places. [E6](../../math_to_math_convergence_weave/E6_TROPICAL_CROSSING_PEEL.md), [frontier §81](../../../cartography/UNLOCK_FRONTIER.md#L1287) and [math0 #116](https://github.com/Foundation-0/math0/tree/bee7c162/projects/tropical-valuation-duality) already separated valuation order from ring order, proved cancellation limitations and gave graph duality examples. The one-sided test here uses classical [residuation](https://link.springer.com/article/10.1007/s10957-018-1429-8). The contributions here are the corrected split, checked certificates and a Lean statement covering both multiplicities.
* [math0 #185](https://github.com/Foundation-0/math0/tree/b6c35d7/studies/erdos-open-progress/erdos-311) supplies the reduction, bounds, words and prior Lean work. The local [proof](../../erdos_portal/peel_311_astra/REPORT.md), [integer products](../../erdos_portal/peel_311_astra/search/FINITE.md), [dual](../../erdos_portal/peel_311_astra/ideas/DUAL.md) and [V2 audit](../../v2_audit_peel_311_report.md) distinguish the crossing from the old rational obstruction. Both JSON certificates, FINITE.md, DUAL.md and Transfer.lean match b6c35d7 byte for byte. The new step is **exact attainment** in this model. No external priority claim.
* [Bayt #32](https://github.com/Foundation-0/bayt-al-hikma/tree/fcb385f3/studies/exact-zij-krawczyk-huber) already had both degrees, Sturm isolation through 24 places, a tenth-digit comparison and binary64 diagnostics. [Bayt #37](../../bayt_kashi_radix/study/README.md) already reconstructed the two tables. The ledger's cancellation theorem concerns the small difference \(2D-s\) in a chord computation. Its hypotheses do not imply a precision ceiling on every sine algorithm. The independent cyclotomic construction, extended cells and finite Lean checks here are verification work.

The Python programs have no shared application code and import only the standard library. They use published mathematical data and formulas. The Lean extension explicitly imports the earlier #311 development and adapts its transfer proof.

## FB-02 · What the valuation sees

### The extra Hensel digit

For \(f(X)=X^2+1\) start at 2 modulo 5. Given a lift \(r\) modulo \(5^k\), the next digit solves
\[
f(r)/5^k+2rd=0\pmod 5.
\]
The linear coefficient is a unit forever. This proves infinite continuation and uniqueness on this branch. The verifier enumerates the digits through \(k=16\), checks both signs and obtains \(102662389557\). At stages eight **and nine** the representative is 280182. In fact
\[
280182^2+1=40193\cdot5^9,\qquad 40193\equiv3\pmod5.
\]
The compatible infinite lift \(i_5\equiv2\pmod5\) makes \(-1\) a square. That rules out a compatible total ring order, since squares would be nonnegative. A finite congruence alone would leave this argument incomplete.

Take \(r=280182\). In the Gaussian integers the two primes are \(2+i,2-i\), each of norm 5. Repeated exact division gives
\[
r+i=(2+i)^9(-103+172i),\qquad r-i=(2-i)^9(-103-172i).
\]
The remaining norm is 40193. Neither factor is divisible by the rational integer 5 in \(\mathbb Z[i]\). At the prime \((2-i)\), the orders of \((r-i,r+i)\) are \((9,0)\), and at the conjugate prime they reverse. In the chosen 5-adic embedding \(r+i_5\equiv4\pmod5\), forcing the same 9 and 0 by multiplicativity. Adjoining a formal root by the quadratic quotient over \(\mathbb Z_5\) gives two components by CRT. There is no canonical single split without choosing a place. The **additive** tie is between \(r^2\) and 1, both units. Ties permit cancellation. Products add orders.

### Exact alternative for a prescribed target

Let \(A_{ij}=v_5(M_{ij})\), \(c_j=v_5(b_j)\), with infinity for zero. Seek nonnegative heights \(x_i\), allowing infinity, for which every column minimum equals \(c_j\) with at least \(d\) hits at each finite target. Use \(d=1\) for membership, \(d=2\) for the requested extra tie. Infinite targets require all terms infinite.

Disable any row finite in a column of infinite target. In each remaining row form
\[
L_i=\max(\{0\}\cup\{c_k-A_{ik}: c_k,A_{ik}<\infty\}).
\]
Use infinity for a disabled row. Every feasible vector dominates \(L\), which itself satisfies all lower inequalities. Thus any equality attainable by any feasible vector already holds at \(L\). Exactly one alternative follows.

1. Every finite target has at least \(d\) hits at \(L\). Take \(x=L\).
2. Some finite column \(j\) has fewer than \(d\) possible hits. Exempt fewer than \(d\) rows. For every other row either its entry is infinite, the forced height \(c_j-A_{ij}\) is negative, or that height violates an explicitly indexed lower constraint. This certificate excludes **every** choice of heights.

The dual checker tests the forced heights directly. A tie of two variables can be feasible, so its existence cannot generally certify infeasibility. No matrix or right side is specified by W-I itself. For an ordinary equation \(\sum_i u_i M_{ij}=b_j\) the necessary bend is on the **augmented** list including \(-b_j\), unless all terms vanish. The smallest order cannot occur only once in a zero sum. It may be strictly below the order of the right side.

* With two identical rows \((1,1)\), targets \((1,1)\) and \((1,2)\) have identical valuations. The former lifts with \((2,-1)\), the latter fails already modulo 5.
* Rows \((1,1),(1,5)\) with coefficients \((4,1)\) yield \((5,9)\). Target orders \((1,0)\) fail ordinary min-plus membership because the first column forces both heights positive.
* [Replay](R4.log) covers all 1,458 small two-by-two cases over \(0,1,\infty\) for both multiplicities, 512 seeded random cases including actual linear images, 15 strict cancellations and 256 matched feasible/infeasible pairs. Enumeration clips heights above the largest finite target to infinity without changing any required hit. A forged separator is rejected.

## FB-13 · Closing the six-form gap

### Which objective?

Use the #185 definition \(\delta(N)=\min_{A\subseteq[1,N],\ e(A)\ne0}|e(A)|\), where \(e(A)=\sum_{n\in A}1/n-1\), and \(c_*=\liminf_N -\log\delta(N)/N\). For the proposed Euler sum \(\sum_p\log(1-p^{-a})\), each summand is negative and its derivative \(\log(p)/(p^a-1)\) positive for \(a>1\). Both series converge locally uniformly there by comparison with integer sums. Stationarity is impossible even for the proposed surrogate. The actual auxiliary polynomial in identity (7) is
\[
F(q)=-2q^3-2q^5-2q^6,\qquad qF'(q)-F(q)=-4q^3-8q^5-10q^6<0.
\]

For \(c_*\le0.8127\) the desired upper bound is immediate. Otherwise the bootstrap, prime counts and shift averaging in #185 §§2–3 give a ratio \(q\in[1.075,1.077]\) and three limiting normalized moments \(1,1/2,1/3\) for \(1,q^{-b},q^{-j}\). Here \(q\) is the limsup of the m-th roots of record heights. Actual successive ratios need not converge. Prime labels are zero before birth, then binary \(0,2\) for \(b\) records and in \(0,1,2,3\) until age \(j\), with \(b=9,10\) and \(j-b=5,6\).

Use the six forms in order \(X,X-Y,X-Z,X-Y-Z,X-Y+Z,X+Y-Z\). Let \(W\) be the six degree-at-most-five weights in [certificate.json](../../erdos_portal/peel_311_astra/certificate.json). For every phase the verifier minimizes the weighted vanishing score over paths with the last two labels as state. Each Bellman comparison uses a lower bound on the difference over the entire interval via signed Horner arithmetic. With \(S\) the minimum discounted by \(q^{-k}\) at age \(k\), it verifies
\[
(q-1)q^jS=q^jH+q^{j-b-1}G+F.
\]
Multiplying the averaged cost inequality by \(6q^2\) and using the moments yields
\[
c_*\le\min(B,C),\quad B=5/(2(q+2)),\quad C=U/V,
\]
\[
U=6q^2\sum W-6qH-3G-2qF,\quad
V=6q^2\sum_f r_f W_f,\quad r=(q,1,q^{-1},q^{-1},q^{-1},q^{-1}).
\]
The coefficient comparisons, \(V>0\) and \(U'V-UV'>0\) are checked exactly. The increasing and decreasing branches meet once. The maximum is a corner where the active constraint switches. Define \(D=2(q+2)U-5V\), with ascending coefficients
`[-24,12,-12,-528,508,-472,-80,384,92]`.
After 180 rational bisections its root \(q_0\) and \(a_0=B(q_0)\) are in the following open cells.

~~~text
1.0760850752812496849712616980174426458918 < q0 < 1.0760850752812496849712616980174426458919
0.8127213450919989193483067887372628608072 < a0 < 0.8127213450919989193483067887372628608073
~~~

Thus \(c_*\le a_0\) gives a strictly smaller rational upper endpoint than the ledger. The difference is below \(7\times10^{-19}\). There is no improvement to the algebraic upper bound from #185.

## FB-15 · Cyclotomic sine and sexagesimal isolation

The exact cyclotomic construction gives degree 48 for \(\sin 1^\circ\). Sturm variation counts `(24, 24, 23, 23)` isolate the root, and 40 nested radix-60 cells give

`0;01,02,49,43,11,14,44,16,26,18,28,49,20,26,50,41,13,06,46,25,26,26,34,06,40,18,50,31,06,35,20,44,06,39,18,05,38,58,02,00`.

The cell is `(N/60^40, (N+1)/60^40)` with `N=2332949477400685870479422552750554152819413703643270483574060214016920`; its decimal truncation at 68 places is `0.01745240643728351281941897851631619247225272030713964268361242764059`. Both truncation and rounding to ten places give tenth digit **18**, while the historical comparison has **17**. The historical tables and prior work are identified in the source boundary above.

## Verification and closing verdict

| Candidate | Verdict | Python R4 exits (-I -B / -I -O -B / -I -B -W error) |
|---|---|---|
| FB-02 | Corrected 5-adic split and fixed-target alternative | 0/0/0 |
| FB-13 | Stationary crossing and exact saturation in the six-form relaxation | 0/0/0 |
| FB-15 | Degree 48 and 40-place Sturm isolation; tenth digit 18 | 0/0/0 |

All three Python AST scans find zero bare asserts, and the three stdout streams match for each script. The current replay timed out after 45 seconds (exit 124) during the fresh check of Strike311. Prior `worker.log` records fresh Lean checker PASS for both files; `#print axioms` reports the standard axioms `propext`, `Classical.choice`, `Quot.sound` for the main abstract theorems, and no axioms for the three finite local checks. Neither source declares an axiom or contains `sorry`. The Lean result covers the stated formal lemmas, not every mathematical claim in this report. See [summary](SUMMARY_STRIKE2A_MATH.md) for hashes and PR readiness.
