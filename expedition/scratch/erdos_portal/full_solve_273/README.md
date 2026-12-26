# Erdős #273 (LPI-129) · PARTIAL_UNSOLVED

**The existence question remains open in this work.** I found a full cover
for one of the two parity subproblems and several necessary conditions
for a solution. I did not find disjoint covers of both parities or a
proof that no pair exists.

## Statement and evidence

I read record 273 in [the ranked JSON](../FULL_SOLVE_CANDIDATES_RANKED.json),
[the ranked Markdown](../FULL_SOLVE_CANDIDATES_RANKED.md) and [the captured discussion](../full_solve_live_evidence/extracted.json)
before beginning the mathematics. The [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/273.lean)
also uses a strict covering system over the integers.

The target is a **finite** list of pairs \((m,a)\) with pairwise distinct
\(m\ge4\), \(m+1\) prime, and every integer in at least one of the
classes \(a\bmod m\). Overlaps are allowed. Canonical representatives
\(0\le a<m\) lose no generality. The empty family fails. Finiteness makes
coverage of one whole LCM period equivalent to coverage of all positive,
zero and negative integers. Allowing \(p=3\) introduces modulus 2 and
changes the problem, as in Selfridge's example. Repetitions, infinitely
many classes and density estimates cannot certify a solution.

The captured posts 9177, 9218 and 9222 discuss parity and exclusions
through \(L<8,000,000\). Claim 147 concerns \(L\ge393120\). Post 7483
reports a shifted-prime range exclusion through 877 and a reciprocal
sum estimate. I have treated these as background, with no dependence
on the forum computations in the proofs below.

## A constructive result and its precise scope

Write \(m=2q\) and \(a=2b+e\), \(e\in\{0,1\}\). Then \(2x+e\equiv
2b+e\bmod 2q\) holds exactly when \(x\equiv b\bmod q\). Every class is
confined to its own parity. Thus the problem is equivalent in both
directions to two finite covers of the integers using **disjoint sets**
of \(q\ge2\) with \(2q+1\) prime. [Reduction.lean](half/Reduction.lean) proves this equivalence with
a bound on the indices for finiteness and a single residue function
for distinctness. At least one must avoid \(q=2\).

[126 explicit pairs](half/rows.txt) solve the latter single-cover
problem. Each line gives \(q,b\). All \(q\ge3\), the maximum is 226800,
and their LCM is \(381024000=2^8 3^5 5^3 7^2\). Doubling both columns
gives a valid list covering exactly the even integers, with maximum prime
453601. The other parity cannot reuse any of those moduli. This particular
list is not forced in a hypothetical solution.

[The Lean theorem](half/Half.lean) proves coverage for every integer,
distinctness, size and primality for this **one** cover. It compiles with
Lean 4.36.0 and Mathlib, without placeholders or custom axioms. The
[axiom report](half/lean.log) lists only propext, Classical.choice and
Quot.sound. The two independent Python verifiers use trial division and
different complete partitions.

* [tree.py](half/tree.py) refines a progression \(b+k\mathbb Z\) into \(p\)
  progressions with step \(kp\). A leaf is wholly contained in one row.
  There are 906 leaves of total integer weight 381024000 over that period.
* [fibres.py](half/fibres.py) checks the 840 lifts of each of 453600
  representatives using modular inverses and bit masks.
* [controls.py](half/controls.py) tests ten deletions, ten composite
  successors, ten duplicates and ten residue changes. Both verifiers
  reject all 40 in all three interpreter modes. This is validation
  of the single-parity result only.

## Best recorded direct placement

[The full-system trial](construction/best.txt) contains 35,443 distinct
admissible moduli, with largest prime 98,465,401. **It misses 32**.
Its exact uncovered fraction \(N/L\) is given by the integers on lines
2 and 3 of [best.count](construction/best.count). In particular
\[
 13559902724\le10^{12}N/L<13559902725.
\]
This is about 1.35599027 percent uncovered, with no claim of optimality.
Here \(L=9979200\prod_{13\le r\le4999,\ r\ {\rm prime}}r\).
The base has 139 eligible divisors and the trial uses 664 additional
prime coordinates. [Construction details](construction/README.md)
give the exact candidate rules, seeds, run limits and an independent
CRT recount. The search for placements is heuristic. Arbitrarily small
positive uncovered density alone would still be insufficient.

## Necessary conditions for any solution

| Result | Proof and reproducibility |
|---|---|
| \(L>10^{14}\) | [Two independently implemented exhaustive period bounds](period/README.md) using the same mathematical inequality. |
| Some \(p>70000\) | [Two implementations of the distortion argument](distortion/README.md) exclude all 6,933 moduli through that cutoff simultaneously. |
| \(\omega(L)\ge8\) | [Bounds by number of prime factors](lifting/README.md) plus [exclusion of all 17-smooth periods](distortion/README.md), with arbitrary exponents. |
| Some prime \(r\ge19\) has \(\sum_{P^+(m)=r}r^{-v_r(m)}\ge1\) | [CRT lifting after the 17-smooth exclusion](distortion/README.md). In particular at least \(r\) moduli have largest prime factor \(r\). |
| \(\sum_m 1/m>1+4\cdot10^{-45}\) | [Overlap calculation](budget.md), using [Filaseta and Kalogirou, Lemmas 1 and 2](https://arxiv.org/pdf/2407.15280v1#page=6). |
| Two extension families are impossible | [Branch and bound](construction/README.md) for \(B=762048000\) and \(B=9979200\) separately. Allowed forms are \(m\mid B\) or \(m=rd\) with \(d\mid B\), \(r\) any prime coprime to \(B\). The prime may vary among rows. |

The last result means that extending the recorded half-cover within
the first family or changing placements within the second family
cannot finish the problem. It leaves open moduli with several additional
prime factors, higher powers and other choices of base. The bounds on
period and prime range impose no upper bound on a hypothetical witness.
No claim of priority or external review is made.

## Reproduction

Run from this directory. The shell script uses the installed Mathlib
package tree specified in [lean.sh](half/lean.sh), or set PACKAGES to
a compatible directory containing the Lake dependencies including mathlib.

~~~sh
bash check.sh
bash check.sh all
~~~

The quick run checks the Python outputs in all three modes, regenerates
the Lean source and checks it, and runs the two prime-range and two
smooth-period implementations. The longer run additionally rebuilds
the C++ exclusions and counts the direct trial with GMP. Each component
has saved logs. The [audit script](audit.py) also reconstructs the
direct candidate pool and checks the numerical inequalities used in the
budget calculation. The early diagnostic programs in exploratory/ are
superseded by the exact programs and have no role in any proof.
