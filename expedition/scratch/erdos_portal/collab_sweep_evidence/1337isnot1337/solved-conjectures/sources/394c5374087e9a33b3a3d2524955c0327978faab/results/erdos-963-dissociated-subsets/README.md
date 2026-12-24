# Erdős’s dissociated-subset problem

Let $f(n)$ be the smallest possible size of a largest dissociated subset in a set of $n$ real numbers. In a dissociated set all subset sums are distinct. Our [large-size theorem](DENSE.md) gives
```math
 \lim_{n\to\infty}\big(f(n)-\log_2 n\big)=+\infty.
```
In particular the floor bound proposed by Erdős holds for all sufficiently large sets. The proof gives no practical cutoff and the question for every size remains open.

Every set of $n\ge1$ distinct real numbers contains at least $`\lfloor\log_2 n\rfloor-6`$ elements whose subset sums are all different. This estimate applies even below the unknown cutoff.

The [uniform proof](PROOF.md) rounds three independent real multiples of each number. A random congruence groups the numbers by powers of two. Choosing a representative with small rounding errors from each group keeps every possible relation intact, and the distinct powers of two then rule out any relation. The resulting error in the size bound is independent of $n$.

The [energy bound](ENERGY.md) gives additional information when few pairs have the same sum. If $E$ counts all ordered solutions of $a+b=c+d$ in the set, the lower bound is also $`\log_2 n+0.19\log_2(n^3/E)-O(1)`$. In particular every counterexample must have at least a fixed positive multiple of $n^3$ such solutions.

**Lean status:** none. The [uniform checks](checks.py), [lattice checks](lattice-checks.py) and [offset checks](template-checks.py) test calculations and small examples. The [scope and review record](REVIEW.md) gives the limits of those checks. There has been no independent mathematical review.

[Erdős, 1965, p. 188](https://users.renyi.hu/~p_erdos/1965-02.pdf#page=8) · [Problem 963](https://www.erdosproblems.com/963) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1101)
