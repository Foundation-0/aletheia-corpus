## Summary

Adds `studies/synchronizing-interval-automata/`: a standalone Pure-`Init` Lean 4.36.0 formalization (`import Init` only, zero Mathlib) and exact-integer Python oracle establishing the exact shortest reset-word length of circular automata on $\mathbb{Z}/n\mathbb{Z}$ with arbitrary forward interval maps ($x \le f(x) \le k$ for $x < k$, fixing $x \ge k$) and bounded clockwise rotations $0 \le s \le d$:

$$\operatorname{rt}(n, k, d) = 1 + \left\lfloor \frac{n - 2}{k} \right\rfloor \left(1 + \left\lceil \frac{n - k}{d} \right\rceil\right), \qquad \forall\, 1 \le k < n,\; d \ge 1.$$

Including arbitrary nonmonotone forward maps on $[0, k]$ never lowers the reset threshold below the single maximal collapse $b(x) = \max(x, k)$. Dropping both $d \mid (n - k)$ and $d \le n - k$ shows that partial rotations cannot be amortized across wraparounds: every lap must pay the full $\lceil(n - k)/d\rceil$ rotation letters.

## What is proved in Lean 4 (`SynchronizingIntervalAutomata.lean`, 28 public theorems)

- **Divisible displacement invariant (`cost`, `track`, `lower`, `app`, `spin`, `win`, `threshold`):** Proves $\operatorname{rt}(n, k, d) = 1 + \lfloor(n - 2)/k\rfloor(1 + (n - k)/d)$ whenever $rd = n - k$, witnessed by $b(a_d^r b)^m$.
- **Černý benchmark specialization (`cerny_letter_dichotomy`, `cerny_reduction`):** Proves that for $k = d = 1$ and $n \ge 2$ the letter family acts strictly via identity, unit shift $+1 \bmod n$, and the Černý merge $0 \mapsto 1$, giving $\operatorname{rt}(n, 1, 1) = (n - 1)^2$.
- **Unconditional exact threshold (`rots_add_gates`, `trackGen`, `lowerGen`, `rotBlock_length`, `spinBlock`, `wordGen_length`, `winGen`, `thresholdGen`):** Replaces cumulative distance by discrete rotation count and ceiling wraparound progress $\phi(q) = \lceil(q - k)_+/d\rceil$, proving matching lower and upper bounds for all $1 \le k < n$ and $d \ge 1$.
- **Boundary corollaries (`threshold_unbounded_rotations`, `nondivisible_witness_4_1_2`):** Proves $\operatorname{rt}(n, k, d) = 1 + 2\lfloor(n - 2)/k\rfloor$ for all $d \ge n - k$, and proves $\operatorname{rt}(4, 1, 2) = 7$, strictly above the amortized displacement bound $6$.

## Scope

The results hold for forward interval transformations ($x \le f(x) \le k$ on $[0, k - 1]$, identity on $[k, n - 1]$) and clockwise rotations $0 \le s \le d$. Backward interval moves, bidirectional rotations, multiple active intervals, and literature priority remain open.

## Verification

- **Lean 4.36.0** (`lean -DwarningAsError=true`): exit 0, zero warnings, zero `sorry`, zero custom axioms, zero `native_decide`.
- **Kernel replay:** `leanchecker -v SynchronizingIntervalAutomata` and `leanchecker --fresh SynchronizingIntervalAutomata` both exit 0 on Lean 4.36.0.
- **Axiom audit (`CheckAxioms.lean`):** all 28 public theorems depend solely on subsets of `[propext, Classical.choice, Quot.sound]`.
- **Exact-integer Python oracle (`verify_synchronizing_interval_automata.py`):** byte-identical PASS across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (44 divisible BFS instances, 11 Černý cases, 222 unconditional BFS triples including 144 non-divisible and 86 unbounded-rotation cases, 5 large bitmask instances up to $n = 1{,}052{,}672$, and 9,869 negative controls); zero AST `Assert` nodes, zero floats.
