## Summary

Adds `studies/mixed-rado-prime-obstruction/`, containing a standalone `Init`-only Lean 4.36.0 proof and an exact-rational Python verifier establishing that the mixed linear–reciprocal Rado number $F(4, \ell)$ attains its upper endpoint $4\ell + 4$ for every odd $\ell \ge 13$ with $4\ell + 3$ prime, disproving eventual equality $F(k, \ell) = k\ell + k - 1$ already at fixed $k = 4$.

Let $F(k, \ell)$ denote the least integer $n$ such that every 2-colouring of $\{1, \dots, n\}$ contains either a red solution to $x_1 + \dots + x_k = y$ or a blue solution to $\sum_{i=1}^\ell 1/x_i = 1/y$, with repetitions permitted.

- **Exact prime-endpoint theorem (`exact4`):** For every odd $\ell \ge 13$ such that $p = 4\ell + 3$ is prime,
  $$F(4, \ell) = 4\ell + 4.$$
- **Infinitely many witnesses:** Writing $\ell = 2t + 1$ gives $4\ell + 3 = 8t + 7 \equiv 7 \pmod 8$; infinitely many primes $p \equiv 7 \pmod 8$ exist (elementarily via prime divisors of $2P^2 - 1$, or by Dirichlet's theorem), so $F(4, \ell) = 4\ell + 4$ holds for infinitely many odd $\ell \ge 13$.
- **Disproof of eventual equality:** Even for fixed $k = 4$, $F(4, \ell)$ does not settle onto $4\ell + 3$ for all sufficiently large $\ell$.

## Mechanism

- **Lower bound (`lower`, `clearP`, `sizeB`):** For $p = 4\ell + 3$ prime and $\ell \ge 13$, colour $R = [1, 3] \cup [4\ell, 4\ell + 2]$ red and $B = [4, 4\ell - 1] \cup \{p\}$ blue. Any red 4-term sum from $[1, 3]$ falls in $[4, 12]$ (disjoint from $R$ since $4\ell \ge 52$), while any sum including an element $\ge 4\ell$ is at least $4\ell + 3 > \max R$. Any blue solution to $\sum_{i=1}^\ell 1/x_i = 1/y$ satisfies $y \ge 4$ and $y\ell \le p$, forcing $y = 4$. Clearing denominators modulo $p$ gives $p \mid c_p$, where $c_p \le \ell < p$ is the multiplicity of $p$ in $(x_i)$. Hence $c_p = 0$, every $x_i \le 4\ell - 1$, and $\sum_{i=1}^\ell 1/x_i \ge \ell/(4\ell - 1) > 1/4$, a contradiction.
- **Matching upper bound (`force`, `upper`):** At $n = 4\ell + 4$ with $\ell \ge 13$ odd, adding the odd-arity identity
  $$\frac{(\ell - 1)/2}{4\ell - 4} + \frac{(\ell + 1)/2}{4\ell + 4} = \frac{1}{4}$$
  to a finite 21-vertex system of linear 4-sums and reciprocal $\ell$-sums produces an unsatisfiable forcing hypergraph, proving `Hit l (4*l + 4) R` for every 2-colouring $R$.

Scope note: Lean 4.36.0 formalises the exact threshold `exact4` from `Init` alone; the elementary proof that infinitely many primes satisfy $p \equiv 7 \pmod 8$ is supplied in `README.md`. This obstruction was derived independently; worldwide literature priority remains unconfirmed.

## Verification

- **Lean 4.36.0 (`MixedRadoPrimeObstruction.lean`):** `import Init` only, compiled verbatim with `-DwarningAsError=true` and replayed with both `leanchecker -v` and `leanchecker --fresh`. All 9 public theorems (`unit`, `bound`, `clearP`, `sizeB`, `lower`, `reps`, `force`, `upper`, `exact4`) depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`.
- **Exact rational Python oracle (`verify_mixed_rado_prime_obstruction.py`):** AST-verified zero `assert` nodes and zero floating-point literals or calls (all rational arithmetic uses `fractions.Fraction`); byte-identical output (`PASS 18 10`, `PASS 14 10`, `PASS 15 10`) across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, checking all 47 odd prime-endpoint instances across $\ell \in [13, 312]$ (both the avoiding colouring on $[1, 4\ell + 3]$ and DPLL unsatisfiability of the forcing hypergraph on $[1, 4\ell + 4]$) plus 30 composite negative controls ($7 \mid 4\ell + 3$) where the colouring fails explicitly via $\frac{3(\ell - 1)/7}{4\ell - 4} + \frac{(4\ell + 3)/7}{4\ell + 3} = \frac{1}{4}$.
- **Checksums:** `SHA256SUMS` included and verified.

## Files Added

- `studies/mixed-rado-prime-obstruction/README.md`
- `studies/mixed-rado-prime-obstruction/MixedRadoPrimeObstruction.lean`
- `studies/mixed-rado-prime-obstruction/verify_mixed_rado_prime_obstruction.py`
- `studies/mixed-rado-prime-obstruction/HEADLINER_ENTRY.json`
- `studies/mixed-rado-prime-obstruction/SHA256SUMS`
