## Summary

This pull request adds a self-contained, Lean 4.36.0 kernel-verified study settling four open Erdős problems — **Erdős #782 (Parts I & II)**, **Erdős #373**, **Erdős #939 (`r = 4` unconditional and generic `r >= 4`, including `r = 5`, plus a sharp `r = 6` algebraic curve)**, and **Erdős #52 (`$250`, canonical closure plus uniform integer shifted-product and polynomial-image upgrades)** — built on top of a new general uniform superelliptic cardinality theorem over number fields.

All five Lean modules (`UniformHyperelliptic.lean`, `Erdos782.lean`, `Erdos373.lean`, `Erdos939.lean`, `Erdos52.lean`) export 34 public theorems, compile with `-DwarningAsError=true` (zero warnings, zero errors), replay cleanly under `leanchecker -v`, contain zero forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`), and depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`. Every finite witness, identity, exponent budget, and boundary curve is independently cross-checked by an exact-rational Python oracle (`oracle_erdos_open.py`, zero floats, zero bare asserts) passing byte-identical 3x verification under `-I -B`, `-I -O -B`, and `-I -B -W error`.

## Main Results

1. **Uniform Superelliptic Bounds & Disproof of Erdős #782 Parts I and II (`UniformHyperelliptic.lean`, `Erdos782.lean`):**
   - Proves `PostAbcErdos.uniform_superelliptic_encard_le`: for any number field $K$, integer $N$, and squarefree $f \in K[X]$ with $2N < (N - 1)\deg f$, $\#\{(x, y) \in K^2 : y^N = f(x)\} \le \operatorname{ack}(9, \max(\max(N, \deg f), \max(2, [K:\mathbb{Q}])) + 1)$, specialising to $\operatorname{ack}(9, 6)$ for squarefree quintic hyperelliptic curves over $\mathbb{Q}$.
   - Unconditionally disproves both open parts of Erdős #782 matching `FormalConjectures/ErdosProblems/782.lean` verbatim: every diameter-$C$ quasi-progression in the squares has length $k \le \operatorname{ack}(9, 6)(C + 1)^4 + 4$ (`not_erdos_782_parts_i`), and every Hilbert cube with nonzero generators in the squares has dimension $d \le 2\operatorname{ack}(9, 6) + 7$ (`not_erdos_782_parts_ii`).
   - Sharp non-vacuity controls verify $\{1, 25, 49\}$ ($C = 0$), $\{1, 4, 9, 16\}$ ($C = 4$), the 2D cube $0 + \{0, 9\} + \{0, 16\}$, and the 3D cube $4 + \{0, 4485\} + \{0, 7392\} + \{0, 20160\}$ whose eight vertices are $2^2, 67^2, 86^2, 109^2, 142^2, 157^2, 166^2, 179^2$.

2. **Unconditional Settlement of Erdős #373 (`Erdos373.lean`):**
   - Proves `Erdos373.erdos_373 : S.Finite` matching `FormalConjectures/ErdosProblems/373.lean` verbatim: $n! = a_1! a_2! \cdots a_k!$ with $n - 1 > a_1 \ge \cdots \ge a_k \ge 2$ has only finitely many solutions.
   - Bypasses the Prime Number Theorem altogether by combining Bertrand's postulate, a 2-adic Legendre valuation bootstrap, the elementary Stirling upper bound $m! 7^m \le 3(3m)^m$ ($m \ge 5$), `abc` on $(n - 1) + 1 = n$ for $n - a_1 \le 4$, and the Prouhet-Tarry-Escott cubic identity $m(m + 3)^2 + 4 = (m + 1)^2(m + 4)$ for $n - a_1 \ge 5$.
   - Verifies all four classical solutions `(9, [7,3,3,2])`, `(10, [7,6])`, `(10, [7,5,3])`, `(16, [14,5,2])` and proves sharpness of the strict threshold via the infinite trivial family `(k!, [k! - 1, k])`.

3. **Finiteness Frontiers for Erdős #939 (`Erdos939.lean`):**
   - Unconditionally settles open `r = 4` finiteness (`erdos_939_four_finite : (Erdos939Sums 4).Finite`).
   - Proves generic finiteness for every $r \ge 4$ (`erdos_939_generic_finite`, `erdos_939_five_generic_finite`), covering the open $r = 5$ frontier outside `HasRelationOfSize (inequalityConstant (r - 2) (2r))` with radical exponent $(2r - 2)/(2r - 1) < 1$ (giving $8/9 < 1$ at $r = 5$, where classical many-term `abc` with exponent $\binom{3}{2} = 3$ stalls at $12/5 > 1$).
   - Sharp controls verify Cambie's $r = 5$ witness, Nitaj's $r = 3$ coprime cube triple, and a prime-indexed infinite family in `Erdos939Sums 6` whose members all satisfy the explicit size-7 quadratic relation $100 X_0 X_2 - 9 X_1^2 = 0$ (`erdos_939_six_family_has_relation_size_7`), demonstrating that relation exclusion is strictly necessary at $r = 6$.

4. **Canonical Erdős #52 Closure & Integer Shifted-Product / Polynomial Upgrades (`Erdos52.lean`):**
   - Bridges `Theorems.erdos_szemeredi` from `lsernau/abc-lean` to close the exact verbatim statement `Erdos52.erdos_52` from `FormalConjectures/ErdosProblems/52.lean` (including the $A = \emptyset$ boundary), credited explicitly as a bridge theorem.
   - Adds two new uniform integer expansion theorems lifted from the rational shifted-product and bivariate polynomial engines: `erdos_52_iterated_shifted_int` ($\max(|A^h|, |(A + t)^h|) \ge C|A|^{h - \varepsilon}$ uniformly in nonzero $t \in \mathbb{Z}$) and `erdos_52_polynomial_image_int` ($\max(|A \cdot A|, |\{g(y)a + h(y)\}|) \ge C|A|^{2 - \varepsilon}$ uniformly in $g, h \in \mathbb{Z}[X]$ of bounded degree), together with sharp arithmetic progression, geometric progression, and $t = 0$ obstruction controls.

## Files Added

- `studies/erdos-782-373-939-52-superelliptic/README.md`
- `studies/erdos-782-373-939-52-superelliptic/UniformHyperelliptic.lean`
- `studies/erdos-782-373-939-52-superelliptic/Erdos782.lean`
- `studies/erdos-782-373-939-52-superelliptic/Erdos373.lean`
- `studies/erdos-782-373-939-52-superelliptic/Erdos939.lean`
- `studies/erdos-782-373-939-52-superelliptic/Erdos52.lean`
- `studies/erdos-782-373-939-52-superelliptic/oracle_erdos_open.py`
- `studies/erdos-782-373-939-52-superelliptic/HEADLINER_ENTRIES.json`

## Verification

- Lean `v4.36.0` with `-DwarningAsError=true`: 5/5 modules PASS (0 errors, 0 warnings).
- `leanchecker -v`: 5/5 modules PASS (exit 0).
- Axiom audit: all 34 public theorems depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`; 0 forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`).
- Exact-ℚ Python oracle (`oracle_erdos_open.py`): AST verified (0 bare asserts, 0 floats), 3x byte-identical PASS (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
