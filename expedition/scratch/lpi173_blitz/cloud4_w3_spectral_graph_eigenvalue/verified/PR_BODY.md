## Summary

Adds a Pure-`Init` Lean 4.36.0 formalisation and an independent exact bit-enumeration Python oracle under `studies/binary-gram-singleton-obstruction/` giving an exact if-and-only-if characterisation of the attainable Hamming distance (equivalently, $\pm 1$ Gram off-diagonal $N - 2d$) between two binary rows partitioned into an even number $k$ of column blocks with common integer row-weight shifts $0 \le x \le t$, $0 \le y \le u$ ($t, u \ge 1$):

$$D = \bigl([\ell, h] \cap (L(0) + 2\mathbb{Z})\bigr) \setminus (E, O), \qquad O - E \le S.$$

At a fixed shift pair $(x, y)$, the realisable distances form the step-$2$ interval $[L(x - y), H(x + y)]$ of parity $L(0) \bmod 2$ (because $k$ is even), decoupling the lower envelope $L(x - y)$ from the upper envelope $H(x + y)$. Moving along the diagonal $(x, y) \mapsto (x - 1, y - 1)$ preserves $x - y$ while shifting $x + y$ by $-2$, so any omitted parity-compatible distance $d \in [\ell, h]$ induces the mod-$2$ descent invariance $H(s) < d \iff H(s - 2) < d$ across $2 \le s \le t + u$. Paired with the universal inequality $L(0) \le H(1)$, this confines every possible gap to the single open interval $(E, O)$ with $E = \max(H(0), H(2))$ and $O = \min(L(-1), L(1))$.

Summing block-by-block shows that every nonsingleton block ($n_i \ge 2$) contributes nonpositive defect to $L(1) + L(-1) - H(0) - H(2)$, whereas each singleton block ($n_i = 1$) contributes $+2$; hence $O - E \le S = \#\{i : n_i = 1\}$ and at most $\max(0, \lfloor S/2 \rfloor - 1)$ parity-compatible distances can be missed. If $S = 0$, the gap vanishes; if $S > 0$, feasibility on any singleton block forces $t = u = 1$ and makes $(E, O)$ completely unreachable.

### Main formalised results (`BinaryGramSingletonObstruction.lean`)

- `bounds`: At every feasible shift pair $(x, y)$, column-multiplicity realisability `Mat q x y d` holds iff $L(x - y) \le d \le H(x + y)$ and $d \equiv L(x - y) \pmod 2$.
- `par`, `bridge`, `descend`: Even-block parity alignment, the bridge bounds $L(0) \le H(1)$ and $L(1) + L(-1) \le H(0) + H(2) + 2S$, and mod-$2$ strong descent.
- `classify`: For any even-length block list fitting $(t, u)$ with $t, u \ge 1$, proves `Realized q t u d ↔ Inside q t u d ∧ (d ≤ E q ∨ O q ≤ d)` together with $O(q) - E(q) \le S(q)$ and $E(q) \equiv O(q) \equiv L(q, 0) \pmod 2$.
- `sharp`: Proves that the explicit infinite family `family r s e` ($r, s \ge 0$, $e \in \{0, 1\}$) has singleton count $S = 2s + e$ and realisable spectrum $2\mathbb{Z} \cap ([2r, 4r + 2e] \cup [4r + 2s + 2e, 6r + 2s + 2e])$, attaining $O - E = 2\lfloor S/2 \rfloor$ and $\max(0, \lfloor S/2 \rfloor - 1)$ missing parity-compatible distances for every singleton count $S$ with arbitrarily large nonsingleton parts.

### Verification

- **Lean 4.36.0 (`import Init` only):** Compiled with `lean -DwarningAsError=true` (`6.96s`) and replayed independently with both `leanchecker -v` (`2.55s`) and `leanchecker --fresh` (`55.99s`). Zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`; all six public theorems (`bounds`, `par`, `bridge`, `descend`, `classify`, `sharp`) depend strictly on `[propext, Classical.choice, Quot.sound]` (`par` and `descend` on `[propext, Quot.sound]`).
- **Exact bit-enumeration Python oracle (`verify_binary_gram_singleton.py`):** Zero AST `Assert` nodes and zero floats/true-divisions; passes with byte-identical output (`PASS 64951 multisets 1188 negative controls`) under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, directly enumerating binary words via XOR/popcount across $64{,}951$ even-length multisets ($k \in \{2, 4\}$, $1 \le t, u \le 3$), $234$ sharp-family instances, and $1{,}188$ missing-distance negative controls.

### Scope note

Odd block counts $k$, non-uniform per-block shift caps, and Gram completion for three or more binary rows remain outside the proved theorems. Worldwide literature priority has not been independently certified.
