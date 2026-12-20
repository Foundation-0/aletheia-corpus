## Summary

Adds `studies/triangle-clique-book-frustration/`, containing a standalone `Init`-only Lean 4.36.0 proof and an exact-integer Python verifier establishing the exact maximum switching frustration of every clique book built over a base triangle.

For integers $n, m \ge 0$ and page sizes $k_1, \dots, k_m \ge 2$, define the chordal clique book
$$G = K_3 \vee \Bigl(n K_1 \sqcup \bigsqcup_{i=1}^{m} K_{k_i}\Bigr),$$
let $\ell(G, \sigma)$ be the minimum number of negative edges attainable from a signing $\sigma$ via vertex switching, and let $F(G) = \max_\sigma \ell(G, \sigma)$. Setting $h(t) = \lfloor (t-1)^2/4 \rfloor$:

- **Exact universal formula (`exactBook`):**
  $$F(G) = \left\lfloor \frac{6 + 3n + \sum_{i=1}^{m} \bigl(4 h(k_i + 3) - 6\bigr)}{4} \right\rfloor.$$
- **Two-parameter $K_2$-page specialization:** Taking $k_i = 2$ for every $i$ yields
  $$F\bigl(K_3 \vee (n K_1 \sqcup m K_2)\bigr) = \left\lfloor \frac{6 + 3n + 10m}{4} \right\rfloor.$$
- **Unbounded gap over the all-negative signing:** For $n = 0$ and $k_i = 2$ ($m \ge 1$), the all-negative signing has frustration $m + 3$, while the rotated extremal signing achieves $\lfloor (6 + 10m)/4 \rfloor$, widening the gap at linear rate $3m/2$.

## Mechanism

Normalizing vertex $0$ of the base triangle $K_3$ to be unswitched leaves four switching states $s \in S = \mathbb{F}_2^2$. Because distinct pages are disjoint outside $K_3$, the conditional minimum negative-edge count decomposes additively across the base triangle and each page.

- **Upper bound (`small`, `more`, `step`, `upper`):** Adding a vertex to a signed clique adds at most $\lfloor \text{size}/2 \rfloor$ negative edges (`more`). Checking $k \in \{1, 2\}$ exhaustively (`small`: state-sum bounds $3$ and $10$) propagates by induction to $\sum_{s \in S} p_k(f, r, s) \le 4 h(k + 3) - 6$ for every signing $f$ of a $K_k$-page, and averaging over the four states gives $\min_s v(s) \le \lfloor W / 4 \rfloor$.
- **Matching construction (`lower`, `gain`, `heavy`, `sharp`):** Because bipartitions of $K_3$ take only two shapes — $(3, 0)$ at one state and $(2, 1)$ at the other three — an all-negative $K_k$-page gauge-shifted on $\{1, 2\}$ by $r \in S$ attains $p_k(Z, r, s) \ge h(k + 3) - 3$ at $s = r$ and $\ge h(k + 3) - 1$ at $s \ne r$. Rotating thick pages in blocks of four across $S$ flattens the state vector completely; matching the remaining $m \bmod 4$ pages with either the unbalanced (`[3,1,1,1]`) or balanced (`[0,2,2,2]`) triangle signing, followed by explicit $K_1$-page residue placements, reaches $\lfloor W / 4 \rfloor$ on every state simultaneously.

Prior-art context: Gadouleau–Zeng ([arXiv:2606.11108](https://arxiv.org/abs/2606.11108)) studied maximum frustration and chordal graphs; no prior occurrence of this mixed clique-book formula was located, though worldwide literature priority remains unconfirmed.

## Verification

- **Lean 4.36.0 (`TriangleCliqueBookFrustration.lean`):** `import Init` only, compiled verbatim with `-DwarningAsError=true` and replayed with both `leanchecker -v` and `leanchecker --fresh`. All 14 public theorems (`square`, `bal`, `both`, `more`, `lower`, `small`, `big`, `step`, `upper`, `gain`, `one`, `heavy`, `sharp`, `exactBook`) depend strictly on `[propext, Quot.sound]` (`small` uses `[propext]`; `one` uses zero axioms), with zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`.
- **Exact Python oracle (`verify_triangle_clique_book_frustration.py`):** AST-verified zero `assert` nodes and zero floating-point literals or calls; byte-identical output (`0 R4 PASS`, `1 R4 PASS`, `2 R4 PASS`) across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, checking exhaustive single-page maxima ($k = 1, \dots, 4$), exhaustive cycle-space switching frustration on small mixed clique books, 1,728 randomized mixed books across $n, m < 24$, and 36 all-negative gap controls ($m = 2, \dots, 13$ across 3 seeds).
- **Checksums:** `SHA256SUMS` included and verified.

## Files Added

- `studies/triangle-clique-book-frustration/README.md`
- `studies/triangle-clique-book-frustration/TriangleCliqueBookFrustration.lean`
- `studies/triangle-clique-book-frustration/verify_triangle_clique_book_frustration.py`
- `studies/triangle-clique-book-frustration/HEADLINER_ENTRY.json`
- `studies/triangle-clique-book-frustration/SHA256SUMS`
