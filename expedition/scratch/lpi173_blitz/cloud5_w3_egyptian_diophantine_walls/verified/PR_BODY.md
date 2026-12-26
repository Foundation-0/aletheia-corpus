## Summary

Adds `studies/nested-nonlinear-2adic-determinants/`, containing a standalone `Init`-only Lean 4.36.0 formalisation and exact-arithmetic Python verifier for an exact 2-adic Vandermonde determinant valuation theorem covering arbitrary finite binary trees of nested nonlinear polynomial orbit differences.

Let $B(x) = 1 + x + x^2$, let $P \in \mathbb{Z}[x]$ be arbitrary, and set $F_P(x) = x + 4(B(x) + 2P(x))$. Given any finite ordered binary tree $T$ whose leaves $\ell$ are independently labelled by pairs $(P_\ell, n_\ell)$ with $P_\ell \in \mathbb{Z}[x]$ and $n_\ell \ge 1$, define:
- at each leaf: $D_{P,n}(x) = F_P^{\circ n}(x) - x$,
- at each internal node: $D_{(L,R)}(x) = D_L(x + D_R(x)) - D_L(x)$,
- additive tree weight: $W(T) = \sum_{\ell \in L(T)} (2 + v_2(n_\ell))$.

We prove:
- **Structural factorisation (`norm`):** For every tree $T$, there exists $Q_T \in \mathbb{Z}[x]$ such that $D_T(x) = 2^{W(T)}(B(x) + 2Q_T(x))$, independent of tree shape, leaf degrees, and polynomial choices.
- **Exact determinant valuation (`sharp`):** For the $3 \times 3$ determinant $M_T(a,b,c) = \det\begin{pmatrix}1 & a & D_T(a) \\ 1 & b & D_T(b) \\ 1 & c & D_T(c)\end{pmatrix}$, there exists $z \in \mathbb{Z}$ with $M_T(a,b,c) = 2^{W(T)}(b-a)(c-a)(c-b)(1 + 2z)$; hence for all pairwise distinct integers $a, b, c$,
  $$v_2(M_T(a,b,c)) = W(T) + v_2\!\big((b-a)(c-a)(c-b)\big).$$
- **Orbit specialisation (`orbit`):** Along any orbit $x_{j+1} = F_P(x_j)$ with arbitrary $x_0 \in \mathbb{Z}$ and $i < j < k$,
  $$v_2(M_T(x_i, x_j, x_k)) = W(T) + 6 + v_2\!\big((j-i)(k-i)(k-j)\big).$$
- **Step-size boundary witness:** Replacing step factor $4$ by $2$ breaks exactness at $P = 0$, $n = 2$, $(a, b, c) = (0, 2, 4)$, yielding $6528 = 2^7 \cdot 51$ rather than the analogous prediction of valuation $6$.

## Mechanism

Writing $H_P(x) = B(x) + 2P(x)$, the difference identity $B(x + \delta) - B(x) = \delta(1 + 2x + \delta)$ makes $H_P(x + 4t H_Q(x)) - H_P(x) = 4t H_R(x)$ a closed polynomial semigroup (`delta`) because $B'(x) \equiv 1 \pmod 2$. Doubling an iterate satisfies $F_{t,P}^{\circ 2}(x) - x = 8t H_P(x) + 16t^2 H_R(x) = 4(2t) H_{P + t H_R}(x)$ (`twice`), extracting $2^{v_2(n)}$ at every leaf (`lift`) without mod-$2$ cancellation — the exact step where replacing $4$ by $2$ creates the carry collision $H_P + H_R \equiv 2B \equiv 0 \pmod 2$. Because $B[a,b,c] = 1$, every $H_P[a,b,c]$ is odd (`sharp`), and $B(x) = 1 + x(x+1) \equiv 1 \pmod 2$ on $\mathbb{Z}$ fixes every orbit step valuation at $2 + v_2(m)$ (`gap`).

## Verification

- **Lean 4.36.0 (`Init`-only):** compiled `NestedNonlinear2AdicDeterminants.lean` with `-DwarningAsError=true`; replayed with both `leanchecker -v` and `leanchecker --fresh`. All 12 public theorems (`subP`, `diff`, `hp`, `fp`, `delta`, `plus`, `twice`, `lift`, `norm`, `sharp`, `gap`, `orbit`) depend strictly on `[propext, Classical.choice, Quot.sound]` (`subP`, `hp`, `fp` use zero axioms; `plus` uses only `propext`), with zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`.
- **Exact Python oracle (`verify_tree_2adic_det.py`):** AST-verified zero `assert` statements, zero floating-point literals or calls, and zero `/` operators; passed byte-identically under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, checking 884 positive instances and 48 negative-control rejections per run (2,652 positive and 144 negative checks across the three execution modes, spanning exact `Fraction` quotients and exact mod-$2^{128}$ tree and orbit evaluations).
- **Checksums:** `SHA256SUMS` included and verified.

## Files Added

- `studies/nested-nonlinear-2adic-determinants/README.md`
- `studies/nested-nonlinear-2adic-determinants/NestedNonlinear2AdicDeterminants.lean`
- `studies/nested-nonlinear-2adic-determinants/verify_tree_2adic_det.py`
- `studies/nested-nonlinear-2adic-determinants/HEADLINER_ENTRY.json`
- `studies/nested-nonlinear-2adic-determinants/SHA256SUMS`
