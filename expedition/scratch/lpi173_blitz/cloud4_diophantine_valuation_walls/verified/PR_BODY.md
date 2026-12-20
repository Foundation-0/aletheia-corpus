## Summary

Adds `studies/bessel-2adic-divided-differences/`, containing an `Init`-only Lean 4.36.0 formalisation and exact-rational Python verifier for a sharp seven-coefficient 2-adic classification of triangular Newton divided differences, its Hensel lifting theorem, and the resulting exact 2-adic valuation law for three-index Bessel polynomial determinants.

Let $T_i = i(i+1)/2$, $P_j(t) = \prod_{i=0}^{j-1}(t - T_i)$, and $F_x(t) = \sum_{j=1}^N c_j x^{j-1} P_j(t)$ with $N \ge 7$ and $c_j \in \mathbb{Z}$, writing $S_x = F_x[u,v]$ and $D_x = F_x[u,v,w]$ for the first and second polynomial divided differences.

- **Exact seven-coefficient classification (`Triangular.classification`):** For odd $x$ and same-parity integers $u \equiv v \equiv w \pmod 2$, the simultaneous congruences $S_x(u,v) \equiv x - 1 \pmod 4$ and $D_x(u,v,w) \equiv 2 \pmod 4$ hold universally if and only if
  $$(c_1, \dots, c_7) \equiv (b, b, 2, -b, 2, 2e, 2f) \pmod 4 \qquad (b \in \{1, 3\},\; e, f \in \{0, 1\}),$$
  with every coefficient $c_j$ ($j \ge 8$) completely unrestricted. Exactly $8$ of the $16,384$ residue vectors modulo $4$ qualify, and the cutoff at $c_7$ is sharp.
- **2-adic isometry and unique lifting (`Triangular.fibres`):** For every series in this class, $H(z) = S_x(u, u + 2z)$ satisfies $H(z) - H(r) = 4(z - r)(1 + 2b)$ and hence $v_2(H(z) - H(r)) = 2 + v_2(z - r)$ for $z \ne r$. Every target $y \equiv x - 1 \pmod 4$ therefore has a unique preimage residue class modulo $2^k$ at precision $2^{k+2}$.
- **Bessel polynomial determinant valuation:** Writing $B_n(x) = y_n(2x) = \sum_{j=0}^n \frac{(n+j)!}{(n-j)!j!} x^j$, the identity $(n-k)(n+k+1) = 2(T_n - T_k)$ gives $B_n(x) = 1 + 2x \sum_{j=1}^n \frac{2^{j-1}}{j!} x^{j-1} P_j(T_n)$. Because $v_2(2^{j-1}/j!) = s_2(j) - 1 \ge 0$, clearing the odd denominator $\operatorname{odd}(N!)$ lands directly on the base pattern $(1, 1, 2, 3, 2, 2, 0) \pmod 4$. For distinct $a, b, c \ge 0$ and nonzero integer $x$, the determinant $\Delta = (B_a - B_b)(T_a - T_c) - (B_a - B_c)(T_a - T_b)$ satisfies
  $$v_2(\Delta) - v_2\!\big((T_a - T_b)(T_a - T_c)(T_b - T_c)\big) = \begin{cases} 1 + 2v_2(x), & 2 \mid x, \\ 1, & 2 \nmid x \text{ and mixed node parity}, \\ 2, & 2 \nmid x \text{ and common node parity}. \end{cases}$$
  In particular, no three points $(T_n, B_n(x))$ are collinear for any nonzero integer $x$.

## Mechanism

Modulo $4$, the triangular sequence $T_i$ is period-$8$ with values $(0, 1, 3, 2, 2, 3, 1, 0)$, hitting each parity four times across $i \in \{0, \dots, 7\}$. Deleting two factors to form $P_j[u, v, w]$ at $j \ge 8$ on same-parity nodes always leaves at least two even factors, annihilating the entire tail $j \ge 8$ modulo $4$ (`Triangular.ztail`), while $V_7(0, 0, 2) \equiv 2 \pmod 4$ keeps $c_7$ active. Seven witness evaluations cut $(\mathbb{Z}/4\mathbb{Z})^7$ down to the $8$ admissible patterns, and $D_x \equiv 2 \pmod 4$ turns the step-$2$ difference $H(z) - H(r) = 2(z - r) D_x$ into $4(z - r)$ times a 2-adic unit.

## Verification

- **Lean 4.36.0 (`Init`-only):** compiled `Bessel2AdicDividedDifferences.lean` with `-DwarningAsError=true`; replayed with both `leanchecker -v` and `leanchecker --fresh`. All 24 public theorems in `Triangular` (including `classification`, `lifting`, and `fibres`) depend strictly on `[propext, Classical.choice, Quot.sound]` (`Triangular.small` uses zero axioms), with zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`. The Lean formalisation covers the general triangular Newton classification and lifting theorems; the Bessel specialisation is proved in `README.md` and independently checked by the exact rational oracle.
- **Exact Python oracle (`verify_bessel_2adic.py`):** AST-verified zero `assert` statements and zero floating-point literals or calls (all divisions are exact `Fraction` arithmetic); passed byte-identically under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` across all 16,384 coefficient vectors (8 accepted), 11 rejected negative controls, 4,096 signed triples, 32,752 lifting target classes through $k = 10$, 24,496 Bessel triples, and 16,192 Bessel determinants.
- **Checksums:** `SHA256SUMS` included and verified.

## Files Added

- `studies/bessel-2adic-divided-differences/README.md`
- `studies/bessel-2adic-divided-differences/Bessel2AdicDividedDifferences.lean`
- `studies/bessel-2adic-divided-differences/verify_bessel_2adic.py`
- `studies/bessel-2adic-divided-differences/HEADLINER_ENTRY.json`
- `studies/bessel-2adic-divided-differences/SHA256SUMS`
