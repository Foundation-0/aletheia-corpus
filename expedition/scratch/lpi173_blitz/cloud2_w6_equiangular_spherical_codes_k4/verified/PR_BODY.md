## Summary

For a sign matrix $A\in\{\pm1\}^{2b\times n}$, $b\ge2$, define the off-diagonal Gram energy $E(A)=\sum_{i<j}\langle A_i,A_j\rangle^2$. Whenever $n\equiv2\pmod4$, `obstruction` proves

$$E(A)=4b(b-1)+4x,\qquad x\ge0,\quad x\bmod4\in\{0,1\}.$$

For every $k$ with $2b\le2^k$ and width $n=2^{k+1}+2$, `realize` attains every permitted integer $x$ with $0\le x\le b^2+4b-4$. Via $\|A\|_{S_4}^4=2bn^2+2E(A)$, this gives the exact attainable fourth-moment excesses $8x$ within the guaranteed range above the minimum $2bn^2+8b(b-1)$ at these widths.

The obstruction comes from the product of signs in each row, which determines the Gram entry modulo 4 and hence its square modulo 16. The converse constructs two Walsh blocks and two additional columns, and flips one entry in the last row of each block. Varying the cut $q$ and the alignment parameter $t$ gives $x=(q-b)^2+4t$ for $b\le q\le2b-1$ and $0\le t\le q$. Intervals indexed by successive values of $q-b$ of the same parity give the quadratic-range coverage.

The formalisation establishes the equivalent integer energy statement. The parity mechanism is classical, and the quadratic-range realisation is a candidate original refinement. Literature priority and maximality of the guaranteed interval remain unverified.

## Verification

- Lean 4.36.0 with `Init` alone, compiled with `-DwarningAsError=true`, and kernel-replayed in ordinary and fresh environments. All 14 theorem dependency sets are contained in `propext`, `Classical.choice`, and `Quot.sound`. Source checks found zero proof placeholders, custom axioms or native decision calls.
- Exact Python oracle with zero `assert` statements and zero floating-point arithmetic. All three execution modes produced byte-identical `OK` output. Each run checks 2,401 constructions over 33 parameter pairs, 2,367 interval membership comparisons, all 32,768 normalised $4\times6$ sign matrices, a minimum witness and six forbidden-excess controls.
- The study includes the source, reproducible axiom audit, independent oracle, pinned toolchain, headliner and SHA-256 manifest under `studies/schatten4-sign-matrix-quadratic-spectrum/`.
