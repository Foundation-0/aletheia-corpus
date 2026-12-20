## Summary

Formalizes in Pure-`Init` Lean 4.36.0 (zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`) the exact transfer and obstruction boundary of the positive-definite quadratic key from degree-2 elliptic curves ($L(E,s)$, Néron–Tate heights) to the degree-3 self-dual setting: the symmetric square $\mathrm{Sym}^2 E$ (trace $b_p = a_p^2 - p$) and the Néron–Severi lattice $\mathrm{NS}(E \times E)$ (rank $3$ without CM, rank $4$ with CM).

### Key Mathematical Results

1. **Exact Lattice Transfer (`NeronSeveri.lean`, `PrimitiveKey.lean`, `SpectralDefect.lean`):**
   - Computes $\det G_4 = t^2 - 4d = -D$ and the completed quadratic form $2Q(x) = 4ab - (2z+tw)^2 - Dw^2$.
   - Proves the Hodge index theorem on $H_0^\perp$ ($H_0 = F_1 + F_2$) and $H_1^\perp$ ($H_1 = F_1 + F_2 + \Delta$) with explicit integral bases, discriminants, evenness ($-Q \ge 2$ on nonzero primitive classes), and positive primitive norm $2(4d - t^2) > 0 \iff \phi \notin \mathbb{Z}$.
   - Transfers all three components of the positive-definite quadratic key (square completion + $k^2$-scaling, sharp spectral-defect bound $F \ge 2kc^2(n+2)/(n-k+2)$, and Gram-cone squeeze) intact onto the Hodge-primitive complement $H^\perp$.
2. **Exact Trace-Side Obstruction & CM Moment Correction (`Sym2Frobenius.lean`, `MomentTomography.lean`, `CurveCounts.lean`):**
   - Proves that the normalized symmetric-square trace $x_p = b_p / p$ lies in the asymmetric box $[-1, 3)$ and that measures matching the first two moments have third moments spanning $[0, 8/3]$ (non-CM) or $[2, 14/3]$ (CM), proving that a second-moment bound cannot resolve the skew or lift local fixed lines to a global invariant.
   - Refutes the frequently stated CM moment tuple $(0, 2, 2, 7)$ (`CM_claim_refuted`), proving the exact CM moments of $x_p$ over $\mathbb{Q}$ are $(m_1, m_2, m_3, m_4) = (0, 2, 3, 10)$ (while confirming non-CM $(0, 1, 1, 3)$).
   - Links the lattice and trace sides via the exact Frobenius-graph identity $4p - a_p^2 = 3p - b_p \ge 3$ (sharp bound $b_p \le 3p - 3$).

### Verification

- **Lean 4.36.0 (`lake clean && lake build --wfail`):** `RC=0` (14 jobs), **122 theorems** across 6 Pure-`Init` modules (`NeronSeveri`, `PrimitiveKey`, `SpectralDefect`, `Sym2Frobenius`, `MomentTomography`, `CurveCounts`), `0` warnings, `0` `sorry`/`admit`, `0` custom axioms (`CheckAxioms.lean`: 13 axiom-free, 7 `propext`, 3 `propext + Quot.sound`, 99 standard `propext + Classical.choice + Quot.sound`).
- **Independent Kernel Replay:** `lake env leanchecker -v` (`RC=0`, 6/6 modules) and `lake env leanchecker --fresh` (`RC=0`, 6/6 modules).
- **Exact $\mathbb{Z}/\mathbb{Q}$ Verifier (`verify_sym2_tate.py`):** `313/313` checks PASS across all good primes $p < 10^4$ for 7 elliptic curves, zero floats, zero bare `assert`s; byte-identical across `-I -B`, `-I -O -B`, and `-I -B -W error` (SHA-256 `310b894039b910f4c281610da8c01842644685914898b2e9b8703ae36b2e57f7`).
