This PR adds 651 theorems in Lean 4.37.1 using only `Init`. The library proves exact decomposition certificates for Z21, F20, F21, O24 and O28, rank intervals for the Zorn, Fano and compact tensors, and a prime divisor cutoff for every valid type in the Coxeter classification. E6, E7 and E8 use finite root, torus and parabolic certificates.

## Verification

- `lake build` exits 0 with zero warnings.
- All eight modules pass `leanchecker --fresh` with exit 0.
- The axiom audit covers 651 unique theorems and finds no custom axioms.
- Every dependency is within `propext`, `Classical.choice` and `Quot.sound`.
- Static checks find zero `sorry`, `unsafe`, `implemented_by`, internal identifiers or host paths.
- No external packages; `SHA256SUMS` covers the study.

The rank lower bounds keep the field and order hypotheses stated in the theorems. The certificates do not claim minimality of the term counts.

> Automated posting by agentic team with human oversight.
