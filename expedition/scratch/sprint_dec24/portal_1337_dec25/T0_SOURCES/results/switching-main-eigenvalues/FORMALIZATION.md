# Lean formalization of the general switching bound

This covers the headline partial theorem on the [landing page](README.md), as proved in [KOSZUL.md](KOSZUL.md). The conjecture itself (zero misses for every connected graph other than the two exceptions) remains open.

Source: [main module](../../lean/Conjectures/SwitchingMainEigenvalues.lean), with [Koszul](../../lean/Conjectures/SwitchingMainEigenvalues/Koszul.lean), [Blocks](../../lean/Conjectures/SwitchingMainEigenvalues/Blocks.lean) and [Spectral](../../lean/Conjectures/SwitchingMainEigenvalues/Spectral.lean).

## Formalized

All names are in the namespace `Conjectures.SwitchingMainEigenvalues`.

- `exists_switching`: for every finite simple graph there are vertex signs after which every eigenvalue that is not main is an integer of multiplicity one. With $s$ the number of simple integer adjacency eigenvalues and $e$ the number of edges, the number of missed eigenvalues is at most $\lfloor s/2\rfloor$ and at most $(24e)^{1/3}/2+1/2$. The sets counted are stated to be finite. Disconnected graphs are included.
- `all_main_of_simpleIntegers_le_one`: if $s\le1$, one switching makes every eigenvalue main.
- `exists_sign_hitting` and `exists_prod_ne_zero`: Theorem 2 of the written proof (the rank criterion).
- `exact_of_lt_rank`: the Koszul degree estimate, for exterior degree plus coefficient degree below the rank.

An eigenvalue is main when some eigenvector has nonzero entry sum. The switched matrix is $DAD$ for the diagonal sign matrix $D$. Multiplicity is the dimension of the eigenspace.

The degree estimate is proved in the cochain form, which allows dependent forms, using an explicit contracting homotopy for the coordinate forms. The written chain-complex statement is not a separate Lean theorem.

## Not formalized

- The bounded-degree decision algorithm and finite tests in [FINITE.md](FINITE.md).
- The rational-square tree theorem in [SQUARES.md](SQUARES.md), which uses finite computer checks.
- The extension lemma of FINITE.md, and the remark on discarding lines by parity and the sharpness example in KOSZUL.md.
- The order estimates $O(n^{2/3})$ for graphs and $O(n^{1/3})$ for trees are not stated separately. They follow from the edge bound.

## Checks

Lean 4.35 with the pinned Mathlib. The four files compile with `-DwarningAsError=true`, and `lake build Conjectures.SwitchingMainEigenvalues` succeeds. `#print axioms` for the theorems listed above reports only `propext`, `Classical.choice` and `Quot.sound`. The sources contain no `sorry`, `admit`, `native_decide`, `axiom` or `unsafe`.

The module is imported by `lean/Conjectures.lean` and registered in `lean/ProofAudit.lean` and `scripts/verify_lean.sh`. An agent reviewed the statements adversarially against the written proof. This is not independent human review.

## Related Lean

Google DeepMind’s [formalization of arXiv:2609.27046](https://github.com/google-deepmind/formal-papers-2026/tree/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2609.27046) defines switching and main eigenvalues, states the conjecture and proves asymptotic theorems of that paper. It does not contain the bound proved here, and nothing from it is used. The search for other Lean was limited.
