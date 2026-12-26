## Summary

For bounded symmetric rational Laurent-jet data, the block Hankel kernel factors as the Gram kernel of the principal-part states with respect to the linear coefficient of a symmetric affine pencil. This gives a rank obstruction that is attained in the abstract jet setting, where existence at budget $r$ is equivalent to containment of the Hankel rows in the span of $r$ functions.

The same recurrence that yields the obstruction also constructs a realization from any given Hankel row basis. If $a_i=(p_i,n_i,u_i)$ are basis indices and $a_i^+$ advances the order by one, the pencil has entries

$$
D(x)_{ij}=(x-p_i)H_{a_i,a_j}-H_{a_i^+,a_j}.
$$

It is symmetric and has trivial kernel off the poles. With the corresponding input and readout, it recovers the finite sum of prescribed principal parts over a distinct pole list. Restricting the kernel to one pole and advancing the order identifies the successive shifted Hankel budgets.

Adds `symmetric_laurent_jet_hankel/` with the proof, exact rational verifier and README. The finite-pencil theorem assumes a supplied row basis. General finite-basis extraction and numerical Jordan multiplicities remain outside the formalisation.

## Verification

- Lean 4.36.0, `Init` only, compiled with warnings treated as errors and passed ordinary and fresh kernel replay. Axiom audit of all 27 theorems is confined to `propext`, `Classical.choice` and `Quot.sound`.
- Exact rational verification covers 15 families, 60 off-pole evaluations with affine-coupling comparisons, 31 negative controls and the double-pole rank example. Three isolated execution modes produce byte-identical successful output.
