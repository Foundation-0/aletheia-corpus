For integers $k,s\geq6$, the least endpoint at which every two-colouring of $[s,N]\cap\mathbb Z$ contains a monochromatic pairwise distinct quadruple satisfying $x+y+kz=w$ is

$$
D(k,s)=(k^2+5k+5)s+3k+10.
$$

With $A=(k+2)s+3$ and $B=(k+2)A+3$, colouring $[s,A-1]\cup[B,D(k,s)-1]$ red and $[A,B-1]$ blue attains the lower bound. For the upper bound, overlapping colour-preserving translations arising from small monochromatic triples force the interval $[s,2s+4]$ to be monochromatic. Weighted sums then force opposite colours at the endpoint $D(k,s)$.

## Verification

- Standalone Lean 4.36.0 formalisation in `four_variable_rado_threshold/`, with four theorems including both bounds and the closed-form identity. Compilation with warnings treated as errors and both ordinary and fresh kernel replay passed, with all axiom dependencies confined to `propext`, `Classical.choice` and `Quot.sound`.
- The exact integer verifier independently checks the sharp colouring and finite forcing argument at both endpoints for nine parameter pairs. All three execution modes passed with byte-identical output.

Publication priority remains unconfirmed.
