## Summary

An infinite family of four-term Egyptian fraction problems has a sharp denominator threshold and a rigidity gap that grows with its parameter. For $t\ge0$ and $1\le d\le4$, set

$$
N=d(5t+4)(15t+11),\qquad X=d(4t+3)(15t+11),\qquad M=d(4t+3)(15t+12).
$$

The minimum largest denominator representing $5/N$ by four positive unit fractions, with repetitions allowed, is $M$. More strongly, if $h(h+1)\le dt$, every sorted representation with largest denominator at most $M+h$ is $(X,M,M,M)$. Since $N\equiv4d\pmod5$, this gives examples in every nonzero residue class. The scale restriction is sharp at $d=5$, where four equal denominators strictly improve the bound.

The identity $5(X+3M)=16N+d$ couples the Cauchy bound on the denominator sum with integrality. Secant inequalities then force the sum and exclude any competing smallest denominator throughout the rigidity interval, using two explicit strict polynomial certificates.

Adds `four_term_egyptian_5n/` with the proof, an exact enumerative verifier and README. Publication priority remains unconfirmed.

## Verification

- Lean 4.36.0, `Init` only, compiled with warnings treated as errors and passed ordinary and fresh kernel replay. Axiom audit covers all 16 theorems, including the four public results and twelve private lemmas, with dependencies confined to `propext`, `Classical.choice` and `Quot.sound`.
- Exact enumeration verifies 104 thresholds and rigidity gaps, 104 witness mutations and 26 scale-five controls. Three isolated execution modes produce byte-identical successful output.
