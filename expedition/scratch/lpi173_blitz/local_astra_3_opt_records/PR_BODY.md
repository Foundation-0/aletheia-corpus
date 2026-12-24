# A lower bound of $1.0336\times10^{-8}$ for the Ramsey multiplicity of $K_7$

I get

$$
C_{89d}\ge\frac{323}{31\,250\,000\,000}.
$$

This is a 32.93% increase over the [listed lower bound](https://github.com/teorth/optimizationproblems/blob/4d32733ba08a705586ffdb36f1e308fc08c9a052/constants/89d.md) of $7.7755207\times10^{-9}$. The stronger variant discussed in the same row also falls below the new bound. The comparison uses the certificate values before display rounding.

The useful observation is that a red six-clique in a mixed common neighbourhood extends to a red seven-clique through one vertex, while a blue six-clique extends through the other. Keeping just one restriction from the opposite colour gives a degree weight on a marked vertex of the seven-clique. This makes it possible to change the sampling measure and prove a uniform improvement by induction. The proof works even when the rooted clique counts vary across the graph.

## Verification

The [study](studies/extremal-optimization-records-wave2/README.md) gives the proof and the exact constants. `Mixed.seven` establishes the bound for finite rational kernels using the [Eriksson](https://github.com/lluiseriksson/ramsey-k7-flag-cascade/tree/dc9778a20f79ed56660affa17f30a622a7f49683) and [Pinho](https://github.com/rpinho/math-certificates/tree/603b40c6fee0f0c8a5b6cfa2b07f6f96545fb857/c89c/round3) inequalities as explicit hypotheses. `Mixed.finite` proves the $21/N$ correction. `Mixed.obstruction` shows that a counterexample would violate a prior inequality on the same kernel after reweighting.

The two flag certificates are checked separately by exact integer enumeration on all 1,044 and 12,346 graph classes. The study explains the averaging argument and passage to the limit. These steps are outside the formal proof.

Run `bash verify.sh` in the study directory for the Lean 4.36.0 checks and rational oracle. Add `--full` to fetch the pinned integer factors and repeat both recounts. The tests include 11 explicit kernels, 15 rejected mutations and two corrupted Gram matrices.

This candidate is unrefereed. AI assistance was used in the research, implementation and writing.
