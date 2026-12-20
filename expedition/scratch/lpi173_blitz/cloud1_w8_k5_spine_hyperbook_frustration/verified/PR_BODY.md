For $G_m=K_5\vee mK_1$, the maximum switching frustration over all edge signings is

$$
F(G_m)=\left\lfloor\frac{80+25m}{16}\right\rfloor
-\mathbf{1}_{\{m\bmod16\in\{0,11\}\ \lor\ m\in\{4,9\}\}},\qquad m\geq0.
$$

Averaging over the 16 spine switches gives $16\ell\leq80+25m$. The local five-neighbour identity constrains the distribution of excess cost modulo three, and a sound finite rejection argument excludes the averaging target in residues 0 and 11 and at the two additional boundaries $m=4,9$. These exceptions have frustration 10 and 18 respectively. Eighteen seed signings and the uniform block of all 16 page types establish the matching lower bound for every $m$. Consequently the exact frustration increases by 25 every 16 pages from $m=10$ onward. Total switching defect one also forces a balanced spine and $m\geq25$.

## Verification

- The standalone formalisation in `k5_spine_hyperbook_frustration/` contains 13 theorems in Lean 4.36.0 with `Init` alone. All pass compilation with warnings as errors and both ordinary and fresh kernel replay, with axiom dependencies confined to `propext`, `Classical.choice` and `Quot.sound`.
- The independent integer verifier checks the 18 seeds and five uniform block lifts of each, the edge-character identities and 4,709 excess multisets. All three isolated execution modes pass with byte-identical output.
