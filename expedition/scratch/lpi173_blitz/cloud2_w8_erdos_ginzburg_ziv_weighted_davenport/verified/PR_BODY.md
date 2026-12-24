For $A=\{\pm1,\pm4,\pm5\}$ and $R_t=5(3^t-1)/2$, the exact weighted Davenport constant is

$$
D_A(C_{3^j m})=t+j+1
\qquad (j,t\geq0,\ \gcd(m,10)=1,\ R_t<m<3^{t+1}).
$$

The difference set of $\{0,1,5\}$ supplies the upper bound by collisions among ternary digit assignments. The powers of three supply the matching length-$t+j$ sequence because every nonempty weighted sum is nonzero and divisibility by three reduces the problem by one term and one factor of three in the modulus. The formalisation also proves the exact criterion for this witness when $m>0$ and either $3\nmid m$ or $t=0$, and the infinite family $m=3^{t+1}-10$ for $t\geq3$.

## Verification

- Standalone Lean 4.36.0 formalisation in `six_weight_davenport_egz/`, with 18 theorems and axiom dependencies confined to `propext`, `Classical.choice` and `Quot.sound`. Compilation with warnings treated as errors and both ordinary and fresh kernel replay passed.
- The exact integer verifier passed 2,100 spectrum cases, 12 family cases, six exhaustive small threshold checks and boundary controls, with identical output in all three execution modes.

Publication priority remains unconfirmed.
