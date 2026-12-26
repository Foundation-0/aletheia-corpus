For integers $b>0$ and $n,m\geq 0$ with $b\geq 6n$, take the lines $x=s$, $y=s$ and $x+y=b-s$ for all levels

$$
S=\{-2m,\ldots,-1\}\cup\{1,\ldots,2n\}
  \cup\{b-4i-3:0\leq i<n\}.
$$

The exact lattice piercing number of these $9n+6m$ lines is

$$
\tau_{\mathbb Z^2}(\mathcal L_{b,n,m})=3(n+m).
$$

The weight $w(s)=\max(0,\min(b,b-s))$ gives the entire arrangement weight $6b(n+m)$. Each lattice point meets at most $2b$ of that weight, because its three associated levels sum to $b$. Cyclically rotating the triples $(2i+1,2i+2,b-4i-3)$ and $(-2j-1,-2j-2,b+4j+3)$ gives the matching construction.

## Verification

- The six theorems in the `Init`-only Lean 4.36.0 module compile with warnings treated as errors and pass ordinary and fresh kernel replay. The axiom set of each is `propext`, `Classical.choice` and `Quot.sound`.
- The exact oracle tests 324 constructions and point deletions, 32 exhaustive optima and three negative controls beyond the separation hypothesis. All three execution modes return byte-identical output.

The proof and oracle are in `three_direction_lattice_piercing/`. Publication priority remains unconfirmed.
