## Exact obstruction threshold

For two terminals joined by $k$ length-two paths and $q$ length-three paths with disjoint interiors, assign two-element lists to the internal vertices and permit an arbitrary finite relation $R$ of terminal-colour pairs. Let $d$ count diagonal pairs, $p$ count unordered pairs with both orientations in $R$, and $s=|R|-2p-d$. The exact minimum $q$ for which an obstructing assignment exists is

$$
\left\lceil\frac d2\right\rceil+(p+s-k)_++(p-k)_+.
$$

Counting ordered and unordered off-diagonal demands together gives the lower bound, since a long path that blocks an off-diagonal pair cannot block any other pair. The construction first covers reversible pairs with short paths and packs the diagonal colours two at a time. The proof applies to arbitrary finite relations, including products of terminal lists.

## Verification

- `Theta.lower` and `Theta.sharp` in [MixedPathListColoring.lean](mixed_path_list_coloring/MixedPathListColoring.lean) establish necessity and attainability in the path-obstruction representation. All eight named theorems compile with Lean 4.36.0, `Init` only and warnings as errors. Both ordinary and fresh kernel replay pass. Every axiom set is a subset of `[propext, Classical.choice, Quot.sound]`.
- The independent [exact verifier](mixed_path_list_coloring/verify.py) checks all relations on four terminal colours for eight values of $k$. It passes 524,288 threshold checks and 509,952 checks immediately below the threshold in each of the three execution modes, with byte-identical stdout.

Publication priority remains unverified.
