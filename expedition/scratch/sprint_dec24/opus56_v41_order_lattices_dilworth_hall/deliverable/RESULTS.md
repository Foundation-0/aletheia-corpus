# Results

## Orders and fixed points

A Galois connection is a pair of maps with `f a ⊑ b` exactly when `a ⊑ g b`.

- `GaloisConnection.fgf` and `gfg`: `f g f = f` and `g f g = g`.

- `GaloisConnection.closure` and `kernel`: `g f` is a closure operator and `f g` is a kernel operator.

- `isLUB_image` and `isGLB_image`: every join that exists is kept by `f`, and every meet that exists is kept by `g`.

- `left_adjoint_iff`: between complete lattices, a map keeps all joins exactly when it has a right adjoint.

- `IsClosure.galois`: every closure operator comes from such a pair.

`knaster_tarski` covers every monotone map `F` on every complete lattice. The least fixed point is the meet of all `x` with `F x ⊑ x`, and the greatest is the join of all `x` with `x ⊑ F x`.

`fixLattice` makes the fixed points a complete lattice with explicit operations. The join of a set `S` of fixed points is the meet of all `x` with `F x ⊑ x` that lie above `S`. `fix_join_not_ambient` gives two fixed points whose join in the larger lattice is not fixed, so the two joins can differ.

On a poset with `n` elements and a least element, `kleene_finite` reaches the least fixed point after at most `n - 1` steps. `kleene_sharp` shows that a chain needs all `n - 1` steps.

Two examples show what the hypotheses do. Negation on the lattice with two elements is not monotone and has no fixed point. The successor on the natural numbers is monotone and has none either, because that order is not complete.

## Lattices

The pentagon `N5` and the diamond `M3` are the two lattices with five elements that break the distributive law.

- `modular_iff_no_n5`: a lattice is modular exactly when `N5` does not embed in it.

- `distributive_iff_no_m3`: a modular lattice is distributive exactly when `M3` does not embed in it.

- `minimal_obstruction_size`: lattices with at most four elements are distributive and modular. `M3` has five elements and is modular but not distributive. `N5` has five elements and is not modular.

Birkhoff's map sends `x` to the set of join-irreducible elements below `x`. For a finite distributive lattice, `birkhoffIso` proves that it is an isomorphism onto the downsets, with the inverse that takes the join of a downset. `birkhoffMap_surjective_iff` gives the exact scope: on any finite bounded lattice the map is injective, and it is onto exactly when the lattice is distributive.

## Chains, antichains and set families

`mirsky` splits a poset by the length of the longest chain that ends in each element. `dilworth` uses Galvin's induction, which removes one maximal element at a time. Neither has a size limit.

`erdos_szekeres` applies both to the order in which `i` is below `j` when `i ≤ j` and `a i ⊑ a j`. A sequence with more than `r s` terms has a weakly increasing subsequence of length `r + 1` or a strictly decreasing one of length `s + 1`. `erdos_szekeres_sharp` gives a sequence of length `r s` with neither, for all `r` and `s`.

`lym` is the inequality in integers: over an antichain of subsets of an `n`-element set, the sum of `|A|! (n - |A|)!` is at most `n!`. The proof counts maximal chains by the last element they gain. This becomes an induction on the set. `lym_layer_sharp` shows equality for every full layer.

`width_boolean` says that the largest antichain of subsets has exactly `C(n, n/2)` members. With Dilworth's theorem, `chainCover_boolean` splits the subsets into that many chains and no fewer.

## Matchings

Write `ν` for the largest matching, `τ` for the smallest vertex cover and `α` for the largest independent set.

- `gallai`: `α + τ = |V|` in every finite graph.

- `konig`: `ν = τ` in every finite bipartite graph. The proof turns the graph into an order of height two and applies Dilworth's theorem.

- `hall_deficiency`: `ν` plus the maximum of `|S| - |N(S)|` over all sets `S` on the left is `|L|`.

- `hall`: the left side can be matched exactly when `|S| ≤ |N(S)|` for every `S`.

- `birkhoff_von_neumann`: a matrix of natural numbers with all line sums `k` is a sum of `k` permutation matrices. Entries above one are allowed.

- `one_factorization`: a `k`-regular bipartite graph with `k ≥ 1` has sides of equal size and splits into `k` perfect matchings. Each edge lies in exactly one of them.

- `chainCover_add_matching`: take two copies of a finite poset and join `x` to `y` when `x` is strictly below `y`. The fewest chains that cover the poset plus the matching number of this graph is the size of the poset.

`odd_cycle` proves `ν = k` and `τ = k + 1` for the cycle with `2k + 1` vertices and every `k ≥ 1`. The triangle is the first case. `bipartite_of_size_le_two` shows that no smaller graph fails to be bipartite.

## Common short forms that are false

| Short form | What holds | Lean name |
|---|---|---|
| No poset has as many downsets as `M3` has elements | The chain with four elements has five downsets. `M3` is not a downset lattice because it is not distributive | `chain_downsets`, `obstructions_not_downset_lattices` |
| Birkhoff's map may fail to be injective on `M3` | It is injective on every finite bounded lattice. On `M3` it misses the downset `{a, b}` | `birkhoffMap_injective`, `m3_birkhoff` |
| Birkhoff's theorem holds for every finite distributive lattice | The lattice must have an element. The empty lattice has none, and the empty poset has one downset | `empty_lattice_obstruction` |
| A graph with `ν = τ` is bipartite | The triangle with one extra pendant vertex has `ν = τ = 2`. Bipartite is sufficient and not necessary | `konig_converse_fails` |
| For an antitone pair, `f g` is a kernel operator | Both composites are closure operators, and both maps turn joins into meets | `AntitoneGaloisConnection.closure`, `isGLB_image` |

The law for an antitone pair is also different: `b ⊑ f a` exactly when `a ⊑ g b`.

## The checker

| Kind | An accepted certificate proves |
|---|---|
| 1 | two maps between finite orders are adjoint, and the listed map is their closure operator |
| 2 | `x` is the least fixed point, reached in exactly `k` steps |
| 3 | a map is not monotone and has no fixed point |
| 4 | the tables form a distributive lattice, isomorphic to the downsets of the listed elements |
| 5 | the lattice contains `M3` or `N5`, so it is not distributive, and not modular in the second case |
| 6, 7 | the height or the width of an order is `k`, and so is the matching cover number |
| 8 | a family of subsets is an antichain with the given LYM sum, and both bounds hold |
| 9 | a bipartite graph has `ν = τ = k` |
| 10 | a set `S` has too few neighbours, so the left side cannot be matched |
| 11 | the listed matching and cover of an odd cycle have sizes `k` and `k + 1`, and both are best possible |
| 12 | a matrix is a sum of the `k` listed permutations |

`check_sound` proves these statements from the general theorems. `accepted_rows_valid` applies it to every accepted row of the comparison.

The 1000 random changes start from a fixed seed. Of these, 949 are refused and 51 are still true. All 41 fault codes occur among them, and also among the 48 stored certificates that were changed by hand. Python recomputes the 173 accepted statements by other methods, such as exhaustive search and augmenting paths.

## Axioms

The audit lists 329 public theorems. Of these, 290 are theorems and propositional instances, and 39 are proof fields of structures. 117 use no axiom. The others use only `propext`, `Classical.choice` and `Quot.sound`. The audit also scans all 1542 constants of the library and finds no other axiom.

## Limits

- The mathematics is classical, and no claim of novelty is made. Attributions are from memory.

- Cardinalities and extremal numbers are defined with classical logic. They are not programs that compute the width or the matching number of a given input.

- The decomposition into permutation matrices is proved for natural numbers. The version for real matrices is not stated.

- Soundness of the checker is proved. Completeness is not: a refused certificate may still describe a true statement. The checker accepts sizes up to 32.

- The agreement of the two checkers is established on the 1170 listed rows only.
