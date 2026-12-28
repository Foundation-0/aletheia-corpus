# Results

Notation: `K_s` is a set of `s` pairwise adjacent vertices, `C_4` is a cycle of length four, `e` is the number of edges, and `C(n, k)` is a binomial coefficient.

## Turán's theorem

`T(n, r)` has the vertices `0, …, n-1`, and two of them are adjacent when they differ modulo `r`.

- `Graph.turan_weight` is the main step. If a set of `m` vertices contains no `K_{r+1}`, the number of ordered adjacent pairs in it is at most `m² + r q (q + 1) - (2q + 1) m`. This holds for every number `q`. The proof is by induction on `r`: keep the neighbours of a vertex of largest degree and bound the rest.

- `Graph.edges_turan`: with `q = ⌊n / r⌋` the bound is an equality for `T(n, r)`. This gives `Graph.turan_bound`.

- `Graph.turan_bound_int`: `2 r e ≤ (r - 1) n²`. `Graph.edges_turan_mod` gives the exact gap for `T(n, r)`, which is `s (r - s)` with `s = n mod r`. So the integer form is attained only when `r` divides `n` (`Graph.turan_int_eq_iff`).

- `Graph.turan_free` and `turan_hasClique`: `T(n, r)` contains no `K_{r+1}`, and it contains `K_r` when `r ≤ n`.

- `Graph.turan_saturated`: joining any two distinct vertices that are not adjacent in `T(n, r)` creates a `K_{r+1}`. Such a pair exists exactly when `r < n`.

- `Graph.mantel_extremal`: the case `r = 2`, with the complete bipartite graph whose parts have `⌊n/2⌋` and `⌈n/2⌉` vertices.

## Graphs without four-cycles

In a graph without `C_4`, two vertices share at most one neighbour. Counting the pairs of neighbours of each vertex gives `∑ C(deg v, 2) ≤ C(n, 2)` (`Graph.kst_count`). The Cauchy-Schwarz inequality in integers (`sum_sq_le`) then gives `4 e² - 2 n e ≤ n² (n - 1)` (`Graph.kst_int`), or `e (2e - n) ≤ n C(n, 2)` (`Graph.kst_int_half`).

- `kst_bipartite_count` and `kst_bipartite_int` are the versions for `m` lines and `n` points in which two lines share at most one point: `∑ C(d, 2) ≤ C(n, 2)` and `e (e - m) ≤ m n (n - 1)`.

- `fano_sharp`: the Fano plane has 7 lines with 3 points each, and `7 C(3, 2) = 21 = C(7, 2)`. The bound on `e` is an equality too (`fano_sharp_edges`), so 21 is the largest value for 7 lines and 7 points (`fano_extremal`). `heawood_free` is the same object as a graph on 14 vertices.

- `Graph.windmill_sharp`: `k` triangles with one common vertex attain the count `C(n, 2)`. So the counting form is sharp for every odd `n`.

- `Graph.ex_c4_small`: the largest numbers of edges on 4, 5, 6, 7 and 8 vertices are 4, 6, 7, 9 and 11. The value for 7 vertices is attained by the graph that comes from the Fano plane by joining points `x` and `y` with `x + y` in `{0, 1, 3}` modulo 7.

The bound on `e` alone gives 4, 6, 8, 10 and 12. For 6 and 8 vertices the last step is a complete search over adjacency tables, run by the Lean kernel. For 8 vertices the graph would have all degrees equal to 3, and the search starts after a renaming of the vertices.

## Ramsey numbers

`Arrows N s t` says that every graph on `N` vertices contains `K_s` or `t` independent vertices. `ramsey s t` is the least such `N`. A graph and its complement play the roles of red and blue edges, and `erdos_szekeres_colouring` states the theorem for colourings.

- `ramsey_step`: `R(s, t) ≤ R(s-1, t) + R(s, t-1)` for `s, t ≥ 1` with `s + t ≥ 3`.

- `ramsey_step_even`: when both terms on the right are even and `s, t ≥ 2`, the bound drops by one. Otherwise there would be a graph with an odd number of vertices whose degrees are all equal to the same odd number.

- `ramsey_le_choose`: `R(s, t) ≤ C(s + t - 2, s - 1)`.

| Value | Lower bound: a graph on one vertex fewer | Upper bound |
|---|---|---|
| `R(3, 3) = 6` | differences `±1` modulo 5 | `3 + 3` |
| `R(3, 4) = 9` | differences `±1, 4` modulo 8 | `4 + 6 - 1`, by parity |
| `R(3, 5) = 14` | differences `±1, ±5` modulo 13 | `5 + 9` |
| `R(4, 4) = 18` | nonzero squares modulo 17, the Paley graph | `9 + 9` |

The kernel runs the clique searches for the lower bounds. `paley17_squares` confirms that the listed differences are the squares, and `paley17_selfcomplementary` shows that multiplication by 3 exchanges edges and non-edges.

## Schur's theorem

`ramsey_multicolour` extends Ramsey's theorem to any number of colours by merging colours. `schur` colours the pair `x, y` with the colour of `|x - y|`. A triangle of one colour then gives `x + y = z` in one colour. The case `x = y` is allowed.

`schurNumber k` is the largest `n` for which `1, …, n` can be split into `k` classes without `x + y = z` inside a class. For three colours the classes `{1, 4, 10, 13}`, `{2, 3, 11, 12}` and `{5, 6, 7, 8, 9}` reach 13.

The upper bound `schur_3_upper` is a complete search. The numbers 1 and 2 have different colours because `1 + 1 = 2`, so the search can fix both. It visits 325 partial colourings.

## Intersecting families

A cyclic order is a permutation of the `n` elements, and an arc is a block of `k` consecutive positions.

- `katona`: for `n ≥ 2k`, at most `k` of the `n` arcs belong to an intersecting family.

- `Perm.card_image_eq`: the number of cyclic orders that place a given `k`-set on a given arc is the same for all sets and arcs. The double count needs only this fact, because the number itself cancels.

- `erdos_ko_rado_mul`: `|F| n ≤ k C(n, k)`. `erdos_ko_rado` is the form `|F| ≤ C(n - 1, k - 1)`.

- `card_star`: the `k`-subsets that contain a fixed element number exactly `C(n - 1, k - 1)`.

- `full_family_exceeds`: for `k < n < 2k` all `k`-subsets together form an intersecting family with `C(n - 1, k)` members more than the bound.

## Common short forms that are false

| Short form | What holds | Lean name |
|---|---|---|
| The five-cycle and the Petersen graph have the most edges without `C_4` | They have 5 and 15 edges. The largest number for 5 vertices is 6, and 10 vertices allow at least 16 | `Graph.c5_free`, `Graph.ex_c4_small`, `Graph.petersen_free`, `Graph.ten_vertices_sixteen_edges` |
| The bound on `e` is exact for 4 to 8 vertices | It is exact for 4 and 5 vertices, and one too large for 6, 7 and 8 | `Graph.ex_c4_small` |
| The differences `1, 5, 8, 12` modulo 13 are the squares or the non-squares | They are the nonzero cubes. `1` and `12` are squares, `5` and `8` are not | `differences13` |
| The recursion for `R(s, t)` and its even case hold for all `s, t ≥ 1` | Both fail for `s = t = 1`, where `R(0, 1) = R(1, 0) = 0` and `R(1, 1) = 1` | `ramsey_step_fails_at_one` |
| The bound `C(n - 1, k - 1)` fails for all `n < 2k` | It holds again for `n ≤ k`. For `n = k` it is the equality `1 = 1` | `erdos_ko_rado_iff` |

Two smaller points concern wording and an edge case. The property that every added edge creates a `K_{r+1}` is called saturation. Supersaturation is a different statement about many copies, and it is not proved here. For `k = 0` an intersecting family is empty, because the empty set does not meet itself (`intersecting_zero`).

## The checker

| Kind | An accepted certificate proves |
|---|---|
| 1 | a graph has `e` edges, no `K_{r+1}`, and exactly `d` edges fewer than `T(n, r)` |
| 2 | the listed vertices form a `K_{r+1}` in `T(n, r)` with one extra edge |
| 3 | a graph has `e` edges and no `C_4` |
| 4 | two lines of a table share at most one point, and exactly `d` pairs of points lie on no line |
| 5 | the listed vertices form a `C_4` |
| 6 | a graph has neither `K_s` nor `t` independent vertices, so `R(s, t) > n` |
| 7 | a graph is large enough for the binomial bound, and the listed vertices are the clique or the independent set |
| 8 | a colouring of `1, …, n` has no `x + y = z` in one colour, so `S(k) ≥ n` |
| 9 | the listed `x + y = z` have one colour |
| 10 | a family is intersecting with `n ≥ 2k`, and the bound holds for it |
| 11 | a family consists of all `k`-subsets that contain `x`, and it attains the bound |
| 12 | a family consists of all `k`-subsets with `k < n < 2k`, is intersecting, and exceeds the bound |

`check_sound` proves these statements from the general theorems. `accepted_rows_valid` applies it to every accepted row of the comparison.

The 1200 random changes start from a fixed seed. Of these, 1023 are refused and 177 are still true. All 30 fault codes occur among them, and also among the 48 stored certificates that were changed by hand. Python recomputes the 303 accepted statements by listing cases.

Python also tests the general theorems on small cases: all 33868 graphs on at most 6 vertices for the four-cycle bounds, all graphs on at most 5 vertices for Turán's theorem, and all graphs on 6 vertices for `R(3, 3) ≤ 6`. It finds the Schur numbers up to three colours and the largest intersecting families for 11 pairs `n, k` by its own searches.

## Axioms

The audit lists 324 public theorems. Of these, 316 are theorems and propositional instances, and 8 are proof fields of structures. 33 use no axiom. The others use only `propext`, `Classical.choice` and `Quot.sound`. The audit also scans all 1562 constants of the library and finds no other axiom.

## Limits

- The mathematics is classical, and no claim of novelty is made. Attributions are from memory.

- Uniqueness of the extremal graphs and families is not proved. This concerns `T(n, r)` in Turán's theorem and the families through one element for `n > 2k`.

- Cardinalities, Ramsey numbers and Schur numbers are defined with classical logic. They are not programs that compute the value.

- For ten vertices without `C_4` only the example with 16 edges is given. An upper bound of 16 is not proved.

- Soundness of the checker is proved. Completeness is not: a refused certificate may still describe a true statement. The checker accepts sizes up to 20.

- The agreement of the two checkers is established on the 1374 listed rows only.
