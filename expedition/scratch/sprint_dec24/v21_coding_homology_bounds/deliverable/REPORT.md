# Codes, complexes and matroids: exact statements and proofs

This report states what binary codes, chain complexes over finite fields, sparse check graphs and small matroids can and cannot do. These subjects belong together because one matrix plays four roles: its kernel is a code, its rows are the checks of a graph, two such matrices make a complex, and its columns make a matroid.

Every statement names a theorem checked by the Lean 4 proof assistant. Locations such as `Chain.lean:46` are file and line under `lean/CodingHomology/`. "Iff" means "if and only if".

## The setting

`F2` is the field with two elements 0 and 1, where `1 + 1 = 0`. `F3` has three elements 0, 1 and -1. The weight of a vector is the number of entries other than 0, and the distance of two vectors is the number of places where they differ. All computations use integers and finite fields, so nothing is rounded.

The linear algebra is built from the core library alone. Rank, kernel, dimension and transposes hold over every field, and so do the chain condition, the homology formula and the product formula. The counting bounds and the MacWilliams identity are for `F2`.

## 1. Codes and duals

A linear `[n, k, d]` code is a subspace of dimension `k` in vectors of length `n` whose lightest nonzero word has weight `d`. The dual code holds the vectors orthogonal to all words. A check matrix `H` defines the code of all `v` with `H v = 0`, and `H v` is called the syndrome of `v`.

| Statement | Theorem |
|---|---|
| Rows `G` generate the code with the checks `H` iff `G Hᵀ = 0` and the ranks add up to `n` | `span_eq_ker` (`Code.lean:116`) |
| A code is self-dual iff it is orthogonal to itself and `2 k = n` | `selfDual_iff` (`Code.lean:142`) |
| Below half the distance the syndrome determines the error | `syndrome_determines_error` (`Code.lean:195`) |
| Removing the lightest vector with the same syndrome gives a nearest word | `nearest_word` (`Code.lean:204`) |

The MacWilliams identity turns the weights of a code into those of its dual. Let `W_C(x, y)` be the sum of `x^(n - wt c) y^(wt c)` over all words `c`.

| Statement | Theorem |
|---|---|
| The signs `(-1)^(u . v)` summed over the words `u` of a code give its size if `v` is in the dual, and 0 otherwise | `sign_sum` (`MacWilliams.lean:72`) |
| Poisson summation for any integer function on binary vectors | `poisson` (`MacWilliams.lean:100`) |
| `W_C(x + y, x - y) = size(C) * W_D(x, y)` for the dual `D`, at all integers `x` and `y` | `macwilliams` (`MacWilliams.lean:118`) |
| The same weight by weight, with Krawtchouk numbers | `macwilliams_weights` (`MacWilliams.lean:244`) |

Examples: the Hamming code has the weights `1, 7, 7, 1` at 0, 3, 4 and 7, and its dual has `1, 7` at 0 and 4 (`hamming_simplex_weights` (`Named.lean:45`)). The extended Hamming code has `1, 14, 1` at 0, 4 and 8, and the identity returns the same list (`extended_weights` (`Named.lean:63`)).

The Reed-Muller code of order 1 and length 16 is a self-orthogonal `[16, 5, 8]` code and is not self-dual (`reed_muller` (`Named.lean:72`)).

## 2. Size against distance

A code need not be linear here. It is a list of words with pairwise distance at least `d`. `ball(n, t)` is the number of vectors within distance `t` of a given one.

| Bound | Statement | Theorem |
|---|---|---|
| Singleton | at most `2^(n + 1 - d)` words; `k + d <= n + 1` for linear codes over every field | `singleton_bound` (`Bounds.lean:121`), `singleton_linear` (`Bounds.lean:140`) |
| Hamming | with distance `2 t + 1`, words times `ball(n, t)` is at most `2^n`, with equality iff the balls cover everything | `hamming_bound` (`Bounds.lean:175`), `perfect_iff` (`Bounds.lean:181`) |
| Plotkin | for `n < 2 d` and `d <= n`, at most `2 floor(d / (2 d - n))` words | `plotkin_bound` (`Bounds.lean:300`) |
| Gilbert-Varshamov | the greedy code has at least `2^n / ball(n, d - 1)` words, rounded up | `gilbert_varshamov` (`Bounds.lean:468`), `gilbert_varshamov_ceil` (`Bounds.lean:474`) |

### Where the bounds are sharp

| Statement | Theorem |
|---|---|
| A binary `[n, k, n + 1 - k]` code with `1 <= k <= n` exists iff `k` is 1, `n - 1` or `n` | `binary_mds_iff` (`Mds.lean:232`) |
| No binary code with 4 words of length 4 has distance 3, linear or not. Over `F3` there is a `[4, 2, 3]` code | `no_four_words` (`Mds.lean:133`), `ternary_423` (`Uniform.lean:179`) |
| The Hamming bound is an equality for `[7, 4, 3]`, `[23, 12, 7]` and all odd repetition codes | `hamming_sharp` (`Named.lean:116`), `repetition_perfect` (`Mds.lean:251`) |
| It is strict for the `[6, 3, 3]` and the `[8, 4, 4]` code | `hamming_slack` (`Named.lean:120`) |
| The Plotkin bound is an equality for the simplex code and for 12 words of length 11 and distance 6 from a Hadamard matrix | `plotkin_sharp` (`Named.lean:126`) |
| Without `d <= n` the Plotkin formula fails, for a code with one word | `plotkin_needs_length` (`Named.lean:132`) |

No bound replaces the others. `[6, 3, 4]` passes Singleton and Hamming and fails Plotkin (`only_plotkin` (`Named.lean:136`)). `[7, 5, 3]` passes Singleton, is outside the range of Plotkin, and fails Hamming (`only_hamming` (`Named.lean:140`)).

Past half the length the picture changes. A linear code with `n < 2 d` has at most `2 n` words (`past_half` (`Bounds.lean:368`)). If `n <= q k` also holds, then `n <= 2 q q + q` (`no_rate_past_half` (`Bounds.lean:392`)). So for each fixed positive rate only finitely many lengths are possible.

## 3. Chain complexes

Two check matrices with `X Zᵀ = 0` form a chain complex with three terms. A cycle is a vector with `X z = 0`, and a boundary is a combination of rows of `Z`. The condition says that every boundary is a cycle (`isComplex_iff` (`Chain.lean:26`)). The homology is the space of cycles with boundaries counted as 0. Exchanging `X` and `Z` gives the cohomology.

| Statement | Theorem |
|---|---|
| The homology has dimension `k` iff `rank X + rank Z + k = n` | `homology_iff` (`Chain.lean:46`) |
| Its classes correspond one to one to the vectors of length `k` | `homology_classes` (`Chain.lean:124`) |
| The cohomology has the same dimension | `cohomology_dim` (`Chain.lean:67`) |
| The product of a cocycle and a cycle depends only on their classes | `pairing_well_defined` (`Chain.lean:75`) |
| A cycle is a boundary iff its product with every cocycle is 0 | `boundary_iff` (`Chain.lean:86`) |
| A cycle is nontrivial iff some cocycle has a nonzero product with it | `nontrivial_iff` (`Chain.lean:92`) |

The pair is called an `[[n, k, d]]` code if the lightest nontrivial cycle or cocycle has weight `d`. This is the algebra behind the quantum codes of Calderbank, Shor and Steane. Only the algebra is treated here.

| Complex | Parameters | Theorem |
|---|---|---|
| Hamming matrix used twice (Steane) | `[[7, 1, 3]]`, both distances 3 | `steane` (`Named.lean:155`) |
| Shor | `[[9, 1, 3]]`, both distances 3 | `shor` (`Named.lean:165`) |
| Torus with 2 by 2 squares, with a basis of two loops | `[[8, 2, 2]]` | `toric_two` (`Named.lean:171`), `torus_two_basis` (`Named.lean:191`) |
| Torus with 3 by 3 squares, with a basis of two loops | `[[18, 2, 3]]` | `toric_three` (`Named.lean:174`), `torus_three_basis` (`Named.lean:196`) |

### Two ways to fail

One odd overlap between a row of `X` and a row of `Z` destroys the complex, since that row of `Z` is then a boundary and not a cycle (`clash` (`Chain.lean:40`)). It happens to the Hamming matrix paired with itself after a cyclic change of columns (`shifted_hamming_clash` (`Named.lean:210`)).

The second failure is a cycle that looks like a hole and is none. On the torus of size 3 the sum of two neighbouring squares has weight 6. The distance is 3, and still this cycle is a boundary (`heavy_and_trivial` (`Named.lean:203`)).

## 4. Products of check matrices

Let `H1` have `r1` rows and `n1` columns, and `H2` have `r2` rows and `n2` columns. The construction of Tillich and Zémor uses Kronecker products:

```
X = [ H1 ⊗ 1 | 1 ⊗ H2ᵀ ]      Z = [ 1 ⊗ H2 | H1ᵀ ⊗ 1 ]
```

The length is `n1 n2 + r1 r2`.

| Statement | Theorem |
|---|---|
| `X Zᵀ = 0` for all binary `H1` and `H2` | `hypergraph_product` (`Product.lean:418`) |
| The same over every field, with a minus sign in front of `H1ᵀ`. Over `F3` the sign is needed | `product_complex` (`Product.lean:77`), `sign_needed` (`Product.lean:424`) |
| The homology has dimension `k1 k2 + t1 t2`, where `k` stands for the kernel of a factor and `t` for that of its transpose (Künneth) | `kunneth` (`Product.lean:132`) |
| Each check has the weight of a row of one factor plus that of a column of the other | `product_row_weights` (`Product.lean:362`), `product_column_weights` (`Product.lean:387`) |
| If rows and columns of both factors have weight at most `w`, the checks have weight at most `2 w` | `product_sparse` (`Product.lean:377`) |
| Nontrivial cycles have at least the smaller distance of `ker H1` and `ker H2ᵀ`, and cocycles that of `ker H1ᵀ` and `ker H2` | `product_cycles` (`Product.lean:248`), `product_cocycles` (`Product.lean:261`) |

A distance of an empty kernel counts as infinite in the last line. Three families follow, each for every size.

| Factors | Parameters | Theorem |
|---|---|---|
| ring of `L` places, twice | `[[2 L L, 2, L]]`, the torus | `toric` (`Toric.lean:115`) |
| path of `L` places, twice | `[[L L + (L - 1)(L - 1), 1, L]]` | `planar` (`Toric.lean:126`) |
| independent checks of an `[n, k, d]` code, and a path of `d` places | `[[n d + r (d - 1), k, d]]` with `r = n - k` | `times_path` (`Toric.lean:145`) |

The Hamming code in the last line gives `[[27, 4, 3]]` (`hamming_times_repetition` (`Named.lean:215`)). With a ring of 3 places in place of the path the homology still has dimension 4, on 30 places (`hamming_times_ring` (`Named.lean:222`)).

## 5. Short cycles and bit flipping

Draw a graph with one node for each check, one for each place, and an edge for each entry 1. Its shortest cycle is called the girth. The greedy decoder looks at each place and flips it if more than half of its checks fail.

| Statement | Theorem |
|---|---|
| Two checks lie on a cycle of length 4 iff they share at least two places, that is `(H Hᵀ) i j >= 2` over the integers | `fourCycle_iff` (`Tanner.lean:47`) |
| Girth at least 6 means that no two checks share more than one place | `girth_six_iff` (`Tanner.lean:69`) |
| Without 4-cycles each error misleads at most one check at every other place | `misleading_le` (`Tanner.lean:167`) |
| So with every place in at least `2 t` checks, one round corrects every pattern of at most `t` errors | `one_round` (`Tanner.lean:211`), `one_round_word` (`Tanner.lean:227`) |
| Under the same degree condition a stall on at most `t` errors forces a 4-cycle | `stall_needs_cycle` (`Tanner.lean:233`) |
| With girth at least 6 and at least `g` checks at every place, the distance is at least `g + 1` | `distance_from_degree` (`Tanner.lean:244`) |
| The places of a word form a stopping set: a check that touches it touches it twice | `word_stopping` (`Tanner.lean:267`) |

Example of a stall: 9 checks on 12 places, each place in 4 checks, give a `[12, 4, 5]` code.

Errors at the places 0 and 1 share two checks. No place has more than half of its checks failing, so the decoder stops at once, while the syndrome determines this error among all errors of weight 2 or less (`stall` (`Named.lean:238`)).

The degree condition matters as much as the girth. The ring of 5 checks on 5 places has girth at least 6 and distance 5, and two neighbouring errors stall it (`girth_not_enough` (`Named.lean:258`)). In the projective plane of order 4, with 21 places and 5 checks at each, one round corrects any 2 errors (`plane_recovers` (`Named.lean:253`)).

## 6. Matroids and fields

A matroid on `n` places is a family of independent sets that contains the empty set and all subsets of its members, and in which a smaller member can always be extended from a larger one.

The three rules for circuits, the minimal dependent sets, are proved from this (`circuit_nonempty` (`Matroid.lean:168`), `circuit_minimal` (`Matroid.lean:176`), `circuit_elimination` (`Matroid.lean:223`)).

A field represents the matroid if some matrix over it has these independent sets of columns.

| Statement | Theorem |
|---|---|
| If columns represent `U(r, n)` with `r < n`, their relations form an `[n, n - r, r + 1]` code, which meets the Singleton bound | `uniform_code` (`Uniform.lean:39`) |
| So `U(r, n)` with `r <= n` is binary iff `r` is 0, 1, `n - 1` or `n` | `uniform_binary_iff` (`Uniform.lean:153`) |
| `U(2, 4)` is not binary and is ternary | `u24_not_binary` (`Uniform.lean:164`), `u24_ternary` (`Uniform.lean:176`) |
| A field that represents the Fano matroid has `2 = 0` | `fano_two` (`Fano.lean:146`) |
| A field that represents the non-Fano matroid has `2 ≠ 0` | `nonFano_two` (`Fano.lean:153`) |
| Fano: binary, not ternary, not rational | `fano_binary` (`Fano.lean:163`), `fano_not_ternary` (`Fano.lean:164`), `fano_not_rational` (`Fano.lean:165`) |
| Non-Fano: ternary and rational, not binary | `nonFano_ternary` (`Fano.lean:168`), `nonFano_rational` (`Fano.lean:169`), `nonFano_not_binary` (`Fano.lean:167`) |
| So neither the binary nor the ternary class contains the other | `binary_ternary_incomparable` (`Fano.lean:173`) |

The Fano matroid is the matroid of the seven columns of the Hamming matrix. The proof for all fields at once reads coordinates off six lines and finds that the seventh line exists iff `2 = 0` (`six_lines` (`Fano.lean:87`)).

### Regular matroids

A matroid is regular if every field represents it. Tutte's theorem says that two fields decide this: a matroid is regular iff `F2` and `F3` both represent it (`regular_iff` (`Regular.lean:443`)).

So the regular matroids are the overlap of the binary and the ternary ones, and a matroid in the overlap that is not regular does not exist. The regular class is smaller than each of the two, since the Fano matroid is binary only and `U(2, 4)` is ternary only (`not_regular` (`Regular.lean:471`)).

| Statement | Theorem |
|---|---|
| An integer matrix with 3 rows and rank 3, whose 3 by 3 determinants are all 0, 1 or -1, gives the same matroid over every field | `same_over_all_fields` (`Unimodular.lean:188`) |
| Every integer matrix that reduces to the Hamming matrix modulo 2 has three columns with a determinant of size at least 2 | `hamming_lift` (`Unimodular.lean:208`) |
| The Hamming matrix read over the integers has determinant -2 on the line `{2, 4, 5}` | `fano_det` (`Unimodular.lean:222`) |
| The incidence matrix of a cycle has independent columns iff the length is odd and `2 ≠ 0` | `cycle_injective_iff` (`Unimodular.lean:248`) |
| Its integer determinant is 2, 0, 2, 0 for the lengths 3, 4, 5, 6 | `cycle_dets` (`Unimodular.lean:297`) |
| The graph with 4 vertices and all 6 edges has a regular matroid | `k4_regular` (`Unimodular.lean:309`) |

The number 2 is the obstruction in each case. It vanishes over `F2` and survives over `F3` and the rational numbers, so a relation that holds for binary columns fails after the lift.

## Certificates

A certificate is a small piece of data for one claim about one example. There are 23 kinds: 6 about codes, 3 about numbers of words, 7 about complexes, 3 about graphs and 4 about matroids. The theorem `accepted_claim` (`Reader.lean:379`) says that each accepted input proves its claim, and `rejected_faults` (`Reader.lean:391`) says that each rejected input was read and has at least one fault.

| Stored inputs | Number | In Lean |
|---|---|---|
| valid, accepted | 134 | all verdicts and all claims proved (`genuine_claims` (`CertificateSuite.lean:84`)) |
| altered, rejected with a listed set of faults | 108 | all verdicts proved (`tampered_rejected` (`CertificateSuite.lean:222`)) |
| malformed, refused with a listed reason | 77 | 69 verdicts proved (`malformed_refused` (`CertificateSuite.lean:334`)) |

The other 8 malformed inputs are texts that are not JSON, or numbers with 10,000 digits. They are tested in Python only. All 61 pairs of a kind and a fault tag occur among the altered inputs.

The Python checker shares no code with the Lean proofs and uses other methods where there is a choice. It tests boundaries through the null space, computes dual weights by multiplying polynomials, takes determinants over all permutations, and finds dependent columns from the supports of all relations.

1,200 random changes of valid certificates were judged by both sides. Lean evaluates its verdict function inside the kernel, so agreement is a theorem for each batch. All 1,200 verdicts agree, including the order of the fault tags: 191 accepted, 698 rejected, 311 refused.

## Tests on small cases

A third body of code, separate from both checkers, lists all vectors of small spaces and compares the theorems with what it counts.

| Subject | What was listed | Checks |
|---|---|---|
| Codes | 150 random codes up to length 8, with their duals and weights | 1,419 |
| Sizes | the true maximum for 19 pairs of length and distance, and all linear codes up to length 5 | 535 |
| Complexes | 120 random complexes up to length 8, with all classes | 2,750 |
| Products | 200 random products, the torus up to size 8, open edges up to size 5 | 619 |
| Graphs | all 4,096 matrices with 3 checks on 4 places, and four larger graphs | 5,458 |
| Matroids | both planes over `F2` and `F3`, and all 4,096 choices of signs in the Hamming matrix | 4,107 |

## Audit

| Item | Result |
|---|---|
| Theorems | 928 in 37 modules: 617 in the theory, 311 verdicts |
| Without any axiom | 15 |
| Axioms of the others | `propext`, `Classical.choice`, `Quot.sound` |
| Build | no warnings, warnings count as errors |
| Kernel replay from an empty environment | passed |
| Python in three modes | identical output, no assert statements, no decimal numbers |

`lean/check.sh` repeats all of this and compares the axioms with `lean/lean_axioms_receipt.txt`.

## Limits

| Subject | What is not covered or not new |
|---|---|
| Novelty | N0 (known): the main theorems, which go back to Hamming, Golay, Singleton, Plotkin, Gilbert, Varshamov, MacWilliams, Tutte, Steane, Shor, Kitaev, Tillich and Zémor. N1 (known parts, newly combined): the certificates and some examples. No literature search was made for them. |
| Fields | The bounds of Hamming, Plotkin and Gilbert-Varshamov, the MacWilliams identity and the results on bit flipping are proved for `F2` only. |
| Distances | For general products the report gives lower bounds. Exact distances are proved for the three families and the named examples. |
| Bit flipping | The recovery theorem covers one round and a worst case with few errors. Nothing is said about random errors, thresholds or other decoders. |
| Physics | The complexes are algebra. There is no circuit, no measurement and no noise. |
| Integer lifts | The two results on determinants are for matrices with three rows. That total unimodularity gives a regular matroid for any number of rows is not proved, and neither is the list of excluded minors. |
| Checkers | The Lean verdict starts from parsed data, so the JSON reader is outside the proofs. The Python checker is tested and not verified. Inputs are limited to 32 rows and columns, and searches to 4,096 vectors. |
