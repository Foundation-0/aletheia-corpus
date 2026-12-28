# Findings

Which codes, complexes and matroids can exist, and what decides it? Each answer is an exact condition with a machine-checked proof. Locations are file and line under `lean/CodingHomology/`. `[n, k, d]` is a linear code of length `n` with `2^k` words and distance `d`. `[[n, k, d]]` is a chain complex with `n` places, homology of dimension `k`, and lightest nontrivial cycle or cocycle of weight `d`.

| Question | Exact answer | Theorem |
|---|---|---|
| What do the weights of a code say about its dual? | Everything: `W_C(x + y, x - y) = size(C) * W_D(x, y)`, also weight by weight with Krawtchouk numbers. Hamming weights `1, 7, 7, 1` give simplex weights `1, 7` | `macwilliams` (`MacWilliams.lean:118`), `macwilliams_weights` (`MacWilliams.lean:244`), `hamming_simplex_weights` (`Named.lean:45`) |
| Which binary codes meet the Singleton bound `k + d = n + 1`? | Only the trivial ones: `k = 1`, `k = n - 1` or `k = n`. There is no binary `[4, 2, 3]` code | `binary_mds_iff` (`Mds.lean:232`), `no_binary_423` (`Mds.lean:128`) |
| How large can a code be? | The bounds of Singleton, Hamming and Plotkin hold, and the greedy code reaches the Gilbert-Varshamov size. For length 7 and distance 3 the guarantee is 5 words, the greedy code has 16, and 16 is the maximum | `singleton_bound` (`Bounds.lean:121`), `hamming_bound` (`Bounds.lean:175`), `plotkin_bound` (`Bounds.lean:300`), `gilbert_varshamov` (`Bounds.lean:468`), `greedy_seven` (`Named.lean:145`) |
| What survives past half the length? | At most `2 n` words. A linear code with `n < 2 d` and `n <= q k` has `n <= 2 q q + q`, so no positive rate survives for long codes | `past_half` (`Bounds.lean:368`), `no_rate_past_half` (`Bounds.lean:392`) |
| How many holes does a complex have? | `k = n - rank X - rank Z`, the same for cohomology. A cycle is trivial iff it is orthogonal to all cocycles | `homology_iff` (`Chain.lean:46`), `cohomology_dim` (`Chain.lean:67`), `boundary_iff` (`Chain.lean:86`) |
| When is the product of two check matrices a complex? | Always. Its homology has dimension `k1 k2 + t1 t2`, from the kernels of the factors and of their transposes, and its checks have at most twice the weight | `hypergraph_product` (`Product.lean:418`), `kunneth` (`Product.lean:132`), `product_sparse` (`Product.lean:377`) |
| What are the parameters of the torus? | `[[2 L L, 2, L]]` for every size `L`. With open edges it is `[[L L + (L - 1)(L - 1), 1, L]]` | `toric` (`Toric.lean:115`), `planar` (`Toric.lean:126`) |
| When does greedy bit flipping work? | Two checks lie on a 4-cycle iff they share two places. Without 4-cycles, and with every place in at least `2 t` checks, one round corrects `t` errors | `fourCycle_iff` (`Tanner.lean:47`), `one_round_word` (`Tanner.lean:227`), `stall_needs_cycle` (`Tanner.lean:233`) |
| Which fields represent the Fano matroid? | Only fields with `2 = 0`. The non-Fano matroid needs `2 ≠ 0`. `U(r, n)` is binary iff `r` is 0, 1, `n - 1` or `n` | `fano_two` (`Fano.lean:146`), `nonFano_two` (`Fano.lean:153`), `uniform_binary_iff` (`Uniform.lean:153`) |
| Which matroids work over every field? | The matroids that are both binary and ternary | `regular_iff` (`Regular.lean:443`) |

| Named object | Exact parameters | Theorem |
|---|---|---|
| Hamming code, simplex code | `[7, 4, 3]`, perfect; `[7, 3, 4]` | `hamming_code` (`Named.lean:24`), `hamming_perfect` (`Named.lean:28`), `simplex_code` (`Named.lean:36`) |
| Extended Hamming code | self-dual `[8, 4, 4]` | `extended_hamming` (`Named.lean:55`) |
| Golay codes | `[23, 12, 7]`, perfect; self-dual `[24, 12, 8]` | `golay_code` (`Named.lean:92`), `golay_perfect` (`Named.lean:98`), `extended_golay` (`Named.lean:106`) |
| Complexes of Steane and Shor | `[[7, 1, 3]]` and `[[9, 1, 3]]`, both distances 3 | `steane` (`Named.lean:155`), `shor` (`Named.lean:165`) |
| Hamming code times repetition code | `[[27, 4, 3]]` | `hamming_times_repetition` (`Named.lean:215`) |

| Common claim | What holds instead | Theorem |
|---|---|---|
| Two good codes form a complex | Reordering the columns of one Hamming matrix breaks `X Zᵀ = 0` | `shifted_hamming_clash` (`Named.lean:210`) |
| A heavy cycle is a nontrivial one | On the torus of size 3 a cycle of weight 6, twice the distance, is a boundary | `heavy_and_trivial` (`Named.lean:203`) |
| Enough distance makes flipping work | A `[12, 4, 5]` code stalls on 2 errors that share two checks, although the syndrome determines them | `stall` (`Named.lean:238`) |
| Girth 6 alone makes flipping work | The ring of 5 checks stalls on 2 neighbouring errors: every place has only 2 checks | `girth_not_enough` (`Named.lean:258`) |
| The product formula needs no sign | True over the field with 2 elements, false over the field with 3 | `sign_needed` (`Product.lean:424`) |
| Some matroids are binary and ternary and still not regular | None are, by Tutte's theorem | `regular_iff` (`Regular.lean:443`) |
| A binary check matrix lifts to integers with all determinants 0, 1 and -1 | No integer lift of the Hamming matrix does. The line `{2, 4, 5}` has determinant -2 | `hamming_lift` (`Unimodular.lean:208`), `fano_det` (`Unimodular.lean:222`) |

**Lean.** 928 theorems in 37 modules, 15 of them without any axiom, the others only with `propext`, `Classical.choice` and `Quot.sound`. Core library only, no build warnings, full kernel replay passed. 311 theorems fix verdicts: 134 accepted, 108 rejected, 69 refused. Record: `lean/lean_axioms_receipt.txt`.

**Python.** The separate checker gives the same verdicts and fault tags, also on 1,200 random changes confirmed by the Lean kernel (191 accepted, 698 rejected, 311 refused). All 61 pairs of kind and tag occur. 14,888 exact checks on small cases pass. Three modes print identical bytes. Record: `python/mode_checks.json`.

**Novelty and limits.** N0 (known): the main theorems. N1 (known parts, newly combined): the exact examples and the certificates, without a literature search. Everything is finite and exact. There is no noise model, no error threshold and no asymptotic family beyond the stated formulas. The Python checker is tested, not verified. Details: `REPORT.md`.
