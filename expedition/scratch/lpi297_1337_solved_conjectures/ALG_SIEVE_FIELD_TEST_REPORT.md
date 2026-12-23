# LPI-297 · Stage 2A | Field test of the algebraic sieve

**The strongest transfer is the five-cycle calculation.** In a common cyclic ordering let A be the C₅ link adjacency. The Weetman example is exactly our odd-girth matrix. Our Horn witness is J − 2A. The incidence Gram of the five triples in the augmented pentagon is J + 2I + A. All five cross-pairs pass both nulls. The last two equalities hold entry by entry even where the matcher assigns no class. On the constant vector the three operators have eigenvalues 2, 1 and 9. On its orthogonal complement their actions are A, −2A and 2I + A. This gives a concrete way to reuse the same two nonprincipal eigenspaces in a link or cut calculation. The Weetman instance has λ = 0, so the calculation alone says nothing about the hard positive-λ case.

**The sharpest miss is also a cycle.** The rainbow C₇ template and math0's sharp odd-girth example at blow-up size one agree entry by entry. Score 88, affine class, both adjusted p values 0.009100. But against our existing C₇ cubic the score is 8, class `none`, both 1.000000. Exact division gives
`χ(C₇) = (x−2)(x³+x²−2x−1)²`.
This is a direct test for a factor-aware matcher. Both graph examples were deliberately selected from the source families. They check retrieval, and do not establish that the respective proof techniques coincide.

## Scope and accounting

The pinned sources are solved-conjectures `28328e8583185b3f38cab3461e26904882330fcc` and aletheia `6690715a8db62d318c0dfe5cf30ac57401ee333c` on the requested feature branch. The C11 self-test passed **42/42**. This is an extraction and comparison audit. I inspected Lean and written proofs without rebuilding Lean or certifying the inventory's solve-status labels.

* The inventory has 28 rows after removing one stray quote before “multiset model” on line 14 in memory. The original is unchanged. **26 rows supplied 27 objects** including both #616 thresholds. Two rows had no faithful finite object selected. Seven additional named studies outside those 28 supplied eight more objects including both lattices. Total **35** across 33 studies, comprising 9 polynomials, 11 symmetric matrices and 15 sequences. All are included in the two families below. The 28-row subset alone accounts for 1,674 of the pairs, with no separate correction.
* The supplied counts were transposed. The actual `lpi294.merged_algebraic_objects.v1` file contains **14 modern and 36 historical** entries, in agreement with the IDs and descriptions. Its SHA-256 is `09f59b57d97ac464a845d1752698a9e87d13a5195661ceea009ed56a777039c4`. Both catalogs preserve all reference payloads on their named sides and add line locators. The modern side adds eight math0 and four continuum objects. Historical names denote catalog associations. No claim of historical attribution or transmission follows.
* Both inputs and both result packets passed the pinned Draft 2020-12 schema. The CLI used `--perms 100000 --seed 42` and default α = 0.05. Each full rerun was byte-identical by cmp and SHA-256. Independent exact checks covered all matrix characteristic polynomials, repeated-factor degrees, reported numeric discriminants, pair coverage and Holm calculations from tail counts. Neither main run had a fatal error or a discriminant overflow flag.

| Comparison | Pairs | Both pass | Pooled only | Stratified only | Neither | Both adjusted values 1 |
|---|---:|---:|---:|---:|---:|---:|
| Our math | 35 × 26 = 910 | 16 | 19 | 0 | 875 | 870 |
| Historical | 35 × 36 = 1,260 | 26 | 24 | 0 | 1,210 | 1,172 |
| Total | 2,170 | 42 | 43 | 0 | 2,085 | 2,042 |

Each result has two separate Holm families over all its pairs. The C code independently shuffles target feature columns, pooled across types or within spectral and sequence groups. This tests unusually concentrated feature agreement under that specific shuffle. Correlated features, repeated factors and short prefixes can make commonplace agreement look rare. There are only four modern sequence targets. A pooled-only sequence hit is particularly weak evidence. Selection of small instances and targeted controls also precludes a discovery-rate interpretation.

Exact tail probabilities are (hits + 1)/100001. In increasing hit order the Holm numerator at rank j is the running maximum of (hits + 1)(pairs − j + 1), capped at 100001. Tables show the CLI's six places. Multiplying any displayed adjusted value by 100001 and rounding recovers its exact numerator. The two minimum adjusted values are 910/100001 and 1260/100001. There were 15 and 22 pairs with zero exceedances under both nulls. No equality at the cutoff affected the strict test.

## Verified identities and limits

* **Erdős #1192** gives δ = k(r−1) − k(k+1)/2. For d = r−2 this is exactly Tₙ with n = r−2. All 12 terms equal the al-Karajī row. Against the sharp C₇ cut n² the order of the first zero difference is three for both. The exact relation is n² = 2Tₙ − n. This is shared quadratic counting, with no transfer of an energy estimate to a graph bound. Summing the δ row gives the Shen Kuo tetrahedral row exactly, even though both adjusted values are 1.
* **Jalan–Moshkovitz** specialized to two binary factors equals the historical Walsh H₄ exactly. Its spectrum ±2 twice each is an affine rescaling of the lifted Folkman form's ±1 twice each. The latter matrix F satisfies the stronger identity `rank4_axial_2plus2_gram = 3I + F`. Interpreting F over the integers loses its original characteristic-two semantics.
* **Binary Sidon** has a real relation the class system misses. Its first 12 sizes are 16 times the powers-of-two row plus one, because the source starts at k = 4. This is a simple normalization identity. No sequence-affine class exists here.
* **Erdős #1194** gives an identifier with roots 0 and −6400000001. The zonotope relation Gram is diag(154,385). Both yield two distinct rational roots, as do all four historical targets they match affinely. A rational affine map takes any ordered pair of distinct rational roots to any other. These eight hits are low-degree coincidences. The planar penalty and Ibn Turk square likewise differ only by translation. The sole significant lift is (x−1)² to (x−1)³.

## Every hit under either null

The columns S and P are `p_holm_stratified` (the requested `p_holm_strat`) and `p_holm_pooled`. The shorthand below expands to the exact emitted class. A dagger flags a suppressed affine class. The interpretation in each row describes the evidence beyond the numerical decision.

| Code | Exact class | Our pairs / both pass | Historical pairs / both pass |
|---|---|---:|---:|
| A | `A_affine_equivalent_over_Q` | 4 / 4 | 11 / 11 |
| D | `A_same_spectral_dna` | 1 / 1 | 0 / 0 |
| F | `A_same_difference_order` | 1 / 1 | 4 / 1 |
| B | `B_one_step_lift` | 39 / 1 | 26 / 0 |
| – | `none` | 865 / 9 | 1,219 / 14 |

There is no `C_spectrum_or_fd` enum at this revision. D and F are its closest diagnostic counterparts. D means matching finite-prime profiles and selected real-root and repetition data. It does not require equal eigenvalues. See `aletheia/csrc/alg_sieve.c:980-982,1016-1054`.

### Our math · 35 pairs

| Source | Target | Score | Class | S | P | Interpretation |
|---|---|---:|:---:|---:|---:|---|
| `e1192.delta` | `m23.cut` | 112 | F | 0.009100 | 0.009100 | Quadratic, squares vs triangles |
| `folkman.symp2` | `rank4_axial_2plus2_gram` | 88 | A | 0.009100 | 0.009100 | Exact shift by 3I |
| `rainbow.C7` | `m23.C7` | 88 | A | 0.009100 | 0.009100 | Identical adjacency |
| `jalan.H4` | `rank4_axial_2plus2_gram` | 88 | A | 0.009100 | 0.009100 | Balanced two-level spectrum |
| `weetman.C5` | `horn_copositive_5x5` | 88 | D | 0.009100 | 0.009100 | Horn equals J − 2A |
| `weetman.C5` | `c5_odd_girth_adj` | 88 | A | 0.009100 | 0.009100 | Identical adjacency |
| `betermin.FCC` | `gram_envelope_3d_cusp_poly` | 88 | –† | 0.009100 | 0.009100 | Unequal simple/double root ratios |
| `betermin.BCC` | `gram_envelope_3d_cusp_poly` | 88 | –† | 0.009100 | 0.009100 | Unequal simple/double root ratios |
| `pentagon.gram` | `horn_copositive_5x5` | 84 | – | 0.009100 | 0.009100 | Same C₅ algebra, J + 2I + A |
| `pentagon.gram` | `c5_odd_girth_adj` | 84 | – | 0.009100 | 0.009100 | Same C₅ algebra, J + 2I + A |
| `betermin.FCC` | `incentre_sq_gram_8x` | 84 | –† | 0.009100 | 0.009100 | Unequal simple/double root ratios |
| `betermin.FCC` | `heptagon_cone_gram_4x` | 84 | –† | 0.009100 | 0.009100 | Unequal simple/double root ratios |
| `betermin.BCC` | `incentre_sq_gram_8x` | 84 | –† | 0.009100 | 0.009100 | Unequal simple/double root ratios |
| `betermin.BCC` | `heptagon_cone_gram_4x` | 84 | –† | 0.009100 | 0.009100 | Unequal simple/double root ratios |
| `folkman.symp2` | `rank4_axial_3plus1_gram` | 72 | – | 0.160198 | 0.035280 | Different root multiplicities |
| `folkman.symp2` | `maxwell_caustic_fold_poly` | 72 | – | 0.125159 | 0.035280 | Different root multiplicities |
| `folkman.symp2` | `union_closed_b3_gram` | 72 | – | 0.125159 | 0.026520 | Different root multiplicities |
| `jalan.H4` | `rank4_axial_3plus1_gram` | 72 | – | 0.160198 | 0.035280 | Different root multiplicities |
| `jalan.H4` | `maxwell_caustic_fold_poly` | 72 | – | 0.125159 | 0.035280 | Different root multiplicities |
| `jalan.H4` | `union_closed_b3_gram` | 72 | – | 0.125159 | 0.026520 | Different root multiplicities |
| `planar.penalty` | `k14_apex_gram_3x` | 64 | B | 0.009100 | 0.009100 | Same root, multiplicity 2 to 3 |
| `perm.cube` | `m23.C7` | 28 | – | 0.035800 | 0.017720 | Different dimensions, 3/12 prime slots |
| `e361.odd` | `m23.cut` | 24 | – | 1.000000 | 0.009100 | Floor vs quadratic, BM degree 3 |
| `e676.hits` | `mm.Laderman` | 10 | – | 0.950150 | 0.009100 | Missing orders, arbitrary term order |
| `e404.prefix` | `mm.Laderman` | 10 | – | 0.950150 | 0.009100 | Missing orders, arbitrary term order |
| `leqiu.D` | `mm.Laderman` | 10 | – | 0.950150 | 0.009100 | Missing orders, arbitrary term order |
| `sidon.size` | `mm.Laderman` | 10 | – | 0.950150 | 0.009100 | Missing orders, arbitrary term order |
| `plactic.row10` | `mm.Laderman` | 10 | – | 0.950150 | 0.009100 | Missing orders, arbitrary term order |
| `e616.upper` | `mm.Laderman` | 8 | – | 1.000000 | 0.009100 | Missing orders, arbitrary term order |
| `e357.greedy` | `mm.Laderman` | 8 | – | 1.000000 | 0.009100 | Missing orders, arbitrary term order |
| `e554.upper` | `mm.Laderman` | 8 | – | 1.000000 | 0.009100 | Missing orders, arbitrary term order |
| `cover.smooth` | `mm.Laderman` | 8 | – | 1.000000 | 0.017720 | Missing orders, arbitrary term order |
| `e616.lower` | `mm.Laderman` | 6 | – | 1.000000 | 0.043900 | Missing orders, arbitrary term order |
| `e761.nested` | `mm.Laderman` | 6 | – | 1.000000 | 0.043900 | Missing orders, arbitrary term order |
| `e301.max` | `mm.Laderman` | 6 | – | 1.000000 | 0.043900 | Missing orders, arbitrary term order |

### Historical · 50 pairs

| Source | Target | Score | Class | S | P | Interpretation |
|---|---|---:|:---:|---:|---:|---|
| `e1194.code` | `nasir_tusi_couple_sym` | 128 | A | 0.012600 | 0.012600 | Two split quadratics |
| `e1194.code` | `karaji_square_minus_10x_plus_21` | 128 | A | 0.012600 | 0.012600 | Two split quadratics |
| `e1194.code` | `khwarizmi_square_plus_10x_minus_39` | 128 | A | 0.012600 | 0.012600 | Two split quadratics |
| `e1194.code` | `khwarizmi_katib_square_eq_4_roots` | 128 | A | 0.012600 | 0.012600 | Two split quadratics |
| `e1192.delta` | `karaji_triangular_seq` | 128 | F | 0.012600 | 0.012600 | Identical triangular numbers |
| `zonotope.box` | `nasir_tusi_couple_sym` | 118 | A | 0.012600 | 0.012600 | Two split quadratics |
| `zonotope.box` | `karaji_square_minus_10x_plus_21` | 118 | A | 0.012600 | 0.012600 | Two split quadratics |
| `zonotope.box` | `khwarizmi_square_plus_10x_minus_39` | 118 | A | 0.012600 | 0.012600 | Two split quadratics |
| `zonotope.box` | `khwarizmi_katib_square_eq_4_roots` | 118 | A | 0.012600 | 0.012600 | Two split quadratics |
| `e1192.delta` | `thabit_pentagonal_seq` | 112 | F | 0.098719 | 0.012600 | Quadratic polygonal counts |
| `e1192.delta` | `thabit_hexagonal_seq` | 112 | F | 0.123299 | 0.012600 | Quadratic polygonal counts |
| `e1192.delta` | `thabit_heptagonal_seq` | 112 | F | 0.147599 | 0.012600 | Quadratic polygonal counts |
| `convex.distance` | `plimpton_reciprocal_quad` | 112 | – | 0.012600 | 0.012600 | Opposite discriminant signs |
| `e158.exponent` | `ibnturk_square_minus_10x_plus_30` | 98 | – | 0.024740 | 0.012600 | Opposite discriminant signs |
| `convex.distance` | `farisi_rainbow_fold_poly` | 98 | – | 0.221218 | 0.012600 | Opposite discriminant signs |
| `folkman.symp2` | `nasir_tusi_walsh_h4` | 88 | A | 0.012600 | 0.012600 | Two double eigenvalues, scale 2 |
| `jalan.H4` | `nasir_tusi_walsh_h4` | 88 | A | 0.012600 | 0.012600 | Identical character table |
| `betermin.FCC` | `khayyam_tangency_cusp` | 88 | –† | 0.012600 | 0.012600 | Unequal simple/double root ratios |
| `betermin.FCC` | `kashi_sin1_shifted_cubic` | 88 | –† | 0.012600 | 0.012600 | Unequal simple/double root ratios |
| `betermin.BCC` | `khayyam_tangency_cusp` | 88 | –† | 0.012600 | 0.012600 | Unequal simple/double root ratios |
| `betermin.BCC` | `kashi_sin1_shifted_cubic` | 88 | –† | 0.012600 | 0.012600 | Unequal simple/double root ratios |
| `planar.penalty` | `ibnturk_square_minus_6x_plus_9` | 88 | A | 0.012600 | 0.012600 | Translated square |
| `bell.logder` | `farisi_rainbow_fold_poly` | 86 | – | 0.049440 | 0.012600 | Different quadratic square classes |
| `bell.logder` | `plimpton_reciprocal_quad` | 82 | – | 0.135519 | 0.012600 | Different quadratic square classes |
| `betermin.FCC` | `tusi_cubic_margin_poly` | 76 | –† | 0.012600 | 0.012600 | Unequal simple/double root ratios |
| `betermin.FCC` | `tusi_shifted_sos_poly` | 76 | –† | 0.012600 | 0.012600 | Unequal simple/double root ratios |
| `betermin.BCC` | `tusi_cubic_margin_poly` | 76 | –† | 0.012600 | 0.012600 | Unequal simple/double root ratios |
| `betermin.BCC` | `tusi_shifted_sos_poly` | 76 | –† | 0.012600 | 0.012600 | Unequal simple/double root ratios |
| `mccrea.H3` | `haytham_specular_quartic` | 62 | – | 0.012600 | 0.024400 | Quartics, only 3/12 prime slots |
| `folkman.symp2` | `khayyam_tangency_cusp` | 60 | – | 0.294237 | 0.024400 | Repeated-root slots, different degrees |
| `folkman.symp2` | `kashi_sin1_shifted_cubic` | 60 | – | 0.233318 | 0.024400 | Repeated-root slots, different degrees |
| `jalan.H4` | `khayyam_tangency_cusp` | 60 | – | 0.294237 | 0.024400 | Repeated-root slots, different degrees |
| `jalan.H4` | `kashi_sin1_shifted_cubic` | 60 | – | 0.233318 | 0.024400 | Repeated-root slots, different degrees |
| `e361.odd` | `karaji_triangular_seq` | 40 | – | 1.000000 | 0.012600 | Floor vs quadratic, BM degree 3 |
| `e361.odd` | `thabit_pentagonal_seq` | 40 | – | 1.000000 | 0.012600 | Floor vs quadratic, BM degree 3 |
| `e361.odd` | `thabit_heptagonal_seq` | 40 | – | 1.000000 | 0.012600 | Floor vs quadratic, BM degree 3 |
| `swanson.B` | `madhava_pade_denom_d4` | 36 | – | 0.135519 | 0.024400 | Degrees 6 and 4, 0/12 prime slots |
| `sidon.size` | `thabit_powers_of_two_seq` | 34 | – | 0.575274 | 0.012600 | Exact scale 16 and offset 1 |
| `e404.prefix` | `thabit_perfect_number_seq` | 26 | – | 0.049440 | 0.012600 | Parity constant on both rows |
| `e761.nested` | `thabit_perfect_number_seq` | 22 | – | 1.000000 | 0.036420 | Weak finite-prefix agreement |
| `e554.upper` | `thabit_perfect_number_seq` | 20 | – | 0.012600 | 0.012600 | Eight terms, unconfirmed BM degree 4 |
| `e676.hits` | `thabit_perfect_number_seq` | 10 | – | 1.000000 | 0.012600 | Weak finite-prefix agreement |
| `e676.hits` | `thabit_powers_of_two_seq` | 10 | – | 1.000000 | 0.012600 | Weak finite-prefix agreement |
| `leqiu.D` | `thabit_perfect_number_seq` | 10 | – | 1.000000 | 0.012600 | Weak finite-prefix agreement |
| `leqiu.D` | `thabit_powers_of_two_seq` | 10 | – | 1.000000 | 0.012600 | Weak finite-prefix agreement |
| `plactic.row10` | `thabit_perfect_number_seq` | 10 | – | 1.000000 | 0.012600 | Weak finite-prefix agreement |
| `plactic.row10` | `thabit_powers_of_two_seq` | 10 | – | 1.000000 | 0.012600 | Weak finite-prefix agreement |
| `e357.greedy` | `thabit_perfect_number_seq` | 8 | – | 1.000000 | 0.036420 | Weak finite-prefix agreement |
| `e357.greedy` | `thabit_powers_of_two_seq` | 8 | – | 1.000000 | 0.048480 | Weak finite-prefix agreement |
| `cover.smooth` | `thabit_perfect_number_seq` | 8 | – | 1.000000 | 0.048480 | Weak finite-prefix agreement |

## What the guards rejected and what got through

**No flagged cubic cusp was pushed to adjusted p = 1.** All six modern and eight historical flags were class demotions only. FCC has simple/double eigenvalue ratio 4, scaled BCC has 1/4. Their product as Gram matrices is 4I. The modern comparison ratios were 2/3, 2 and −2. The historical comparison ratios were −2 and −1/2, each twice. Every mismatch suppressed the affine class and left the raw affine test true. All 14 still passed both nulls. This is consistent with the code. The ratio checks a scale-sensitive feature under translation and supplies a bonus only on equality. It does not erase the other slots or veto inference.

| Diagnostic | Our math | Historical |
|---|---:|---:|
| Adjusted pooled exactly 1 | 870 | 1,172 |
| Adjusted stratified exactly 1 | 883 | 1,221 |
| Score zero, both exactly 1 | 486 | 745 |
| Positive score, both exactly 1 | 384 | 427 |
| Both polynomials have repeated roots, all pairs | 156 | 96 |
| Of those, both exactly 1 | 131 | 72 |
| Of those, pass both / pooled alone | 15 / 6 | 11 / 4 |
| Ratio flags, class demoted / both exactly 1 | 6 / 0 | 8 / 0 |

These are observable outcomes, without a ground-truth count of random or false matches. Of the zero scores, 410 modern and 590 historical are type-incompatible by construction. The other zero scores are within a comparable group. Repeated polynomials lose the universal ramified-prime Jaccard award, yet matching ramified factorization slots still collect four points per prime. The highly dependent degree, repetition, real-root and aggregate features are shuffled independently. See `alg_sieve.c:734,838-854,934-971,1040-1054,1149`.

**Lift inspection.** There are 38 modern and 24 historical spectral B labels. Exact polynomial division over ℚ found only three literal source factors. The planar square divides the apex cubic, the heptagon cone cubic and the Khayyam tangency cubic. Only the apex pair passed. The remaining 59 labels use modular containment or the repeated-root shortcut and supply no literal division witness. The three sequence B labels all start at #1192. The targets are the modern cubic monomials and historical tetrahedral and square-pyramidal numbers. All have both adjusted values 1. Only the tetrahedral row equals the running sums at these indices. Across both families 62 of 65 B labels have both adjusted values 1. The other two nonsignificant lifts pair each lattice with H₄, S = 1.000000 and P = 0.132659. All A, D and F rows are in the tables.

**Short-sequence stress.** The 12 pooled-only Laderman matches score 6–10. The source and target can earn two points for each shared missing order under the older difference slots. The 23-term tensor support list depends on scheme order. The #554 bound and perfect-number list each have just eight terms, BM degree four at all six primes and no confirming term. Their 20 points comprise 12 for those unconfirmed degrees and eight for shared missing orders. The #404 match includes constant parity modulo two, despite one row being odd and the other even. These are poor transfer candidates even where both nulls pass. See `alg_sieve.c:763-782,845-854`.

## Representation gaps and live failures

A study counted as covered when a named formula, construction, extremal count or finite instance admitted a reproducible exact representation. A projection does not encode the full theorem. I excluded two inventory items under that criterion.

| Inventory entry | Why excluded |
|---|---|
| Erdős–Galvin–Hajnal 9/C | `repo/lean/Conjectures/EGHFourConfiguration.lean:14-22` requires an uncountable triple system, chromatic cardinal and CH specialization. Flattening the forbidden patterns loses the witness. |
| Erdős #120 | `repo/lean/Conjectures/Erdos120Sumsets.lean:13-18,910-916` uses arbitrary real sets, little-o spread, compactness, measure and every nonzero similarity. No distinguished integer prefix represents this assertion. |

* For #616 the finite ceilings cannot distinguish 5 + 10⁻⁸ from 5 on the chosen range. The 3/16 row measures a threshold, not an attained transversal number. The old 10⁻²⁸ variant even exceeds the int64 denominator range. For #361 the written large-target formula at `repo/results/erdos-361-critical/PROOF.md:3-15` has a varying least nondivisor. The extracted q = 2 slice uses the unconditional endpoint and exhaustive counts. The Lean caveat for the interior is at `Erdos361OddTarget.lean:7-15`.
* #554 uses an upper bound rather than unknown Ramsey values. #1192 concerns graphs of finite-field maps and moment matrices, with no specified graph Laplacian. #1194 uses the identifier in the actual infinite construction. I found no Singer order formula there. Bell–Skandera concerns real-rooted face polynomials (`repo/lean/Conjectures/BellSkandera.lean:8-17`). The cited derivative numerator is a proof ingredient. #158 retains the minimal polynomial but loses the choice of root. #404's 21st cumulative factorial already exceeds signed int64.
* Nested counts drop directions in #761. The AFKK block drops marks, sampling and the full iteration. The augmented pentagon Gram forgets which vertex is the stem. The 38-row zonotope construction is represented through two columns. The Tutte object fixes q and the graph. The planar object keeps one penalty and loses the multivariate moment. The square-modulus, covering, and additive examples preserve chosen finite slices and omit the varying congruence systems.
* **Reproduced native failure outside the two runs.** Using identical singleton sides, one permutation and seed 42, `probe_stage2a.py` checked `repo/lean/Conjectures/DukesRevstackFiniteRows008To015.lean:18-20,32-34,46-48,60-62,74-76,89-92,105-108,121-124`. Rows 8 and 9 passed. Rows 10–13 passed the schema and then exited 2 with `fatal: primitive remainder exceeds int128` at `alg_sieve.c:368`. The first failure has degree 9 and largest coefficient 1,309,315. Rows 14–15 exceed the degree-12 schema cap. These diagnostics never entered the Holm families. The order-seven main object was unchanged.
* **Interface friction.** The fatal message lacks object ID and arithmetic stage details beyond the remainder. The null description says “modern” even for historical targets. Results omit input source lines, so join by ID. The parser has a 1 MiB ceiling and integer-only numbers beyond JSON Schema rules. There is no native rational, field tag, bivariate input, rectangular incidence type or directed matrix. Sequence length is 4–128 and symmetric dimension at most eight.

## Ranked Tier-4 C11 work

Effort estimates are engineer-days including focused tests, assuming the current parser, checked arithmetic and deterministic PRNG.

| Rank | Change and acceptance test | Effort |
|---|---|---:|
| 1 | **Exact factor and matrix witnesses.** Compute primitive gcd, quotient and multiplicity in both directions. For aligned small matrices solve B = aA + bI + cJ over ℚ by cleared integer elimination and verify every entry. Return the C₇ cubic twice, the Horn and pentagon identities, and separate the three literal B factors from heuristic lifts. | 5–8 |
| 2 | **Calibrate dependent features.** Zero credit for missing differences and unconfirmed BM degrees. Permute related spectral slots as blocks, stratify by degree and repetition where sample size permits, and expose insufficient strata. Keep ratio mismatch as a visible separate decision. Test all 14 flagged pairs, the 12 Laderman rows and the eight-term #554 control. Preserve exact exceedance counts and rerun Holm on the new scores. | 4–7 |
| 3 | **Overflow-safe arithmetic and preflight.** Implement signed multi-limb subresultant remainders with exact division and a checked resource cap. Report object ID, step, bit length and required limit before starting permutations. Compare Dukes 8–13 with exact integer fixtures and reject 14–15 explicitly by degree. | 7–12 |
| 4 | **Exact indexed families.** Add reduced rational floor/ceiling rules with index origins, modular predicates, and bounded sparse exponent tuples. Verify affine sequence relations and cumulative sums by cross multiplication. Store rectangular incidence lists with row/column types and field tags, emitting integer Grams as named projections. Test #616 beyond the first rounding change, #676 divisibility, the Sidon shift, the tetrahedral sum and the Tutte specialization. | 12–18 |

## Source ledger and reproduction

Each locator uses `repository@commit/path:lines`. Resolve with `git -C repository show commit:path` and number from one. The two review revisions are `review/tutte-growth-sequences-1222` at `9ec5947dd` and `review/planar-distance-moments` at `9d041acc5`. The math0 feature snapshots are `study/erdos23-odd-girth-7-sharp` and `feat/matmul-rank-sparsity-zero-import`. The 50 inherited source IDs have their individual merged-file line numbers in the catalogs.

### Inventory objects

| ID | Source at pinned revision | Extraction |
|---|---|---|
| `perm.cube` | `repo@28328e858/lean/Conjectures/PermExpandersAccounting.lean:474-485` | n=6, three disjoint swaps. Unweighted Cayley adjacency in binary order, not an expansion claim. |
| `e616.lower` | `repo@28328e858/results/erdos-616-local-transversals/LINEAR-ERRORS.md:13-16` | Largest integer t satisfying 16t <= 3r for r=3..34. Construction threshold only. |
| `e616.upper` | `repo@28328e858/results/erdos-616-local-transversals/LINEAR-ERRORS.md:4-13` | Ceiling upper bound for r=3..34 via exact rational division. |
| `e361.odd` | `repo@28328e858/lean/Conjectures/Erdos361OddTarget.lean:33-39,79-80` | N=1..16, t least odd >=N, q=2. Exhaustive F equals floor(N/2). Removing t itself never changes avoidance. |
| `folkman.symp2` | `repo@28328e858/lean/Conjectures/DensityFolkmanSymplectic.lean:43-46` | Coordinate matrix of the alternating form over F2, canonical bit representatives. Symmetric only in characteristic two. |
| `bell.logder` | `repo@28328e858/results/bell-skandera/PROOF.md:42-46` | Numerator of the logarithmic derivative in the trace estimate. |
| `e676.hits` | `repo@28328e858/lean/Conjectures/Erdos676SquareDensity.lean:42-48` | w identically 1 and a0=1. Number of bases m>=2 with a hit, n=1..64. |
| `e158.exponent` | `repo@28328e858/lean/Conjectures/Erdos158TwoRepresentations.lean:19-24` | Minimal polynomial of the positive exponent sqrt(6)-2, obtained by squaring x+2. |
| `e1194.code` | `repo@28328e858/lean/Conjectures/Erdos1194PerfectDifferences/CloseLevels.lean:46-53` | Identifier polynomial in i with J=2M=40000 per repo/lean/Conjectures/Erdos1194PerfectDifferences.lean:36-40. |
| `e404.prefix` | `repo@28328e858/results/erdos-404-factorial-sums/fixed-start.md:3-12,16-22` | Consecutive admissible sums 1!+...+n!, n=1..20, not maximal valuations. |
| `e761.nested` | `repo@28328e858/lean/Conjectures/Erdos761Orientations.lean:59-66` | Number of labelled nested t by t Boolean matrices, t=1..10. Sum over k of (k! S(t+1,k+1))^2 using ordered nonzero row and column blocks. |
| `e357.greedy` | `repo@28328e858/lean/Conjectures/Erdos357Greedy.lean:23-42` | a_0..a_24, first increasing choice preserving distinct interval sums. |
| `e301.max` | `repo@28328e858/lean/Conjectures/Erdos301Density.lean:38-41,311-314` | Exhaustive unitFree maximum on [1,n], n=1..14, common-denominator subset sums. |
| `e1192.delta` | `repo@28328e858/results/erdos-1192-quadratic-energy/PROOF.md:7-21` | Energy threshold delta for r=3..14 at d=r-2. |
| `e554.upper` | `repo@28328e858/lean/Conjectures/Erdos554OddCycleRatios/Five.lean:1013-1017` | Floor of proved C5 Ramsey upper bound for k=1..8. Integer square-root enclosures agree after flooring. |
| `rainbow.C7` | `repo@28328e858/lean/Conjectures/RainbowSevenCycleDefs.lean:315-318,333` | Adjacency of the cycle template on residues modulo 7. See results/rainbow-seven-cycle/README.md:7. |
| `jalan.H4` | `repo@28328e858/lean/Conjectures/JalanMoshkovitzGroups.lean:506-516` | Character table for two cyclic factors of order 2 in binary order. |
| `afkk.labels` | `repo@28328e858/lean/Conjectures/AFKKRandomInducedSubgraphs.lean:391-402,419-429,436-446` | Induced label block at q=2,m=K=s=1. A then B1, each with binary labels 00,01,10,11. Symmetrized grpRel, not a whole counterexample. |
| `leqiu.D` | `repo@28328e858/lean/Conjectures/LeQiuExactRatio.lean:351-353` | Minimum weak order over consecutive pairs for n=2..33, including zero-fold sums per LeQiuOrderRatio.lean:38-52. |
| `ng.blowup2` | `repo@28328e858/lean/Conjectures/AbreuBrondaniEqualityCase.lean:15-18,1330-1337` | Balanced path blow-up t=2 in consecutive pairs, endpoint pairs cliques. |
| `cover.smooth` | `repo@28328e858/results/erdos-1188-covering-systems/proof.md:22-29` | Upper count x minus sum floor(x/p) for primes sqrt(x)<p<=x, x=2..33, includes 1. |
| `sidon.size` | `repo@28328e858/lean/Conjectures/BinarySidonCyclicCodes.lean:18-22` | Extremal cyclic code cardinality for k=4..19. |
| `pentagon.gram` | `repo@28328e858/results/turan-augmented-pentagon/PROOF.md:3-6,22-23` | r=3 edge incidence Gram. Each triple is the common stem plus a cycle edge. |
| `mccrea.H3` | `repo@28328e858/results/mccrea-single-crossover/PROOF.md:32-44` | Denominator factor H for the first admissible k=3. |
| `swanson.B` | `repo@28328e858/lean/Conjectures/SaganSwansonNormality.lean:60-62,97-103` | First-kind type B c_B[3,0]=[1][3][5]. |
| `convex.distance` | `repo@28328e858/lean/Conjectures/FranklGeherSagdeevTothStrictConvexity.lean:16-18` | Twice the distance multiplier as a polynomial in t_i+t_k. |
| `star.ranks` | `repo@28328e858/lean/Conjectures/HolroydTalbotDoublePartitions/Core.lean:19-24` | Full star sizes at ranks 1..4 on eight blocks each with two singleton classes. Choose other blocks and labels per HolroydTalbotDoublePartitions/Compress.lean:43. |

### Additional requested studies

| ID | Source at pinned revision | Extraction |
|---|---|---|
| `weetman.C5` | `repo@28328e858/lean/Conjectures/WeetmanLocalFinite.lean:12-17,37-43` | Local SRG instance (5,2,0,1), link of the icosahedron. Boundary lambda=0, not the new positive-lambda case. |
| `betermin.FCC` | `repo@28328e858/lean/Conjectures/BeterminColdSpots.lean:11-13,768-770` | D3 basis 011,101,110 of determinant 2. |
| `betermin.BCC` | `repo@28328e858/lean/Conjectures/BeterminColdSpots.lean:11-13,772-774` | Four times the Gram of the dual basis of the FCC entry. Twice the basis is J-2I. |
| `zonotope.box` | `repo@28328e858/results/cosimple-zonotope-containment/PROOF.md:22-30,141-147` | Relation Gram A^T A of the 38 representatives with half-sides 3 and 5. |
| `dukes.p7` | `repo@28328e858/lean/Conjectures/DukesRevstackFiniteRows000To007.lean:93-98` | Reduced revstack coefficient row at order seven. |
| `plactic.row10` | `repo@28328e858/lean/Conjectures/SaganWilsonPlacticModeCounterexample.lean:39-44,58-60` | Length-ten centralizer coefficients k=0..9 in the source basis, kept as a sequence. |
| `tutte.K4` | `repo@9ec5947dd/research/tutte-growth-lean/Conjectures/TutteGrowth/Polynomial.lean:348-359` | Random-cluster form Z(K4,2,w) enumerating all edge subsets of the smallest simple cubic graph. |
| `planar.penalty` | `repo@9d041acc5/results/erdos-unit-distance-moments/MOMENTS.md:23-28` | Single pair penalty u=(r-1)^2 in the scaled squared distance. |

### New local references

| ID | Source at pinned revision | Extraction |
|---|---|---|
| `m23.C7` | `math0@1b0c483/studies/erdos23-odd-girth-7-sharp/README.md:13-15` | Balanced C7 blow-up at m=1. |
| `m23.cut` | `math0@1b0c483/studies/erdos23-odd-girth-7-sharp/README.md:13-15` | Sharp D2 of balanced C7 blow-ups for m=1..12. |
| `srg.Petersen` | `math0@bb2f250/certs/graph-theory/extremal-graph/docs/srg.md:9-20,32-41` | Minimal polynomial (x-d)(x^2-ux-v) for Petersen, parameter row 41. |
| `srg.HoffmanSingleton` | `math0@bb2f250/certs/graph-theory/extremal-graph/docs/srg.md:9-20,32-42` | Minimal polynomial (x-d)(x^2-ux-v) for HoffmanSingleton, parameter row 42. |
| `srg.Clebsch` | `math0@bb2f250/certs/graph-theory/extremal-graph/docs/srg.md:9-20,32-43` | Minimal polynomial (x-d)(x^2-ux-v) for Clebsch, parameter row 43. |
| `srg.Schlafli` | `math0@bb2f250/certs/graph-theory/extremal-graph/docs/srg.md:9-20,32-44` | Minimal polynomial (x-d)(x^2-ux-v) for Schlafli, parameter row 44. |
| `mm.Strassen` | `math0@53dc26c/studies/matmul-rank-sparsity-zero-import/verify_matmul_schemes.py:15-28` | Gram of seven left-input coefficient vectors in scheme order. |
| `mm.Laderman` | `math0@53dc26c/studies/matmul-rank-sparsity-zero-import/verify_matmul_schemes.py:15-17,49-73` | Nonzero support of each rank-one tensor term in listed order, product of three factor supports. Order dependent. |
| `psd.catalan_3` | `continuum@1f61088/studies/exact-bareiss-diagdom-psd/verify_exact_bareiss_diagdom_psd.py:122` | Exact verifier matrix catalan_3. |
| `psd.hilbert_scaled` | `continuum@1f61088/studies/exact-bareiss-diagdom-psd/verify_exact_bareiss_diagdom_psd.py:125` | Exact verifier matrix hilbert_scaled. |
| `psd.dd_3` | `continuum@1f61088/studies/exact-bareiss-diagdom-psd/verify_exact_bareiss_diagdom_psd.py:128` | Exact verifier matrix dd_3. |
| `kahler.eta4` | `continuum@1f61088/packages/kahler-schur-ptkrein/verify_kahler_schur_ptkrein.py:580` | KREIN_ETA4 metric. |

### Reproduction

From the field directory, set WT to a clean checkout of the pinned matcher. The catalog builder reads Git blobs directly. The standalone verifier uses SymPy and jsonschema, independent of the native implementation.

```bash
python3 -B build_stage2a.py
export PYTHONPATH="$WT"
python3 -B -m aletheia alg-sieve --self-test
for side in OUR_MATH HISTORICAL; do
  python3 -B -m aletheia alg-sieve --perms 100000 --seed 42 \
    --input "CATALOG_1337_VS_${side}.json" --json-out "SIEVE_1337_VS_${side}.json"
done
uv run --no-project --with jsonschema --with sympy python -B verify_stage2a.py "$WT"
uv run --no-project --with jsonschema python -B probe_stage2a.py "$WT"
```
