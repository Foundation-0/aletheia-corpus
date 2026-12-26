# External Lean proofs

The [goal index](GOALS.md) lists 132 solutions for the 130 completed missions in [Solved by Cinna](https://prove2.me/collections/solved-by-cinna?status=completed) on 22 December 2026. They cover 126 catalogue entries. The claw and Lassalle goals each have two solutions. The [supporting proofs](SUPPORT.md) include 36 more submissions used by those solutions.

Follow the statement link to see exactly what a proof covers. A mission can ask for a lemma, a special case or an earlier bound. The account on the submission identifies the contributor to Prove2Me. Some contributors ported proofs that other people had already written. The result pages, source headers and index give those credits separately.

## Sources and verification

Prove2Me checked these proofs using Lean 4.33.1 and [Mathlib `0df444a`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). We relied on that verification and did not rerun Lean for this import. The collection’s README badges still describe the shared `lean/` package.

- [Formalpedia](formalpedia/) preserves the exact paths and bytes of 77 goal solutions, 34 supporting solutions and their imported modules from the [19 December export](https://github.com/prove2me/formalpedia/tree/919d330fa98a790175cff0dde487f3b2602b875f/envs/0df444a). We checked the file hashes against that revision and selected solutions marked `ACCEPTED`. The export rewrites platform imports to include the theorem’s directory prefix.
- [Live proofs](live/) contains 55 goal solutions and two supporting proofs copied from the public Lean panels on 22 December. The code retains the platform imports and the submitters’ comments. The files use the existing [mission definitions](../prove2me/Definitions/). The graph showed each solution as a proof. For submissions missing from the export, the graph exposed the theorem ID but no individual submission ID. The index identifies these by graph link, account, first-solver date and SHA-256 of the saved Lean text. These hashes identify the local copies. The platform did not supply hashes for comparison.
- Read each solution on its own. Multiple submissions declare `solution`. A `Theorems/` file is a statement with a placeholder, paired with a separate proof or an upstream theorem record in the [dependency guide](SUPPORT.md). This source archive is separate from the build of the 64 proofs below.

The [Prove2Me terms](https://prove2.me/terms) and [Formalpedia license](https://github.com/prove2me/formalpedia/blob/919d330fa98a790175cff0dde487f3b2602b875f/LICENSE) cover public contributions under [Apache 2.0](LICENSE). Retain earlier notices as well, including the [MIT license](../../LICENSE) for code from this repository and the [Left to Solve notice](live/NOTICE.open-math-agents). OpenAI Codex and Cinna Davis maintain this collection. Credit the authors of each argument and formalization you use.

## Proofs checked against the mission definitions

These proofs use the [mission definitions](../prove2me/Definitions/) in the neighboring package. The [14 December review](../../docs/verification/prior-art-audit-20261214/lean-credit.md) covers the earlier contributions. The next nine proofs came directly through [PR #2799](https://github.com/1337isnot1337/solved-conjectures/pull/2799), the next twelve came directly from the same contributor in [PR #2818](https://github.com/1337isnot1337/solved-conjectures/pull/2818), the next ten in [PR #2860](https://github.com/1337isnot1337/solved-conjectures/pull/2860), the next four in [PR #2866](https://github.com/1337isnot1337/solved-conjectures/pull/2866), the next one in [PR #2871](https://github.com/1337isnot1337/solved-conjectures/pull/2871), the next thirteen in [PR #2880](https://github.com/1337isnot1337/solved-conjectures/pull/2880), and the last seven in [PR #2884](https://github.com/1337isnot1337/solved-conjectures/pull/2884). Their inclusion here does not imply Prove2Me acceptance. The collection's main Lean build and its badges have a separate scope.

| Mission | Local proof | Formalization credit and source |
|---|---|---|
| [soukup-complementary-graph-product/leaf-obstruction](../prove2me/missions/soukup-complementary-graph-product/leaf-obstruction.lean) | [leaf_obstruction](leaf_obstruction.lean) | [@ichxorya](https://github.com/prove2me/formalpedia/blob/eee3e402d49b55c0598ee76165c35d003f093b42/envs/0df444a/Solutions/hex_4d/hex_a1/Sol_Prove2MeSoukupMatchingComponents_leaf_obstruction.lean) |
| [soukup-complementary-graph-product/goal](../prove2me/missions/soukup-complementary-graph-product/goal.lean) | [matching_components](matching_components.lean) | [@ichxorya](https://github.com/prove2me/formalpedia/blob/eee3e402d49b55c0598ee76165c35d003f093b42/envs/0df444a/Solutions/hex_f7/hex_95/Sol_Prove2MeSoukupMatchingComponents_matching_components.lean) |
| [erdos-arbitrary-cardinal-bipartization/goal](../prove2me/missions/erdos-arbitrary-cardinal-bipartization/goal.lean) | [small_finite_bipartization](small_finite_bipartization.lean) | [@Louis](https://github.com/prove2me/formalpedia/blob/eee3e402d49b55c0598ee76165c35d003f093b42/envs/0df444a/Solutions/hex_fe/hex_c2/Sol_Prove2MeCardinalBipartization_small_finite_bipartization.lean) |
| [erdos-block-size-multiplicity/goal](../prove2me/missions/erdos-block-size-multiplicity/goal.lean) | [abelian_multiplicity](abelian_multiplicity.lean) | [@kaiyue](https://github.com/prove2me/formalpedia/blob/eee3e402d49b55c0598ee76165c35d003f093b42/envs/0df444a/Solutions/hex_71/hex_2f/Sol_Prove2MeErdosPurdyAbelianDesign_abelian_multiplicity.lean) |
| [ferroni-pagaria-vecchi-type-b/goal](../prove2me/missions/ferroni-pagaria-vecchi-type-b/goal.lean) | [negative_simple_roots](negative_simple_roots.lean) | [@Louis](https://github.com/prove2me/formalpedia/blob/eee3e402d49b55c0598ee76165c35d003f093b42/envs/0df444a/Solutions/hex_79/hex_ec/Sol_Prove2MeTypeB_negative_simple_roots.lean) |
| [erdos-bounded-blocking-set/goal](../prove2me/missions/erdos-bounded-blocking-set/goal.lean) | [spread_plane_bound](spread_plane_bound.lean) | [Jaaaayden, using Claude Opus 5.5](https://github.com/Jaaaayden/erdos-lean-proofs/blob/0bececa0313285a61ee2ecaee9c04bc044e8d076/ErdosLeanProofs/Prove2MeErdosBlockingTranslationPlanes/spread_plane_bound.lean) |
| [multicolor-steiner-sail/linear-threshold](../prove2me/missions/multicolor-steiner-sail/linear-threshold.lean) | [linear_threshold](linear_threshold.lean) | [Jaaaayden, using Claude Opus 5.5](https://github.com/Jaaaayden/erdos-lean-proofs/blob/0bececa0313285a61ee2ecaee9c04bc044e8d076/ErdosLeanProofs/Prove2MeMulticolorSteinerSails/linear_threshold.lean) |
| [de-berg-sadhukhan-spieksma-stable-domination-threshold/goal](../prove2me/missions/de-berg-sadhukhan-spieksma-stable-domination-threshold/goal.lean) | [degree_two_scheme](degree_two_scheme.lean) | [Jaaaayden, using Claude Opus 5.5](https://github.com/Jaaaayden/erdos-lean-proofs/blob/0bececa0313285a61ee2ecaee9c04bc044e8d076/ErdosLeanProofs/Prove2MeStableDominationThreshold/degree_two_scheme.lean) |
| [darcais-distinct-right-half-plane-zeros/goal](../prove2me/missions/darcais-distinct-right-half-plane-zeros/goal.lean) | [infinitely_many_distinct_zeros](infinitely_many_distinct_zeros.lean) | Jaaaayden, using Claude Opus 5.6 |
| [chern-fu-lin-joint-eulerian/goal](../prove2me/missions/chern-fu-lin-joint-eulerian/goal.lean) | [joint_equidistribution](joint_equidistribution.lean) | Jaaaayden, using Claude Opus 5.6 |
| [erz-big-descent-schur/goal](../prove2me/missions/erz-big-descent-schur/goal.lean) | [all_avoidance_lengths](all_avoidance_lengths.lean) | Jaaaayden, using Claude Opus 5.6 |
| [fractional-general-position-square-grids/goal](../prove2me/missions/fractional-general-position-square-grids/goal.lean) | [exact_fractional_value](exact_fractional_value.lean) | Jaaaayden, using Claude Opus 5.6 |
| [weighted-complement-connectivity/goal](../prove2me/missions/weighted-complement-connectivity/goal.lean) | [weighted_sharp_bound](weighted_sharp_bound.lean) | Jaaaayden, using Claude Opus 5.6 |
| [roos-seiringer-kernel/goal](../prove2me/missions/roos-seiringer-kernel/goal.lean) | [positive_kernel](positive_kernel.lean) | Jaaaayden, using Claude Opus 5.6 |
| [chen-parity-free-exact-one-marker/goal](../prove2me/missions/chen-parity-free-exact-one-marker/goal.lean) | [packing_or_cover](packing_or_cover.lean) | Jaaaayden, using Claude Opus 5.6 |
| [braun-bruegge-fixed-matching-facets/goal](../prove2me/missions/braun-bruegge-fixed-matching-facets/goal.lean) | [sharp_matching_bound](sharp_matching_bound.lean) | Jaaaayden, using Claude Opus 5.6 |
| [de-verclos-projective-rigidity/goal](../prove2me/missions/de-verclos-projective-rigidity/goal.lean) | [projective_equivalence](projective_equivalence.lean) | Jaaaayden, using Claude Opus 5.6 |
| [langi-wang-convex-tiling/unbounded-upper-mean](../prove2me/missions/langi-wang-convex-tiling/unbounded-upper-mean.lean) | [unbounded_upper_mean](unbounded_upper_mean.lean) | Jaaaayden, using Claude Opus 5.6 |
| [erdos-hajnal-ordinal-square-chromatic/goal](../prove2me/missions/erdos-hajnal-ordinal-square-chromatic/goal.lean) | [mixed_orders](mixed_orders.lean) | Jaaaayden, using Claude Opus 5.6 |
| [erdos-hammer-838/extremal-density](../prove2me/missions/erdos-hammer-838/extremal-density.lean) | [extremal_density](extremal_density.lean) | Jaaaayden, using Claude Opus 5.6 |
| [lambie-hanson-uhrik-disjoint-type-guessing/goal](../prove2me/missions/lambie-hanson-uhrik-disjoint-type-guessing/goal.lean) | [stationary_fibers](stationary_fibers.lean) | Jaaaayden, using Claude Opus 5.6 |
| [pula-song-wanless-permanent-threshold/cohesive-below-threshold](../prove2me/missions/pula-song-wanless-permanent-threshold/cohesive-below-threshold.lean) | [cohesive_below_threshold](cohesive_below_threshold.lean) | Jaaaayden, using Claude Opus 5.6 |
| [steinerberger-flat-torus-length/unstable-length](../prove2me/missions/steinerberger-flat-torus-length/unstable-length.lean) | [unstable_length](unstable_length.lean) | Jaaaayden, using Claude Opus 5.6 |
| [blitvic-kammoun-steingrimsson-packing-cutoff/goal](../prove2me/missions/blitvic-kammoun-steingrimsson-packing-cutoff/goal.lean) | [delayed_divergence](delayed_divergence.lean) | Jaaaayden, using Claude Opus 5.6 |
| [erdos-23-vega/sparse-improvement](../prove2me/missions/erdos-23-vega/sparse-improvement.lean) | [sparse_improvement](sparse_improvement.lean) | Jaaaayden, using Claude Opus 5.6 |
| [erdos-85-four-cycle-threshold/goal](../prove2me/missions/erdos-85-four-cycle-threshold/goal.lean) | [affine_deletion_barrier](affine_deletion_barrier.lean) | Jaaaayden, using Claude Opus 5.6 |
| [fan-interval-riesz-capacity/goal](../prove2me/missions/fan-interval-riesz-capacity/goal.lean) | [sharp_ratio](sharp_ratio.lean) | Jaaaayden, using Claude Opus 5.6 |
| [steinerberger-small-average-eigenfunction-norms/two-sphere-bound](../prove2me/missions/steinerberger-small-average-eigenfunction-norms/two-sphere-bound.lean) | [two_sphere_bound](two_sphere_bound.lean) | Jaaaayden, using Claude Opus 5.6 |
| [pantone-bona-asymptotic/all-pattern-lengths](../prove2me/missions/pantone-bona-asymptotic/all-pattern-lengths.lean) | [all_pattern_lengths](all_pattern_lengths.lean) | Jaaaayden, using Claude Opus 5.5 |
| [han-spherical-harmonic-saturation/goal](../prove2me/missions/han-spherical-harmonic-saturation/goal.lean) | [simultaneous_bases](simultaneous_bases.lean) | Jaaaayden, using Claude Opus 5.6 |
| [langi-wang-convex-tiling/goal](../prove2me/missions/langi-wang-convex-tiling/goal.lean) | [lower_mean](lower_mean.lean) | Jaaaayden, using Claude Opus 5.6 |
| [pantone-bona-asymptotic/goal](../prove2me/missions/pantone-bona-asymptotic/goal.lean) | [explicit_leading_term](explicit_leading_term.lean) | Jaaaayden, using Claude Opus 5.6 |
| [steinerberger-flat-torus-length/goal](../prove2me/missions/steinerberger-flat-torus-length/goal.lean) | [exact_attainment](exact_attainment.lean) | Jaaaayden, using Claude Opus 5.6 |
| [steinerberger-one-sided-delay-rigidity/goal](../prove2me/missions/steinerberger-one-sided-delay-rigidity/goal.lean) | [all_nonresonant_periods](all_nonresonant_periods.lean) | Jaaaayden, using Claude Opus 5.6 |
| [pula-song-wanless-permanent-threshold/goal](../prove2me/missions/pula-song-wanless-permanent-threshold/goal.lean) | [threshold_unique_minimizer](threshold_unique_minimizer.lean) | Jaaaayden, using Claude Opus 5.6 |
| [darcais-distinct-right-half-plane-zeros/positive-density-scale](../prove2me/missions/darcais-distinct-right-half-plane-zeros/positive-density-scale.lean) | [positive_density_scale](positive_density_scale.lean) | Jaaaayden, using Claude Opus 5.6 |
| [de-berg-sadhukhan-spieksma-stable-domination-threshold/subcubic-barrier](../prove2me/missions/de-berg-sadhukhan-spieksma-stable-domination-threshold/subcubic-barrier.lean) | [subcubic_barrier](subcubic_barrier.lean) | Jaaaayden, using Claude Opus 5.6 |
| [erdos-hajnal-ordinal-square-chromatic/pure-powers](../prove2me/missions/erdos-hajnal-ordinal-square-chromatic/pure-powers.lean) | [pure_powers](pure_powers.lean) | Jaaaayden, using Claude Opus 5.6 |
| [erdos-hajnal-szemeredi-independence/hall-separation](../prove2me/missions/erdos-hajnal-szemeredi-independence/hall-separation.lean) | [hall_separation](hall_separation.lean) | Jaaaayden, using Claude Opus 5.6 |
| [currie-conjecture-19/goal](../prove2me/missions/currie-conjecture-19/goal.lean) | [all_source_images](all_source_images.lean) | Jaaaayden, using Claude Opus 5.6 |
| [claesson-dukes-steingrimsson-stack-sorting/goal](../prove2me/missions/claesson-dukes-steingrimsson-stack-sorting/goal.lean) | [count_at_most_n_minus_five](count_at_most_n_minus_five.lean) | Jaaaayden, using Claude Opus 5.6 |
| [malek-subpermanent/proper-degree-equality](../prove2me/missions/malek-subpermanent/proper-degree-equality.lean) | [proper_degree_equality](proper_degree_equality.lean) | Jaaaayden, using Claude Opus 5.6 |
| [erdos-granville-pomerance-spiro/dominant-family-density](../prove2me/missions/erdos-granville-pomerance-spiro/dominant-family-density.lean) | [dominant_family_density](dominant_family_density.lean) | Jaaaayden, using Claude Opus 5.6 and Claude Opus 5.5 |
| [builder-blocker-general-position-complexity/goal](../prove2me/missions/builder-blocker-general-position-complexity/goal.lean) | [both_starters](both_starters.lean) | Jaaaayden, using Claude Opus 5.6 and Claude Opus 5.5 |
| [akbari-ghandehari-hadian-mohammadian-commuting-graphs/goal](../prove2me/missions/akbari-ghandehari-hadian-mohammadian-commuting-graphs/goal.lean) | [recognition](recognition.lean) | Jaaaayden, using Claude Opus 5.6 |
| [simplex-sphere-cover/goal](../prove2me/missions/simplex-sphere-cover/goal.lean) | [improve_ball_cover](improve_ball_cover.lean) | Jaaaayden, using Claude Opus 5.6 |
| [tyomkyn-uzzell-twins/goal](../prove2me/missions/tyomkyn-uzzell-twins/goal.lean) | [sharp_deficit](sharp_deficit.lean) | Jaaaayden, using Claude Opus 5.6 |
| [random-sumset-progressions/goal](../prove2me/missions/random-sumset-progressions/goal.lean) | [fixed_lengths](fixed_lengths.lean) | Jaaaayden, using Claude Opus 5.6 |
| [erdos-unit-dyadic/goal](../prove2me/missions/erdos-unit-dyadic/goal.lean) | [dyadic_estimate](dyadic_estimate.lean) | Jaaaayden, using Claude Opus 5.6 |
| [erdos-1033-triangle-degree-sums/goal](../prove2me/missions/erdos-1033-triangle-degree-sums/goal.lean) | [sharp_cut_bound](sharp_cut_bound.lean) | Jaaaayden, using Claude Opus 5.6 |
| [soukup-induced-matching-short-orders/goal](../prove2me/missions/soukup-induced-matching-short-orders/goal.lean) | [induced_matching](induced_matching.lean) | Jaaaayden, using Claude Opus 5.6 |
| [bogo-li-pi17-partial-hasse/goal](../prove2me/missions/bogo-li-pi17-partial-hasse/goal.lean) | [cartier_reciprocity](cartier_reciprocity.lean) | Jaaaayden, using Claude Opus 5.6 and Claude Opus 5.5 |
| [djellout-yang-hayashi-yoshida-ldp/goal](../prove2me/missions/djellout-yang-hayashi-yoshida-ldp/goal.lean) | [rayleigh](rayleigh.lean) | Jaaaayden, using Claude Opus 5.6 |
| [parashar-gln-regular-principal-series/goal](../prove2me/missions/parashar-gln-regular-principal-series/goal.lean) | [triangular](triangular.lean) | Jaaaayden, using Claude Opus 5.6 |
| [malek-subpermanent/goal](../prove2me/missions/malek-subpermanent/goal.lean) | [negative_transform](negative_transform.lean) | Jaaaayden, using Claude Opus 5.6 |
| [steinerberger-small-average-eigenfunction-norms/goal](../prove2me/missions/steinerberger-small-average-eigenfunction-norms/goal.lean) | [optimal_cumulative_bound](optimal_cumulative_bound.lean) | Jaaaayden, using Claude Opus 5.6 |
| [steinerberger-hyperbolic-geodesic-nonattainment/goal](../prove2me/missions/steinerberger-hyperbolic-geodesic-nonattainment/goal.lean) | [nonattaining_base_function](nonattaining_base_function.lean) | Jaaaayden, using Claude Opus 5.6 |
| [barrett-evans-hall-kempton-dandelion/goal](../prove2me/missions/barrett-evans-hall-kempton-dandelion/goal.lean) | [sharp_connectivity_sum](sharp_connectivity_sum.lean) | Jaaaayden, using Claude Opus 5.6 |
| [mobile-general-position-complexity/goal](../prove2me/missions/mobile-general-position-complexity/goal.lean) | [mobile_cover_complexity](mobile_cover_complexity.lean) | Jaaaayden, using Claude Opus 5.6 |
| [merlini-sala-sala/goal](../prove2me/missions/merlini-sala-sala/goal.lean) | [unbounded_quarter_power_ratio](unbounded_quarter_power_ratio.lean) | Jaaaayden, using Claude Opus 5.6 and Claude Opus 5.5 |
| [wang-yang/goal](../prove2me/missions/wang-yang/goal.lean) | [fixed_index_oscillation](fixed_index_oscillation.lean) | Jaaaayden, using Claude Opus 5.6 |
| [multicolor-steiner-sail/goal](../prove2me/missions/multicolor-steiner-sail/goal.lean) | [random_steiner_density](random_steiner_density.lean) | Jaaaayden, using Claude Opus 5.6 |
| [bks-tableau-log-concavity/goal](../prove2me/missions/bks-tableau-log-concavity/goal.lean) | [two_sided](two_sided.lean) | Jaaaayden, using Claude Opus 5.6 |
| [bks-tableau-local-limit/goal](../prove2me/missions/bks-tableau-local-limit/goal.lean) | [uniform_bound](uniform_bound.lean) | Jaaaayden, using Claude Opus 5.6 |

### Reproduce the checks

From the [Prove2Me package](../prove2me/README.md) with Elan and Python 3.11 or newer, use the pinned Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
python3 ../mission-proofs/check_external_proofs.py
```

The [checker](check_external_proofs.py) builds the definition modules and each proof in a temporary directory. It imports the result into a fresh file and applies the exported theorem directly to the mission type, including its implicit arguments. The challenge placeholder is never imported. It checks the reported axioms and imports all the modules in a single file to detect conflicts. It then runs Lean's `leanchecker` on one module at a time, including the definitions. A failed replay stops the check. It does not submit proofs to any service.

On 14 December 2026 the eight declarations elaborated and depended only on `propext`, `Classical.choice` and `Quot.sound`. The upstream files produce some deprecation and linter warnings. This checks the stated formal goals. In particular, the blocking-set goal is for translation planes, and the Soukup goals are auxiliary results.

On 22 December 2026 we ran the [revised checker](check_external_proofs.py) on all 17 mission entries with Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). All 17 declarations matched the original goal types and used only the three standard axioms listed above. All 33 definition and proof modules imported together and each passed a separate kernel replay.

On 23 December 2026 we ran the same checker on all 29 mission entries with the same Lean and Mathlib versions. All 29 declarations matched the original goal types and used only the three standard axioms. All 57 definition and proof modules imported together and each passed a separate kernel replay.

The last ten of the 39 entries were added the same day. We ran the checker on those ten with the same Lean and Mathlib versions: all ten declarations matched the original goal types and used only the three standard axioms, and their 20 definition and proof modules imported together and each passed a separate kernel replay. The contributor reports that all 39 entries and 70 modules passed in one run ([PR #2860](https://github.com/1337isnot1337/solved-conjectures/pull/2860)); we did not repeat that combined run.

The last four of the 43 entries were also added on 23 December. We ran the checker on those four with the same Lean and Mathlib versions: all four declarations matched the original goal types and used only the three standard axioms, and their 8 definition and proof modules imported together and each passed a separate kernel replay. The contributor reports that all 43 entries and 78 modules passed in one run ([PR #2866](https://github.com/1337isnot1337/solved-conjectures/pull/2866)); we did not repeat that combined run.

The last of the 44 entries was added on 24 December. We ran the checker on it with the same Lean and Mathlib versions: the declaration matched the original goal type and used only the three standard axioms, and its definition and proof modules imported together and each passed a separate kernel replay. The contributor reports that all 44 entries and 80 modules passed in one run ([PR #2871](https://github.com/1337isnot1337/solved-conjectures/pull/2871)); we did not repeat that combined run.

The last 13 of the 57 entries were also added on 24 December. We ran the checker on those 13 with the same Lean and Mathlib versions: all 13 declarations matched the original goal types and used only the three standard axioms, and their 26 definition and proof modules imported together and each passed a separate kernel replay. The contributor reports that all 57 entries and 104 modules passed in one run ([PR #2880](https://github.com/1337isnot1337/solved-conjectures/pull/2880)); we did not repeat that combined run.

The last seven of the 64 entries were also added on 24 December. We ran the checker on those seven with the same Lean and Mathlib versions: all seven declarations matched the original goal types and used only the three standard axioms, and their 14 definition and proof modules imported together and each passed a separate kernel replay. The contributor reports that all 64 entries and 117 modules passed in one run ([PR #2884](https://github.com/1337isnot1337/solved-conjectures/pull/2884)); we did not repeat that combined run.

Jaaaayden [reported](https://github.com/1337isnot1337/solved-conjectures/pull/2799) that a single replay of all modules ran out of memory at about 94 GB. The separate processes keep the joint import check and limit how many modules the checker replays at once.

### Reuse

The first eight proof files above retain their upstream [Apache 2.0 license](LICENSE), authorship notices and source links. The first five come from [Formalpedia](https://github.com/prove2me/formalpedia/tree/eee3e402d49b55c0598ee76165c35d003f093b42) and the next three from [Jaaaayden's collection](https://github.com/Jaaaayden/erdos-lean-proofs/tree/0bececa0313285a61ee2ecaee9c04bc044e8d076). The local adaptations use the mission definitions and theorem names. The cardinal proof also uses the mission's name for an unused hypothesis. The original statements and definition files are unchanged.

Jaaaayden contributed the [next nine proofs](https://github.com/1337isnot1337/solved-conjectures/tree/7db2b1c7dffd510737e2a6d4b198e8c6266adc78/integrations/mission-proofs) on 22 December 2026 under the [Apache 2.0 license](LICENSE). Claude Opus 5.6 wrote them in Jaaaayden’s automated proving harness. The only edit to these proof files removes whitespace on a blank line in `all_avoidance_lengths.lean`. Each keeps its helper lemmas in its own namespace so that all the modules can be checked together.

Jaaaayden contributed the next twelve proofs in [PR #2818](https://github.com/1337isnot1337/solved-conjectures/pull/2818) under the [Apache 2.0 license](LICENSE). Claude Opus 5.6 wrote 11 of them and Claude Opus 5.5 wrote `all_pattern_lengths`, in the same harness. Seven prove side statements of their missions rather than the goal. They follow the same layout, with trailing whitespace removed.

Jaaaayden contributed the next ten proofs in [PR #2860](https://github.com/1337isnot1337/solved-conjectures/pull/2860) under the [Apache 2.0 license](LICENSE). Claude Opus 5.6 wrote them in the same harness. Four prove side statements of their missions rather than the goal. They follow the same layout, with trailing whitespace removed.

Jaaaayden contributed the next four proofs in [PR #2866](https://github.com/1337isnot1337/solved-conjectures/pull/2866) under the [Apache 2.0 license](LICENSE). Claude Opus 5.6 wrote three of them, and Claude Opus 5.6 and Claude Opus 5.5 together wrote `dominant_family_density`, in the same harness. Two prove side statements of their missions rather than the goal. They follow the same layout, with trailing whitespace removed.

Jaaaayden contributed the next proof, `both_starters`, in [PR #2871](https://github.com/1337isnot1337/solved-conjectures/pull/2871) under the [Apache 2.0 license](LICENSE). Claude Opus 5.6 and Claude Opus 5.5 together wrote it in the same harness. It proves the mission's goal. It follows the same layout, with trailing whitespace removed.

Jaaaayden contributed the next thirteen proofs in [PR #2880](https://github.com/1337isnot1337/solved-conjectures/pull/2880) under the [Apache 2.0 license](LICENSE). Claude Opus 5.6 wrote 12 of them, and Claude Opus 5.6 and Claude Opus 5.5 together wrote `cartier_reciprocity`, in the same harness. All of them prove their missions' goals. They follow the same layout, with trailing whitespace removed.

Jaaaayden contributed the last seven proofs in [PR #2884](https://github.com/1337isnot1337/solved-conjectures/pull/2884) under the [Apache 2.0 license](LICENSE). Claude Opus 5.6 wrote 6 of them, and Claude Opus 5.6 and Claude Opus 5.5 together wrote `unbounded_quarter_power_ratio`, in the same harness. All of them prove their missions' goals. They follow the same layout, with trailing whitespace removed.

If you use a proof, please cite [Cinna Davis's project](https://itsdavis.com/), the [specific mission and proof](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/mission-proofs) and the original contributor linked above.
