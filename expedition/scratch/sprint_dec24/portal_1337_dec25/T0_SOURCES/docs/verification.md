# Verification

[20 December 2026 comparison](verification/erdos-ledger-20261220.md) covers the priority correction for Erdős 197, external Lean proofs and later results on problems in the partial list.

## Shared Lean proofs of 18 December 2026

Start with the [proofs and reproduction commands](verification/shared-lean-20261218.md).
Each command checks a theorem and its local imports, audits the axioms and
replays the compiled declarations. The [repository check](../scripts/verify_lean.sh)
also tests the combined imports and required declarations.

[External Lean proofs and attribution](verification/prior-art-audit-20261214/lean-credit.md) distinguishes the shared package from isolated checks against mission statements. See the [source review](verification/prior-art-audit-20261214/README.md) for prior work.

## Erdős’s planar unit-distance problem

The [unit-distance proofs](../results/erdos-unit-distance-moments/) are written arguments. In a Python 3.12 environment with SymPy installed, run all five scripts with assertions enabled. The workflow uses SymPy 1.14.0.

```sh
python3 -I -B results/erdos-unit-distance-moments/verify_moments.py
python3 -I -B results/erdos-unit-distance-moments/verify_jacobian.py
python3 -I -B results/erdos-unit-distance-moments/verify_anchors.py
python3 -I -B results/erdos-unit-distance-moments/verify_trees.py
python3 -I -B results/erdos-unit-distance-moments/verify_binary.py
```

The first checks four determinants, six integrations and 256 ordered samples including collisions. The second checks the two-circle change of variables, 5,040 orders of seven points and 256 lattice displacements. The third checks 1,680 pairs of circles, 438 centre reconstructions and four weighted multiplication matrices. The fourth checks all 134,217,728 subsets of leaves at height three by grouping them into 667 classes. It also checks 16 pairs of embeddings on a scaled lattice. The fifth checks 65,536 binary overlap patterns at height four, 1,464 at greater heights, 256 maps with alternate parents and 5,160 paths of length five. These examples do not evaluate the full moment formula or prove the general assertions.

## Binary symmetric channel reliability

Run `python3 results/bsc-reliability/check.py` for the one-bit remainder, parity-extended distance shells and stopped random walk checks. The [proof](../results/bsc-reliability/PROOF.md) establishes the exponent identity analytically. The [audit](../results/bsc-reliability/AUDIT.md) describes the scope of the checks.

## Trifference and the weighted fourth moment

The Lean module [`TrifferenceFourthMoment.lean`](../lean/Conjectures/TrifferenceFourthMoment.lean) proves the weighted fourth-moment estimate and its consequences and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/trifference/FORMALIZATION.md). Run `python3 -I -B results/trifference/check.py` and `python3 -I -B results/trifference/check_transfer.py`. The [projection check](../results/trifference/check.py) tests two choices of weights on 111 small codes. The [transfer check](../results/trifference/check_transfer.py) compares the two polynomial expansions and the survival normalization in 662 exact evaluations. The [proof](../results/trifference/MOMENT.md) is independent of these examples.

## Hadamard conjecture: sparse cut certificates and compression

[Proof and audit](../results/hadamard-sparse-cut-certificates/PROOF.md). Rank-size weighted cut certificates give exact completion; a one-extra-cut certificate gives a row replacement under its total-weight hypothesis. Minimum residual type count gives compression to a divisor. The unrestricted conjecture remains open. Direct written self-audit only; no independent mathematical review or Lean verification.

## Friedgut–Kalai Fourier entropy–influence conjecture

[Fourier entropy is bounded by a constant times influence](../results/fei-gated-phase-extensions/incidence/BICLIQUES.md) when each fixed-size set of variables occurs in boundedly many monomials. The constant depends on the set size and the bound. The [gated phase theorem](../results/fei-gated-phase-extensions/PROOF.md) covers bounded interfaces and selectors under an influence budget. The general conjecture remains open. [Author checks and a second AI worker’s review](../results/fei-gated-phase-extensions/incidence/AUDIT.md) cover the incidence argument. No Lean verification.

Run `python3 -I -B -O results/fei-gated-phase-extensions/incidence/check.py` for the exact Walsh, clique and conditional projection checks. These illustrate identities used in the written proof.

## EFX completion for additive goods

The Lean module [`EFXAdditiveGoods.lean`](../lean/Conjectures/EFXAdditiveGoods.lean) proves the completion theorems in normalized line form and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/efx-additive-goods/FORMALIZATION.md). Read the [proof](../results/efx-additive-goods/), [ordered extension](../results/efx-additive-goods/ORDER.md), [successive-groups argument](../results/efx-additive-goods/LAYERS.md) and [audit](../results/efx-additive-goods/SOURCES.md). Check the two strict champion inequalities, the equality case for the crossing parameters and the disjoint source paths. Run `python3 results/efx-additive-goods/check.py` for small exact examples, including a full-rank matrix. The general proof of the sufficient conditions is written.

## Sample compression and fractional Helly order

The Lean module [`SampleCompressionVotes.lean`](../lean/Conjectures/SampleCompressionVotes.lean) proves both theorems, the voting upper bound from the ε-net theorem as an explicit hypothesis, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/sample-compression-votes/FORMALIZATION.md). The [audit and internal review](../results/sample-compression-votes/AUDIT.md) check independence of the intersection witnesses from the unselected draws, the finite minimax step and the order of the quantifiers in the lower bound. The [proof](../results/sample-compression-votes/PROOF.md) is analytic and has no computational dependency.

## Koiran’s real τ-conjecture for two products

Run `python3 -I -B results/koiran-real-tau/check.py` with Python 3.12. It uses only the standard library. The [script](../results/koiran-real-tau/check.py) checks a reciprocal unit-binomial example at three rational points, counts positive roots in the first two sharp examples, and checks additional products and clearing identities. The lower bound is proved in [`KoiranRealTau.lean`](../lean/Conjectures/KoiranRealTau.lean) and its submodules, part of the `scripts/verify_lean.sh` package gate. See the [superlinear construction](../results/koiran-real-tau/LOWER.md), [comparable-gap theorem](../results/koiran-real-tau/COMPARABLE.md) and [divisibility-chain bound](../results/koiran-real-tau/PROOF.md). See the [audit](../results/koiran-real-tau/AUDIT.md) for scope and sources.

## Gilbreath’s conjecture: sieve bounds and lacunary prime windows

[Proof and audit](../results/gilbreath-prime-window-sieve/PROOF.md). A prime-tuple sieve bounds rare fixed-depth blocks at distinct endpoints; lacunary prime tuples give arbitrarily high local windows despite fixed modular constraints. The left-diagonal conjecture remains open. Direct written audit only; no independent review or formal verification.

## Conforti–Cornuéjols replication in rank three

The [proof](../results/conforti-cornuejols-rank-three/PROOF.md) is analytic. The [audit](../results/conforti-cornuejols-rank-three/AUDIT.md) checks lifting through a contraction, both endpoint capacities, parity, triangle exclusion and the dimension count. There is no numerical or Lean dependency.

## Tuza’s conjecture: single-spine triangles

[Proof and audit](../results/tuza-single-spine-triangles/PROOF.md). The factor-two bound holds when each triangle contains at most one edge of triangle multiplicity at least three, with no bound on book sizes or graph degree. Unrestricted conjecture open. Direct written audit only; no independent review or formal verification.

## Mixing profiles from a prescribed vertex of a regular expander

The [radial comparison](../results/transitive-expander-cutoff/radial-profiles.md) bounds the error from clipping nonbacktracking endpoint probabilities. The [converse](../results/transitive-expander-cutoff/profile-realization.md) constructs expanders with controlled branch delays. The [internal review](../results/transitive-expander-cutoff/AUDIT.md) checks the uniform gap, passage times, limiting laws and the extra spectral hypotheses for covers. Both arguments are analytic and require no numerical verifier.

## Ramsey growth, balanced colourings and stability

Run `python3 -I -B results/erdos-77-ramsey-limit/check.py`. The [checker](../results/erdos-77-ramsey-limit/check.py) enumerates 1,099 labelled graphs through order five and tests the finite covering bounds, telescoping identity and both inverse sums with exact arithmetic. The [area estimate](../results/erdos-77-ramsey-limit/proof.md) and [stability argument](../results/erdos-77-ramsey-limit/stability.md) are analytic. The [audit](../results/erdos-77-ramsey-limit/audit.md) credits Henriksson’s product endpoint formulas and records the scope of the second reading.

## Shannon capacity and the limits of finite product tests

The [review](../results/shannon-capacity/AUDIT.md) checks the [promise reduction](../results/shannon-capacity/INITIAL-POWERS.md), the [consecutive comparisons](../results/shannon-capacity/PRODUCT-TESTS.md), [binary splits](../results/shannon-capacity/ALL-SPLITS.md), [growing test orders](../results/shannon-capacity/GROWING-TESTS.md) and [finite witness bounds](../results/shannon-capacity/FINITE-CERTIFICATES.md). The capacity criterion uses a disjoint-union identity. The general converse from the research draft is excluded. The proofs require no numerical verifier.

## Relay channels, initial slope and exponential converse

The [author audit](../results/relay-initial-slope/AUDIT.md) checks the support components, the divergence bound for dependent inputs and the order of limits in the rare-event construction. The [slope proof](../results/relay-initial-slope/PROOF.md) and the exponential converses with [one auxiliary](../results/relay-initial-slope/EXPONENT.md) and [two auxiliaries](../results/relay-initial-slope/TWO-AUXILIARIES.md) are analytic. The latter uses causal coupling after conditioning on correct decoding. The proofs have no computational dependency. A [second reading](https://github.com/1337isnot1337/solved-conjectures/pull/2471#issuecomment-7718431955) by another Codex worker checked all three arguments.

## Five-cycle double cover conjectures: exact cubic boundary replacements

[Ordinary boundary proof](../results/five-cycle-double-cover-universal-boundary/PROOF.md) and [orientable boundary proof](../results/five-cycle-double-cover-universal-boundary/ORIENTABLE-BOUNDARY.md). Exact cubic replacements preserve every prescribed exterior cover. The signed topology works for every palette of at least five members. Both unrestricted conjectures remain open. Direct written audit only; no independent review or formal verification.

## Stanley’s pure O-sequence conjecture

[Statement and proofs](../results/stanley-pure-o-sequence/) · [Cogirth and hyperplanes](../results/stanley-pure-o-sequence/cogirth-sources.md) · [Flats](../results/stanley-pure-o-sequence/flat-audit.md) · [Laminar contractions](../results/stanley-pure-o-sequence/laminar-audit.md)

```sh
python3 -B results/stanley-pure-o-sequence/check_cogirth.py
python3 -B results/stanley-pure-o-sequence/check_hyperplane.py
python3 -B results/stanley-pure-o-sequence/check_flat.py
python3 -B results/stanley-pure-o-sequence/check_laminar.py
python3 -B results/stanley-pure-o-sequence/check_half.py
```

The first two check the algebraic dimensions, degree bounds and hyperplane construction. The next two check the graded identities, divisor closure, extension and comparison under truncation. The [half-weight check](../results/stanley-pure-o-sequence/half.md#scope-and-checks) tests quotient dimensions and exterior ranks on six examples. These are finite checks of written partial theorems.

## Rota’s basis conjecture: common-reference exchange distance

[Proof and audit](../results/rota-basis-common-reference-distance/PROOF.md). Latin completion and a rank-two repair handle total exchange distance at most n; the local lemma extends to superlinear defects and gives universal last rows under explicit sparsity hypotheses. Direct written audit only; no independent review or formal verification.

## Erdős–Nešetřil conjecture

The 31-color proof for maximum degree five requires both finite
checks. The first enumerates red edge sets. The second uses the
complete output of the first. See the commands, the expected counts
and the proof of exhaustiveness at

https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nesetril/degree-five-31.md#reproduction

Check the [reciprocal clique lemma and center counts](../results/erdos-nesetril/PROOF.md) with the [input and review notes](../results/erdos-nesetril/AUDIT.md). For the Graph Atlas examples use Python 3.12 and NetworkX 3.7.

```sh
python3 -B results/erdos-nesetril/verify.py
```

The replay covers 1,253 host graphs through order seven. The size theorem relies on Peng and Wu’s reciprocal inequality. This script does not replay their certificate.

## Harary’s edge reconstruction conjecture

The Lean module [`EdgeReconstructionMinDegree.lean`](../lean/Conjectures/EdgeReconstructionMinDegree.lean) proves the minimum-degree layers and the four-vertex path and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/edge-reconstruction/FORMALIZATION.md). Check the [five-position cancellation](../results/edge-reconstruction/REDUCTION.md), [inverse Laplacian comparison](../results/edge-reconstruction/RESOLVENT.md) and [symmetry bounds](../results/edge-reconstruction/CORE.md) with the [review and scope limits](../results/edge-reconstruction/AUDIT.md). The private-neighbor result assumes an edge in a second layer. The written arguments require no computational input.

## GNRS conjecture for edge sums

Run `python3 -I -B results/gnrs-edge-sums/check.py` for the [finite arithmetic tests](../results/gnrs-edge-sums/check.py) of the centered sweep, edge shortening and particle bounds. The [written proof](../results/gnrs-edge-sums/) establishes the uniform theorem using the [cited embedding and transport results](../results/gnrs-edge-sums/audit.md).

## Tutte’s 5-flow conjecture: prescribed short-factor half-flow pairs

[Proof and audit](../results/tutte-five-flow-short-cycle-factors/PROOF.md). Exact local matching-flow criterion, the pentagon-quotient equivalence, and strand and Hall-slot constructions, sharp pentagon thresholds, and odd-cycle routing. Direct written audit only; no independent review or formal verification.

## Erdős–Gyárfás conjecture: mixed triangle blow-ups and fractional cycle double covers

[Proof and audit](../results/erdos-gyarfas-mixed-cycle-double-covers/PROOF.md). No fractional double cover of weight greater than 27n/65 is possible in a cubic skeleton whose mixed blow-up avoids lengths 4, 8 and 16. A claw-free surface theorem removes all facial and width conditions, and a separate turn-core criterion covers arbitrary mixed expansions. Direct audit only; no independent review or formal verification.

## Square-lattice hard-core model

Read the [pressure and component proof](../results/hard-core-square/), [neighborhood theorem](../results/hard-core-square/neighborhoods.md) and [fixed-size proof](../results/hard-core-square/canonical.md). Run the following from the repository root.

```sh
python3 -I -B results/hard-core-square/check.py
python3 -I -B results/hard-core-square/check_frames.py
python3 -I -B results/hard-core-square/check_canonical.py
```

The scripts check component probabilities, the signs of grouped strip contributions, pinned patterns, reflected attachments, and insertion identities for two involutions. They do not establish the infinite-volume claims.

## Periodic De Gregorio regularity

Read the [single-zero proof](../results/de-gregorio-circle/PROOF.md) and [two-arc proof](../results/de-gregorio-circle/ARCS.md) with the [source and sign checks](../results/de-gregorio-circle/AUDIT.md). Check the pressure coefficient after the time change, the mixed terms for signed tails, and the arc correction on either side of the upward transition. Neither written argument relies on computation.

## Local stability of the Gaussian tetrahedron

Run `python3 results/standard-simplex/check_tetrahedron.py` for the rational estimates and finite identities. The [audit](../results/standard-simplex/AUDIT.md) separates those checks from the [analytic proof](../results/standard-simplex/TETRAHEDRAL_STABILITY.md). The analytic proof and [voting transfer](../results/standard-simplex/FOUR_VOTE.md) are local results with an [internal mathematical review](https://github.com/1337isnot1337/solved-conjectures/pull/2475#issuecomment-7718462879) and no external refereeing or Lean verification.

## Frankl’s conjecture: conditional occupancy along induced paths

[Proof and audit](../results/frankl-conditional-path-occupancy/PROOF.md). Conditional bounds, uniform weighted limits and repeated bipartite strips with arbitrary within-color interfaces, plus an explicit counterexample to a claimed auxiliary heavy-column theorem. The unconditioned rare-vertex existence in this class is already known. Direct written audit only; no formal or independent verification.

## Stanley’s tree-isomorphism conjecture: joint core reconstruction

[Proof and audit](../results/stanley-joint-core-reconstruction/PROOF.md). Joint component weight/order recovery, colored degree and edge-sum recovery, and wedge tests for repeated internal weights. Direct audit, no independent review or formalization.

## Ryser’s Latin square conjecture

For the [many-character obstruction](../results/ryser-latin-square/) run the following component checks from the repository root.

```sh
python3 -I -B -O results/ryser-latin-square/check_many.py
python3 -I -B -O results/ryser-latin-square/check_phases.py
python3 -I -B -O results/ryser-latin-square/check_mixing.py
python3 -I -B -O results/ryser-latin-square/check_resilience.py
```

These check integer reserves, group block counts, phase averages, walk identities and switches. The [audit](../results/ryser-latin-square/many-audit.md) gives the limits of these tests. The proof is written and the conjecture remains open.

## Erdős Matching Conjecture: matroid basis families

[Matroid bases and covers](../results/erdos-matching-matroid-bases/). The written proofs cover matroid bases, thresholds of bounded total cost, Schubert matroid nonbases and unions of two tests. The unrestricted conjecture remains open. A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2470#issuecomment-7718646157) reviewed the arguments. No external refereeing or Lean verification. The [endpoint checker](../results/erdos-matching-matroid-bases/check_endpoints.py) compares the normalization with exact threshold counts. The [cover checker](../results/erdos-matching-matroid-bases/check_covers.py) optimizes the finite allocations of the total cost and checks both scope examples. The [chain checker](../results/erdos-matching-matroid-bases/check_nested.py) compares the transfer formulas to direct counts and tests disjointness for two arbitrary cores.

```sh
python3 -I -B -O results/erdos-matching-matroid-bases/check_endpoints.py
python3 -I -B -O results/erdos-matching-matroid-bases/check_covers.py
python3 -I -B -O results/erdos-matching-matroid-bases/check_nested.py
```

## Alon–Tarsi conjecture: fixed autotopism strata

[Proof and audit](../results/alon-tarsi-autotopism-signed-strata/PROOF.md). Structural parity and exact quotient counts for labeled symmetry strata only. No independent review or formalization.

## Kelly–Ulam reconstruction conjecture: non-main spectral width

[Proof and audit](../results/kelly-ulam-nonmain-spectral-width/PROOF.md). Spectral-width and walk-profile constraints turn balanced changes into isomorphic switches. Restricted without independent review or formalization.

## Linear arboricity conjecture: anchored independent blow-ups

[Proof and audit](../results/linear-arboricity-anchored-blowups/PROOF.md). Odd and even fiber constructions with a shared spare forest; restricted anchored templates only, with direct audit and no independent review or formalization.

## Berge’s strong path-partition conjecture: directed cographs

[Proof and audit](../results/berge-strong-directed-cographs/PROOF.md). An orthogonal coloring for each prescribed optimum on directed cographs. Direct written audit only; no independent review or formalization.

## Linial’s path-partition conjecture: joins and substitutions

[Proofs and audit](../results/linial-path-partition-join-closure/README.md). Exact bidirected joins and packing profiles; directed cographs and profile-based module replacement. Restricted partial proofs only, with direct written audit and no independent review or formalization.

## Gallai’s path decomposition conjecture: signed endpoint absorption

[Proof and audit](../results/gallai-uniform-independent-blowups/ENDPOINT-ABSORPTION.md). Exact signed slot allocation for fixed lifts and simultaneous Euler-tour sign balance. Restricted partial result only; no independent review or Lean work.

## Loebl–Komlós–Sós conjecture: high-degree cores

[Proofs and audit](../results/loebl-komlos-sos-high-degree-cores/README.md). Multiple rounds of leaf absorption, exact high-core boundary via Erdős–Sós rigidity, and a long-arm nonedge relay. Partial only; no independent mathematical review, Lean formalization, or priority claim.

## Gallai’s path decomposition conjecture: uniform independent blow-ups

[Proof and audit](../results/gallai-uniform-independent-blowups/PROOF.md). Check the lifted path seams, clean matching preservation, and distinct Hamilton-cycle cuts. Direct written self-audit only.

## Erdős–Turán additive basis conjecture

The Lean module [`ErdosTuranReflectedPatterns.lean`](../lean/Conjectures/ErdosTuranReflectedPatterns.lean) proves the reflected-patterns theorem and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-turan-additive-basis/FORMALIZATION.md). The [proof audit](../results/erdos-turan-additive-basis/AUDIT.md) checks the recursive contexts, finite description bounds and reflected patterns. The [example script](../results/erdos-turan-additive-basis/verify_finite_complexity.py) checks complementary sums in three grammars and the cut encodings for 32 read-once programs. The proofs are independent of the examples.

```sh
python3 -I -B -O results/erdos-turan-additive-basis/verify_finite_complexity.py
```

## Erdős–Szekeres convex polygon conjecture: ordered cluster profiles

The Lean module [`ErdosSzekeresClusterProfiles.lean`](../lean/Conjectures/ErdosSzekeresClusterProfiles.lean) proves the exact gluing formulas and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-szekeres-ordered-cluster-profiles/FORMALIZATION.md). [Proof and audit](../results/erdos-szekeres-ordered-cluster-profiles/PROOF.md). Check endpoint side assignment, neighbor tests for whole chains, mixed slope preservation, and the Baek–Balko binomial-tail transfer. Direct written self-audit only.

[Recursive sharp joint profile](../results/erdos-szekeres-ordered-cluster-profiles/RECURSIVE-SHARP-JOINT-PROFILE.md). Check the classical cutoff, superadditivity and two-endpoint correction in the binomial band. Direct written self-audit only.

[Quota bounds and equality](../results/erdos-szekeres-ordered-cluster-profiles/QUOTA-RIGIDITY.md). Sharp total and maximizing block profiles for supported convex quotients with minimum outward-chain sizes. Direct written audit only; no independent review or formal verification.

Check the [two-end count](../results/erdos-szekeres-ordered-cluster-profiles/ARBITRARY-SLOPES.md#4-comparing-the-masses) and [minimality arguments](../results/erdos-szekeres-ordered-cluster-profiles/WEIGHTED-OBSTRUCTIONS.md) against the [review](../results/erdos-szekeres-ordered-cluster-profiles/SLOPE-AUDIT.md). To verify the 12-point example and 160,190 saturated pairs through capacity 128 run

```sh
python3 -I -B results/erdos-szekeres-ordered-cluster-profiles/check_slopes.py
```

The finite examples support the written proof. They give no asymptotic cutoff.

## Strict illumination from a nearly cubical projection

[Strict illumination from a nearly cubical projection](../results/illumination-smooth-planar-products/CUBICAL-PROJECTIONS.md). Check the steep directions at collapsed fibers, the largest endpoint slope including the infinite case, the perturbation at each tied neighbor and the two opposite supporting planes. Reverse both edge and height before comparing slopes. The stability step uses compactness and the near-cube theorem of Livshyts and Tikhomirov. A [second worker](https://github.com/1337isnot1337/solved-conjectures/pull/2469#issuecomment-7718418283) checked the projection argument.

## Illumination conjecture: mixed smooth products

[Proof and audit](../results/illumination-smooth-planar-products/PROOF.md). Check the support slices, cyclic determinant parity, cyclic-window spacing, and strict-margin extension. Direct written self-audit only.

[Fractional product rates and angle-scheme limits](../results/illumination-smooth-planar-products/FRACTIONAL-PRODUCT-RATES.md). Check fractional slicing and rounding, Hausdorff stability, and the odd-dimensional fixed-angle obstruction. Direct written self-audit only.

## Gyárfás–Lehel tree packing conjecture: nested-label recognition

[Proof and audit](../results/gyarfas-lehel-nested-label-packing/PROOF.md). Check rank insertion across edge differences, the parity condition on triples, and both spine directions in the obstruction. Direct written self-audit only.

[Double brooms, spiders, and rooted switches](../results/gyarfas-lehel-nested-label-packing/LARGEST-DOUBLE-BROOMS-AND-SPIDERS.md). Check donor-interval endpoints, simultaneous two-edge swaps, root-label parity, and distinct pivots. Direct written self-audit only.

## Woodall’s conjecture: balanced single-sink interfaces

[Proof and audit](../results/woodall-balanced-sink-interfaces/PROOF.md). Check cuts after capping, equality of incoming and outgoing cap color sets, and removal of the port sink from a missing-color shore. Direct written self-audit only.

## Cereceda’s conjecture: weighted recoloring fibers

[Proof and audit](../results/cereceda-weighted-recoloring-fibers/PROOF.md). Check price marginals, consistency across bags, legal synchronization, and the cyclic precedence obstruction. Direct written self-audit only; no independent review.

[Chordal substitution theorem](../results/cereceda-weighted-recoloring-fibers/CHORDAL-SUBSTITUTION.md). Check separate endpoint compressions, fixed token counts, global spare reconciliation, and strict chromatic decrease. Direct written self-audit only.

## Vizing’s domination conjecture: representative-cross projections

[Written proof and audit](../results/vizing-representative-projections/PROOF.md). Check witness retention, macro-cell occupancies, binary sign conditions, and the explicit Aliabadi–Krop 2/3 premise. No independent review.

## Reed’s ω, Δ, χ conjecture: substitution surplus

The [written review](../results/reed-chromatic-substitution-surplus/SUBSTITUTION-AUDIT.md) checks the supporting matrix, stable-set swaps, lattice rounding, exceptional colors and the state bound for the [explicit order cutoff](../results/reed-chromatic-substitution-surplus/cutoff.md). It includes a reproducible finite check on the graph atlas through seven vertices. The proofs use no enumeration. For the [earlier result](../results/reed-chromatic-substitution-surplus/PROOF.md) check the palette comparison, complement matching, module numerators and rounding.

## Lovász’s Hamiltonian path conjecture: alternating endpoint lifts

[Written proof and audit](../results/lovasz-alternating-endpoint-lifts/PROOF.md). Check semiregular path lifting, color-preserving subgroup splices, index-two path transfer, and the cyclic controller obstruction. No computation or independent review. The [voltage interface criterion](../results/lovasz-alternating-endpoint-lifts/VOLTAGE-INTERFACE-CAPACITY.md) gives the exact slot budget for merging a fixed abelian quotient-cycle lift by stock switches. The [two-stage lift](../results/lovasz-alternating-endpoint-lifts/TWO-STAGE-LIFT.md) uses repeated interfaces to repair zero voltage after passing to the subgroup of shared directions. The [odd-controller obstruction](../results/lovasz-alternating-endpoint-lifts/ODD-CONTROLLER-OBSTRUCTION.md) gives infinite Hamiltonian vertex-transitive families where the all-spoke path or monotone stock-switch method fails. The [one-cut phase criterion](../results/lovasz-alternating-endpoint-lifts/ONE-CUT-PHASE-PATH.md) supplies a separate path strategy and characterizes exactly when it can use a fixed stock 2-factor. For the [large neighbor orbit theorem](../results/lovasz-alternating-endpoint-lifts/LARGE-SUBORBITS.md), check the thin tree cut bound on the double cover, the affine matchings, the conditional switching count and the two-sided allocations. See the [author audit](../results/lovasz-alternating-endpoint-lifts/SUBORBIT-AUDIT.md).

## Square-lattice connective constant

[Box proof](../results/square-lattice-saw/) · [Locality](../results/square-lattice-saw/LOCALITY.md) · [Sources and audit](../results/square-lattice-saw/SOURCES.md)

Run `python3 -I -B results/square-lattice-saw/check.py` to check perpendicular gluing, random grid cuts and the first lower endpoint by exact enumeration. The all-width inequalities use the written argument. The exact value remains open.

## Aharoni–Berger conjecture: two-pattern cycle blocks

[Written proof and audit](../results/aharoni-berger-cycle-blocks/PROOF.md). Check the leaf deletion invariant, local one-spare packing, the residual capacitated Hall inequality, and the attribution to Ma et al. for the all-present perfect-block case. No computation or independent review. The [one-hole theorem](../results/aharoni-berger-cycle-blocks/ONE-HOLE-PATTERNS.md) allows a missing edge in each offered alternating pattern. The [cactus-pivot theorem](../results/aharoni-berger-cycle-blocks/CACTUS-PIVOT-BUDGETS.md) handles arbitrary cycle slices under explicit loss budgets, and the [feedback-edge certificate](../results/aharoni-berger-cycle-blocks/FEEDBACK-THREAT-MATCHINGS.md) applies to general supports but fails on a positive dense family. [Certificate recognition](../results/aharoni-berger-cycle-blocks/PIVOT-RECOGNITION.md) is NP-complete on disjoint 6-cycles and reduces to 2-SAT on disjoint 4-cycles. The [modular Hall reduction](../results/aharoni-berger-cycle-blocks/MODULAR-NEAR-PERFECT.md) assembles verified near-perfect local packings across arbitrarily many cycle blocks.

## Rota’s basis conjecture: prescribed blocks

The Lean module [`RotaFlagBlockTilings.lean`](../lean/Conjectures/RotaFlagBlockTilings.lean) proves the prescribed-block criterion and the flag transfer, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/rota-flag-block-tilings/FORMALIZATION.md). The [written proof](../results/rota-flag-block-tilings/PROOF.md) uses capacitated Hall, an exact adverse instance for the degree criterion, and contraction along a common flag. The original written argument received a self-check. [Irregular block factors](../results/rota-flag-block-tilings/IRREGULAR-BLOCKS.md) remove rank divisibility in the stated local setting, and [multiplicity transfer](../results/rota-flag-block-tilings/MULTIPLICITY-TRANSFER.md) combines exact local repeated-copy arrangements. The [last-row cofactor transfer](../results/rota-flag-block-tilings/UNRESTRICTED-LAST-ROW.md) and the [matroid witness transfer](../results/rota-flag-block-tilings/MATROID-WITNESSES.md) cover noncoset schedules with stated local completion data. [Grade switches](../results/rota-flag-block-tilings/GRADE-SWITCH-CYCLES.md), the [two-row cycle coefficient](../results/rota-flag-block-tilings/TWO-LATE-CYCLE-COEFFICIENT.md), the [one-sided sign formula](../results/rota-flag-block-tilings/ONE-SIDED-SIGNED-COEFFICIENT.md), and [paired-factor tests](../results/rota-flag-block-tilings/PAIRED-FACTOR-SIGNS.md) characterize aspects of the frozen alternating certificate. The [small-cut formula](../results/rota-flag-block-tilings/SIGNED-SMALL-CUTS.md) gives odd-shore cancellation, exact two-edge splicing, and connected nonzero masks at the stated already-known block-sum ranks.

The [supplement review](../results/rota-flag-block-tilings/REPAIR-AUDIT.md) checks the cost of exchanges, rounding, completion on prescribed cycles and a Hall repair. Run `python3 -I -B results/rota-flag-block-tilings/check_repair.py` for [2,885 exact budget checks](../results/rota-flag-block-tilings/check_repair.py) on 37 cuts. Run `python3 -B results/rota-flag-block-tilings/check_two_rows.py` for [the Hall example, 96 ternary placements and two sets of 128 Vámos trials](../results/rota-flag-block-tilings/check_two_rows.py). These are finite illustrations of the written proofs.

## Signed sets with heterogeneous and biased labels

[Support-dependent modal labels](../results/borg-signed-set-strictness/SUPPORT-DEPENDENT-MODES.md) extend strictness, and the [higher-intersection template theorem](../results/borg-signed-set-strictness/HIGHER-INTERSECTION-TEMPLATES.md) treats only one complete-intersection trace template at a time. Both supplements are written only.

See the [priority correction](../results/borg-signed-set-strictness/AUDIT.md) for the common alphabet. In the [heterogeneous extension](../results/borg-signed-set-strictness/HETEROGENEOUS.md), check the order inside each block when exchanging the blocks. For [biased labels](../results/borg-signed-set-strictness/WEIGHTED-PRODUCT-LABELS.md), check the one-half cap and the equality conditions when reversing a compression.

### Chvátal outerplanar support

[Written proof](../results/chvatal-toughness/OUTERPLANAR-SUPPORT.md) and [replay](../results/chvatal-toughness/check_outerplanar_support.py) (244 literal tests) distinguish outerplanar support from outerplanarity of the original graph. No resolution or independent review.

### Chvátal outerplanar support

[Written proof](../results/chvatal-toughness/OUTERPLANAR-SUPPORT.md) and [replay](../results/chvatal-toughness/check_outerplanar_support.py) (244 literal tests) distinguish outerplanar support from outerplanarity of the original graph. No resolution or independent review.

### Chvátal bounded-rank separators

[Rank-two proof](../results/chvatal-toughness/BOUNDED-QUOTIENT-TREES.md) and [replay](../results/chvatal-toughness/check_bounded_quotient.py) (432 cut comparisons, 78 positive lifts) verify the quotient cut model. [Bounded-rank proof](../results/chvatal-toughness/BOUNDED-RANK.md) and [replay](../results/chvatal-toughness/check_bounded_rank.py) cover 280 label checks and 180 split-cut inequalities. These are written restricted results, with no independent review.

### Chvátal pruned expander cores

The [finite replay](../results/chvatal-toughness/check_pruned_expander_core.py) checks deficit and switches; a [second replay](../results/chvatal-toughness/check_clique_boundary_compression.py) checks exact outside-boundary counts and torso cuts. Neither substitutes for the written arguments.

### Chvátal physical receivers and universal cores

[Dense receiver proof](../results/chvatal-toughness/DENSE-RECEIVERS.md) and [exact replay](../results/chvatal-toughness/check_dense_receivers.py) cover 900 prescribed covers, 585 noncomplete. [Universal core proof](../results/chvatal-toughness/UNIVERSAL-CORE.md) gives a separate rank-free sufficient condition. Direct written self-audit only.

### Chvátal simultaneous sparse cores

The [finite replay](../results/chvatal-toughness/check_simultaneous_sparse_cores.py) checks torso cuts, repeated ports and the independent-start accounting. It does not replace the linkage or expander arguments.

### Chvátal flexible excursions and matched blocks

The [excursion replay](../results/chvatal-toughness/check_flexible_excursion_routing.py) checks the adaptive budget and cyclic reassembly. The [cover replay](../results/chvatal-toughness/check_matched_expander_blocks.py) checks cut repair and conflict explosions. Neither replaces the written proofs.

### Chvátal separator signature circuits

The [literal replay](../results/chvatal-toughness/check_separator_signature_circuits.py) checks exact signature decisions, matching bundles, rainbow reserves, and universal-port degrees. It supplements the written proof.

### Chvátal independent and tight cuts

Run python3 with the [independent-cut replay](../results/chvatal-toughness/check_independent_cut.py) to compare 2,550 separator-cut and partition models and 800 literal Hamilton-cycle and Euler-quotient models. The [written independent-cut proof](../results/chvatal-toughness/INDEPENDENT-CUT-HYPERTREES.md) uses the Frank–Király–Kriesell packing theorem and Hall's theorem; neither the replay nor the [written suppression obstruction](../results/chvatal-toughness/TIGHT-CUT-SUPPRESSION.md) resolves the unrestricted conjecture.


## Integral separator stitching

[Written proof](../results/chvatal-toughness/SEPARATOR-ATTACHMENTS.md) compares a min-cut with the real vertex cut and uses matching-preserving closure. Run `python3 -B results/chvatal-toughness/check_separator_attachments.py` for 1,600 direct assignment comparisons. The [written rotation audit](../results/chvatal-toughness/ROTATION-MATCHING-CLOSURE.md) checks immutable initial path edges and slot accounting separately. Run `python3 -B results/chvatal-toughness/check_rotation_matching.py` for the 500-graph, 737-state replay. No independent review or Lean verification.

## Chvátal port substitution

[Written proof and audit](../results/chvatal-toughness/PROOF.md). Replay with `python3 -B results/chvatal-toughness/check_port_substitution.py` to compare 645 exact cut classifications. Check separately the isolated-index contribution and the Euler-circuit lifting proof. The [Hall padding supplement](../results/chvatal-toughness/HALL-PADDING.md) checks prescribed visit counts; run `python3 -B results/chvatal-toughness/check_hall_padding.py`. The [split-graph exact-walk proof](../results/chvatal-toughness/EXACT-SPLIT-WALKS.md) has a separate replay `python3 -B results/chvatal-toughness/check_exact_spider.py`. [Tree completion](../results/chvatal-toughness/TUTTE-PADDING.md) uses a projected Tutte criterion; run `python3 -B results/chvatal-toughness/check_tutte_padding.py` for 5,721 direct clone-matching comparisons. No independent review or Lean verification.

## 1/3–2/3 conjecture: comparison windows

[Written proof and audit](../results/one-third-two-thirds/PROOF.md). Check the ideal-order reset injection, the forward and backward coupling margins, the local description of feasible boundary ideals, and the finite-state characterization. For the [rank-one refinement](../results/one-third-two-thirds/RANK-ONE-BOUNDARY.md), check the product count over nested ideals. For the [one-sided limit](../results/one-third-two-thirds/ONE-SIDED-LIMIT.md), check the uniform backward comparison and connected-prefix extraction. For the [chain-star criterion](../results/one-third-two-thirds/CHAIN-STAR-SEAM.md), check the exact prefix insertion count and the discrete crossing-probability sweep. In the [golden upgrade](../results/one-third-two-thirds/GOLDEN-CHAIN-STAR.md), check the adaptive branch masses. In the [seam-chain theorem](../results/one-third-two-thirds/SEAM-CHAINS.md), check the bridge orientation, transfer weights, and disjoint swap bijection. Check the [two-chain transfer](../results/one-third-two-thirds/TWO-CHAIN-INTERFACE.md) by its exposed prefix and suffix count, the [association theorem](../results/one-third-two-thirds/INTERFACE-FKG.md) by the lattice weight identity, and the [crossing obstruction](../results/one-third-two-thirds/CROSSING-OBSTRUCTION.md) by its five exact weighted orders. Supplemental finite replay is linked, not a premise. No computation is a premise and no independent review or Lean formalization is claimed. Check the [threshold tests](../results/one-third-two-thirds/INTERFACE-THRESHOLD-GOLD.md) by the branch masses, weighted swap, and exposed-chain sweep. The [survival-weighted sweep](../results/one-third-two-thirds/SURVIVAL-WEIGHTED-SWEEP.md) bounds late jumps, the [exact reinsertion count](../results/one-third-two-thirds/INTERFACE-EXACT-JUMP.md) gives a two-sided test, and [survival log-concavity](../results/one-third-two-thirds/SURVIVAL-LOG-CONCAVITY.md) constrains realizable weights. A [rank sweep](../results/one-third-two-thirds/INTERFACE-RANK-SWEEP.md) bounds the pooled no-crossing tail.

[One-deletion final planar audit](../results/erdos-gyarfas-abelian-covers/SIX-SINGLETONS-SIX-SHORT-PLANAR-ONE-DELETION-FINAL.md) checks all four-interleaver virtual face words and the forced short extensions.
## List Edge-Coloring: balanced kernel-orientation barrier

[Written proof and audit](../results/list-edge-coloring/PROOF.md). Check the centered local ranks, the directed odd-cycle obstruction, and the source-cut slack bound. [Absorbing bands](../results/list-edge-coloring/ABSORBING-BANDS.md): check the outdegree counts, the two-part kernel construction and the bipartite quotas. [Prefix slack](../results/list-edge-coloring/PREFIX-SLACK.md) uses the no-incoming-arc condition across every topological prefix. Direct self-audit only; no independent review or Lean formalization.

## Hajós cycle decomposition: routed even cuts

[Written proof and audit](../results/hajos-cycle-decomposition/PROOF.md). Check the weighted floor bound, spare pair repair, the hub cut capacity, and disjointness of all insertions in one cycle. No independent review or Lean formalization.

## Tutte 3-flow terminal pairing and residual cuts

[Written proof and audit](../results/tutte-three-flow/PROOF.md). Check the virtual Eulerian matching, the phase-cut max-flow equivalence, the low-support and acyclic-incidence algorithms, and the girth obstruction. Direct self-audit only; no independent review or Lean verification. The [hardness boundary](../results/tutte-three-flow/ALIGNED-COMPLETION-HARDNESS.md) applies only to the fixed-routing problem, even when a general 3-flow is given.

## Berge–Fulkerson parity-switch forests

The Lean module [`BergeFulkersonForest.lean`](../lean/Conjectures/BergeFulkersonForest.lean) proves the forest criterion and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/berge-fulkerson/FORMALIZATION.md). [Written proof and audit](../results/berge-fulkerson/PROOF.md). Check that switches reuse no copies, incidence is acyclic, and each component has even odd-cycle parity. Verify the two-color preprocessing equations and the scope of the rectangle cost reduction. Direct self-audit only. [Port matching](../results/berge-fulkerson/PORT-MATCHING.md) handles alternative rectangles. [Optional multiway switches](../results/berge-fulkerson/SWITCH-FOREST-OPTIMIZATION.md) have an exact parity-aware optimization on a supplied forest. [Pentad projections](../results/berge-fulkerson/PENTAD-DEFECTS.md) give the even-defect invariant and complementary-factor path pairings for a supplied cover. [Symplectic flow](../results/berge-fulkerson/SYMPLECTIC-FLOW.md) gives the prescribed-flow test and a full-span structural criterion. [Cycle completion](../results/berge-fulkerson/CYCLE-COMPLETION.md) gives exact prefix tests and a supplemental exhaustive comparison on 1,024 generated inputs.

[Universal boundary replacement](../results/berge-fulkerson/UNIVERSAL-BOUNDARY.md). An eight-vertex four-port network gives exact parity-preserving cubic replacements at arbitrary arity. Direct written audit only; no independent review or formal verification.

For [prescribed-pair extension](../results/berge-fulkerson/PRESCRIBED-PAIR.md), the [written review](../results/berge-fulkerson/PRESCRIBED-PAIR-AUDIT.md) checks the Euler circuit encoding, auxiliary girth, explicit three-edge-coloring and cyclic cut bounds. The auxiliary orders depend only on the fixed threshold. No computation is required.

## Tuza's shared-edge interface criterion

[Written proof and audit](../results/tuza-conjecture/PROOF.md). Check the exact packing objective over disjoint port sets, the Edmonds rank cut and contraction, and the case where all three edges of a triangle interface are active. The [mixed extension](../results/tuza-conjecture/MIXED-INTERFACE-GAINS.md) checks rank compatibility after buying a signature cover. The [anti-Gallai proof](../results/tuza-conjecture/CLAW-FREE-ANTI-GALLAI.md) includes polynomial packing and cover certificates. Self-audited; no independent review or Lean verification.

New to the repository? Complete the [setup and local smoke tests](setup.md) first.
Run the result-specific commands below from the repository root; their additional
dependencies and proof scope are separate from the site checks.


[Marked simple planar brace exclusion](../results/erdos-gyarfas-abelian-covers/TWO-ONE-ONE-ONE-ONE-FOUR-DECAGONS.md) is a self-audited written partial. Its proof uses the face-incidence and perimeter constraints; no independent review or Lean verification is claimed.


[Marked tight-leaf and triple exclusions](../results/erdos-gyarfas-abelian-covers/TWO-ONE-ONE-ONE-ONE-CLEAN-TIGHT-LEAVES.md) is written, with the explicit cap and matching transfer arguments. No independent review or Lean verification is claimed.

## Caccetta–Häggkvist deficient-vertex equality

[Written proof and audit](../results/caccetta-haggkvist/PROOF.md) and [cyclic-core supplement](../results/caccetta-haggkvist/CYCLE-CORES.md). Check the weighted second-neighborhood equalities, the source-cycle weight sum and the degree count around a putative four-vertex support. Direct written self-audit only; no independent review. The Lean module [`CaccettaHaggkvistPartial.lean`](../lean/Conjectures/CaccettaHaggkvistPartial.lean) proves the headline theorem and its extension from Seymour’s second-neighbourhood theorem as an explicit hypothesis and is part of the `scripts/verify_lean.sh` package gate; see the [formalization scope](../results/caccetta-haggkvist/FORMALIZATION.md).

[Abelian cyclic layers](../results/caccetta-haggkvist/ABELIAN-CYCLIC-LAYERS.md). Check the orbit lift, Kneser quotient and period saturation, integer lap bound, and projection. No independent mathematical review.

[Nonabelian layers and equality cases](../results/caccetta-haggkvist/NONABELIAN-LAYERS-AND-EQUALITY.md). Check product periods, exact nonnormal coset return lifting, and the equality defect identity. Direct written self-audit only.

For the [in-neighborhood and descent arguments](../results/caccetta-haggkvist/INCOMING-AUDIT.md), run `python3 -I -B results/caccetta-haggkvist/check_deficient_intervals.py` and `python3 -I -B results/caccetta-haggkvist/check_cyclic_descent.py`. The [interval](../results/caccetta-haggkvist/check_deficient_intervals.py) and [support](../results/caccetta-haggkvist/check_cyclic_descent.py) checks test the recurrence through length 101 and the attachment, gap and displacement bounds at orders 4, 7, 10 and 13. The proofs apply to arbitrary orders under their stated hypotheses.

New to the repository? Complete the [setup and local smoke tests](setup.md) first.
Run the result-specific commands below from the repository root; their additional
dependencies and proof scope are separate from the site checks.


[Marked simple planar brace exclusion](../results/erdos-gyarfas-abelian-covers/TWO-ONE-ONE-ONE-ONE-FOUR-DECAGONS.md) is a self-audited written partial. Its proof uses the face-incidence and perimeter constraints; no independent review or Lean verification is claimed.


[Marked tight-leaf and triple exclusions](../results/erdos-gyarfas-abelian-covers/TWO-ONE-ONE-ONE-ONE-CLEAN-TIGHT-LEAVES.md) is written, with the explicit cap and matching transfer arguments. No independent review or Lean verification is claimed.

New to the repository? Complete the [setup and local smoke tests](setup.md) first.
Run the result-specific commands below from the repository root; their additional
dependencies and proof scope are separate from the site checks.


[Marked simple planar brace exclusion](../results/erdos-gyarfas-abelian-covers/TWO-ONE-ONE-ONE-ONE-FOUR-DECAGONS.md) is a self-audited written partial. Its proof uses the face-incidence and perimeter constraints; no independent review or Lean verification is claimed.


[Marked tight-leaf and triple exclusions](../results/erdos-gyarfas-abelian-covers/TWO-ONE-ONE-ONE-ONE-CLEAN-TIGHT-LEAVES.md) is written, with the explicit cap and matching transfer arguments. No independent review or Lean verification is claimed.

## Erdős’s primitive sets at prescribed scales

Run `python3 results/erdos-primitive-sequence/check_transport.py` for the matching and averaging identities and `python3 results/erdos-primitive-sequence/check_divisors.py` for the second moment and nested cutoffs. Run `python3 results/erdos-primitive-sequence/check_intervals.py` for the [interval theorem](../results/erdos-primitive-sequence/intervals.md) identities. All three scripts use only the standard library. The [counting theorem](../results/erdos-primitive-sequence/counting-test.md) and [transport proof](../results/erdos-primitive-sequence/transport.md) are mathematical arguments. The [audit](../results/erdos-primitive-sequence/REVIEW.md) gives the exact scope and limitations of these checks.

## Erdős–Ruzsa prime covers and sparse Jacobsthal gaps

The [written argument](../results/erdos-ruzsa-prime-covers/missing-primes.md) gives the uniform error estimates used in the [covering and gap bounds](../results/erdos-ruzsa-prime-covers/sparse-gaps.md). For the exact filling, Selberg and probability identities run the standard-library check from the repository root.

```bash
python3 results/erdos-ruzsa-prime-covers/check_missing.py
```

The [audit](../results/erdos-ruzsa-prime-covers/missing-primes-audit.md) separates the analytic argument from the finite examples.

## Holroyd–Talbot and unanchored double partitions

The Lean module [`HolroydTalbotDoublePartitions.lean`](../lean/Conjectures/HolroydTalbotDoublePartitions.lean) and its submodules prove the strict weighted star theorem, the independent-trace inequality and the signed-lift theorems. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/holroyd-talbot/FORMALIZATION.md). The [near-extremal obstruction](../results/holroyd-talbot/NEAR-EXTREMAL-TRACE-OBSTRUCTION.md) and [recognition theorem](../results/holroyd-talbot/TRACE-RECOGNITION.md) delimit the independent-trace hypothesis. The [signed-lift equality theorem](../results/holroyd-talbot/SIGNED-LIFT-RIGIDITY.md) classifies maximizers when the unsigned base is EKR. Check the four witnesses, exact exclusions, literal choices, and the antipodal projection argument. No computation is a premise.

The [audit](../results/holroyd-talbot/trace-review.md) describes the finite tests of the cyclic inequalities, exact available sets, balanced profiles and separator merges. Run both scripts with Python 3.12 from the repository root.

```sh
python3 results/holroyd-talbot/check_double_partitions.py
python3 results/holroyd-talbot/check_clique_trees.py
```

The general arguments are written proofs. The checks use only the standard library.

## Ulam decompositions of two odd-uniform hypergraphs

The [odd-uniform bounds](../lean/Conjectures/UlamOddResult.lean) give the partition and common-piece orders for two systems of each fixed odd uniformity at least five. The shared check runs through `scripts/verify_lean.sh`. See the [proof and checks](../results/ulam-odd-decompositions/README.md).

Run `python3 results/ulam-odd-decompositions/check.py` to check the switching inequality and the mean over small maps with replacement, and to test polynomial blocks over two prime fields. The [alignment lemma](../results/ulam-odd-decompositions/alignment.md) and [reduction](../results/ulam-odd-decompositions/reduction.md) give the asymptotic argument. [Scope and checks](../results/ulam-odd-decompositions/sources.md)

## Typical deletion orders in translatable semigroups

The Lean module [`GrekosGroupOrders.lean`](../lean/Conjectures/GrekosGroupOrders.lean) proves the upper bound in every infinite abelian group and the equality under the hypotheses of the symmetric construction; it is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/grekos-group-orders/FORMALIZATION.md). Run `python3 -I -B results/grekos-group-orders/check.py` for 477 marked omissions in the [symmetric construction](../results/grekos-group-orders/proof.md). Run `python3 -I -B results/grekos-group-orders/check_vector.py` for the length inequalities in the collision lemma and `python3 -I -B results/grekos-group-orders/check_sharp.py` for finite stages, unequal-length collisions and omissions in the [prime-field construction](../results/grekos-group-orders/sharp.md). Run `python3 -I -B results/grekos-group-orders/check_sets.py` for the [quotient counterexample](../results/grekos-group-orders/sets.md#the-quotient-lift-at-fixed-order) and small instances of the [coefficient bound](../results/grekos-group-orders/bounded.md#an-estimate-on-coefficient-vectors). Run `python3 -I -B results/grekos-group-orders/check_faces.py` for finite tests of the [ordered-group estimate](../results/grekos-group-orders/faces.md#across-the-face), [height intervals](../results/grekos-group-orders/boundary.md) and conversion from modular lists. The [review](../results/grekos-group-orders/REVIEW.md) gives the scope of the checks.

## Gyárfás–Riasanovsky–Sherman-Bennett’s one-intersection question

Run `python3 results/gyarfas-one-intersection/check.py` to construct the 40-vertex example, check its one-intersection coloring and three-clique, and count proper three-colorings by blocks. The count is zero on ten blocks. The [general proof](../results/gyarfas-one-intersection/PROOF.md) and [star classification](../results/gyarfas-one-intersection/STARS.md) are independent of this [finite check](../results/gyarfas-one-intersection/AUDIT.md).

## Unrestricted fast Johnson–Lindenstrauss embeddings

Run `python3 -I -O -B results/fast-johnson-lindenstrauss/check.py` for exact checks of the numerical inequalities, exponent changes and the recombination and energy of two small circuit decompositions. The [audit](../results/fast-johnson-lindenstrauss/audit.md) separates these tests from the [uniform submatrix estimate](../results/fast-johnson-lindenstrauss/power.md) and the [probability proof](../results/fast-johnson-lindenstrauss/embedding.md).

The [Lean checks](verification/shared-lean-20261218.md#fastjlmain) cover the submatrix estimate, the full embedding and its restricted isometry consequence, including the arithmetic cost per vector.

## Unavoidable hypergraphs in the dense range

The [Lean proof](../lean/Conjectures/UnavoidableDense.lean) is included in `scripts/verify_lean.sh`. See the [verified statement and checks](../results/unavoidable-hypergraphs/README.md#lean-verification).

Run `python3 results/unavoidable-hypergraphs/check.py` to test the [ordering inequality](../results/unavoidable-hypergraphs/ordering.md) on small integer tables and mixtures in larger dimensions. The [embedding](../results/unavoidable-hypergraphs/embedding.md) and [source audit](../results/unavoidable-hypergraphs/sources.md) give the proof and its scope. Run `python3 results/unavoidable-hypergraphs/sparse_check.py` to test the [one-centre ordering](../results/unavoidable-hypergraphs/sparse.md) in part of the adjacent interval. Run `python3 results/unavoidable-hypergraphs/interval_check.py` for the [two transitions](../results/unavoidable-hypergraphs/interval.md) over the whole interval in large uniformity. Use `python3 results/unavoidable-hypergraphs/middle_check.py` to test the [shorter blocks](../results/unavoidable-hypergraphs/middle.md). For the [seven-position lemmas](../results/unavoidable-hypergraphs/seven.md) in the cases of uniformities nine and ten, each solver must also return `210 unsat` for each of four cases.

For the [seven-uniform estimate](../results/unavoidable-hypergraphs/uniform-seven.md) and the [remaining phases in eight](../results/unavoidable-hypergraphs/eight-finish.md), `branch_check.py` directly tests all interval inequalities on samples. Both solvers must report `unsat` in each of two [initial cases](../results/unavoidable-hypergraphs/seven-start.md) with 21 trial pairs each, four [terminal cases](../results/unavoidable-hypergraphs/seven-finish.md) with 198, 690, 60 and 180 orders, and the [pair case in eight](../results/unavoidable-hypergraphs/eight-pair.md) with 180 orders.

For the [first interval](../results/unavoidable-hypergraphs/first.md), [uniformity five](../results/unavoidable-hypergraphs/five.md) and the [entropy formula](../results/unavoidable-hypergraphs/entropy.md), use the first two commands below as supplementary checks. The [six-uniform lower bound](../results/unavoidable-hypergraphs/six.md) relies on a linear real arithmetic lemma. Run both encodings of its negation. Each must report `180 unsat`. cvc5 also checks its proof internally.

```sh
python3 results/unavoidable-hypergraphs/first_check.py
python3 results/unavoidable-hypergraphs/entropy_check.py
python3 results/unavoidable-hypergraphs/branch_check.py
python3 -m pip install z3-solver==5.5.0.0 cvc5==1.5.0
python3 results/unavoidable-hypergraphs/six_order.py z3
python3 results/unavoidable-hypergraphs/six_order.py cvc5
python3 results/unavoidable-hypergraphs/seven_order.py z3
python3 results/unavoidable-hypergraphs/seven_order.py cvc5
python3 results/unavoidable-hypergraphs/seven_start.py z3
python3 results/unavoidable-hypergraphs/seven_start.py cvc5
python3 results/unavoidable-hypergraphs/seven_finish.py z3
python3 results/unavoidable-hypergraphs/seven_finish.py cvc5
python3 results/unavoidable-hypergraphs/eight_pair.py z3
python3 results/unavoidable-hypergraphs/eight_pair.py cvc5
```

## Clique partition ratio

The [full Lean proof](../lean/Conjectures/ErdosFaudreeOrdmanFinal.lean) is part of the `scripts/verify_lean.sh` package gate. The Python checks below apply to the written argument. See the [formalization scope](../results/erdos-faudree-ordman-clique-ratio/FORMALIZATION.md). For the [Erdős–Faudree–Ordman theorem](../results/erdos-faudree-ordman-clique-ratio/PROOF.md) use Python 3.12 with assertions enabled. On Ubuntu 24.04 install `libcdd-tools` for `cddexec_gmp`. The floating-point `cddexec` binary does not give the required rational enumeration.

```sh
python3 -m pip install numpy==2.5.5 scipy==1.18.1 highspy==1.16.1
python3 results/erdos-faudree-ordman-clique-ratio/verify.py
```

The [combined verifier](../results/erdos-faudree-ordman-clique-ratio/verify.py) runs the star and four-cycle certificates, the packing and slope inequalities, the stationary and neighborhood tests for four to six covers, and finally the three-cover simplex subdivision. It also cross-checks the rectangle estimate on small arrays. The numerical solvers propose coefficients. Rational or integer tests decide acceptance, and the four-cycle enumeration uses GMP cddlib. Subdivision counts may vary with solver choices. The [self-review](../results/erdos-faudree-ordman-clique-ratio/REVIEW.md) records the scope of the computational steps.

## Verifying rainbow disjoint triangles

The [proof](../results/erdos-tuza-rainbow-triangles/proof.md) uses exact computer assistance. Run Python 3 with assertions enabled and compile the six-point checker with C++17 and the Boost.Multiprecision headers. No numerical solver is required.

```sh
d=results/erdos-tuza-rainbow-triangles
python3 "$d/connected_palette_orbits.py"
python3 "$d/verify_star_leaf_A.py"
python3 "$d/verify_five_palette_certificate.py"
curl -fsSL -o /tmp/erdos-tuza-six-weights.tar.gz \
  https://github.com/1337isnot1337/solved-conjectures/releases/download/repo-archives-2026-12-15/erdos-tuza-six-weights.tar.gz
echo "898fd531cb21b2acc1bd2083d312a45bc72d13db7b0c1b2278a5950a7cd8a96c  /tmp/erdos-tuza-six-weights.tar.gz" | sha256sum -c -
tar -xzf /tmp/erdos-tuza-six-weights.tar.gz -C /tmp
c++ -O2 -std=c++17 "$d/check_six.cpp" -o /tmp/check-erdos-tuza-six
/tmp/check-erdos-tuza-six < "/tmp/$d/six-weights.txt"
```

Expect four link-family orbits. The four-point minimum is 16. The five-point minimum is 72 for the original family and the penalty is 699,516 per triangle of one extra palette. The six-point checker covers 3,329,856 labeled roots and checks 3,901,025 extensions of their representatives. See the [verification receipt](../results/erdos-tuza-rainbow-triangles/audit.md#verification-receipt) for scope and counts.

For the [Cayley supplement](research-results/erdos-tuza-rainbow-triangles/all-cayley.md), also run `python3 docs/research-results/erdos-tuza-rainbow-triangles/palettes.py`, `python3 docs/research-results/erdos-tuza-rainbow-triangles/four_vertex.py` and `python3 docs/research-results/erdos-tuza-rainbow-triangles/check_progression.py`. The five-point check above is shared by both arguments.

## Proper h-conflict-free coloring

The [list bounds](../lean/Conjectures/PCFResult.lean) prove both conjectures by taking equal lists. The separate random quartic result has a written proof. The shared check runs through `scripts/verify_lean.sh`. See the [proof and checks](../results/proper-conflict-free-coloring/README.md).

Run `python3 -I -B results/proper-conflict-free-coloring/check.py` for exact small priority distributions, erasures of double collisions and checks of the two greedy completion rules. The mathematical proofs are the [partial coloring lemma](../results/proper-conflict-free-coloring/PROOF.md) and the [two deductions](../results/proper-conflict-free-coloring/APPLICATIONS.md). See the [source comparison and author audit](../results/proper-conflict-free-coloring/AUDIT.md).

For the [list extension](../results/proper-conflict-free-coloring/LIST.md) run `python3 -I -B results/proper-conflict-free-coloring/check_lists.py` to check savings in the first trial, singleton counts in disjoint blocks and survival under adaptive proposals. See the [list audit](../results/proper-conflict-free-coloring/LIST-AUDIT.md).

## Unavoidable hypergraphs near complete density

The Lean module [`UnavoidableNearComplete.lean`](../lean/Conjectures/UnavoidableNearComplete.lean) proves the two-sided estimate. See the [formalization scope](../results/unavoidable-near-complete/FORMALIZATION.md). Run `python3 results/unavoidable-near-complete/check.py` to test the [pair transfer and common-link inequality](../results/unavoidable-near-complete/proof.md) on small graphs and degree multisets. The [source audit](../results/unavoidable-near-complete/sources.md) explains the graph theorem used in the proof.

## Allen–Böttcher–Skokan–Sudakov’s triangle-free packing question (all orders)

The [all-orders theorem](../lean/Conjectures/ABSSResult.lean) gives packing at n ≥ C Dd/log(2 + min(D,d)) with the first graph triangle-free, the explicit large-order estimate and the [balanced bound](../lean/Conjectures/ABSSOuterEstimate.lean). The shared check runs through `scripts/verify_lean.sh`. See the [proof and checks](../results/abss-triangle-free-packing/README.md).

Run `python3 results/abss-triangle-free-packing/check_all_orders.py` to check 1,296 products across an edge, 1,458 in the same row, 21 return identities and six rotations. The [all-orders audit](../results/abss-triangle-free-packing/ALL-ORDERS-AUDIT.md) describes the examples and the scope of these checks.

Run `python3 results/abss-triangle-free-packing/check.py` to verify the power margins and enumerate the proposal laws on two copies of a square and two copies of a triangle. The [self-audit](../results/abss-triangle-free-packing/AUDIT.md) gives the expected counts and limitations. The [written proof](../results/abss-triangle-free-packing/PROOF.md) is independent of these finite checks.

## Ulam decompositions of triple systems

The [triple-system bounds](../lean/Conjectures/UlamUniversal.lean) give the worst-case order for every fixed number of systems at least two. For two systems the [common-piece estimate](../lean/Conjectures/UlamCommon.lean) is also proved. The shared check runs through `scripts/verify_lean.sh`. See the [proof and checks](../results/ulam-triple-decompositions/README.md).

For two systems compare the [labelled embedding](../results/ulam-triple-decompositions/embedding.md) with the [matching examples](../results/ulam-triple-decompositions/examples.md). For larger families check the [density ranges](../results/ulam-triple-decompositions/many.md), [reduction](../results/ulam-triple-decompositions/simultaneous.md) and [second moments](../results/ulam-triple-decompositions/moments.md). The [source record](../results/ulam-triple-decompositions/sources.md) identifies the published theorem on unavoidable stars used in the written proof for three or more systems. Lean proves the needed bound in the [partite argument](../lean/Conjectures/UnavoidablePartite.lean).

## Alon–Friedgut–Kalai–Kindler’s random independent-set conjecture

The Lean module [`AFKKSamplingConsequences.lean`](../lean/Conjectures/AFKKSamplingConsequences.lean) disproves Conjectures 2.8 and 5.1 and proves the regular version. The Lean module [`AFKKRandomInducedSubgraphs.lean`](../lean/Conjectures/AFKKRandomInducedSubgraphs.lean) proves the construction and disproves Conjecture 2.9; it is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/afkk-random-induced-subgraphs/FORMALIZATION.md). Run `python3 results/afkk-random-induced-subgraphs/verify.py` to check the slot constraints, small independence numbers, thinning distribution and constant estimates. The [proof](../results/afkk-random-induced-subgraphs/proof.md) supplies the probabilistic induction.

## Rainbow seven-cycle densities and exact odd-cycle thresholds

Run `python3 results/rainbow-seven-cycle/check.py` to check the five-clique formula, enumerate small weighted graphs, compare block capacities, test neighborhood counts and search for simple cycles through prescribed edge pairs. The [Lean modules](../lean/Conjectures/RainbowSevenCycle.lean) prove Questions 1–5 and the exact odd-cycle threshold and extremal characterization unconditionally without using Szemerédi’s regularity lemma; see the [formalization scope](../results/rainbow-seven-cycle/FORMALIZATION.md), [exact theorem](../results/rainbow-seven-cycle/EXACT.md), [density theorem](../results/rainbow-seven-cycle/WALKS.md), [stability proof](../results/rainbow-seven-cycle/PROOF.md), [spectral cleaning](../results/rainbow-seven-cycle/CLEANING.md) and [self-review](../results/rainbow-seven-cycle/REVIEW.md).

## Liu–Mubayi’s conjecture on jumps below 4/9

The [interval theorem](../lean/Conjectures/MubayiResult.lean) adds two closed intervals of positive length and a left neighborhood of 4/9 to the chain certificate below one third. The first non-jump for triples is still unknown. The shared check runs through `scripts/verify_lean.sh`. See the [formalization scope](../results/liu-mubayi-nonjump/FORMALIZATION.md). The [chain proof](../results/liu-mubayi-nonjump/CHAIN.md) uses an exact polynomial certificate. Run `python3 results/liu-mubayi-nonjump/chain_check.py` to reproduce the seven inequalities and nine graph expansions.

Read the independent [interval argument](../results/liu-mubayi-nonjump/PROOF.md), [tree estimates](../results/liu-mubayi-nonjump/TREE.md), [cut construction](../results/liu-mubayi-nonjump/CUTS.md) and [audit](../results/liu-mubayi-nonjump/REVIEW.md). Run `python3 results/liu-mubayi-nonjump/check.py` to verify the polynomial identities, rational margins, subtree replacements, a finite overlap estimate and cut examples. The infinite construction and interval arguments are proved in the text.

## Duke–Erdős–Rödl’s ten-cycle threshold

The [ten-cycle proof](../lean/Conjectures/TenCycleResult.lean) gives the quadratic guarantee through β = 1/2, matching clique examples and a power loss for 1/2 &lt; β &lt; 1. It handles both rounding conventions. The shared check runs through `scripts/verify_lean.sh`. See the [formalization scope](../results/duke-erdos-rodl-ten-cycles/FORMALIZATION.md). Run `python3 results/duke-erdos-rodl-ten-cycles/check.py` for the small routing graphs and conflict cases. Run `python3 results/duke-erdos-rodl-ten-cycles/incidence.py` for the digit-sphere lines and active-family tests. The [proofs](../results/duke-erdos-rodl-ten-cycles/) and [review](../results/duke-erdos-rodl-ten-cycles/review.md) give the asymptotic estimates separately.

## Pikhurko–Yang–Zhu’s augmented pentagon problem

The Lean module [`TuranAugmentedPentagonDensity.lean`](../lean/Conjectures/TuranAugmentedPentagonDensity.lean) proves the two density bounds. The Lean module [`TuranAugmentedPentagon.lean`](../lean/Conjectures/TuranAugmentedPentagon.lean) proves the finite construction for all $`n\ge r\ge2`$. Both are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/turan-augmented-pentagon/FORMALIZATION.md). Run `python3 -I -B results/turan-augmented-pentagon/verify_checksum.py` with Python 3.12 and its standard library. This checks the effect of inserting a vertex, separation between bins, exact averages for small uniformities and bipartiteness of links in finite examples. The [written proof](../results/turan-augmented-pentagon/PROOF.md) is independent of these checks. See the [source comparison and self-audit](../results/turan-augmented-pentagon/REVIEW.md).

## Dyer–Payne–Shalaby–Wicks’s Skolem pivot questions

```sh
python3 -B results/rosa-skolem-pivots/check.py
python3 -B results/rosa-skolem-pivots/check_linear.py
```

The Lean modules [`RosaSkolemPivots`](../lean/Conjectures/RosaSkolemPivots.lean) prove the negative answer to Question 2, the deterministic core of Question 1, the necessity of both coverage tests and the linear bound at a hub, with Simpson’s published theorem as a hypothesis; they are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/rosa-skolem-pivots/FORMALIZATION.md). The first script compares the [enumeration](../results/rosa-skolem-pivots/classification.md) with direct growth through nine pendants and checks the pivot construction. It also verifies 54 certificates and the exhaustive searches used in the small-order supplement to Question 2. The second reconstructs 6,767 complete labellings, including hooked cases, and verifies all differences. Both use the Python standard library. The [coverage estimates](../results/rosa-skolem-pivots/proof.md) and [linear bound](../results/rosa-skolem-pivots/linear.md) are written proofs. See the [scope of the checks](../results/rosa-skolem-pivots/audit.md).

## Yan–Peng’s sparse hypergraph conjecture

Lean proves the [sparse bound](../lean/Conjectures/YanPengSparsePerfection.lean), [optimal exponent](../lean/Conjectures/YanPengSharpOptimal.lean), [second value](../lean/Conjectures/YanPengSecondExact.lean), [asymptotic gap](../lean/Conjectures/YanPengGapLimit.lean) and [exact Turán theorem](../lean/Conjectures/YanPengStableResult.lean). The shared check runs through `scripts/verify_lean.sh`. See the [formalization scope](../results/yan-peng-sparse-perfection/FORMALIZATION.md). Read the [proof](../results/yan-peng-sparse-perfection/PROOF.md), [embedding lemma](../results/yan-peng-sparse-perfection/PACKING.md), [exact extension theorem](../results/yan-peng-sparse-perfection/EXTENSIONS.md) and [self-audit](../results/yan-peng-sparse-perfection/AUDIT.md). Run `python3 results/yan-peng-sparse-perfection/sparse_check.py` to check examples of the collision bounds, vertex sampling, partial injections, switching and parameter inequalities in exact arithmetic. The general results follow from the written argument.

## Hall–Tenenbaum’s mean minimum conjecture

Run `python3 -I -B results/hall-tenenbaum-minimum/check.py` with Python 3.12 and its standard library. This checks residue assignments, grouped sieve inequalities, the cutoff argument and the tilted weights on finite examples. The [proof](../results/hall-tenenbaum-minimum/PROOF.md) and its [sieve comparison](../results/hall-tenenbaum-minimum/SIEVE.md) need no finite computation. See the [source comparison and self-audit](../results/hall-tenenbaum-minimum/REVIEW.md).

## Davies–Kang occupancy conjecture

The Lean module [`DaviesKangOccupancy.lean`](../lean/Conjectures/DaviesKangOccupancy.lean) proves the full theorem, including the equality case and the weighted form, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/davies-kang-occupancy/FORMALIZATION.md). Run `python3 -I -B results/davies-kang-occupancy/check.py` from the repository root. The exact checks cover the mean, equality and variance correction in small graphs, and the weighted counting identities for the [bipartite comparison](../results/davies-kang-occupancy/SQUARES.md). The [proof](../results/davies-kang-occupancy/PROOF.md) and [scalar estimate](../results/davies-kang-occupancy/SCALAR.md) are analytic. See the [author audit](../results/davies-kang-occupancy/AUDIT.md).

## Triangle-free correspondence packing

For every C > 1 the [cover theorem](../lean/Conjectures/CliqueFreePackingSharpTriangle.lean) gives independent transversals partitioning a triangle-free cover of maximum degree at most d with part size ⌈Cd/log d⌉ for large d. The [specializations](../lean/Conjectures/CliqueFreePackingSharpResult.lean) give correspondence and list packings. The shared check runs through `scripts/verify_lean.sh`. See the [proof and checks](../results/triangle-free-correspondence-packing/README.md).

Run `python3 results/triangle-free-correspondence-packing/check.py` to check the joint proposal probabilities in a four-board example and the truncated multiplier bounds at rational thresholds. The [written argument](../results/triangle-free-correspondence-packing/PROOF.md) proves the asymptotic theorem independently of the script. See the [scope and author audit](../results/triangle-free-correspondence-packing/REVIEW.md).

## Clique-free correspondence packing

The [Lean proof](../lean/Conjectures/CliqueFreePackingGeneral.lean) is included in `scripts/verify_lean.sh`. See the [verified statement and checks](../results/clique-free-correspondence-packing/README.md#lean-verification).

Run `python3 results/clique-free-correspondence-packing/check.py` to check the effect of a common conflict neighbor and overlapping random adjustments on three boards. The script uses exact rational arithmetic at three scales. The [written argument](../results/clique-free-correspondence-packing/PROOF.md) proves the asymptotic theorem independently of the script. See the [scope and author audit](../results/clique-free-correspondence-packing/REVIEW.md).

## Erdős’s spanning hypercube problem

Run `python3 results/erdos-1035-spanning-hypercube/check.py` to check the local height rule, the pair-list sampling identities and the weighted cycle reversals on small examples. The [proof](../results/erdos-1035-spanning-hypercube/proof.md) gives the general estimates. The [audit](../results/erdos-1035-spanning-hypercube/audit.md) records the limits of these checks. The [Lean proof](../results/erdos-1035-spanning-hypercube/FORMALIZATION.md) of the theorem is part of the `scripts/verify_lean.sh` package gate.

## Ruzsa’s question on progressions in uniform sets

Run the [target verification command](../results/ruzsa-uniform-progressions/audit.md#lean-verification) to rebuild the 29 project modules, audit their declarations and replay the kernel. The [receipt](verification/ruzsa-uniform-20261213/receipt.json) includes input digests and the [root module](../lean/Conjectures/RuzsaUniform.lean) states the three unconditional results. The full collection uses `scripts/verify_lean.sh`.

For the original finite examples, run `python3 -I -B results/ruzsa-uniform-progressions/check.py` and `python3 -I -B results/ruzsa-uniform-progressions/verify.py`. The [audit](../results/ruzsa-uniform-progressions/audit.md#reproducible-finite-checks) distinguishes these examples from the verified argument and the [earlier construction](../results/ruzsa-uniform-progressions/review.md).

## Cames van Batenburg–Kang’s bounded-codegree graph packing problem

The [triple-codegree theorem](../lean/Conjectures/TripleResult.lean) covers all orders with no degree ratio restriction. The [pair-codegree theorem](../lean/Conjectures/PackingBoundedCodegree.lean) gives the constant 30000t. The shared check runs through `scripts/verify_lean.sh`. See the [formalization scope](../results/packing-bounded-codegree/FORMALIZATION.md). Run `python3 results/packing-bounded-codegree/check.py` for the exact deletion probabilities, conflict rotations on four vertices and exponent comparisons. The [proof](../results/packing-bounded-codegree/PROOF.md) is analytic. See the [self-audit](../results/packing-bounded-codegree/REVIEW.md) for the test scope and the separate checks on the large-order dependency.

For [random quartic graphs](../results/proper-conflict-free-coloring/random/README.md) run `python3 -I -B results/proper-conflict-free-coloring/random/check.py` to check the rational Bernstein bounds, entropy constants, legal words and cycle traces. The [proof audit](../results/proper-conflict-free-coloring/random/AUDIT.md) distinguishes the finite checks from the limiting argument.

## Aistleitner–Blomer–Radziwiłł on bounded gaps with Poissonian correlations

The Lean module [`PoissonCorrelationsBoundedGaps.lean`](../lean/Conjectures/PoissonCorrelationsBoundedGaps.lean) proves the main theorem without hypotheses and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/poisson-correlations-bounded-gaps/FORMALIZATION.md). Run `python3 results/poisson-correlations-bounded-gaps/check.py` to check ordered grid counts, moment determinants, interpolation weights and signed corrections on overlapping intervals. The [written proofs](../results/poisson-correlations-bounded-gaps/) establish the limits. The [audit](../results/poisson-correlations-bounded-gaps/REVIEW.md) gives the finite scope of each check.

## Babson–Steingrímsson’s higher-degree integrality question

Run `python3 results/babson-steingrimsson-integrality/verify.py` from the repository root with Python assertions enabled. The [verifier](../results/babson-steingrimsson-integrality/verify.py) checks the 64 assignments, the three linear combinations of equations and every selection of 26 positions in each of 64 test permutations. The [proof](../results/babson-steingrimsson-integrality/PROOF.md) handles all permutations and all mean degrees from four upward. See the [review and source comparison](../results/babson-steingrimsson-integrality/AUDIT.md).

## Erdős–Graham’s proportional discrepancy question (Erdős 176)

Run `python3 -I -B -O results/erdos-176-proportional/check_scales.py`. It checks the scale decomposition, the modular phase calculation and separation on common-box triples, including rounding on nested grids. Lean verifies the [paired scales argument](../lean/Conjectures/Erdos176Proportional.lean) and [one signing for all lengths](../lean/Conjectures/Erdos176Simultaneous.lean). See also the [simultaneous version](../results/erdos-176-proportional/ONE-COLORING.md) and [audit](../results/erdos-176-proportional/AUDIT.md).

## Costello–Elvin’s interval Ramsey multiplicity limit

Run `python3 -I -B -O results/costello-elvin-interval-limit/check_templates.py`. It checks polygon volumes against direct counts, valuation sublattices, right periods in the Heisenberg group and the digit test on circle grids. The [main theorem](../results/costello-elvin-interval-limit/PROOF.md), [transfer](../results/costello-elvin-interval-limit/TRANSFER.md) and [orbit calculation](../results/costello-elvin-interval-limit/ORBITS.md) are written proofs. The [audit](../results/costello-elvin-interval-limit/AUDIT.md) records the analytic inputs and exact scope. A [progression application](../results/costello-elvin-interval-limit/PROGRESSIONS.md) leaves the order in the length open.

The [Lean proof](verification/shared-lean-20261218.md#costellomain) answers the two-color convergence question for every homogeneous integer equation, allowing repeated coordinates, zero coefficients and intervals without solutions.

## Dong–Mani–Pham–Tidor’s odd-length conjecture

Run `python3 -I -B -O results/odd-linear-equations/check_odd.py`. Exact endpoint convolution checks the signed corner formula on five equations, including the equal-magnitude families of lengths five and seven. The [proof](../results/odd-linear-equations/PROOF.md) handles every odd length and the simultaneous balanced construction. The [audit](../results/odd-linear-equations/AUDIT.md) records the source, previous results and scope.

The [Lean proof](verification/shared-lean-20261218.md#oddequationmain) includes the uniform error bound, the balanced construction and the version with probabilities arbitrarily close to uniform.

## Zhu’s vertex coloring game questions

The Lean modules [`ZhuColoringGame`](../lean/Conjectures/ZhuColoringGame.lean) prove the theorem for all stated parameters and are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/zhu-coloring-game/FORMALIZATION.md). Run `python3 results/zhu-coloring-game/check_reversal.py` for sample graph orders, move counts and minimax in both local endgames. The [proof](../results/zhu-coloring-game/reversal.md) covers all stated parameters without computation. See the [source and check record](../results/zhu-coloring-game/audit.md).

## Duke–Erdős–Rödl’s strong six-cycle problem

The [Lean proof](../lean/Conjectures/StrongSixAsymptotic.lean) is included in `scripts/verify_lean.sh`. See the [verified statement and checks](../results/erdos-584-strong-c6/README.md#lean-verification).

Run `python3 results/erdos-584-strong-c6/check.py` to verify the polynomial dimension inequalities and small examples for the row constraint, the signed-digit construction and character orthogonality. The [proof](../results/erdos-584-strong-c6/proof.md) is self-contained on the asymptotic estimates. See the [test scope and self-audit](../results/erdos-584-strong-c6/audit.md).

## Keszegh–Pálvölgyi’s Property S conjecture

Run `python3 results/keszegh-palvolgyi-property-s/check.py` to test all 512 majority and point patterns, all single-block contacts and the tail surpluses in the [proof tables](../results/keszegh-palvolgyi-property-s/PROOF.md). The [audit](../results/keszegh-palvolgyi-property-s/AUDIT.md) explains the matching argument and the scope of the check.

## Non-bent components of quadratic APN maps

Run `python3 -I -B results/quadratic-apn-mask-bound/check.py` from the repository root. The [checker](../results/quadratic-apn-mask-bound/check.py) uses the Python standard library. It checks rank compression in dimension four, 8,000 projection triples and the APN, radical and indicator identities for three Gold maps. The asymptotic theorem depends on the [written proof](../results/quadratic-apn-mask-bound/PROOF.md) and [matrix lemma](../results/quadratic-apn-mask-bound/MATRICES.md). See the [scope and audit](../results/quadratic-apn-mask-bound/REVIEW.md).

## Davies–Jenssen–Perkins–Roberts independence ratio

Run `python3 -I -B results/triangle-free-independence-ratio/check.py` from the repository root. It checks the [residual graph identities and linear bound](../results/triangle-free-independence-ratio/PROOF.md) through six vertices and compares the joint random graph counts in the [large-girth argument](../results/triangle-free-independence-ratio/LIMIT.md) with direct enumeration at order five. The asymptotic proof uses Frieze's theorem. See the [scope notes](../results/triangle-free-independence-ratio/AUDIT.md). The Lean module [`TriangleFreeIndependenceRatio.lean`](../lean/Conjectures/TriangleFreeIndependenceRatio.lean) proves the linear bound from the Radziszowski–Kreher edge bound as an explicit hypothesis and is part of the `scripts/verify_lean.sh` package gate; see the [formalization scope](../results/triangle-free-independence-ratio/FORMALIZATION.md).

## Strong colorability at fixed partition width

Run `python3 -I -B results/strong-colorability/check.py` for the simultaneous search and leaf incidence checks on three pairs. The [sampling](../results/strong-colorability/LOCAL.md), [batch argument](../results/strong-colorability/PACKING.md) and [palette estimate](../results/strong-colorability/AUDIT.md) are written proofs. The exact conjecture remains open.

## Essential subsets in integer bases

Run `python3 -I -B results/hegarty-essential-subsets/check.py` for the residue overlap example, linear forms on the plane modulo three, seven binary examples, twelve product quotients and every designated deletion and one-term restoration in those examples. Run `python3 -I -B results/hegarty-essential-subsets/check_diameters.py` for the direct order computations, norm exclusions, diagrams and mixed-radix examples. The [proof and check record](../results/hegarty-essential-subsets/REVIEW.md) separates these examples from the asymptotic argument.

## Erdős’s additive irreducibility conjecture for perturbed squares

Run `python3 results/erdos-perturbed-squares/check.py` with assertions enabled. It checks 6,577 edge selections, both rounding carries for scales 1 through 12 and the sharpness example through 10,000. The [proof](../results/erdos-perturbed-squares/PROOF.md) is self-contained. See the [self-review](../results/erdos-perturbed-squares/REVIEW.md) for the scope of the checks and a second derivation.

## Mauldin’s matrix-ring dimension problem

Run `python3 results/mauldin-matrix-subrings/check.py` from the repository root. The check evaluates all 1,024 matrix-unit tuples in the scalar extraction argument and recovers the four coordinate functionals. The [written proof](../results/mauldin-matrix-subrings/PROOF.md) includes the dimension gap and the matrix reduction. The [self-audit](../results/mauldin-matrix-subrings/REVIEW.md) details the Fourier input and the limits of the check.

## Cilleruelo’s infinite quasi-sum-Sidon question

Run `python3 results/cilleruelo-infinite-quasi-sidon/verify.py` with assertions enabled. It uses the standard library to check finite-field fibers, the binary rank construction, tag recovery, word separation and a change of modulus. The [written argument](../results/cilleruelo-infinite-quasi-sidon/) proves the limiting assertions. See the [audit](../results/cilleruelo-infinite-quasi-sidon/REVIEW.md) for the scope of the tests.

## Akbari–Ghandehari–Hadian–Mohammadian’s commuting-graph conjecture

Run `python3 results/akbari-ghandehari-hadian-mohammadian-commuting-graphs/verify.py` from the repository root (requires Python 3.12+). It verifies the commutative–centralizer dimension bound $`\dim_F U + \dim_F C_{M_m(F)}(U) \le m^2`$ over finite fields including non-prime fields and $`p \mid m`$, checks bimodule and skew-local-ring centralizer indices, verifies the $`p`$-adic valuations and Diophantine branch obstructions, and checks the composite reduction identities. [Proof](../results/akbari-ghandehari-hadian-mohammadian-commuting-graphs/PROOF.md) · [Independent review](../results/akbari-ghandehari-hadian-mohammadian-commuting-graphs/REVIEW.md)

## APN distance from the binary inverse

The Lean module [`APNInverseDistance.lean`](../lean/Conjectures/APNInverseDistance.lean) proves the bounds from two special cases of Weil’s bound as explicit hypotheses and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/apn-inverse-distance/FORMALIZATION.md). Run `python3 -I -B results/apn-inverse-distance/check.py` from the repository root. The [verifier](../results/apn-inverse-distance/check.py) checks the Kloosterman maxima, triple counts and forced pairs for the finite part of the [proof](../results/apn-inverse-distance/PROOF.md). It requires only the Python standard library. The character-sum and counting arguments are written. See [scope and sources](../results/apn-inverse-distance/REVIEW.md).

## Ackelsberg–Richter’s density sumset stability problem

Run `python3 results/ackelsberg-richter-density-stability/check.py` from the repository root. It enumerates two-fibre gap unions on cyclic grids of orders three through eight and truncated deficit vectors in two through five classes with denominators up to twelve. The [proof](../results/ackelsberg-richter-density-stability/PROOF.md) and [linear estimate](../results/ackelsberg-richter-density-stability/LINEAR.md) treat the limiting arguments, including the order of the extractions and the exclusion of rational frequencies. [Sources and self-check](../results/ackelsberg-richter-density-stability/REVIEW.md)

## Asymptotic degree conjecture for path-pairable graphs

The [two limits](../lean/Conjectures/PathPairResult.lean) give minimum maximum degree asymptotic to log n / log log n for even n and log f(k) asymptotic to k log k. The shared check runs through `scripts/verify_lean.sh`. See the [proof and checks](../results/path-pairable-degree/README.md).

Run `python3 -I -B results/path-pairable-degree/verify.py` for the finite routing checks in the [audit](../results/path-pairable-degree/REVIEW.md). The script checks endpoint assignments and individual edges of both simple networks. The [proof](../results/path-pairable-degree/PROOF.md) gives the probabilistic and asymptotic estimates.

## Johnson’s question on blocks in nearly Sidon sumsets

The Lean modules [`JohnsonNearlySidonBlocks`](../lean/Conjectures/JohnsonNearlySidonBlocks.lean) prove the construction and are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/johnson-nearly-sidon-blocks/FORMALIZATION.md). Run `python3 results/johnson-nearly-sidon-blocks/verify.py` with assertions enabled. It uses the standard library to test modular and integer covers, the correction of signed carries and whole sumset and difference-set identities. The asymptotic claims use the [written proof](../results/johnson-nearly-sidon-blocks/). The [source record and audit](../results/johnson-nearly-sidon-blocks/REVIEW.md) describe the finite examples.

## Micheli–Papikian’s Drinfeld isogeny stabilization conjecture

Run `python3 results/micheli-papikian-drinfeld-isogeny-stabilization/verify.py` from the repository root (requires Python 3.12+). It verifies the exact lattice-filtration stabilization bound $`N(\phi,\psi) \le r`$ across cyclic, split, and wild-$`p \mid r`$ maximal orders over $`\mathbb{F}_q[T]`$, verifies the explicit maximal-stabilization witnesses $`N = r`$ for $`r = 2, 3, 4, 5`$, and checks all explicit examples in Micheli–Papikian. [Proof](../results/micheli-papikian-drinfeld-isogeny-stabilization/PROOF.md) · [Independent review](../results/micheli-papikian-drinfeld-isogeny-stabilization/REVIEW.md)

## Kusner’s conjecture in Manhattan space

The Lean module [`KusnerL1Symmetry.lean`](../lean/Conjectures/KusnerL1Symmetry.lean) proves the commuting-symmetry theorem and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/kusner-l1/FORMALIZATION.md). Read the [coordinate estimates and symmetry proofs](../results/kusner-l1/). For the [general bound](../results/kusner-l1/reflection.md), check the diagonal variance, the subtraction of the other chains and the endpoint estimates in the integral inequality. The proof and the limiting distribution use no computation. Run `python3 -B results/kusner-l1/check.py` for the exceptional orbit-size table in the [coordinate-pair case](../results/kusner-l1/axis-pairs.md). This verifies the finite divisibilities. The classification invoked for uniqueness is a cited dependency.

## Switching for main eigenvalues

Read the [rank proof](../results/switching-main-eigenvalues/KOSZUL.md) for the bound in terms of simple integer eigenvalues. The [finite reduction](../results/switching-main-eigenvalues/FINITE.md) proves the deletion criterion, the algorithm for a given graph and the universal reductions at fixed degree. The proofs do not depend on running the resulting universal tests. The general bound is proved in [`SwitchingMainEigenvalues.lean`](../lean/Conjectures/SwitchingMainEigenvalues.lean) and its submodules, part of the `scripts/verify_lean.sh` package gate.

Read the [proof for eigenvalues with rational square](../results/switching-main-eigenvalues/SQUARES.md) and run `python3 -I -O -B results/switching-main-eigenvalues/check_squares.py`. The [script](../results/switching-main-eigenvalues/check_squares.py) checks all unlabelled trees of orders three through twelve and the 28 small grids used in the proof.

## Sokal’s little Domb and Domb conjectures

Read the [coefficient proof](../results/sokal-domb/BULK.md) with its [contour estimates](../results/sokal-domb/CUTS.md), then the [low coefficients](../results/sokal-domb/LOW.md) and [density calculations](../results/sokal-domb/DENSITY.md). The [Domb midpoint](../results/sokal-domb/MIDDLE.md) needs the [short-segment lemma](../results/sokal-domb/SWEEP.md). Run `python3 -I -O -B results/sokal-domb/check.py` to check the two unshifted examples, their shifts and six rational bounds. The partial theorem is analytic.

## Chae–Lee’s dense sumset conjecture

The Lean module [`ChaeLeeThreefoldSumsets.lean`](../lean/Conjectures/ChaeLeeThreefoldSumsets.lean) and its submodules prove the disproof of Conjecture 5.1 through binary vector spaces. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/chae-lee-threefold-sumsets/FORMALIZATION.md). Run `python3 -I -B results/chae-lee-threefold-sumsets/check_construction.py` with assertions enabled. It exhausts mixed-sum exclusions in five small groups and computes exact cyclic thresholds. The limiting exponents use the [written proof](../results/chae-lee-threefold-sumsets/). See the [audit](../results/chae-lee-threefold-sumsets/AUDIT.md) for the checks and the separate dependency of the upper bound.

## Zhu–Lin’s spectral Turán problem with two extra colors

Run `python3 -I -B results/chromatic-turan-second-layer/verify.py` to check the eight exact polynomial comparisons, the three nonsingleton blocks and 1,479 sample joins. The [review](../results/chromatic-turan-second-layer/REVIEW.md) describes a second calculation by determinants. The [structure theorem](../results/chromatic-turan-second-layer/STRUCTURE.md) and the [optimization proofs](../results/chromatic-turan-second-layer/) apply above a parameter-dependent threshold. The [forest argument](../results/chromatic-turan-second-layer/PATHS.md) gives the equality range for the leading cost.

## Weetman’s finiteness conjecture

The Lean module [`WeetmanLocalFinite.lean`](../lean/Conjectures/WeetmanLocalFinite.lean) and its submodules prove the case $`\mu=1`$ and two ranges with $`\mu\ge2`$. See the [formalization scope](../results/weetman-locally-strongly-regular/FORMALIZATION.md). Run `python3 results/weetman-locally-strongly-regular/check.py` from the repository root. The check uses rational arithmetic for the neighborhood estimates and an alternative polynomial calculation for the final contradiction. The [written proof](../results/weetman-locally-strongly-regular/PROOF.md) supplies the counting and spectral arguments. The [self-audit](../results/weetman-locally-strongly-regular/REVIEW.md) gives the sources and the exact limits of the check.

## Van Doorn–Liu–Tang’s eventual uniqueness question

Run `python3 -I -B results/eventual-additive-complements/checks.py`. It enumerates finite prefixes and tests the reflected triple count. The [audit](../results/eventual-additive-complements/REVIEW.md) explains the finite scope. The [proof](../results/eventual-additive-complements/PROOF.md) does not require the script.

## Kneser’s theorem for rectangular lower density

Run from the repository root.

```sh
python3 results/rectangular-kneser/check.py
```

The [checker](../results/rectangular-kneser/check.py) counts the losses in all anchored rectangles for five finite grids, computes a complete two-stage sumset by bitsets and checks the rational gap. The [proof](../results/rectangular-kneser/PROOF.md) handles arbitrarily long rectangles and infinitely many scales. The [audit](../results/rectangular-kneser/REVIEW.md) gives the precise scope of the tests.

## Volkmann’s small Davenport conjecture

Run from the repository root with Python 3.12 or later.

```sh
python3 results/extraspecial-davenport/check.py
```

The Lean module [`ExtraspecialDavenport.lean`](../lean/Conjectures/ExtraspecialDavenport.lean) proves the disproof of Volkmann’s formula and the lower bound, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/extraspecial-davenport/FORMALIZATION.md). The [verifier](../results/extraspecial-davenport/check.py) reads [1,646 equations](../results/extraspecial-davenport/equations.txt), enumerates their 3,738 nonempty Boolean solutions and checks the orders of the forced noncentral terms. Add `--emit` to print all 3,357 group elements. See the [finite proof](../results/extraspecial-davenport/PROOF.md), [written realization argument](../results/extraspecial-davenport/REALIZATION.md) and [self-audit](../results/extraspecial-davenport/REVIEW.md).

## Shramov’s p-Jordan exponent conjecture (Kourovka 21.121(b))

Run `python3 results/shramov-kourovka-21-121b-p-jordan/verify.py` from the repository root (requires Python 3.12+). It verifies the defining-characteristic automorphism inequalities across 2,892 finite simple groups of Lie type, checks the exact partition of all 27 sporadic and Tits groups, tests 704 cross-characteristic $`\mathrm{PSL}_2(r^f)`$ triples, computes exact conjugacy-class minima $`\kappa(U_0)`$ from raw matrix/group laws for all five rank-1/2 unipotent families, checks explicit $`\mathrm{P\Gamma L}_2`$ torus actions, and performs brute-force subgroup-lattice verification across nine finite groups. [Proof](../results/shramov-kourovka-21-121b-p-jordan/PROOF.md) · [Independent review](../results/shramov-kourovka-21-121b-p-jordan/REVIEW.md)

## Billey–Konvalinka–Swanson’s skew-tableau normality conjecture

Read the [proof](../results/bks-skew-normality/PROOF.md) with the [mixture calculation](../results/bks-skew-normality/MIXTURE.md), [long-line estimate](../results/bks-skew-normality/LINES.md) and [audit](../results/bks-skew-normality/AUDIT.md). From the repository root, run the following command with Python 3.12 and assertions enabled.

```bash
python3 results/bks-skew-normality/check_skew.py
```

The script compares the insertion-shape major-index counts and determinant identities on all diagrams through seven cells after deleting empty lines. The convergence claims use the written proof.

## Billey–Konvalinka–Swanson’s tableau log-concavity conjecture

Run `python3 results/bks-tableau-log-concavity/check_shapes.py` from the repository root with Python 3.12. The [checker](../results/bks-tableau-log-concavity/check_shapes.py) compares the hook formula with all 48,927 standard tableaux of nonempty shapes through size 11 and reproduces the source’s 3,774 log-concave shapes out of 5,604 at size 30. These are consistency checks. The [proof](../results/bks-tableau-log-concavity/PROOF.md) uses no computational cutoff. [Source and audit](../results/bks-tableau-log-concavity/AUDIT.md)

## Billey–Konvalinka–Swanson’s tableau local limit conjecture

Run `python3 results/bks-tableau-local-limit/check_local.py` from the repository root with Python 3.12. The [checker](../results/bks-tableau-local-limit/check_local.py) tests hook and content identities, row cancellation and variance bounds on shapes through size 25, and the subset formula through size 24. These examples check the algebra. The [proof](../results/bks-tableau-local-limit/PROOF.md) has no computational cutoff. [Source and audit](../results/bks-tableau-local-limit/AUDIT.md)

## Billey–Konvalinka–Swanson on rectangular tableaux

All four programs are part of the proof. Use GCC, the GMP development libraries and Python 3.12 with assertions enabled. Run the commands in the [verification guide](../results/bks-rectangular-tableaux/RECTANGLE-AUDIT.md) from `results/bks-rectangular-tableaux/`. The two exact checks cover [areas through 1,023](../results/bks-rectangular-tableaux/check_rectangles.cpp) and [prefixes at larger areas](../results/bks-rectangular-tableaux/check_prefix.cpp), with 368,566,775 coefficient comparisons in total. The [central](../results/bks-rectangular-tableaux/check_center.py) and [tail](../results/bks-rectangular-tableaux/check_tail.py) interval bounds use `python-flint==0.9.0`.

## Bogo–Li’s partial Hasse self-reciprocity conjecture

Run `python3 results/bogo-li-pi17-partial-hasse/verify.py` from the repository root (requires Python 3.12+). It verifies the involution invariance and self-reciprocity of the Cartier–Manin matrix and partial Hasse polynomials over $`\mathbb{F}_p`$ for split and inert primes, checks exact divisibility at apparent singularities, and certifies the $`p = 31327`$ double-root degree drop $`15661`$ versus $`15663`$ in exact $`\mathbb{F}_{31327}`$ arithmetic. [Proof](../results/bogo-li-pi17-partial-hasse/PROOF.md) · [Independent review](../results/bogo-li-pi17-partial-hasse/REVIEW.md)

## Djellout–Yang’s Hayashi–Yoshida large-deviation conjecture

Run `python3 results/djellout-yang-hayashi-yoshida-ldp/verify.py` from the repository root (requires Python 3.12+, NumPy, and SciPy). It verifies the exact log-MGF and rate-function identities, checks the strict gap dominance across the full correlation range $`\rho \in (-1, 1)`$, and confirms the exact two-gap partial-overlap lower bounds contradicting the conjectured $`\sqrt{n}`$-speed LDP rate function. [Proof](../results/djellout-yang-hayashi-yoshida-ldp/PROOF.md) · [Independent review](../results/djellout-yang-hayashi-yoshida-ldp/REVIEW.md)

## Filipin–Fujita–Jurasić’s triangular D(n)-quadruple conjecture

The Lean module [`TriangularDnQuadruples.lean`](../lean/Conjectures/TriangularDnQuadruples.lean) and its submodules prove the prime case, which is Conjecture 1.3. See the [formalization scope](../results/filipin-fujita-jurasic-triangular-dn-quadruples/FORMALIZATION.md). Run `python3 results/filipin-fujita-jurasic-triangular-dn-quadruples/verify.py` from the repository root (requires Python 3.12+). It verifies all five exact Padé Taylor identities, Rickert integrality/determinant/contour bounds ($`k = 1, \dots, 8`$), certified 80-digit `Decimal` ratio and window-overlap bounds, Zone 2 Pell-divisibility constants and exact integer elimination of $`(6, 21)`$, all 14 small-$`l`$ tuples (489 candidate pairs from raw triangularity), and 2,821 pairs across 42 primes. [Proof](../results/filipin-fujita-jurasic-triangular-dn-quadruples/PROOF.md) · [Independent review](../results/filipin-fujita-jurasic-triangular-dn-quadruples/REVIEW.md)

Run `python3 results/filipin-fujita-jurasic-triangular-dn-quadruples/check_inert.py` for the [composite supplement](../results/filipin-fujita-jurasic-triangular-dn-quadruples/INERT.md). It checks 583 pairs at small indices, 540 separated index bounds and 13 consecutive cases, using only integers and rational numbers.

## Ferroni–Higashitani’s edge-polytope Ehrhart positivity conjecture

The Lean module [`EdgePolytopeEhrhart.lean`](../lean/Conjectures/EdgePolytopeEhrhart.lean) and its submodules prove the disproof of Conjecture 4.9(i) from the real convex hull. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/ferroni-higashitani-edge-polytope-ehrhart/FORMALIZATION.md). Run `python3 results/ferroni-higashitani-edge-polytope-ehrhart/verify.py` from the repository root (requires Python 3.12+, NumPy, and SciPy). It certifies exact rational primal/Farkas convex-hull lattice membership on small graphs, independently interpolates the full degree-$`d`$ Ehrhart polynomials of all six headline counterexamples through $`t = d + 4`$, checks $`[t^1]E \lt 0`$ in exact rational arithmetic for all $`14 \le a \le 160`$ and $`15 \le a \le 180`$, and certifies the pure-rational monotonic tail bounds at $`a = 160, 180`$. [Proof](../results/ferroni-higashitani-edge-polytope-ehrhart/PROOF.md) · [Independent review](../results/ferroni-higashitani-edge-polytope-ehrhart/REVIEW.md)

## Parashar’s regular constituent conjecture

Run `python3 results/parashar-gln-regular-principal-series/verify.py` from the repository root (requires Python 3.12+ and NumPy). Using exact integer and exact cyclotomic-ring $`\mathbb{Z}[\zeta_N]`$ arithmetic directly from Definition 2.1 (zero floating point), it verifies all 19 group families across $`n\in\{2,3,4\}`$, $`\ell\in\{2,3,4,5\}`$, and $`q\in\{2,3,4\}`$, including equal characteristic, unramified mixed characteristic, and ramified mixed characteristic $`\mathbb{Z}_2[\sqrt{2}]/(\varpi^3)`$. [Proof](../results/parashar-gln-regular-principal-series/PROOF.md) · [Independent review](../results/parashar-gln-regular-principal-series/REVIEW.md)

## Erdős’s barrier heights for prime factors and divisors

Run `python3 -I -B results/erdos-barrier-heights/check.py` from the repository root with assertions enabled; the script refuses to run under `-O`. It uses only the standard library. It checks all 16 shared-prime residue patterns modulo 5005, six tests of the averaged product, 1,000 Bonferroni product cases and 2,401 weighted moving-threshold vectors, then prints the divisor exponents. These are finite identities and bounds, and neither proof depends on them. [Results](../results/erdos-barrier-heights/) · [Review](../results/erdos-barrier-heights/REVIEW.md)

## Friman–Nivasch’s Grundy-value-three gap question for i-Mark

Run `python3 -I -B results/imark-grundy-three-gap/check_imark_gap.py` from the repository root (requires python-sat; CI uses 1.9.dev27). It checks the gap directly for every position below 3,888, verifies the SHA-256 of the [thirteen window certificates](../results/imark-grundy-three-gap/imark_windows.json) and decides each with CaDiCaL, then computes the first 147,707,821 values to confirm that the gap 240 is attained. It takes about a minute; `--skip-sharp` omits the last computation. [Proof](../results/imark-grundy-three-gap/PROOF.md) · [Audit](../results/imark-grundy-three-gap/AUDIT.md)

## Buratti–Galici–Montinaro–Nakić–Wassermann’s cyclic additive (511, 7, 1)-design question

Run `python3 -I -B results/cyclic-additive-steiner-511/check_steiner_511.py` from the repository root. It uses only the standard library and runs in under a second. It builds the 6,205 blocks from the twelve base blocks and the 73 cosets of the subgroup of order 7, then checks the difference family, that every block sums to zero, that each of the 130,305 pairs of points lies in exactly one block, and that multiplication by a primitive element and squaring preserve the blocks. [Proof](../results/cyclic-additive-steiner-511/PROOF.md) · [Audit](../results/cyclic-additive-steiner-511/AUDIT.md)

## van Doorn–Monticone–Nathanson’s signed three-stamp problem, h ≡ 59 (mod 60)

Run `python3 -I -B results/signed-three-stamp-exceptional-class/check_signed_stamps.py` from the repository root. It uses only the standard library and runs in about a second. It compares the interval criterion with direct sumsets on 5,236 small triples, recomputes the maximum range and every extremal set for h = 60k − 1 (k = 1, …, 14 by full search, and k = 22, 77 and 154 by a band search), and confirms the extremal sets for h = 59, 419 and 839 from their sumsets. The theorem for every k is the [written proof](../results/signed-three-stamp-exceptional-class/PROOF.md). [Audit](../results/signed-three-stamp-exceptional-class/AUDIT.md)

## Larsson–Saha–Yokoo’s Figure 17 question

The Lean module [`LSYFigure17.lean`](../lean/Conjectures/LSYFigure17.lean) proves the answer on the whole board and is part of the `scripts/verify_lean.sh` package gate. For an independent finite cross-check, run `python3 -I -B results/lsy-figure-17-arithmetic-additive/check_figure_17.py` from the repository root. For a = 1, 2 and 3 it compares brute-force Sprague–Grundy values on a 240 × 480 box with the closed formula. For a = 1 it also runs the Figure 17 colouring rules from their seeds and checks that they give exactly the 31,592 losing positions. Pass a width as the argument for a larger box. [Proof](../results/lsy-figure-17-arithmetic-additive/PROOF.md) · [Audit](../results/lsy-figure-17-arithmetic-additive/AUDIT.md)

## Dukes’s step-two inversion conjecture

The [proof](../results/dukes-involution-inversions/INVERSION.md) uses an integer enclosure for sizes through 4,095 and [rational inequalities](../results/dukes-involution-inversions/AUDIT.md) in the remaining argument. Use a C++20 compiler with unsigned 128-bit integers and Python 3.12 or later. The last command is an additional check against small involutions and exact coefficient rows.

```bash
(
  set -e
  cd results/dukes-involution-inversions
  out=$(mktemp -d)
  g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic check_determinants.cpp -o "$out/det"
  "$out/det"
  python3 check_inversion_bounds.py
  python3 check_inversions.py
)
```

## Kurşungöz’s generalized q-Bessel unimodality conjecture

The [computer-assisted proof](../results/kursungoz-generalized-q-bessel/PROOF.md)
requires exact polynomial checks and a closed interval cover. The
[verification guide](../results/kursungoz-generalized-q-bessel/VERIFICATION.md)
explains the floating-point assumptions, coverage, author checks and
expected counts. Use Python 3.12 with assertions enabled and a C++20
compiler with strict binary64 operations.

```bash
python3 -m pip install python-flint==0.9.0
(
  cd results/kursungoz-generalized-q-bessel || exit 1
  set -e
  python3 check_algebra.py
  python3 check_small.py
  out=$(mktemp -d)
  g++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math -Wall -Wextra -pedantic fourier.cpp -o "$out/fourier"
  "$out/fourier"
  python3 check_moments.py
)
```

The last command is a regression check on profiles through weight 18.
The general moment bounds use the written derivation and the exact
algebra verifier. There is no Lean formalization.

## Dukes’s parity conjectures for signed involutions

The [argument](../results/dukes-signed-involutions/PROOF.md) uses exact initial rows before
applying the uniform Fourier bounds. The [verification record](../results/dukes-signed-involutions/VERIFICATION.md)
explains which signed statistic is used and how the finite check
feeds the induction. The Python checks use only the standard library.
The Lean module [`DukesSignedInvolutions.lean`](../lean/Conjectures/DukesSignedInvolutions.lean) and its submodules prove Conjecture 4.1(iv) and (v). See the [formalization scope](../results/dukes-signed-involutions/FORMALIZATION.md).
For the second implementation use a C++20 compiler and GMP with its
C++ bindings. Keep assertions enabled in both languages.

```bash
(
  set -e
  cd results/dukes-signed-involutions
  python3 check_range.py
  python3 check_windows.py
  python3 check_bounds.py
  out=$(mktemp -d)
  g++ -std=c++20 -Wall -Wextra -pedantic -O2 check_differences.cpp -lgmpxx -lgmp -o "$out/check"
  "$out/check"
)
```

## Sokal’s Boros–Moll conjecture

The [two coefficient estimates](../results/sokal-boros-moll/) have written proofs. Run `python3 -B results/sokal-boros-moll/check.py` with assertions enabled for the normalization, differential recurrence, determinant row expansion and numerical majorant. The [audit](../results/sokal-boros-moll/AUDIT.md) records the scope of these checks.

## Jin–Nebel’s unimodality conjecture

The scoped Lean gate rebuilds the sixty-four modules under `Conjectures.JinNebel` with warnings as errors, audits every owned declaration for the three standard axioms, and replays the closure in the stock kernel, one module per process. It does not certify the repository-wide gate. The kernel-evaluated finite certificates are sharded across independent modules under `CertRun/` and `KernelCert/` so every module stays within `-M8192` (peaking at about 7.3 GB). [Written proof](../results/jin-nebel-unimodality/PROOF.md) · [Lean scope](../results/jin-nebel-unimodality/README.md#lean-verification) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/jin-nebel-unimodality/verification/receipt.json)

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.JinNebel \
  --require JinNebel.Conjecture \
  --require JinNebel.main \
  --per-module-replay \
  --out "$(mktemp -d)"
```

## Bressoud–Goulden’s unimodality conjecture

The scoped Lean gate rebuilds the four modules under `Conjectures.BressoudGoulden` with warnings as errors, audits every owned declaration for the three standard axioms, and replays the closure in the stock kernel. It does not certify the repository-wide gate. [Written proof](../results/bressoud-goulden-unimodality/PROOF.md) · [Lean scope](../results/bressoud-goulden-unimodality/README.md#lean-verification) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/bressoud-goulden-unimodality/verification/receipt.json)

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.BressoudGoulden \
  --require BressoudGoulden.Conjecture \
  --require BressoudGoulden.main \
  --require BressoudGoulden.family_not_unimodal \
  --require BressoudGoulden.family_coeff_diff \
  --require BressoudGoulden.family_coeff_symm \
  --out /tmp/bressoud-goulden-unimodality-check
```

For the separate [partial results on the major index](../docs/research-results/bressoud-goulden-major-index/README.md), run `python3 docs/research-results/bressoud-goulden-major-index/check_effective.py` and `python3 docs/research-results/bressoud-goulden-major-index/check_apex.py`. The first checks constants and moments by direct enumeration. The second is the finite certificate for the one-vertex theorem. Both use the standard library.

## Hart–Rowley’s involution length profile conjectures

The [disproof of (ii)](../results/hart-rowley-involution-lengths/ODD.md) is elementary.
The [odd profile checker](../results/hart-rowley-involution-lengths/ODD-AUDIT.md) uses the Python
standard library to enumerate the small groups and verify the tables.

For (i), the [proof](../results/hart-rowley-involution-lengths/PROOF.md) uses finite polynomial checks,
exact interpolation and interval bounds. See the
[verification guide](../results/hart-rowley-involution-lengths/VERIFICATION.md) for the hypotheses,
expected counts and checks of the type A dependency. Use an x86-64
environment with Python 3.12, a C++20 compiler and GMP with its C++
development files. Keep assertions enabled and use strict binary64
operations. The moment calculation needs several GiB of memory.

```bash
(
  set -e
  cd results/hart-rowley-involution-lengths
  python3 check_odd.py
  python3 -m pip install python-flint==0.9.0 sympy==1.14.0
  python3 check_profiles.py
  python3 check_finite.py
  python3 check_small.py
  python3 check_constants.py
  out=$(mktemp -d)
  g++ -std=c++20 -Wall -Wextra -pedantic -O3 -fno-fast-math -ffp-contract=off fourier.cpp -o "$out/fourier"
  "$out/fourier"
  g++ -std=c++20 -Wall -Wextra -pedantic -O3 moments.cpp -lgmpxx -lgmp -o "$out/moments"
  "$out/moments" > "$out/moments.txt"
  python3 check_low.py "$out/moments.txt"
  python3 check_samples.py "$out/moments.txt"
)
```

## Fu–Tang–Han–Zeng’s gamma-positivity conjecture for 123-avoiding derangements

The scoped Lean gate rebuilds the nine modules under `Conjectures.FuTangHanZengGamma` with warnings as errors, audits every owned declaration for the three standard axioms, and replays the closure in the stock kernel. It does not certify the repository-wide gate. [Written proof](../results/fu-tang-han-zeng-gamma/PROOF.md) · [Lean scope](../results/fu-tang-han-zeng-gamma/README.md#lean-verification) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/fu-tang-han-zeng-gamma/verification/receipt.json)

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.FuTangHanZengGamma \
  --require FtzGamma.Conjecture \
  --require FtzGamma.main \
  --require FtzGamma.group_gammaNonneg \
  --require FtzGamma.Cone.gammaNonneg \
  --out /tmp/fu-tang-han-zeng-gamma-check
```

## Gyárfás–Sumner for edge-stable graphs and shift subgraphs

For the [edge-stable theorem](../results/gyarfas-sumner-set-defined/edge-stable/PROOF.md), see the [source and audit](../results/gyarfas-sumner-set-defined/edge-stable/AUDIT.md). Run `python3 results/gyarfas-sumner-set-defined/edge-stable/check.py` for the incidence, interaction and clique-index tests on all 1,099 labeled simple graphs of orders one through five.

For the [line and sphere applications](../results/gyarfas-sumner-set-defined/algebraic/PROOF.md), run `python3 results/gyarfas-sumner-set-defined/algebraic/check.py` to cross-check the geometric tests on 61,425 pairs of line descriptions and 69,825 sphere inputs. See the [scope and checks](../results/gyarfas-sumner-set-defined/algebraic/README.md).

The Lean module [`GyarfasSumnerSetDefined.lean`](../lean/Conjectures/GyarfasSumnerSetDefined.lean) proves the set-defined theorem and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/gyarfas-sumner-set-defined/FORMALIZATION.md). Read the [proof for arbitrary set-defined classes](../results/gyarfas-sumner-set-defined/PROOF.md) and [audit](../results/gyarfas-sumner-set-defined/AUDIT.md). Run `python3 results/gyarfas-sumner-set-defined/check.py` to test 4,262 small placement histories and the two negative controls. For [Adenwalla et al. Problems 1.13 and 1.14](../results/gyarfas-sumner-set-defined/shift/README.md), run `python3 results/gyarfas-sumner-set-defined/shift/check.py` to check the tuple reduction on eight labels and enumerate paths in small depth graphs.

For the [comb-or-ladder theorem](../results/gyarfas-sumner-set-defined/hasse/PROOF.md), see the [path audit](../results/gyarfas-sumner-set-defined/hasse/AUDIT.md). Run `python3 results/gyarfas-sumner-set-defined/hasse/check.py` to check 2,233 incidence patterns and 167 possible step patterns. These five scripts use the standard library with assertions enabled.

For the [full comb and caterpillar results](../results/gyarfas-sumner-set-defined/combs/README.md), run `python3 -I -B -O results/gyarfas-sumner-set-defined/combs/check.py`. It tests the fork switch, exceptional paths with repeated labels and the union comparisons. The two-sided induction and the arguments for unrestricted sizes are written.

## Erdős’s triangle degree-sum problem

The [replay instructions](../results/erdos-1033-triangle-degree-sums/REVIEW.md#reproduce-the-checks) use Python 3.12, SymPy 1.14.0, NumPy 2.2.6 and a C++17 compiler. In `results/erdos-1033-triangle-degree-sums/` run the seven Python checks and the C++ checker with assertions and signed overflow checks enabled. They cover the algebra, Bernstein coefficients, linear certificates and exhaustive interval exclusion in the [proof](../results/erdos-1033-triangle-degree-sums/PROOF.md). No independent review or Lean verification.

## Erlbacher’s five-positive-summand conjecture

Compile and run both C++20 programs in [the result directory](../results/erdos-866-positive-five/) with the [reproduction commands](../results/erdos-866-positive-five/review.md). One searches by the largest reflected pair sum. The other searches a graph on positive vertices and tests constraints on missing odd labels. Keep assertions enabled. Both are by the same agent. The [proof](../results/erdos-866-positive-five/proof.md) uses these finite checks for the exact range and gives a separate argument for all sufficiently large n.

## Chung–Erdős–Graham’s covering product problem

Run `python3 results/ceg-covering-extrema/verify.py` with assertions enabled. Only the standard library is required. The [finite checks](../results/ceg-covering-extrema/finite.md) reproduce the boundary table, test the divisibility obstructions, expand four block families and exclude the nine-point case by exhaustive branching. [Lean](verification/shared-lean-20261218.md#coverproductmain) verifies both extrema and the equality tests. The additional [structural classification](../results/ceg-covering-extrema/structure.md) remains written.

## Plagne’s exact-order bound for additive bases

The Lean module [`PlagneExactOrder.lean`](../lean/Conjectures/PlagneExactOrder.lean) proves Conjecture 28 for every $`h\ge48`$ without hypotheses and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/plagne-exact-order/FORMALIZATION.md). Run `python3 results/plagne-exact-order/verify.py` with the Python standard library. The [proof](../results/plagne-exact-order/PROOF.md) reduces the orders from 7 through 47 to 14 possible size profiles and 20 cases including the modulus. The verifier tests 5,998 translations of matching sets and finds no cover. This calculation is essential to the proof. The [verification record](../results/plagne-exact-order/REVIEW.md) explains the larger and smaller orders.

## Draganić and Girão’s linear chord question

The Lean modules [`LinearChordFraction`](../lean/Conjectures/LinearChordFraction.lean) prove the full theorem and are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/linear-chord-fraction/FORMALIZATION.md). Run `python3 -I -B results/linear-chord-fraction/checks.py` from the repository root. It enumerates matchings between two paths and path covers in a graph with shared attachment sites. The [audit](../results/linear-chord-fraction/REVIEW.md) gives the counts and scope. The [existence proof](../results/linear-chord-fraction/PROOF.md) is independent of these computations.

## Biggs and Ito’s even-girth question and fixed-radius Moore bounds

The [uniform bounds](../lean/Conjectures/MooreUniformResult.lean) cover odd girth and diameter. For even girth and bipartite diameter the logarithmic bounds require a positive gap at h = 4 and 6. The [diameter-three bound](../lean/Conjectures/MooreNormResult.lean) has exponent 4/5. The shared check runs through `scripts/verify_lean.sh`. See the [proof and checks](../results/moore-fixed-radius/README.md).

Read the [even-girth proof](../results/moore-fixed-radius/EVEN.md), the [odd-girth and diameter proof](../results/moore-fixed-radius/PROOF.md) and the [source and scope audit](../results/moore-fixed-radius/SOURCES.md). Run `python3 -B results/moore-fixed-radius/check.py` and `python3 -B results/moore-fixed-radius/check_even.py` for the finite identity checks.

For the [diameter-three supplement](../results/moore-fixed-radius/diameter-three/README.md), run `python3 -B results/moore-fixed-radius/diameter-three/check.py` for the cycle and entropy count and `python3 -B results/moore-fixed-radius/diameter-three/check_lists.py` for the two path lists and residual estimate. Both use exact arithmetic. The [written four-fifths proof](../results/moore-fixed-radius/diameter-three/TRACE-NORM.md) separates spectral clusters. The [formal spectral proof](../lean/Conjectures/MoorePriceResult.lean) sums a logarithmic inequality over the full spectrum.

## Erdős’s square-modulus density question

The Lean module [`Erdos676Concentration.lean`](../lean/Conjectures/Erdos676Concentration.lean) proves the uniform concentration estimate and both corollaries. The Lean module [`Erdos676SquareDensity.lean`](../lean/Conjectures/Erdos676SquareDensity.lean) proves the density criterion and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-676-square-density/FORMALIZATION.md). Run `python3 results/erdos-676-square-density/check.py` for the finite checks of the pair counts, compatible residues, progression bound and truncation losses. The [proof](../results/erdos-676-square-density/proof.md) is analytic and uses no computation. The [audit](../results/erdos-676-square-density/audit.md) records the endpoints and the limits of these checks.

## Erdős’s jump problem for triples

Read the [uniform separation proof](../results/erdos-1075-triples/PROOF.md) and [audit](../results/erdos-1075-triples/REVIEW.md). The checks cover the link restrictions, pair and triple completions, rational certificates in the two-row case and the masks used in the limit argument. The general question at $`2/9`$ remains open.

```sh
python3 -I -B results/erdos-1075-triples/three_check.py
python3 -I -B results/erdos-1075-triples/check.py
python3 -I -B results/erdos-1075-triples/two.py
python3 -I -B results/erdos-1075-triples/diffuse.py
```

## Erdős’s jump conjecture for 4-graphs

The Lean module [`Erdos1075UniformityFour.lean`](../lean/Conjectures/Erdos1075UniformityFour.lean) proves that $`3/32`$ is a non-jump for 4-graphs and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-1075-uniformity-four/FORMALIZATION.md). Read the [proof](../results/erdos-1075-uniformity-four/PROOF.md) and [source comparison and self-audit](../results/erdos-1075-uniformity-four/REVIEW.md). Run `python3 results/erdos-1075-uniformity-four/four_check.py` for the rational margins and finite edge tests, and `python3 results/erdos-1075-uniformity-four/bernstein.py` for a second proof of the last scalar inequality by nonnegative coefficients. Both use only the standard library. Neither checks the entire argument.

## Green–Ruzsa’s prime sumset prediction

The Lean module [`GreenRuzsaPrimeSumsets.lean`](../lean/Conjectures/GreenRuzsaPrimeSumsets.lean) proves the sumset lower bound and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/green-ruzsa-prime-sumsets/FORMALIZATION.md). The [sumset proof](../results/green-ruzsa-prime-sumsets/PROOF.md) counts distinct outputs after rotating the same input word. The [difference-set proof](../results/green-ruzsa-prime-sumsets/DIFFERENCES.md) handles symmetry under negation. See the [review record](../results/green-ruzsa-prime-sumsets/REVIEW.md) for the scope of the following finite checks.

```sh
python3 results/green-ruzsa-prime-sumsets/verify.py
python3 results/green-ruzsa-prime-sumsets/check_differences.py
```

## Malen’s five-colour sphere question

Run `python3 -I -O -B results/malen-five-sphere/verify.py` for exact rational checks on 68 angular samples, 2,258 transverse pairs and 88 boundary chords. The [proof](../results/malen-five-sphere/proof.md) uses measure, topology and compactness to exclude four measurable colours. Lean [proves the theorem](../lean/Conjectures/SphereFiveMain.lean). The program only checks selected identities and the endpoint colouring convention. See the [audit](../results/malen-five-sphere/audit.md) for sources and limits.

## Regular-simplex sphere covering conjecture

Run `python3 -I -O -B results/simplex-sphere-cover/verify.py` to check the stationary equations, second-order coefficients and their redistribution in dimensions four through nine. See the [proof](../results/simplex-sphere-cover/proof.md) for why all global diameter pairs are covered and the [author audit](../results/simplex-sphere-cover/sources.md) for the expected values. Dimension four is a zero-gain control for the deformation. For the [sharp lower bound](../results/simplex-sphere-cover/global.md), the script checks the endpoint inequalities, the energy margin, the discriminant and the graph cases among all 618 connected supports of minimum degree two in the Petersen graph. The [linear stability proof](../results/simplex-sphere-cover/stability.md) is analytic. The same command checks all 32,768 ordered generator pairs for the [four-dimensional cube construction](../results/simplex-sphere-cover/limit.md), with 64 exact equalities. The [volume bound](../results/simplex-sphere-cover/deficit.md) and the limiting argument are analytic. These results have no independent review, and the shared Lean package does not cover them. An [external Lean proof](../results/simplex-sphere-cover/README.md#external-lean-proof-of-the-mission-goal) covers the disproof in dimensions at least five.

## Minimal bases of orders four and five

Run `python3 -I -B results/erdos-nathanson-simultaneous-orders/check.py`. It checks the order-four congruences at moduli 7 through 32 and a finite set of symbolic comparisons involving whole groups, including singletons. See the [proof](../results/erdos-nathanson-simultaneous-orders/construction.md) for arbitrary parameters and the [source and review record](../results/erdos-nathanson-simultaneous-orders/REVIEW.md) for the use of Pilatte’s theorem and the limits of the checks. The proof has no computer-assisted step. It has had self-review only and has no Lean formalization.

## Ruzsa’s two-sided stability question at the proposed sublogarithmic rate

Run `python3 -I -O -B results/ruzsa-slow-bases/check.py` to check the finite-field counts, digit carries, quotient transfer, graph reconstruction, shifted prime powers and frequency classes. The [audit](../results/ruzsa-slow-bases/audit.md) describes the tests and the [proof](../results/ruzsa-slow-bases/) treats the infinite set.

For the [proposed rate](../results/ruzsa-slow-bases/endpoint/solution.md) also run the following from the repository root.

```sh
python3 -I -O -B results/ruzsa-slow-bases/endpoint/check_endpoint.py
python3 -I -B results/ruzsa-slow-bases/endpoint/check_solution.py
```

The first checks the approximation of boxes, convexity and weighted matching estimates. The second tests digit grids, cuts, norm comparisons, separation of two roots and the primitive representation bound. See the [audit](../results/ruzsa-slow-bases/endpoint/review.md) for counts and limits of these tests.

## Grekos’s typical order problem

The Lean module [`GrekosTypicalOrder.lean`](../lean/Conjectures/GrekosTypicalOrder.lean) proves the upper bound $`S(3)\le 5`$, and the modules in `lean/Conjectures/GrekosTypicalOrder/` prove the lower-bound construction and `GrekosTypicalOrder.S_three_eq_five` for subsets of $`\mathbb N`$ with no hypothesis. They are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/grekos-typical-order/FORMALIZATION.md). Run `python3 -I -B results/grekos-typical-order/check.py`. It checks finite examples of the auxiliary construction at moduli 7, 11, 13 and 25, including repeated terms, the marked pair condition and replacement sums. The [upper bound](../results/grekos-typical-order/upper.md) and [lower construction](../results/grekos-typical-order/lower.md) are written arguments independent of these tests. See [sources and review](../results/grekos-typical-order/REVIEW.md) for the tested cases and proof checks. Self-review only for the written proof; the statement for subsets of $`\mathbb N`$ is formalized in Lean.

## Plagne’s asymptotic typical order problem

The [construction](../lean/Conjectures/GrekosGrowthEstimate.lean) prescribes the order after every subset of the marks is deleted. The two bounds imply that S(h)/h tends to 2. The [uniform bound](../lean/Conjectures/GrekosUniformBound.lean) controls exceptional deletions independently of the basis. The shared check runs through `scripts/verify_lean.sh`. See the [formalization scope](../results/grekos-order-growth/FORMALIZATION.md). Run `python3 -I -B results/grekos-order-growth/check.py`. It checks the coefficient vectors, lifts across digit blocks, residue choices, and the condition that forces an entire row of terms. The [written proof](../results/grekos-order-growth/) gives the infinite construction and the [array proof](../results/grekos-order-growth/upper.md) of the upper bound. Neither argument relies on the script. The [review record](../results/grekos-order-growth/REVIEW.md) distinguishes the self-reviewed modular proof from the concurrent external digit-block proof and its reported Lean checks.

## The logarithmic gap in Fourier dimension

The [dimension bound](../lean/Conjectures/FourierSignDimension.lean) holds for all Boolean signs, and the [address examples](../lean/Conjectures/FourierSignSharp.lean) attain its order. The [adaptive tree](../lean/Conjectures/FourierSignDepth.lean) has depth exponent 0.49975. The shared check runs through `scripts/verify_lean.sh`. See the [proof and checks](../results/fourier-sparsity-dimension/README.md).

Run `python3 -B results/fourier-sparsity-dimension/check.py` with assertions enabled. The script checks the exponent comparisons, signed trace identities, all Boolean signs through dimension four up to global sign, finite quotient examples and conditional probability identities. The [general proof](../results/fourier-sparsity-dimension/PROOF.md) needs no computation. See [sources and scope](../results/fourier-sparsity-dimension/REVIEW.md).

## Sharp Fourier rank for plateaued spectra and the dimension of bent families

The Lean module [`PlateauedFourierRank.lean`](../lean/Conjectures/PlateauedFourierRank.lean) proves the sharp inequality, the plateaued and bent bounds and both sharpness constructions, and is part of the `scripts/verify_lean.sh` package gate; see the [formalization scope](../results/plateaued-fourier-rank/FORMALIZATION.md). For an independent finite cross-check, run `python3 -B results/plateaued-fourier-rank/check.py` with assertions enabled. The script checks the sharp inequality on all Boolean signs through dimension four up to global sign, the period graph, recursive supports, signed convolution and all members of the constructed bent families through six variables. The [general proof](../results/plateaued-fourier-rank/PROOF.md) needs no computation. See [sources and scope](../results/plateaued-fourier-rank/REVIEW.md).

## Eriksson’s high-dimensional sparse-ruler conjecture

The Lean module [`ErikssonHighDimensionalRulers.lean`](../lean/Conjectures/ErikssonHighDimensionalRulers.lean) proves the main lower bound and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/eriksson-high-dimensional-rulers/FORMALIZATION.md). Run `python3 results/eriksson-high-dimensional-rulers/verify.py` for exact checks of the small grids, representative graphs, cyclic lifts and [planar contour estimates](../results/eriksson-high-dimensional-rulers/PLANAR.md). The [written proof](../results/eriksson-high-dimensional-rulers/PROOF.md) establishes the general inequalities. See the [verification record](../results/eriksson-high-dimensional-rulers/REVIEW.md) for the tested ranges and the separate dependency of the supplementary bound.

## Eze–Jajcay’s cage questions and the fixed-degree Moore bounds

The [exponential gap](../lean/Conjectures/CageMassResult.lean) holds on multiples of 257 at fixed degree and [disproves BB2](../lean/Conjectures/CageMassEnd.lean). The arbitrary-girth and arbitrary-diameter statements, including BB3, remain written. The shared check runs through `scripts/verify_lean.sh`. See the [proof and checks](../results/bermond-bollobas-cages/README.md).

Run `python3 -B results/bermond-bollobas-cages/all-girths/check.py` for exact walk matrices, mixed traces and numerical interpolation tests. The [all-girth proof](../results/bermond-bollobas-cages/all-girths/PROOF.md) also gives the fixed-degree diameter statements. Its [review](../results/bermond-bollobas-cages/all-girths/REVIEW.md) records the two supporting lemmas and their scope.

Run `python3 -B results/bermond-bollobas-cages/check.py` for exact prime and exponent margins and sample numerical checks of the trigonometric identities in the [quantitative progression proof](../results/bermond-bollobas-cages/PROOF.md). See its [separate review](../results/bermond-bollobas-cages/SOURCES.md).

## Binary Sidon spaces and cyclic orbit codes at half dimension

The Lean module [`BinarySidonCyclicCodes.lean`](../lean/Conjectures/BinarySidonCyclicCodes.lean) proves the results on cyclic orbit codes. The Lean module [`BinarySidonSpaces.lean`](../lean/Conjectures/BinarySidonSpaces.lean) proves the nonexistence theorem for every $`k\ge4`$. Both are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/binary-sidon-spaces/FORMALIZATION.md). Run `python3 -B results/binary-sidon-spaces/check.py` with assertions enabled. The standard-library script expands the ten-row determinant over the binary field with independent coefficients. It checks the extreme terms, the power-sum and translation supports for dimensions 4 through 14, and the positive examples in dimensions two and three. The [proof](../results/binary-sidon-spaces/PROOF.md) handles arbitrary dimensions without a computer search. See the [source and review record](../results/binary-sidon-spaces/REVIEW.md).

## Carlet’s linear structure question for APN maps

The Lean modules [`CarletAPNLinearStructures.lean`](../lean/Conjectures/CarletAPNLinearStructures.lean) and [`CarletAPNLinearStructuresBounds.lean`](../lean/Conjectures/CarletAPNLinearStructuresBounds.lean) prove all three theorems and are part of the `scripts/verify_lean.sh` package gate; see the [formalization scope](../results/carlet-apn-linear-structures/FORMALIZATION.md). For an independent finite cross-check, run `python3 -B results/carlet-apn-linear-structures/check.py` with assertions enabled. The script enumerates normalized functions through dimension three, tests the cube maps in dimensions three through six, verifies the pair counts and Walsh identities, and checks a Sidon set in nine dimensions with nonzero vector sum. The [general proof](../results/carlet-apn-linear-structures/PROOF.md) needs no computation. See [sources and scope](../results/carlet-apn-linear-structures/REVIEW.md).

## Botsford’s interval-difference and cycle-spectrum conjectures

The Lean module [`BotsfordCycleSpectra.lean`](../lean/Conjectures/BotsfordCycleSpectra.lean) proves the lower half of the interval-difference theorem and the parity-case count, and derives the upper half from two stated hypotheses; it is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/botsford-cycle-spectra/FORMALIZATION.md). Read the [boundary argument](../results/botsford-cycle-spectra/BOUNDARY.md) and [difference-set proof](../results/botsford-cycle-spectra/DIFFERENCES.md) together. The [review record](../results/botsford-cycle-spectra/REVIEW.md) identifies the required savings and the extra even lengths in the two-hub family. To reproduce the counts from the published tables and enumerate all small attachment patterns, run the following command from the repository root.

```sh
python3 results/botsford-cycle-spectra/verify_counts.py
```

The finite checks are supplementary. The asymptotic proofs are written and have no Lean verification.

## Erdős’s minimum-degree problem for four-critical graphs

The [two bounds](../lean/Conjectures/Erdos1032Result.lean) give order n/log n for the maximum minimum degree of four-critical graphs at all large orders. The upper bound is due to Ethan Yang. The shared check runs through `scripts/verify_lean.sh`. See the [proof and checks](../results/erdos-1032-order/README.md).

Run `python3 results/erdos-1032-order/verify.py` to check small triangle powers, the address trees, single-conflict colorings and the local conditions on the return edges. The [main proof](../results/erdos-1032-order/PROOF.md) and [implementation](../results/erdos-1032-order/ROUTING.md) give the general argument. [Scope of the checks](../results/erdos-1032-order/REVIEW.md)

## Tyomkyn–Uzzell’s twin threshold in strong Turán stability

Run `python3 results/tyomkyn-uzzell-twins/check_twins.py` to check the branching inequalities, small marked families, the clique search and five examples before and after saturation. The [proof](../results/tyomkyn-uzzell-twins/PROOF.md), [counting lemma](../results/tyomkyn-uzzell-twins/COVERS.md) and [constructions](../results/tyomkyn-uzzell-twins/CONSTRUCTIONS.md) give the general argument. [Scope of the checks](../results/tyomkyn-uzzell-twins/REVIEW.md)

## Erdős’s nine-color critical graph conjecture

Run `python3 results/erdos-917-critical-graphs/verify.py` for the explicit coloring checks on four graphs. For an optional SAT cross-check with `python-sat` installed, run `python3 results/erdos-917-critical-graphs/check_sat.py`. Both scripts use the same graph generator. The [proof](../results/erdos-917-critical-graphs/PROOF.md) is independent of the calculations. See the [test cases and review limits](../results/erdos-917-critical-graphs/REVIEW.md).

## Chae–Lee’s vanishing exponent conjecture

The Lean module [`ChaeLeeLargeOrder.lean`](../lean/Conjectures/ChaeLeeLargeOrder.lean) proves the full theorem and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/chae-lee-large-order/FORMALIZATION.md). Run `python3 -I -B -O results/chae-lee-large-order/check_selection.py` from the repository root. It checks projection, greedy coverage, translation losses, reuse of intervals and padding. The [proof](../results/chae-lee-large-order/PROOF.md) gives the asymptotic bound. The [author’s audit](../results/chae-lee-large-order/AUDIT.md) records the source, scope and test counts. There is no independent review or Lean verification.

## Hutchinson–Richter–Seymour’s uniform width question

Run `python3 -I -B results/hutchinson-richter-seymour/check_width.py` with Python 3.12 or later. The [checker](../results/hutchinson-richter-seymour/check_width.py) reconstructs three triangulations, checks their vertex links, genera, degrees and short distances in the filling disk, and tests the inner lists and 72 palette cases. These [finite checks](../results/hutchinson-richter-seymour/AUDIT.md) illustrate the [construction](../results/hutchinson-richter-seymour/README.md). The proof works independently of them. The [Lean proof](../results/hutchinson-richter-seymour/FORMALIZATION.md) of the theorem is part of the `scripts/verify_lean.sh` package gate.

## Kotrbčík et al.’s double-torus coloring question

```bash
python3 -I -B results/grunbaum-even-double-torus/check_even.py
python3 -B results/grunbaum-even-double-torus/check_minima.py
```

The Lean module [`GrunbaumEvenDoubleTorus.lean`](../lean/Conjectures/GrunbaumEvenDoubleTorus.lean) proves the properties of the double-torus example, including non-colorability, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/grunbaum-even-double-torus/FORMALIZATION.md). The first checker verifies the [double-torus example](../results/grunbaum-even-double-torus/README.md), its two Petersen completions, all perfect matchings and the Petersen rotation calculation. The second checks the weak snarks, enumerates partitions of angles into facial cycles, tests orientability and computes [map isomorphism classes](../results/grunbaum-even-double-torus/MAPS.md). The [minimum proof](../results/grunbaum-even-double-torus/MINIMA.md) also relies on the published count of small weak snarks, as explained in the [audit](../results/grunbaum-even-double-torus/EVEN-AUDIT.md).

## Matijasevick’s odd-target conjecture

The Lean module [`Erdos361OddTarget.lean`](../lean/Conjectures/Erdos361OddTarget.lean) proves Conjecture 9.4 using [the proof of the sparse Freiman lemma](../lean/Conjectures/FreimanSparse.lean). The package check includes both modules. See the [formalization scope](../results/erdos-361/FORMALIZATION.md). Run `python3 results/erdos-361/check.py` from the repository root. It tests the residue classification for prime powers through eleven and enumerates five small subset-sum examples. The [written proof](../results/erdos-361/PROOF.md) establishes the eventual claim. [Source audit and limits](../results/erdos-361/REVIEW.md)

## Ackelsberg–Richter’s Freiman theorem for density

Run `python3 results/ackelsberg-richter-density-freiman/check.py` from the repository root. It tests dyadic widths with both endpoint conventions and the residue obstructions for a common radius. These finite checks are supplementary. The [proof](../results/ackelsberg-richter-density-freiman/PROOF.md) uses a lattice of characters and a limiting argument. See the [source and scope audit](../results/ackelsberg-richter-density-freiman/REVIEW.md).

## Erdős–Pomerance’s mean matching conjecture

Run from the repository root.

```sh
python3 results/erdos-pomerance-mean-matching/check.py
```

The Lean module [`ErdosPomeranceMeanMatching.lean`](../lean/Conjectures/ErdosPomeranceMeanMatching.lean) proves the upper bound from two explicit analytic hypotheses and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-pomerance-mean-matching/FORMALIZATION.md). The [checker](../results/erdos-pomerance-mean-matching/check.py) compares exact matchings over complete small periods with the constructions and obstructions in the [integer](../results/erdos-pomerance-mean-matching/PROOF.md) and [prime](../results/erdos-pomerance-mean-matching/PRIMES.md) proofs. These are consistency tests. The asymptotics rely on the written arguments. See the [source and proof audit](../results/erdos-pomerance-mean-matching/REVIEW.md) for scope and review status.

## Erdős–Freud sumsets and quasi-Sidon sets

Run the standard-library tests with assertions enabled.

```sh
python3 results/erdos-819-quasi-sidon/check.py
python3 results/erdos-819-quasi-sidon/check_digits.py
python3 results/erdos-819-quasi-sidon/sharp/verify.py
```

These check the earlier reflection estimates, the private digit blocks, exact integer lifts with and without carries, the dilation count and finite convolution identities. The limiting arguments are in the [written proof](../results/erdos-819-quasi-sidon/sharp/README.md) and [whole sumset curve](../results/erdos-819-quasi-sidon/sharp/curve.md). The [Lean record](verification/shared-lean-20261218.md#sumcurvemain) gives commands for all three limits. See [sources and self-audit](../results/erdos-819-quasi-sidon/sharp/REVIEW.md) for scope.

## Rohrbach’s two-stamp problem (Erdős 791)

Run the two standard-library checks from the repository root.

```sh
python3 -I -B results/rohrbach-finite-bases/certificate.py
python3 -I -B results/rohrbach-finite-bases/verify.py
```

The first recomputes the rational range bound from every one-sided density value in the [witness](../results/rohrbach-finite-bases/witness.md). The second exercises the integer covering lemma in both directions, multi-bucket linear systems and the exceptional-block repair. The [Lean proof](verification/shared-lean-20261218.md#rohrbachbrackets) covers both limits, the variational formula, the numerical witness and the finite brackets. See the [audit](../results/rohrbach-finite-bases/REVIEW.md) for the exact scope.

## Faust–Tait’s fixed-order postage stamp limit

Run the standard-library [arithmetic check](../results/faust-tait-postage-limit/verify.py) from the repository root.

```sh
python3 -I -B results/faust-tait-postage-limit/verify.py
```

It tests decoding with carries, signed and simultaneous differences, all targets in a sample block, three coupled buckets, and exceptional-block repairs including clipping at the upper endpoint. See the [audit](../results/faust-tait-postage-limit/REVIEW.md) for the counts. The [Lean proof of Conjecture 1.5](verification/shared-lean-20261218.md#postagemain) gives convergence for integer and nonnegative denominations. The [written proof](../results/faust-tait-postage-limit/README.md) also identifies the limiting constants and treats restricted bases.

## Kohonen’s symmetry question for extremal two-stamp bases

The Lean module [`KohonenExtremalSymmetry.lean`](../lean/Conjectures/KohonenExtremalSymmetry.lean) proves the finite upper bound and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/kohonen-extremal-symmetry/FORMALIZATION.md). Run `python3 -I -B results/kohonen-extremal-symmetry/verify.py` from the repository root for the [finite estimates](../results/kohonen-extremal-symmetry/bounds.md) and the [kernel bounds](../results/kohonen-extremal-symmetry/kernels.md) for [all restricted bases](../results/kohonen-extremal-symmetry/restricted.md). The [proof](../results/kohonen-extremal-symmetry/README.md) also uses the [ordinary lower construction](../results/rohrbach-finite-bases/README.md). See the [scope and audit](../results/kohonen-extremal-symmetry/REVIEW.md).

## Tengely–Ulas–Zygadło’s fixed-term multiplicity conjecture

Run `python3 results/tengely-ulas-zygadlo/check.py` from the repository root. It checks the six small term counts and classifies the possible omissions directly through 320 summands. The [written argument](../results/tengely-ulas-zygadlo/PROOF.md) proves unbounded multiplicity in every arithmetic progression of term counts. The [source and audit](../results/tengely-ulas-zygadlo/REVIEW.md) distinguish the other questions about the equation.

## Erdős–Selfridge least-common-multiple exceptions

Run both commands from the repository root with Python 3.12 or later.

```sh
python3 results/erdos-1095-uniform-lcm/witnesses.py
python3 results/erdos-1095-uniform-lcm/bridge.py
```

The first checks the five small minima and 448 interval witnesses through 100,000. The second establishes the numerical sieve inequalities in all 740 blocks through four million. The [written proof](../results/erdos-1095-uniform-lcm/PROOF.md) derives the finite certificate tests and proves the bound for every larger index.

## Hegyvári–Hennecart–Plagne’s restricted-gap conjecture

Run `python3 results/hhp-gap-monotonicity/verify.py` for the digit and label checks, then `python3 results/hhp-gap-monotonicity/cross_check.py` for the carry and marker-subset calculations from the displayed data. Use Python 3 with assertions enabled. The [elementary disproof](../results/hhp-gap-monotonicity/COUNTEREXAMPLE.md) is self-contained. The [smaller example](../results/hhp-gap-monotonicity/SPECTRUM.md) uses the finite residue certificate.

## Erdős’s reciprocal growth question for consecutive sums

The Lean module [`ErdosReciprocalGrowthDivisorBound.lean`](../lean/Conjectures/ErdosReciprocalGrowthDivisorBound.lean) proves the divisor estimate that the construction needs and the unconditional theorem. The Lean module [`ErdosConsecutiveReciprocalGrowth.lean`](../lean/Conjectures/ErdosConsecutiveReciprocalGrowth.lean) proves the construction. Both are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-consecutive-reciprocal-growth/FORMALIZATION.md). Run `python3 results/erdos-consecutive-reciprocal-growth/check_reciprocal_growth.py` to check the symmetric repairs, their effect on consecutive sums and small admissible extensions. The [proof](../results/erdos-consecutive-reciprocal-growth/reciprocal-growth.md) establishes the infinite construction without computation. See the [scope and prior work](../results/erdos-consecutive-reciprocal-growth/reciprocal-sources.md).

## Lê–Qiu’s order ratio for cyclic groups

The Lean module [`LeQiuExactRatio.lean`](../lean/Conjectures/LeQiuExactRatio.lean) proves the whole theorem, including the finite range, with no assumed hypothesis. The Lean module [`LeQiuOrderRatio.lean`](../lean/Conjectures/LeQiuOrderRatio.lean) proves the lower bound unconditionally and the asymptotic from Kneser’s theorem, an explicit hypothesis there. Both are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/le-qiu-order-ratio/FORMALIZATION.md). Run `python3 results/le-qiu-order-ratio/verify.py` using only the standard library. The [asymptotic proof](../results/le-qiu-order-ratio/PROOF.md) is analytic. The stronger all-orders result uses a separate finite check below 4,096, including 2,980 triples for possible ties. See the [source and verification record](../results/le-qiu-order-ratio/REVIEW.md).

## Shiu’s harmonic denominator counting conjecture

The Lean module [`ShiuHarmonicDenominators.lean`](../lean/Conjectures/ShiuHarmonicDenominators.lean) proves the gap theorem from Emsalem’s hyperplane bound, an explicit hypothesis, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/shiu-harmonic-denominators/FORMALIZATION.md). Run `python3 results/shiu-harmonic-denominators/check_example.py` to reproduce Shiu’s cancellation interval from 54 through 87 by exact fraction arithmetic. The unbounded multiplicative gaps are proved using prime frequencies and simultaneous approximation. [Proof](../results/shiu-harmonic-denominators/PROOF.md) · [Independent review](../results/shiu-harmonic-denominators/REVIEW.md)

## Erdős’s common-difference discrepancy problem

Run `python3 -I -O -B results/erdos-177-discrepancy/verify.py` to check reduced-fraction intersections, stopped continued-fraction partitions and automatic block correlations. The general conclusions rest on [written proofs](../results/erdos-177-discrepancy/). [Author checks and scope](../results/erdos-177-discrepancy/CHECKS.md)

## Klotz’s logarithmic densities

The Lean module [`KlotzLogarithmicDensity.lean`](../lean/Conjectures/KlotzLogarithmicDensity.lean) proves the full classification and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/klotz-logarithmic-density/FORMALIZATION.md). The [written proof](../results/klotz-logarithmic-density/proof.md) has no computational dependencies. Check inequality (1) before taking limits, the uniform bound on primitive sets, and the order in which the two thresholds are chosen. The [source notes](../results/klotz-logarithmic-density/prior-art.md) describe the normalization in Klotz and the separate single-equation question.

## Erdős and Graham’s factorial-sum divisibility problem

The Lean module [`Erdos404FactorialSums.lean`](../lean/Conjectures/Erdos404FactorialSums.lean) and its submodules prove the fixed-start theorem for Erdős 404. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-404-factorial-sums/FORMALIZATION.md). Run `python3 -I -O -B results/erdos-404-factorial-sums/check-identities.py` to check small Hankel matrices, determinant transitions and the integrated Fourier inequality on translation orbits. The [author's audit](../results/erdos-404-factorial-sums/review.md) gives the counts and limits of these checks. The proofs are written arguments.

## Erdős–Graham on approximation by unit fractions

Run `python3 -I -O -B results/erdos-312-unit-fractions/verify.py` to check the lifting of subsums through compression, the count by cofactors, and the mean and variance of the mixture on finite examples. The general bound and the prime reduction use the [written proofs](../results/erdos-312-unit-fractions/).

Run the two additional checks with assertions enabled.

```sh
python3 -I -B results/erdos-312-unit-fractions/check_heavy.py
python3 -I -B results/erdos-312-unit-fractions/check_curve_sieve.py
```

These check exact probability laws, ranks of residue matrices and interpolation examples. The [review record](../results/erdos-312-unit-fractions/REVIEW.md) describes the analytical steps and the limits of these checks.

## Erdős’s all-length unit-fraction problem

The Lean module [`Erdos301Density.lean`](../lean/Conjectures/Erdos301Density.lean) and its submodules prove the density theorem for Erdős 301. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-301-density/FORMALIZATION.md). Run `python3 results/erdos-301-density/check_density.py` for exact subset-sum maxima, the prime decompositions through 16 and two finite divisor bounds. The [proof](../results/erdos-301-density/proof.md) gives the upper limit and controls exceptional sizes. The [source notes](../results/erdos-301-density/prior-art.md) distinguish the result from existing bounds and from the two-summand problem.

Run `python3 results/erdos-301-density/check_trees.py` for the [compatible-split theorem](../results/erdos-301-density/tree-removal.md). It reconstructs branch sums and checks the exponent margins on small trees. The [audit](../results/erdos-301-density/tree-audit.md) distinguishes these finite calculations from the written argument and the remaining crossing case.

Run `python3 results/erdos-301-density/ordinary/check_marginals.py` for the [three-summand estimate](../results/erdos-301-density/ordinary/proof.md). It checks the four root descriptions of an exact identity, finite local congruences, the diagonal margin and the interval summation. The [second moment](../results/erdos-301-density/ordinary/second-moment.md) is proved in writing.

The [common-position proof](../results/erdos-301-density/crossing/) and [transfer theorem](../results/erdos-301-density/transfer/) supply ingredients for the [four-position threshold](../results/erdos-301-density/four/). Run these from the root with assertions enabled.

```sh
python3 -B results/erdos-301-density/crossing/check_common.py
python3 -B results/erdos-301-density/transfer/check_transfer.py
python3 -B results/erdos-301-density/four/check_four.py
```

These check reconstructions, incidence ranks, congruences, samples for all graph shapes and numerical margins. The asymptotic removal, projection and matching arguments are written proofs.

## Local transversals of uniform hypergraphs

Read the [general proof](../results/erdos-local-transversals/GROWING.md) and [quantitative two-point proof](../results/erdos-local-transversals/PROOF.md) with the [general](../results/erdos-local-transversals/GROWING-CHECKS.md) and [two-point](../results/erdos-local-transversals/AUDIT.md) audits. Read the [partition proof](../results/erdos-local-transversals/PARTITIONS.md) with its [matching lemma](../results/erdos-local-transversals/MATCHING.md) and [audit](../results/erdos-local-transversals/CHECKS.md). The programs check finite examples of the group construction, interpolation, estimates, conditional survival probabilities and partition choices. [Lean](../results/erdos-local-transversals/FORMALIZATION.md) proves Theorems 1 and 2 of the general proof as part of the `scripts/verify_lean.sh` package gate; the other asymptotic claims rely on the written proofs.

The [fixed-seven proof](../results/erdos-local-transversals/fixed-seven/README.md) uses additive scores on blocks. The fourth program checks the slot patterns, local pricing inequalities and finite switches between tied deletion choices. [Scope and audit](../results/erdos-local-transversals/fixed-seven/audit.md)

```sh
python3 -I -B results/erdos-local-transversals/check_large_sample.py
python3 -I -B results/erdos-local-transversals/check_growing.py
python3 -I -B results/erdos-local-transversals/check_partitions.py
python3 -I -B results/erdos-local-transversals/fixed-seven/check.py
```

## Erdős–Hajnal–Tuza local transversal problem

The Lean module [`Erdos616LocalTransversals.lean`](../lean/Conjectures/Erdos616LocalTransversals.lean) proves the stronger upper bound and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-616-local-transversals/FORMALIZATION.md). Run `python3 -I -B results/erdos-616-local-transversals/check_linear_errors.py` for the rational bounds, complementary split comparisons and padding in the [stronger estimate](../results/erdos-616-local-transversals/LINEAR-ERRORS.md). See the [proof of the split lemma](../results/erdos-616-local-transversals/SPLIT-SYMMETRY.md) and [author checks](../results/erdos-616-local-transversals/LINEAR-AUDIT.md).

For the first explicit bound run `python3 -I -B results/erdos-616-local-transversals/check.py` for the numerical slack, the 30-row example and the distance obstruction on the pairs of a six-set. The [proof](../results/erdos-616-local-transversals/PROOF.md) and [geometric lemma](../results/erdos-616-local-transversals/FINITE-ROWS.md) give the general upper bound. See the [source audit](../results/erdos-616-local-transversals/AUDIT.md) for scope and limitations.

## Erdős–Graham’s two-colour prime covering problem

Compare the [construction](../results/erdos-467-two-prime-covers/smooth-split.md) with the [restricted lower bound](../results/erdos-467-two-prime-covers/middle-interval.md). The [author checks](../results/erdos-467-two-prime-covers/audit.md) specify the ranges of the analytic inputs, the character estimates and how the factors of a missed point are recovered. The [admissible-tuple tradeoff](../results/erdos-467-two-prime-covers/balanced-partitions.md) permits arbitrary residues under a different assumption on the primes. The three proofs are written. The unrestricted problem remains open.

## Erdős similarity for two summands

The Lean module [`Erdos120Sumsets.lean`](../lean/Conjectures/Erdos120Sumsets.lean) proves the two-summand theorem and both examples. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-120-similarity/FORMALIZATION.md). Run `python3 -I -B -O results/erdos-120-similarity/check_sumsets.py`. The [audit](../results/erdos-120-similarity/AUDIT.md) explains the exact phase, interval and probability checks. The [two-summand theorem](../results/erdos-120-similarity/SUMSETS.md) is a written partial result.

## Growing totals in two harmonic intervals

Run `python3 -I -O -B results/erdos-288-harmonic-intervals/check.py` with Python 3.12. The [audit](../results/erdos-288-harmonic-intervals/audit.md) lists the exact rational examples for the inverse expansions, pivots, Taylor orders and derivative ranks. The [uniform separation estimate](../results/erdos-288-harmonic-intervals/proof.md) is a written argument.

## Burr–Erdős–Graham–Li conjecture on powers

Read the [written proofs](../results/erdos-124-powers/) and [source and proof checks](../results/erdos-124-powers/density-audit.md). Run `python3 results/erdos-124-powers/check_paths.py` to check the index arithmetic on 481,738 far and 107,918 nearby crossing pairs. The general translation bound and the limiting assertions are analytic.

For the [general density supplement](../results/erdos-124-powers/quadratic-growth.md), see the [witness and packing checks](../results/erdos-124-powers/quadratic-checks.md) and [product estimate](../results/erdos-124-powers/product.md). For the [window theorem](../results/erdos-124-powers/window.md), check the [deletion and averaging argument](../results/erdos-124-powers/window-audit.md). These proofs use the same finite-prefix lemma and require no computation.

## Overlap-one permutation packings

Run `python3 -I -O -B results/blitvic-kammoun-steingrimsson-overlap-one/check_six.py`. The [six-letter checks](../results/blitvic-kammoun-steingrimsson-overlap-one/SIX-AUDIT.md) test insertion identities, compare the constants in the first-zero argument, reproduce counts in two ways, restore factorials and check finite Hankel pivots. The [proof](../results/blitvic-kammoun-steingrimsson-overlap-one/SIX.md) gives all orders.

Run `python3 -I -O -B results/blitvic-kammoun-steingrimsson-overlap-one/check_range.py`. The [uniform result](../results/blitvic-kammoun-steingrimsson-overlap-one/FROM-ZERO.md) holds from the first occurrence for sufficiently long patterns at a given gap. The standard-library checks include grid minors, principal minor formulas, exact normalizations, rational Hankel pivots and numerical contour comparisons.

Run `python3 -I -O -B results/blitvic-kammoun-steingrimsson-overlap-one/check_tail.py`. The standard-library replay compares two integer recurrences, the ordering of the rows, their sums and the ratio inequality. Floating-point tests check parameters in the angular bounds and numerical derivatives for finite polynomials. The [proof](../results/blitvic-kammoun-steingrimsson-overlap-one/TAIL.md) gives the asymptotic positivity assertions.

## Erdős–Sárközy squarefree sumsets

The Lean module [`Erdos1109SquarefreeSumsets.lean`](../lean/Conjectures/Erdos1109SquarefreeSumsets.lean) proves the energy bound unconditionally and the size bound from two explicit hypotheses, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-1109-squarefree-sumsets/FORMALIZATION.md). Run `python3 -I -O -B results/erdos-1109-squarefree-sumsets/check_slicing.py`. The standard-library replay checks weighted convolution inequalities by integer rounding, small partitions into residue classes, identities for quadruples of fractions and exact exponent choices. The [written proof](../results/erdos-1109-squarefree-sumsets/slicing.md) gives the asymptotic argument, including its use of Yu's four-fraction count.

## Sidon sumset gaps

Run the integer and rational checks for [Erdős 153](../results/erdos-153-sidon-gaps/) from the repository root with assertions enabled.

```sh
python3 -I -B results/erdos-153-sidon-gaps/check_tail.py
python3 -I -B results/erdos-153-sidon-gaps/check_transfer.py
python3 -I -B results/erdos-153-sidon-gaps/check_patterns.py
```

The [distribution audit](../results/erdos-153-sidon-gaps/tail-review.md) covers quadratic tags, progressions, triangular weights and window counts. The [transfer](../results/erdos-153-sidon-gaps/transfer-review.md) and [subset](../results/erdos-153-sidon-gaps/pattern-review.md) checks cover exceptional triples, integer differences, deletions and cyclic cuts. The asymptotic arguments are written proofs.

## Erdős–Harzheim distinct consecutive sums

Run these standard-library checks from the repository root with assertions enabled.

```sh
python3 -I -B results/erdos-357-distinct-consecutive-sums/check_lower.py
python3 -I -B results/erdos-357-distinct-consecutive-sums/check_blocks.py
python3 -I -B results/erdos-357-distinct-consecutive-sums/check_quadratic.py
python3 -I -B results/erdos-357-distinct-consecutive-sums/check.py
python3 -I -B results/erdos-357-distinct-consecutive-sums/check_greedy.py
python3 -I -B results/erdos-357-distinct-consecutive-sums/check_prime_windows.py
python3 -I -B results/erdos-357-distinct-consecutive-sums/check_short.py
```

The Lean module [`Erdos357Greedy.lean`](../lean/Conjectures/Erdos357Greedy.lean) proves the greedy-sequence theorem and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-357-distinct-consecutive-sums/FORMALIZATION.md). The scripts test conflict lists, block congruences, perturbation slopes, exact floors of perturbed cubic marks, 2-adic rounding, greedy rejections, prime-power congruences and exponential floors. See the [local proof audit](../results/erdos-357-distinct-consecutive-sums/local-review.md) for the two short-sum checks. The asymptotic results use written arguments. See the [finite audit](../results/erdos-357-distinct-consecutive-sums/lower-review.md), [block audit](../results/erdos-357-distinct-consecutive-sums/block-review.md) and [sequence audit](../results/erdos-357-distinct-consecutive-sums/sequence-review.md).

## Erdős essential-component conjecture

Run `python3 -I -O -B results/erdos-1146-expansion/check.py` to check the rational records, digit positions, cube sections, primitive vectors, products of absolute values and interval endpoints for bases with common prime factors. Run `python3 -I -O -B results/erdos-1146-expansion/check_reciprocals.py` to check the height bound using the inside endpoints and the gap charges for the [reciprocal estimate](../results/erdos-1146-expansion/reciprocals.md). The [proofs](../results/erdos-1146-expansion/) are analytic. The tests cover finite examples and do not verify the ineffective uniform estimate.

## Yan–Peng disjoint-union conjecture

The Lean module [`YanPengDisjointUnions.lean`](../lean/Conjectures/YanPengDisjointUnions.lean) and its submodules prove the disjoint-union theorem for all sufficiently large total orders. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/yan-peng-disjoint-unions/FORMALIZATION.md). Run `python3 results/yan-peng-disjoint-unions/check.py` for exact-fraction examples of the sampling weights, random and deterministic rounding, and cancellation after deleting a set from a weighted host. See the [proof](../results/yan-peng-disjoint-unions/PROOF.md) and [scope of the checks](../results/yan-peng-disjoint-unions/AUDIT.md). The large-order theorem has an author self-audit and no independent mathematical review.

## Yan–Peng linear hypergraph conjecture

Read the [proof for all fixed uniformities](../results/yan-peng-linear-perfection/GENERAL.md) and [source and self-audit](../results/yan-peng-linear-perfection/GENERAL-AUDIT.md). The first script tests the list selection and embedding counts, including intersecting witnesses in a finite projective space. The remaining scripts test examples of the exact threshold argument, the quadratic range and the earlier triple embedding. All four use the Python standard library. They check finite calculations. The asymptotic proof has had no independent mathematical review or Lean verification.

```bash
python3 results/yan-peng-linear-perfection/full_check.py
python3 results/yan-peng-linear-perfection/exact_check.py
python3 results/yan-peng-linear-perfection/quadratic_check.py
python3 results/yan-peng-linear-perfection/robust_check.py
```

## Turán numbers of generalized stars (partial result)

Use the [pinned solver versions](../results/generalized-stars/sources.md). Run both integer checks and both versions of the [ordering test](../results/generalized-stars/order.py). Each solver should report `unsat` for seven four-uniform and fifteen five-uniform cases. They share the enumeration. The [large-product estimate](../results/generalized-stars/large.md) has a written proof.

```sh
python3 results/generalized-stars/examples.py
python3 results/generalized-stars/large_check.py
python3 results/generalized-stars/order.py z3
python3 results/generalized-stars/order.py cvc5
```

## Simultaneous Ulam decompositions in higher uniformity (partial result)

The [growing-gap proof](../results/ulam-multiple-decompositions/band.md) and its [extension](../results/ulam-multiple-decompositions/half.md) give their parameter comparisons explicitly. The first five commands check the sparse orders, row choices and switching counts on the stated families. The ordering lemmas for [five-sets](../results/ulam-multiple-decompositions/five-sparse.md) and [six-sets](../results/ulam-multiple-decompositions/six.md) use exact real linear arithmetic. Install the indicated versions in an isolated Python environment and check that both solvers report `unsat` on all three five-set formulas and the single six-set formula. The [written proof](../results/ulam-multiple-decompositions/) and [audit](../results/ulam-multiple-decompositions/sources.md) give the general argument and its scope.

```sh
python3 results/ulam-multiple-decompositions/check.py
python3 results/ulam-multiple-decompositions/four_check.py
python3 results/ulam-multiple-decompositions/strip_check.py
python3 results/ulam-multiple-decompositions/one_less_check.py
python3 results/ulam-multiple-decompositions/two_check.py
python3 -m pip install z3-solver==5.5.0.0 cvc5==1.5.0
python3 results/ulam-multiple-decompositions/five_order.py z3
python3 results/ulam-multiple-decompositions/five_order.py cvc5
python3 results/ulam-multiple-decompositions/six_order.py z3
python3 results/ulam-multiple-decompositions/six_order.py cvc5
```

## Ma’s generalized Zalcman conjecture

Read the [two-index proof](../results/ma-zalcman/) and its [source audit](../results/ma-zalcman/audit.md). Run `python3 -B results/ma-zalcman/check_kernel.py` for finite numerical checks of the radial derivative formulas and the kernel comparison. Run `python3 -B results/ma-zalcman/check_neighbors.py` for exact polynomial checks of 17 chain equations and 17 Milin integrals. The theorem has an analytic proof independent of these checks.

## Grinshpan’s coefficient conjecture

Lean proves the [polynomial, determinant and several-variable inequalities](../lean/Conjectures/GrinshpanUnconditional.lean) and sharpness. Goodman’s unrestricted multivalent conjecture remains open. The shared check runs through `scripts/verify_lean.sh`. See the [proof and checks](../results/goodman-multivalent/README.md).

From the repository root, run the following commands with Python assertions enabled.

```sh
python3 -B results/goodman-multivalent/check_energy.py
python3 -B results/goodman-multivalent/check_quadratic.py
python3 -B results/goodman-multivalent/check_linear.py
python3 -B results/goodman-multivalent/check_deletion.py
python3 -B results/goodman-multivalent/check_degree.py
```

The [all-degree checker](../results/goodman-multivalent/check_energy.py) verifies all 776 finite inequalities in the corrected proof. It also checks the multiplier in (14), the penalty shares and sample identities for the square root, logarithmic evolution and energy. The [earlier Lean calculation](../lean/Conjectures/GrinshpanMain.lean) assumed the analytic estimates now supplied by the [full proof](../results/goodman-multivalent/README.md#lean-verification). The quadratic and linear checks cover the numerical comparisons used in the proof. The last two scripts reproduce checks of the earlier partial results. See the [audit](../results/goodman-multivalent/all-degrees-audit.md) for the analytic arguments and limits of verification.

## Fox–Sudakov’s eight-cycle exponent question

Lean proves the [ordinary and incident thresholds](../lean/Conjectures/EightCycleThreshold.lean), including Li’s positive result, and the [sparse order](../lean/Conjectures/EightCycleSparseFinal.lean). The sharp order between 1/3 and 2/3 remains open. The shared check runs through `scripts/verify_lean.sh`. See the [proof and checks](../results/fox-sudakov-eight-cycles/README.md).

Run `python3 results/fox-sudakov-eight-cycles/check.py`, `python3 results/fox-sudakov-eight-cycles/polynomial.py` and `python3 results/fox-sudakov-eight-cycles/center.py`. These check the finite path, cycle, polynomial and common-center implications in the [sparse proof](../results/fox-sudakov-eight-cycles/sparse.md) and [threshold construction](../results/fox-sudakov-eight-cycles/polynomial.md). Run `python3 results/fox-sudakov-eight-cycles/strong.py` to test the [incident-edge routing lemma](../results/fox-sudakov-eight-cycles/strong.md) by enumerating simple cycles and checking a negative control. The [Lean check](../lean/Conjectures/EightCycleGuarantee.lean) proves the positive bound, including the six-cycle condition. See the [audit](../results/fox-sudakov-eight-cycles/audit.md) for the limits of these checks.

## Erdős–Graham’s two-set permutation problem

Run `python3 -I -B results/erdos-197-two-set-permutations/check_phase.py` with Python 3.12 or later and assertions enabled. It checks the two packing identities on cell partitions, the parity and path arguments on finite inputs, reflected offsets, the paired equality bound and odd comparisons on 13 positions. See the [author audit and exact counts](../results/erdos-197-two-set-permutations/AUDIT.md). The [proof](../results/erdos-197-two-set-permutations/) treats arbitrary one-sided enumerations and does not depend on these finite checks.

## Erdős’s logarithmic representation problem

Run `python3 -I -O -B results/erdos-66-logarithmic-bases/check.py` for the norm colors, lifted ratios, signs, plane counts, carries, rank losses, changes of modulus and reconstructed lists. See the [audit](../results/erdos-66-logarithmic-bases/audit.md) for exact counts and the [proof guide](../results/erdos-66-logarithmic-bases/) for the asymptotic argument. The earlier partial construction has a separate [row rotation test](../results/erdos-66-logarithmic-bases/earlier/check_rotation.py), run with `python3 -I -B results/erdos-66-logarithmic-bases/earlier/check_rotation.py`.

## Erdős–Sauer decomposition at bounded multiplicity

Run `python3 docs/research-results/erdos-sauer-multiplicity/check_multiplicity.py`. The [checker](research-results/erdos-sauer-multiplicity/check_multiplicity.py) tests both covers on every four-set family on six points and on larger examples. It also checks simultaneous replacements, repeated records, the coloring repair and strict finite inequalities. The [proof](research-results/erdos-sauer-multiplicity/MULTIPLICITY.md) gives the all-orders and asymptotic arguments.

## Gyires’s inequality under rank, moment or spectral bounds

Run `python3 results/gyires-rank-two/constants.py` from the repository root. The standard-library checker bounds the Bessel maximum by rational series estimates and checks the probability constants and overlap of the two ranges. See the [proof](../results/gyires-rank-two/) and [scope of the checks](../results/gyires-rank-two/audit.md). The entropy argument and the cited result through order 15 are mathematical inputs.

For the [moment theorem](../results/gyires-rank-two/moment/small-entries.md) and [bounded comparison](../results/gyires-rank-two/moment/bounded.md), use Python 3.12 with SymPy 1.14.0.

```sh
python3 results/gyires-rank-two/moment/check.py
python3 results/gyires-rank-two/moment/check_counts.py
```

The scripts check rational partition, Gaussian, count and determinant identities. They do not compute the threshold or verify the limiting estimates. See the [inputs and scope](../results/gyires-rank-two/moment/AUDIT.md).

Run `python3 results/gyires-rank-two/centered/check.py` for the [spectral theorem](../results/gyires-rank-two/centered/). This checks the constants using rational logarithm bounds and tests a differential inequality coefficient by coefficient for 279 pairs of integer powers. The [trace proof](../results/gyires-rank-two/centered/TRACE.md) treats real powers analytically. See the [spectral audit](../results/gyires-rank-two/centered/AUDIT.md).

## Bollobás–Eldridge–Catlin matched clusters (partial results)

For [triangle density stability](../results/bec-matched-triangle-factors/TRIANGLE-STABILITY.md), run `python3 results/bec-matched-triangle-factors/check_triangle_stability.py`. This checks exact conditional probabilities, fixing marginals and prohibition counts on two small graphs. The [audit](../results/bec-matched-triangle-factors/AUDIT.md#triangle-density-stability) describes the written argument for arbitrary degree growth and its limits.

For the [linear colour-pool theorem](../results/bec-matched-triangle-factors/COLOUR-POOLS.md), run `python3 results/bec-matched-triangle-factors/check_pools.py`. This checks finite boundary cases of the remainder transfer and the simultaneous Hall step. The general proof is written, with direct self-audit only and no independent review or Lean formalization.

Read the [cycle-factor proof](../results/bec-matched-triangle-factors/CYCLE-FACTORS.md), [forest proof](../results/bec-matched-triangle-factors/FORESTS.md), and [scope and source audit](../results/bec-matched-triangle-factors/AUDIT.md). The mathematical arguments use equitable coloring, Hall's theorem, degree budgets, matching products for cycles, and pinned switching for forests. Direct written self-audit only. The repository’s format and site checks are not proof verification. There is no independent review or Lean formalization. [Robust common-neighborhood packing](../results/bec-matched-triangle-factors/ROBUST-COMMON-NEIGHBORHOOD-PACKING.md) proves exact degree-product packing under robust cut hypotheses. The [pair-only theorem](../results/bec-matched-triangle-factors/PAIR-ONLY-ROBUST-CUT-PACKING.md) weakens those hypotheses, and [the lower-pair theorem](../results/bec-matched-triangle-factors/LOWER-PAIR-CUT-PACKING.md) removes all triple assumptions. [Two-hit expansion](../results/bec-matched-triangle-factors/BALANCED-TWO-HIT-PACKING.md) gives an exact-product theorem for balanced growing degrees in its host class; the [follow-on](../results/bec-matched-triangle-factors/TWO-HIT-PACKING-NO-CLUSTERING.md) removes its local clustering assumption. [The component theorem](../results/bec-matched-triangle-factors/SEPARATE-EXPANDING-COMPONENTS.md) covers unions of locally expanding targets; [the interface theorem](../results/bec-matched-triangle-factors/EXPANDING-BLOCKS-SPARSE-INTERFACES.md) permits sparse arbitrary connections and [dense islands](../results/bec-matched-triangle-factors/DENSE-ISLANDS-EXPANDING-CORE.md) can be prepacked by independent classes; [spectral interfaces](../results/bec-matched-triangle-factors/SPECTRAL-INTERFACES.md) allow larger cut-controlled links; [fixed relative degree](../results/bec-matched-triangle-factors/FIXED-RELATIVE-DEGREE-INTERFACES.md) permits interfaces of order b under regularity and a spectral bound. [Irregular interfaces](../results/bec-matched-triangle-factors/IRREGULAR-INTERFACES.md) use large-cut discrepancy and explicit degree budgets; the [growing-block theorem](../results/bec-matched-triangle-factors/GROWING-IRREGULAR-BLOCKS.md) permits a growing number of parts. Unrestricted BEC remains open. The [spectral-host theorem](../results/bec-matched-triangle-factors/EXACT-SPECTRAL-HOSTS.md) proves exact-product packing against every capped source under its centered norm and degree hypotheses, without the lower expansion tests. The [upper-cut extension](../results/bec-matched-triangle-factors/UPPER-CUT-HOSTS.md) admits larger localized defects. The verification is a direct written self-audit only. [Two-sided incidence grids](../results/bec-matched-triangle-factors/TWO-SIDED-SPARSE-INTERFACES.md) pack sparse-interface partitions, with [oriented doubles](../results/bec-matched-triangle-factors/ORIENTED-DOUBLE-SLOTS.md) for overfull pieces. [Robust asymptotic list packing](../results/bec-matched-triangle-factors/ASYMPTOTIC-LIST-PACKING.md) gives an exact-product transfer with a fixed residual target degree gap and no cut condition. [Exceptional neighborhoods](../results/bec-matched-triangle-factors/EXCEPTIONAL-NEIGHBORHOODS.md) and [island prepacking](../results/bec-matched-triangle-factors/ISLAND-PREPACKING.md) extend the upper-cut method under the stated structural hypotheses. [Locally sparse inputs](../results/bec-matched-triangle-factors/LOCALLY-SPARSE-INPUTS.md) give exact packing without cut hypotheses on either graph, using [uniform forbidden boards](../results/bec-matched-triangle-factors/UNIFORM-FORBIDDEN-BOARD.md) for completion. A [fixed product gain](../results/bec-matched-triangle-factors/LOCALLY-SPARSE-PRODUCT-GAIN.md) is also possible under the local hypothesis. [Mixed signed grids](../results/bec-matched-triangle-factors/MIXED-NEUTRAL-GRIDS.md) also permit underfull and overfull pieces together; the [surplus-flow version](../results/bec-matched-triangle-factors/MIXED-SURPLUS-GRIDS.md) requires no neutral parts under its stated bound. The [bounded-deviation corollary](../results/bec-matched-triangle-factors/BOUNDED-DEVIATION-GRIDS.md) requires no sign-pattern condition. [Forced-carrier routing](../results/bec-matched-triangle-factors/SIGN-FREE-FORCED-CARRIERS.md) uses only the mandatory pairs under a load-sensitive exterior bound. [Later carrier refinements](../results/bec-matched-triangle-factors/README.md#beyond-the-original-carrier-bounds) strengthen the exterior and deviation regimes. [Joint routing](../results/bec-matched-triangle-factors/JOINT-ROUTING-LINEAR-PROFILES.md) permits arbitrary linear deviation profiles under the stated exterior bounds. [Grid-count extensions](../results/bec-matched-triangle-factors/README.md#grid-count-offsets) treat both oversized and undersized base grids under their respective capacity tests. [Mixed-axis and local-recognition results](../results/bec-matched-triangle-factors/README.md#mixed-axes-and-recognizable-partitions) address the orientation-capacity test and how to extract pieces from neighborhood hypotheses. [Recognition extensions](../results/bec-matched-triangle-factors/README.md#low-degree-and-bounded-error-recognition) address low-degree remainders and bounded arithmetic errors. [Cap-ratio-free recognition](../results/bec-matched-triangle-factors/README.md#cap-ratio-free-recognition-and-growing-error) includes rapidly disparate caps and growing bounded errors. [Moderate-degree recognition](../results/bec-matched-triangle-factors/MODERATE-DEGREE-NEAR-CLIQUES.md) avoids a supplied partition for another structured class. [Half-cap recognition](../results/bec-matched-triangle-factors/HALF-CAP-NEIGHBORHOOD-DEFECT.md) removes the degree gap and moderate-degree fractions below the half-cap neighborhood defect. [Hybrid grids](../results/bec-matched-triangle-factors/HYBRID-SURPLUS-PARTS.md) allow unequal structural regimes on the two sides. [High-defect clique control](../results/bec-matched-triangle-factors/HALF-CAP-BAD-CLIQUE-NUMBER.md) allows exceptions to the half-cap bound when their induced clique number is small. [Sharp pivot oversize](../results/bec-matched-triangle-factors/SHARP-PIVOT-OVERSIZE.md) proves the best size limit and a spare complement pair in each oversized piece. [Asymmetric pivot packing](../results/bec-matched-triangle-factors/HYBRID-PIVOT-OVERSIZE.md) handles a moderate-degree population on one side and bounded near-regular errors on the other. [Directional pin balancing](../results/bec-matched-triangle-factors/DIRECTIONAL-PIN-BALANCING.md) removes the source defect-coefficient limit using the earlier pieces' forward cuts. [Sublinear moderate populations](../results/bec-matched-triangle-factors/RESEARCH-CHRONOLOGY.md) include a cap-scale asymmetric theorem and a two-sided threshold tradeoff. The [blue-buffer proof](../results/bec-matched-triangle-factors/UNIFORM-RED-RESERVE.md) adds random reserves and deterministic local switches. The [mixed-interior buffer proof](../results/bec-matched-triangle-factors/MIXED-BUFFER-INTERIORS.md) also bounds permutation events with both pins in one block. The [dense buffer proof](../results/bec-matched-triangle-factors/CONCENTRATED-BUFFER-INTERFACES.md) adds a two-stage equitable coloring and a lopsided local lemma for core and buffer conflicts. The [filler pruning proofs](../results/bec-matched-triangle-factors/PREBOOKED-LAYOUT-PRUNING.md) extend the booked-clique model, with no change to verification status.

The [overlap proof](../results/bec-matched-triangle-factors/COMPATIBLE-PAIR-OVERLAP-RESERVE.md) counts disjoint two-hit events. The [audit](../results/bec-matched-triangle-factors/AUDIT.md#compatible-pair-overlap-reserve) checks the thinning rule and the scope of the concentration bounds.

The [hard placement-list supplement](../results/bec-matched-triangle-factors/CYCLE-LIST-COMPLEXITY.md) contains the direct SAT reduction and disjoint-transposition argument. The [local repair supplement](../results/bec-matched-triangle-factors/DENSE-FACTOR-SHARP-REPAIR.md) adds the exact minimum-degree bound for universal repair under frozen outside placements. Repository checks cover the artifact and links, not mechanical verification of the proofs. The [higher-degree proof](../results/bec-matched-triangle-factors/DEGREE-LOAD-REPAIR.md) is also a direct written check, not a formal verification.

[The red-side and interface supplements](../results/bec-matched-triangle-factors/#red-side-criteria-and-arbitrary-blue-interfaces) use direct author-audited slot booking and canonical permutation conflicts, without independent review or Lean. [The exceptional-red supplements](../results/bec-matched-triangle-factors/#linear-blue-external-degree-with-red-exceptions) use variable-size blocks, selected blue clusters, and single-assignment conflicts after pinning. [The weighted-layout supplements](../results/bec-matched-triangle-factors/#growing-red-chromatic-number-with-bounded-blue-multiplicity-per-interface) use weighted sampling, a Hamilton path of low-edge color pairs, and capacitated padding. [The linked-piece palette supplement](../results/bec-matched-triangle-factors/#frugal-red-palettes-across-linked-pieces) uses separate Hall tests and canonical permutation conflicts, with the prior strong-coloring guarantee credited in its audit. [The heavy-tree proofs](../results/bec-matched-triangle-factors/#heavy-red-tree-palettes) use an independent-variable local lemma on chord paths. The nonedge-factor proof conditions on one transport map at a time. [The quotient-gain proof](../results/bec-matched-triangle-factors/HEAVY-CYCLE-GAIN-PALETTES.md) reduces heavy interfaces by balanced type gains before checking light conflicts. [The flexible-transition proofs](../results/bec-matched-triangle-factors/#flexible-type-transitions-and-compatible-red-edges) use an endpoint charge for compatible red edges and a greedy test for contracted gain components. [The quotient-completion supplement](../results/bec-matched-triangle-factors/#degree-exact-and-half-list-quotient-completion) uses a published DP-degree theorem and a separate group-product test. [The affine-path proofs](../results/bec-matched-triangle-factors/#affine-path-compression-and-kernel-completion) use path-product compression and a DP-degree test on the remaining kernel lists. [The palette feasibility barrier](../results/bec-matched-triangle-factors/PALETTE-FEASIBILITY-HARDNESS.md) concerns prescribed shifts only, with no independent review or Lean. [The prescribed cactus completion](../results/bec-matched-triangle-factors/PRESCRIBED-CACTUS-PHASE-COMPLETION.md) gives a written lifting criterion with the stated incidence bound. [Forest and larger-kernel supplements](../results/bec-matched-triangle-factors/#forest-and-larger-kernel-phase-criteria) remove the two-incidence restriction under expansion and classify exact local obstructions in bounded-degree blocks. [The weighted coset-block test](../results/bec-matched-triangle-factors/WEIGHTED-BLOCK-COSET-OBSTRUCTIONS.md) extends the exact obstruction test to several forbidden shifts per edge under a per-block weight cap. [The forest-resampling criterion](../results/bec-matched-triangle-factors/FOREST-RESAMPLING-BROAD-OMISSIONS.md) permits omission sets spread across several coarse classes under the stated dependency bound.

## Xie–Xu for two successive matroid quotients

The Lean module [`XieXuMatroidQuotients.lean`](../lean/Conjectures/XieXuMatroidQuotients.lean) proves the unconstrained case from two Lorentzian-polynomial facts, explicit hypotheses, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/xie-xu-matroid-quotients/FORMALIZATION.md). Run `python3 -I -B results/xie-xu-matroid-quotients/check.py`. This checks the [two linear inequalities](../results/xie-xu-matroid-quotients/proof.md#a-comparison-for-one-step) for all ordinary matroids through four points with an extra matroid constraint and two weight vectors. It checks the rank descriptions and the examples in the [audit](../results/xie-xu-matroid-quotients/audit.md). The general argument for these quotients is a written proof. The unrestricted question is open.

## Ryser–Brualdi–Stein near-transversals

The [written proofs](../results/ryser-brualdi-stein/) give a block transfer theorem and exact lift counts. The [Hamiltonian lift](../results/ryser-brualdi-stein/CYCLES.md) uses four explicit binary cycles, each checked for bijectivity of the two sum maps. Run [the finite controls](../results/ryser-brualdi-stein/check.py) with `python3 -I -B results/ryser-brualdi-stein/check.py`. The [audit](../results/ryser-brualdi-stein/AUDIT.md) records their scope and the limitations of the argument. The Lean module [`RyserBrualdiSteinPartial.lean`](../lean/Conjectures/RyserBrualdiSteinPartial.lean) proves the last binary extension theorem and its counts and is part of the `scripts/verify_lean.sh` package gate; see the [formalization scope](../results/ryser-brualdi-stein/FORMALIZATION.md).

## Rainbow four-cycles in typical Latin squares

From the repository root run the following checks with Python assertions enabled.

```sh
python3 -I -B results/erdos-810-typical-latin/check_random_latin.py
python3 -I -B results/erdos-810-typical-latin/check_block_labels.py
python3 -I -B results/erdos-810-typical-latin/check_latin_exponent.py
python3 -I -O -B results/erdos-810-typical-latin/check_commutation.py
```

The [checks](../results/erdos-810-typical-latin/RANDOM-LATIN-AUDIT.md) enumerate small selections, prescriptions, block labels and ordered patterns of triples. The [matrix check](../results/erdos-810-typical-latin/COMMUTATION.md#scope-and-checks) compares the trace and operator estimates on 4,096 templates and tests all identifications on one small cyclic example. The [proofs](../results/erdos-810-typical-latin/) give the asymptotic statements. There is no Lean verification.

## Square-free cubes with three endpoint labels

Run `python3 -I -O -B results/erdos-86-ternary/check.py` with Python 3.12. This [computer-assisted proof](../results/erdos-86-ternary/) requires all four path checks and the exact certificate inequalities on all 550 legal four-cube orbits. The [audit](../results/erdos-86-ternary/audit.md) distinguishes the relaxation’s lower bound from the edge-density theorem.

## Exclude multiplicities of plateaued APN maps

```sh
python3 -I -B results/plateaued-apn-exclude-multiplicities/check.py
python3 -I -B results/plateaued-apn-exclude-multiplicities/check_scalars.py
python3 -I -O -B results/plateaued-apn-exclude-multiplicities/check_quotient.py
```

The checker enumerates cosets of alternating matrices for the [six-variable obstruction](../results/plateaued-apn-exclude-multiplicities/extremes.md) and tests the identities for the cube maps on four and six variables. The [concentration theorem](../results/plateaued-apn-exclude-multiplicities/concentration.md) is asymptotic and has a written proof. The second checker enumerates small Boolean functions and tests the [scalar and field-line bounds](../results/plateaued-apn-exclude-multiplicities/scalars.md). The third compares the [quotient and stability bounds](../results/plateaued-apn-exclude-multiplicities/QUOTIENT.md) with direct triple counts in dimensions four through ten.

## The real van der Waerden radius under an entry bound

From the root, run these standard-library checks with assertions enabled.

```bash
python3 results/real-van-der-waerden-radius/limit/one_side.py
python3 results/real-van-der-waerden-radius/limit/check.py
python3 results/real-van-der-waerden-radius/limit/matching.py
python3 results/real-van-der-waerden-radius/verify_hall_bound.py
python3 results/real-van-der-waerden-radius/verify_signed_unit_ball.py
```

The first script is needed for the [Gaussian product bound](../results/real-van-der-waerden-radius/limit/phase.md#rational-certificate). It verifies the planar lower bounds, angular mean and transverse loss by rational inequalities. The other scripts cross-check Gaussian pairings, matching expansions, Hall examples and rank-one derivatives. The [entry theorem](../results/real-van-der-waerden-radius/limit/entries.md), [one-sided proof](../results/real-van-der-waerden-radius/limit/one-side.md) and [audit](../results/real-van-der-waerden-radius/limit/audit.md) specify the asymptotic scope.

## Sudakov’s conjecture on degenerate Ramsey numbers

Run `python3 -I -B results/sudakov-degenerate-ramsey/verify.py` to check closure orders on small graphs, probabilities in an example with neutralized vertices, two computations of the [layer indices](../results/sudakov-degenerate-ramsey/LAYERS.md) and selected parameter inequalities. The [author audit](../results/sudakov-degenerate-ramsey/REVIEW.md) explains the tests. The [proof](../results/sudakov-degenerate-ramsey/) gives a subquadratic exponent. The conjecture remains open.

## Orientations of high-chromatic graphs

From the repository root, run both standard-library diagnostics with assertions enabled.

```bash
python3 results/erdos-761-orientations/checks/check-forbidden-colour-record.py
python3 results/erdos-761-orientations/recursive/check_covers.py
```

The Lean module [`Erdos761Orientations.lean`](../lean/Conjectures/Erdos761Orientations.lean) proves the fixed-palette order bound and the set-defined bound and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-761-orientations/FORMALIZATION.md). The first checks the grouping and expected sample cost on 82,944 records. The second checks the fractional cover on 10,752 ordered pairs, the matching lemma on 4,165 matrices and the grid insertion on 38,874 direction words. See the [written proofs and scope](../results/erdos-761-orientations/) and [audit](../results/erdos-761-orientations/audit.md). Erdős 761 remains open.

## Four-valued binary Niho decimations

```sh
g++ -O3 -std=c++17 -Wall -Wextra results/niho-four-values/parity.cpp -o /tmp/niho-parity
/tmp/niho-parity
```

The Lean module [`NihoFourValues.lean`](../lean/Conjectures/NihoFourValues.lean) proves the parity test and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/niho-four-values/FORMALIZATION.md). The [parity test](../results/niho-four-values/SIEVE.md) rejects every remaining candidate through half-degree 24, using the [projective reduction](../results/niho-four-values/) and the [secant product theorem](../results/niho-four-values/PRODUCT.md). The two infinite cases have written proofs. The full conjecture remains open.

## Order-three symmetry in quadratic 3-to-1 functions

```sh
python3 -I -B results/quadratic-triplicate-functions/check.py
python3 -I -B results/quadratic-triplicate-functions/check_radicals.py
```

The first script checks the local factorizations in the [projection proof](../results/quadratic-triplicate-functions/PROOF.md) and enumerates all candidate actions on two cube examples. The second solves the dimension-five constraints in the [stability lemma](../results/quadratic-triplicate-functions/RADICALS.md) and compares radical counts with the pair test. Both are cross-checks of written partial results. The universal conjectures stay open.

## Erdős’s Sidon subset problem

Run `python3 results/erdos-757-sidon-subsets/check_local.py`, `python3 results/erdos-757-sidon-subsets/check_leaf.py` and `python3 results/erdos-757-sidon-subsets/check_thirty_three.py` for the ten-point systems, four-color obstruction, contact tests and final extensions. The [sparse proof](../results/erdos-757-sidon-subsets/PROOF.md) gives $6/11$. Also run `python3 results/erdos-757-sidon-subsets/check_general.py` for the claw, deletion and sharpness cases in the [general theorem](../results/erdos-757-sidon-subsets/GENERAL.md).

For [the degree-three estimate](../results/erdos-757-sidon-subsets/FORTY-TWO.md) run `python3 results/erdos-757-sidon-subsets/check_prescriptions.py` and `python3 results/erdos-757-sidon-subsets/check_forty_two.py`. For [the unrestricted bound](../results/erdos-757-sidon-subsets/TRANSFER.md) run `python3 results/erdos-757-sidon-subsets/check_transfer.py`. The [simultaneous argument](../results/erdos-757-sidon-subsets/CENTRES.md) uses those same checks. See the [verification record](../results/erdos-757-sidon-subsets/REVIEW.md) for the scope of the finite checks.

## Guy’s Sylver Coinage Question 11

The Lean module [`SylverCoinageGrundyFour.lean`](../lean/Conjectures/SylverCoinageGrundyFour.lean) proves the coverage theorem and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/sylver-coinage-grundy-four/FORMALIZATION.md). The [lower bound](../results/sylver-coinage-grundy-four/coverage.md) is a written proof. Run `python3 -I -B results/sylver-coinage-grundy-four/check.py` for the separate [finite-state certificates](../results/sylver-coinage-grundy-four/strips.md). The [checker](../results/sylver-coinage-grundy-four/check.py) compares the first 28 rows against direct play, verifies recurrence of complete states 1,440 rows apart and computes the values for the even replies from 6 through 50 that are congruent to 2 modulo four. This leaves infinitely many even replies untreated. The [linear cutoff](../results/sylver-coinage-grundy-four/cutoff.md) is proved for all fixed widths.

## Erdős–Herzog–Piranian disk-covering conjecture

Run `python3 -I -B results/erdos-509-disk-covering/check_power_maps.py`. The [finite checks](../results/erdos-509-disk-covering/check_power_maps.py) compare the disk recurrence with exhaustive cutoff minimization, test examples on rays and check Chebyshev doublings. The [proofs](../results/erdos-509-disk-covering/) establish the analytic inequalities and the sharp limits. The unrestricted covering conjecture remains open. The [two-interval comparison](../results/erdos-509-disk-covering/TWO-CONTINUA.md) is a written proof using logarithmic capacity. Its [audit](../results/erdos-509-disk-covering/POWER-AUDIT.md) explains the positive mixture and the gap limit.

## Green’s Problem 12 on the Möbius ladder

Run `python3 -I -O -B results/green-12-abelian-mobius-ladder/verify.py`. The checker compares the increment formula with direct counts in small cyclic groups. It also checks the scalar comparisons and the negative character trace. The [proof](../results/green-12-abelian-mobius-ladder/SPECTRAL.md) establishes the interpolation estimate and its consequences. [Sources and scope](../results/green-12-abelian-mobius-ladder/SOURCES.md)

Run `python3 -I -O -B results/green-12-abelian-mobius-ladder/check_moment.py` to check the [rooted inequality](../results/green-12-abelian-mobius-ladder/MOMENT.md) on small binary hosts and reproduce the [indicator and weight comparisons](../results/green-12-abelian-mobius-ladder/MOMENT-AUDIT.md).

Run `python3 -I -O -B results/green-12-abelian-mobius-ladder/check_quarter.py` for the [quarter-density certificates](../results/green-12-abelian-mobius-ladder/QUARTER-CHECKS.md) and `python3 -I -O -B results/green-12-abelian-mobius-ladder/check_variance.py` for the [sparse separation examples](../results/green-12-abelian-mobius-ladder/VARIANCE-CHECKS.md). [Lean](../results/green-12-abelian-mobius-ladder/FORMALIZATION.md) proves the spectral theorem and the low-moment bound as part of the `scripts/verify_lean.sh` package gate; the quarter-density theorem and the rooted bound are not formalized. The general inequality remains open.

## Erdős’s primorial gap problem

Run the following from the repository root with assertions enabled.

`python3 -I -B results/erdos-854-primorial-gaps/check.py` checks 24,000 endpoint pairs and 78,072 finite sieve patterns with their complete-period Fourier means.

`python3 -B results/erdos-854-primorial-gaps/check_spares.py` checks window alignment and the effect of dropping several classes together.

`python3 -I -B results/erdos-854-primorial-gaps/check_sampling.py` enumerates 26,880 ordered samples in 105 endpoint examples and checks 243 upper sieve and Fourier matrix examples. The [proof audit](../results/erdos-854-primorial-gaps/audit.md) covers the analytic steps and the exceptional set. These finite tests cannot certify the asymptotic estimates.

## Lehmer and Lehmer’s problem on consecutive power residues

Run `python3 -I -O -B results/erdos-436-power-residue-triples/check-conditioning.py` to enumerate the finite extension tests and compare multiplicative prime labels with direct powering. The [author's checks](../results/erdos-436-power-residue-triples/dec-review.md) give the counts, analytic argument checks and limitations. The asymptotic theorems are written proofs.

## Erdős–Purdy equal-volume simplices

Run `python3 -I -O -B results/erdos-purdy-simplex-volumes/verify.py` from the repository root. The [exact checks](../results/erdos-purdy-simplex-volumes/REVIEW.md) cover two conic products and the endpoint inequalities in the induction. The geometric classification and counting arguments are [written proofs](../results/erdos-purdy-simplex-volumes/) with no Lean formalization or independent review.

Also run `python3 -I -B results/erdos-purdy-simplex-volumes/check_exchange.py` for the two-edge examples.

## Erdős’s seven-summand problem

The Lean module [`Erdos866PairwiseSums.lean`](../lean/Conjectures/Erdos866PairwiseSums.lean) proves the reduction from the published lower bound and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-866-pairwise-sums/FORMALIZATION.md). Run `python3 -I -O -B results/erdos-866-pairwise-sums/verify.py` to check both summand conventions for the lower construction and to test the two enlargement criteria by exhaustive small cases. See [ranges and limitations](../results/erdos-866-pairwise-sums/REVIEW.md). The [reduction](../results/erdos-866-pairwise-sums/) and [stability theorem](../results/erdos-866-pairwise-sums/rigidity.md) have written proofs. The growth question remains open.

## Turán density on one more vertex than the uniformity

The Lean module [`TuranGrowingFacets.lean`](../lean/Conjectures/TuranGrowingFacets.lean) proves the density theorem and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/turan-growing-facets/FORMALIZATION.md). Run `python3 -I -B results/turan-growing-facets/verify.py` for the small-field arcs, projection counts, deletion patterns with repeated colors and exact lower estimates at five scales. The [proof](../results/turan-growing-facets/PROOF.md) establishes the asymptotic. The [audit](../results/turan-growing-facets/REVIEW.md) gives the expected counts and source comparison.

## Strict growth for rectangular density

Run both commands from the repository root.

```sh
python3 results/bulinski-rectangular-density/check.py
python3 results/bulinski-rectangular-density/check_rows.py
```

The Lean module [`BulinskiRectangularDensity.lean`](../lean/Conjectures/BulinskiRectangularDensity.lean) proves the growth bound from Bulinski’s truncated Plünnecke inequality and the density comparison, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/bulinski-rectangular-density/FORMALIZATION.md). The [growth tests](../results/bulinski-rectangular-density/check.py) cover the upper-set estimate, density comparison and strict-growth bound on small grids. The [row tests](../results/bulinski-rectangular-density/check_rows.py) verify the last-row product estimate and the minimum-density conclusion. The [growth proof](../results/bulinski-rectangular-density/PROOF.md) and [row proof](../results/bulinski-rectangular-density/ROWS.md) are independent of the enumeration. [Sources and scope](../results/bulinski-rectangular-density/REVIEW.md)

## Tyomkyn–Uzzell’s question on the number of vertices with twins

The [written results](../results/tyomkyn-uzzell-tradeoff/) give the asymptotic proportion at each fixed rank and the exact count for triangle-free graphs. Use Python with assertions enabled for the following checks.

```sh
cd results/tyomkyn-uzzell-tradeoff
python3 check_counts.py
python3 check_examples.py
python3 check_exact.py
python3 check_middle.py
python3 check_last.py
python3 check_window.py
```

They cover the counting inequalities, clique search, integer evaluations, constructions, saturation and twin classes. See the [test scope and source review](../results/tyomkyn-uzzell-tradeoff/REVIEW.md). The general integer problem remains open.

## Abelian planar difference sets

Run `python3 -I -B results/abelian-planar-difference-sets/check_rank.py` and `python3 -I -B results/abelian-planar-difference-sets/check_counting.py` to check affine supports, cubic coefficients, divisor identities and exponents. The [audit](../results/abelian-planar-difference-sets/AUDIT.md) distinguishes these bounded checks from the written proofs.

## Erdős’s problem on perfect difference sets

The Lean module [`Erdos1194PerfectDifferences.lean`](../lean/Conjectures/Erdos1194PerfectDifferences.lean) and its submodules prove the endpoint bound with exponent $`2.9999`$. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-1194-perfect-differences/FORMALIZATION.md). Run `python3 -I -O -B results/erdos-1194-perfect-differences/check.py` for the three-level field example and rational exponent comparisons. The [audit](../results/erdos-1194-perfect-differences/audit.md) separates these checks from the [counting argument](../results/erdos-1194-perfect-differences/counts.md) and the [infinite construction](../results/erdos-1194-perfect-differences/proof.md).

## Hegyvári–Hennecart–Plagne bounded-gap threshold

The Lean module [`HHPRestrictedSumsetGaps.lean`](../lean/Conjectures/HHPRestrictedSumsetGaps.lean) proves the lower bound unconditionally and the upper bound from two explicit hypotheses, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/hhp-restricted-sumset-gaps/FORMALIZATION.md). Run `python3 -I -O -B results/hhp-restricted-sumset-gaps/verify.py` to check the mixed-radix costs for orders five to eight and the first-block sumsets for orders five to seven. The [written proof](../results/hhp-restricted-sumset-gaps/PROOF.md) gives the bounds at all scales.

## Erdős–Graham dyadic irrationality problem

The Lean module [`Erdos263Dyadic.lean`](../lean/Conjectures/Erdos263Dyadic.lean) proves the smooth square-root example for every $`c\gt 0`$ and is part of the `scripts/verify_lean.sh` package gate; see the [formalization scope](../results/erdos-263-dyadic/FORMALIZATION.md). Run `python3 -I -O -B results/erdos-263-dyadic/verify.py` for the rational tail product and completed-square identities on 630 seeds. These checks use Python's standard library. The [written proofs](../results/erdos-263-dyadic/) do not depend on this calculation. See the [scope and proof checks](../results/erdos-263-dyadic/review.md).

## Erdős and Graham’s factorial excess

Use Python 3.12 or later with `python-flint==0.9.0`. Run `python3 -I -B results/erdos-400-factorial-excess/two-factors/verify.py` to certify the binary operator bound and both Fourier entropy bounds. Run `python3 -I -B results/erdos-400-factorial-excess/check.py` for exact small checks of the general lower bounds. Both commands need assertions enabled. [Two-factor proof](../results/erdos-400-factorial-excess/two-factors/README.md) · [Review and scope](../results/erdos-400-factorial-excess/REVIEW.md)

## Erdős’s minimum overlap problem

The Lean module [`ErdosMinimumOverlapMoments.lean`](../lean/Conjectures/ErdosMinimumOverlapMoments.lean) and its submodules prove the estimates and the profile exclusion. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-36-minimum-overlap/FORMALIZATION.md). Run `python3 -I -O -B results/erdos-36-minimum-overlap/verify.py` for the pinned prefix certificate and step-profile checks. The convergence and error estimate follow from the [written proof](../results/erdos-36-minimum-overlap/PROOF.md). [Review and data attribution](../results/erdos-36-minimum-overlap/REVIEW.md)

## The arithmetic Kakeya conjecture

Run `python3 -I -B results/arithmetic-kakeya/gap_check.py` with Python 3.12 or later. The [script](../results/arithmetic-kakeya/gap_check.py) checks the polynomial identities and rational bounds on all six steps, 5,760 coefficient tests and 1,024 distinct codes in the interpolation example. The [proof and audit](../results/arithmetic-kakeya/) explain the general entropy and counting arguments. No independent review or Lean verification.

## Erdős’s dissociated-subset problem

Run `python3 -I -B results/erdos-963-dissociated-subsets/checks.py` from the repository root. The checker uses only the standard library. It verifies rational constants, partitions the circle into exact intervals for small pairs and checks congruence counts. Run `python3 -I -B results/erdos-963-dissociated-subsets/lattice-checks.py` for the rank, lattice and entropy checks. Run `python3 -I -B results/erdos-963-dissociated-subsets/template-checks.py` for the offsets and cyclic frequencies. The [large-size argument](../results/erdos-963-dissociated-subsets/DENSE.md), [uniform bound](../results/erdos-963-dissociated-subsets/PROOF.md) and [energy estimate](../results/erdos-963-dissociated-subsets/ENERGY.md) have written proofs.

## Cohen’s logarithmic question on monochromatic progressions

The Lean module [`Erdos187Cohen.lean`](../lean/Conjectures/Erdos187Cohen.lean) and its submodules prove the coloring bound and the negative answer to Cohen’s question. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-187-cohen/FORMALIZATION.md). Run `python3 -I -O -B results/erdos-187-cohen/verify.py` to exercise the grid, box and cut arguments on 4,400 progressions. The construction for arbitrarily many levels is in the [written proof](../results/erdos-187-cohen/PROOF.md). [Checks and limitations](../results/erdos-187-cohen/CHECKS.md)

## Frankl–Füredi's zero-or-two problem

The Lean module [`FranklFurediZeroTwo.lean`](../lean/Conjectures/FranklFurediZeroTwo.lean) proves the finite quadratic bound and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/frankl-furedi-zero-two/FORMALIZATION.md). Run `python3 -I -B results/frankl-furedi-zero-two/verify.py` to enumerate all bit-test outputs on the small parents in the [audit](../results/frankl-furedi-zero-two/REVIEW.md) and compare two singleton counts. The [proof](../results/frankl-furedi-zero-two/PROOF.md) establishes the density lower bounds.

## Erdős’s square-mean basis problem

Run `python3 results/erdos-1192-quadratic-energy/check_signed.py` to compare quotient-ring enumeration and interpolation and to check the shared branch equation in three binary fields. The [signed translates audit](../results/erdos-1192-quadratic-energy/SIGNED-REVIEW.md) gives the optional C++ command for larger counts. The limiting densities follow from the written proof.

The Lean module [`Erdos1192QuadraticEnergy.lean`](../lean/Conjectures/Erdos1192QuadraticEnergy.lean) and its submodules prove the graph theorem. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-1192-quadratic-energy/FORMALIZATION.md). Run `python3 results/erdos-1192-quadratic-energy/check_algebra.py` to compare six moment counts with split-form enumeration, exhaust signed affine frames in a small plane, and check the average energy of a family of cubic graphs. These are checks of the [partial theorem](../results/erdos-1192-quadratic-energy/PROOF.md). They do not test eventual coverage.

## Szymanski’s hypercube routing conjecture

Run `python3 -I -B results/szymanski-almost-all/verify.py` to check fractional loads, drift compensation, overlap counts and exponents as detailed in the [audit](../results/szymanski-almost-all/REVIEW.md). The asymptotic weighted bound follows from the [written proof](../results/szymanski-almost-all/PROOF.md). The [endpoint-switch note](../results/szymanski-almost-all/ENDPOINT-SWITCH.md) includes the port reconstruction, factorial estimates and exact 2-SAT comparisons. The [residual rematching proof](../results/szymanski-almost-all/RESIDUAL-REMATCHING.md) uses Euler circuit insertion and a spanning forest, with no computational premise. Check the forest-component invariant and the adjacent-setting successor exchange; neither has independent review or Lean verification. For the [exchange-distance example](../results/szymanski-almost-all/EXCHANGE-DISTORTION.md), check the four-switch obstruction and the single-bridge Cartesian-product rule. The proof of the unbounded family does not rely on finite search. The [antipodal repair note](../results/szymanski-almost-all/ANTIPODAL-REPAIR.md) checks the local cyclic splice and the tree-cut pattern count in writing, with explicit finite route and coordinate-order checks linked separately. For the [four-start theorem](../results/szymanski-almost-all/FOUR-START.md), run `python3 -I -B results/szymanski-almost-all/check_szymanski_four_start.py`. It derives and checks all 96 compressed cases, reconstructing the unchanged routes and checking the entire directed-arc packing. The lift is a written argument; an extra repeated-column and constant-column replay is supplementary. In the [coset extension](../results/szymanski-almost-all/REPETITION-COSETS.md), verify ownership of each block segment by its baseline start, the subdivision converse for one frozen coset, and independence of compatible prefix patches. [Lean](../results/szymanski-almost-all/FORMALIZATION.md) proves the almost-all routing theorem as part of the `scripts/verify_lean.sh` package gate.

## Rank and affine obstructions for the Erdős box problem

The Lean module [`Erdos1158AffineBoxes.lean`](../lean/Conjectures/Erdos1158AffineBoxes.lean) proves the rank obstruction for $`d\ge8`$, and for $`d\ge6`$ with $`q`$ odd, and the odd-characteristic three-part theorem; it is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-1158-affine-boxes/FORMALIZATION.md). Run `python3 -I -O -B results/erdos-1158-affine-boxes/verify.py` to compare all permutations fixing zero in dimension three over the two-element field with the [classification](../results/erdos-1158-affine-boxes/classification.md), check the scalar lifts of the normalized examples and test a reflection example in characteristic three. Run `python3 -I -O -B results/erdos-1158-affine-boxes/witness.py` for a [rank-seven example](../results/erdos-1158-affine-boxes/seven.md) over the four-element field. It checks the character sums and all sixteen corners for each of four choices of offset. See [coverage](../results/erdos-1158-affine-boxes/REVIEW.md) and the [general proof](../results/erdos-1158-affine-boxes/).

## Letac’s dice conjecture with at most two representations per sum

The Lean module [`LetacUnfairDice.lean`](../lean/Conjectures/LetacUnfairDice.lean) proves the theorem in full generality and is part of the `scripts/verify_lean.sh` package gate; see the [formalization scope](../results/letac-unfair-dice/FORMALIZATION.md). For an independent finite cross-check, run `python3 -I -B results/letac-unfair-dice/check_r2.py`. The [checker](../results/letac-unfair-dice/check_r2.py) tests the arithmetic, sparse path polynomials and recovery of difference triples on small supports. The [proof](../results/letac-unfair-dice/README.md) works for arbitrary finite supports and is independent of those checks. The [audit](../results/letac-unfair-dice/audit.md) records the scope and limitations.

## Induced cycles with short factors

The Lean module [`InducedCyclesShortFactors.lean`](../lean/Conjectures/InducedCyclesShortFactors.lean) proves the square-factor bound and the tight family and is part of the `scripts/verify_lean.sh` package gate; the mixed theorem remains written. See the [formalization scope](../results/induced-cycles-short-factors/FORMALIZATION.md). Read the [short-factor theorem](../results/induced-cycles-short-factors/SHORT-FACTORS.md), [square classification](../results/induced-cycles-short-factors/SQUARES.md) and [audit](../results/induced-cycles-short-factors/AUDIT.md). From the repository root run

```sh
python3 -B results/induced-cycles-short-factors/check_squares.py
python3 -B results/induced-cycles-short-factors/check_short_factors.py
```

These standard-library checks compare the written partial theorem with exact induced-cycle optima and bridge-side calculations. They use Python 3.10 or later with assertions enabled.

## Erdős–Graham odd-cycle Ramsey ratios

The Lean module [`Erdos554OddCycleRatios.lean`](../lean/Conjectures/Erdos554OddCycleRatios.lean) and its submodules prove the main bounds and the ratio limit. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-554-odd-cycle-ratios/FORMALIZATION.md). Run `python3 -I -O -B results/erdos-554-odd-cycle-ratios/verify.py` for 987 short lists and the 108-vertex test colouring. The same script checks the neighbourhood and witness properties for all 13,922 labelled six-vertex graphs without a five-cycle. Both the [triangle construction](../results/erdos-554-odd-cycle-ratios/triangle.md) and the [five-cycle upper bound](../results/erdos-554-odd-cycle-ratios/five.md) have analytic proofs. See the [scope and audit](../results/erdos-554-odd-cycle-ratios/audit.md).

## Erdős’s problem on Sidon subsets of cubes

Run `python3 -I -O -B results/erdos-1206-sidon-cubes/check.py` to compare two exact enumerations for second-smallest root at most 144. The script checks the arithmetic of the three conic pencils on all 225 collisions. The [collision estimate](../results/erdos-1206-sidon-cubes/two-small-roots.md) and [infinite selection argument](../results/erdos-1206-sidon-cubes/infinite.md) rely on the written proofs. [Sources, scope and audit](../results/erdos-1206-sidon-cubes/audit.md)

## Erdős–Graham short monochromatic odd cycles

The Lean module [`Erdos609ShortOddCycles.lean`](../lean/Conjectures/Erdos609ShortOddCycles.lean) proves the quadratic bound and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-609-short-odd-cycles/FORMALIZATION.md). Run `python3 -I -O -B results/erdos-609-short-odd-cycles/verify.py`. The script checks the Clifford relations and 51,200 instances of the signed distance identity across every labelled five-vertex graph. The [quadratic upper bound](../results/erdos-609-short-odd-cycles/PROOF.md) is proved for all numbers of colours without computation.

## Erdős’s distinct products problem at even orders

The Lean module [`Erdos425EvenProducts.lean`](../lean/Conjectures/Erdos425EvenProducts.lean) proves the bound from Janzer’s and Naor–Verstraëte’s theorems, explicit hypotheses, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-425-even-products/FORMALIZATION.md). Read the [proof](../results/erdos-425-even-products/PROOF.md) and [source and argument checks](../results/erdos-425-even-products/AUDIT.md). Run `python3 -B results/erdos-425-even-products/check_rainbow.py` with assertions enabled. It checks the maximal-factor argument at three cutoffs and verifies 11,372 rooted directed rainbow cycles by exact integer products. The asymptotic estimate has a written proof and uses no computational premise.

## Erdős’s subset-sum cardinality problem

The Lean module [`Erdos789SimultaneousCongruences.lean`](../lean/Conjectures/Erdos789SimultaneousCongruences.lean) proves the certificate soundness and both bounds and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-789-simultaneous-congruences/FORMALIZATION.md). Run `python3 results/erdos-789-simultaneous-congruences/check_extraction.py` with assertions enabled. It checks simultaneous selection on six valuation profiles and verifies the bounds for three layered examples. The [proof](../results/erdos-789-simultaneous-congruences/PROOF.md) gives the asymptotic estimates and addresses arbitrary composite moduli.

## Hofstadter’s consecutive-sum sequence

The Lean modules under [`Erdos423Hofstadter.lean`](../lean/Conjectures/Erdos423Hofstadter.lean) prove the omission theorem from a short-interval prime count, an explicit hypothesis, and are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-423-hofstadter/FORMALIZATION.md). Run `python3 -I -B results/erdos-423-hofstadter/check.py` with assertions enabled. It checks collision counts over prefix-sum windows and the representation identities for prime tests and selected omitted integers. The asymptotic bounds use [written proofs](../results/erdos-423-hofstadter/) with an [author audit](../results/erdos-423-hofstadter/audit.md).

## Erdős–Sós on gaps between triangle Ramsey numbers

Read the [written argument](../results/erdos-544-ramsey-gaps/PROOF.md). Run `python3 -I -O -B results/erdos-544-ramsey-gaps/check_four.py` to compare both sides of the replacement for all 64 families of nonempty contact types. The same program checks the separated construction for degrees three through seven. The [source and review note](../results/erdos-544-ramsey-gaps/REVIEW.md) explains the general proof and the scope of the finite tests. No independent review.

## Consecutive governors and Erdős’s binomial divisibility problems

Run `python3 -I -O -B results/erdos-727-governor-pairs/verify-transfer.py` to check the two-sided prime translations, simple-prime boxes, affine substitutions and complete phase periods. The [proof audit](../results/erdos-727-governor-pairs/pair-checks.md) gives the ranges and the analytic steps that require a written argument. The [longer-run audit](../results/erdos-727-governor-pairs/group-audit.md) includes a reproducible residue calculation. The checks use only the Python standard library.

## Erdős’s edge-distance problem

The Lean module [`Erdos934LimitSup.lean`](../lean/Conjectures/Erdos934LimitSup.lean) proves the limit theorem, assuming the cited construction at diameter $`t-1`$ for $`t\ge3`$, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-934-line-diameter/FORMALIZATION.md). Read the [limit theorem](../results/erdos-934-line-diameter/LIMIT.md), [spectral proof](../results/erdos-934-line-diameter/GAP.md) and [marked-edge extension](../results/erdos-934-line-diameter/MARKED.md). The [audit](../results/erdos-934-line-diameter/SOURCES.md) lists the commands for reproducing the full suite. The product, moment, edge-marking, lifting, projection, [girth-six](../results/erdos-934-line-diameter/check_girth_six.py), layer and walk checks supplement the written proofs. The [diameter-three computation](../results/erdos-934-line-diameter/check_regular_three.py) and [higher-diameter computation](../results/erdos-934-line-diameter/check_power.py) form part of the distance-regular proofs. Use Python 3.10 or later with assertions enabled.

## Maximum degree in path-pairable planar graphs

Run the following with Python 3.12 and assertions enabled. Only the standard library is used.

```sh
python3 -I -B results/planar-path-pairable-degree/verify.py
python3 -I -B results/planar-path-pairable-degree/exact-lower.py
python3 -I -B results/planar-path-pairable-degree/exact-routing.py
python3 -I -B results/planar-path-pairable-degree/square.py
python3 -I -B results/planar-path-pairable-degree/exact-half.py
python3 -I -B results/planar-path-pairable-degree/fullcells.py
python3 -I -B results/planar-path-pairable-degree/audit-runs.py
```

The first three cross-check the [integral bounds](../results/planar-path-pairable-degree/), the fourteen-position obstruction and restricted five-hub routing. The square-metric checker tests the Hall inequalities, prices and terminal imbalances for the [stronger integral lower bound](../results/planar-path-pairable-degree/square.md). The enumeration of metric cones, prices, minors and rounding patterns is required by the [half-integral proof](../results/planar-path-pairable-degree/exact-half.md). The [integral construction](../results/planar-path-pairable-degree/fullcells.md) requires the cycle prices and two-step checks in `fullcells.py`. The run audit stress-tests the repairs on short cycles. [Lean](../results/planar-path-pairable-degree/FORMALIZATION.md) proves only the four-vertex routing fact of the four-hub construction, as part of the `scripts/verify_lean.sh` package gate; the degree bounds are not formalized. The exact integral extremum remains open.

## Kitaev’s half-order question

The [Lean proof](../lean/Conjectures/KitaevSharp.lean) is included in `scripts/verify_lean.sh`. See the [verified statement and checks](../results/kitaev-word-representation/README.md#lean-verification).

Read the [proof guide](../results/kitaev-word-representation/), [full argument](../results/kitaev-word-representation/sharp.md), [ceiling reduction](../results/kitaev-word-representation/ceiling.md), [three-color proof](../results/kitaev-word-representation/slots.md) and [self-audit](../results/kitaev-word-representation/AUDIT.md). Run these checks from the repository root with Python 3.12 and assertions enabled.

```bash
python3 results/kitaev-word-representation/check_half.py
python3 results/kitaev-word-representation/check_pairs.py
python3 results/kitaev-word-representation/check_triangles.py
python3 results/kitaev-word-representation/check_independent.py
python3 results/kitaev-word-representation/check_last.py
python3 results/kitaev-word-representation/check_slots.py
python3 results/kitaev-word-representation/check_fractional.py
python3 results/kitaev-word-representation/check_open.py
python3 results/kitaev-word-representation/check_tree.py
python3 results/kitaev-word-representation/check_forest.py
python3 results/kitaev-word-representation/check_splice.py
python3 results/kitaev-word-representation/check_components.py
python3 results/kitaev-word-representation/check_ceiling.py
python3 results/kitaev-word-representation/check_sharp.py
```

The [cover-graph theorem](../results/kitaev-word-representation/covers.md) has one further check. Use a Python environment with NumPy 2.2.6 and SciPy 1.15.3 to match the verification workflow.

```bash
python3 results/kitaev-word-representation/check_covers.py
```

The word checks test letter counts and all two-letter projections. The ceiling check also exercises the three surplus reductions. The tree, forest and component checks test path costs, exchanges and the final partitions. The [proof for surplus at most two](../results/kitaev-word-representation/forest.md) and the [order](../results/kitaev-word-representation/splice.md) and [component](../results/kitaev-word-representation/components.md) criteria are written arguments. The [restoration checker](../results/kitaev-word-representation/check_sharp.py) tests the cases of the general proof, including two paths sharing a step, and checks 1,132 words. No independent review or Lean verification.

## Sums of geometric powers

The partial theorem on [geometric floors](../results/erdos-349-geometric-completeness/) is proved in [`Erdos349Completeness.lean`](../lean/Conjectures/Erdos349Completeness.lean) and its submodules, which are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-349-geometric-completeness/FORMALIZATION.md).

Run these standard-library checks with assertions enabled.

```sh
python3 -I -B results/erdos-349-geometric-completeness/check-single-ray.py
python3 -I -B results/komornik-upper-gaps/check-squares.py
python3 -I -B results/komornik-upper-gaps/check-sparse.py
python3 -I -B results/komornik-upper-gaps/check-universal.py
python3 -I -B -O results/komornik-upper-gaps/check-expanding.py
```

The first checks interpolation, strict estimates and 56 exact residue witnesses for [geometric floors](../results/erdos-349-geometric-completeness/single-ray.md). The second uses integer interval arithmetic for three finite nets in the [upper gap problem](../results/komornik-upper-gaps/square-pisot.md). The third tests [sparse signed words](../results/komornik-upper-gaps/sparse-remainders.md) at five rational bases and checks a common interval of admissible means. The fourth checks two entire intervals of starting values and 15,345 finite sumsets for the [universal expansion theorem](../results/komornik-upper-gaps/universal-expansions.md). The fifth compares 2,331 window counts with two explicit densities and tests cubic bases on both sides of the threshold for [expanding bases](../results/komornik-upper-gaps/expanding-checks.md). The linked written proofs establish the infinite claims.

## Audenaert’s two-row norm-compression conjecture

Read the [uniform comparison](../results/audenaert-norm-compression/interval.md), [trace equality theorem](../results/audenaert-norm-compression/endpoint.md) and [scope](../results/audenaert-norm-compression/). The first two checks use rational interpolation and double boundary differences for the [signed theorem](../results/audenaert-norm-compression/signed.md) and its interpolation lemmas. The third checks the Stieltjes density in the [opposite-sign proof](../results/audenaert-norm-compression/opposite.md). The fourth uses SymPy 1.14.0 for exact operator comparisons. All are finite diagnostics of the written proofs.

```bash
python3 results/audenaert-norm-compression/check_completion.py
python3 results/audenaert-norm-compression/check_mixed.py
python3 results/audenaert-norm-compression/check_stieltjes.py
python3 results/audenaert-norm-compression/check_entropy.py
```

## The fixed-power question for locally Ramsey graphs

Run `python3 results/erdos-805-local-ramsey/check.py`. It checks balancing on a nonuniform probability space, information accounting on a four-child experiment, and the overlap, exponent and rounding estimates for the construction. Lean proves the [lower bound](../lean/Conjectures/LocRamLower.lean) and the [upper bounds](../lean/Conjectures/LocRamUpper.lean). The formal lower bound uses Methuku’s proof of a stronger estimate, and the [argument written here](../results/erdos-805-local-ramsey/LOWER.md) is separate. See the [source audit](../results/erdos-805-local-ramsey/REVIEW.md) for the earlier cubic result and the scope of the new bounds.

## Erdős’s minimum-length unit-fraction conjecture

Run `python3 results/erdos-295-unit-fraction-length/check_short_intervals.py` with assertions enabled for exact checks of the sieve weights and 162,972 signed differences of edited blocks. The [written proof](../results/erdos-295-unit-fraction-length/short-intervals.md) supplies the asymptotic arguments. See the [audit](../results/erdos-295-unit-fraction-length/short-intervals-audit.md) for the distinction between the two-length bound and the remaining pointwise question.

## Erdős–Pomerance distinct multiples

The Lean module [`Erdos711DistinctMultiples.lean`](../lean/Conjectures/Erdos711DistinctMultiples.lean) proves both bounds and the equivalence without hypotheses and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-711-distinct-multiples/FORMALIZATION.md). Run `python3 -I -B results/erdos-711-distinct-multiples/check_transfer.py` to check translated unions, fractional rotations, rounding and the ends of CRT intervals. The [comparison](../results/erdos-711-distinct-multiples/transfer.md) is a written partial theorem. [Audit and limits](../results/erdos-711-distinct-multiples/REVIEW.md)

## Erdős’s triangle-free bipartization conjecture (three-colour, domination, independent set and Vega partial theorems)

For the [three-colour proof](../results/erdos-23-vega/THREE-COLOURS.md), read the [switching estimates](../results/erdos-23-vega/THREE-COLOUR-IMBALANCE-MOMENTS.md) and run `python3 results/erdos-23-vega/check_three_colours.py` without optimization. The exact checker verifies strict negativity on 307 orbits of 622,995 coloured samples. The [audit](../results/erdos-23-vega/THREE-COLOUR-AUDIT.md) records the author checks and absence of independent review.

The [domination theorem](../results/erdos-23-vega/DOMINATION-THREE.md) uses the three-colour theorem. Check the five cuts and the weighted sum of the link inequalities in (3). No further computation is required.

For the [independence cap](../results/erdos-23-vega/INDEPENDENCE.md) and the [half-weight theorem](../results/erdos-23-vega/LARGE-INDEPENDENT-SET.md), check the first variations separately. Only the former permits arbitrary residual weights at the extremal cost. Run `python3 results/erdos-23-vega/check_independence.py` and `python3 results/erdos-23-vega/check_large.py` without optimization. Both use all 469 orbits of 67,017 labelled states. The second tests two endpoint scores. See the [audit](../results/erdos-23-vega/INDEPENDENCE-AUDIT.md).

For the Vega theorem, read the [written proof](../results/erdos-23-vega/PROOF.md) and [independent mathematical review](../results/erdos-23-vega/REVIEW.md). Run `python3 results/erdos-23-vega/verify.py` for exact scalar checks. None of these results has a Lean formalization.

## Erdős’s unit-circle problem

Read the [proof for three supported sites](../results/erdos-104-unit-circles/ALGEBRAIC.md) for the monodromy and tangency argument. For [two supported sites](../results/erdos-104-unit-circles/TWO-SITES.md), check the geometric generic fiber and the poles at antipodal positions before applying the incidence bound. The [review record](../results/erdos-104-unit-circles/REVIEW.md) gives the exponent calculations and distinguishes independent review from an author check. These are written partial results with no computational dependency or Lean formalization.

## Erdős’s triangle threshold at six colors

Read the [six-color proof](../results/erdos-1011/CONSTANT.md) and [audit](../results/erdos-1011/REVIEW.md). Run the following from the repository root with Python 3.10 or newer and a C++20 compiler.

```sh
python3 results/erdos-1011/verify.py
python3 results/erdos-1011/classify.py
python3 results/erdos-1011/construction.py
c++ -O3 -std=c++20 results/erdos-1011/upper.cpp -o /tmp/erdos1011-upper
/tmp/erdos1011-upper
```

The first script checks small instances and all 59,049 positive pentagon size vectors with entries through nine. The other three programs prove finite steps in the six-color theorem. They classify the deletion graphs, verify the 46-vertex example, and exclude every correction greater than −36. Pass `--no-symmetry` to the executable for a longer replay without the pentagon orbit reduction. No data download is needed for the six-color case.

The separate [seven-color proof](../results/erdos-1011/SEVEN.md#reproduction) uses a published graph6 census. The check pins its SHA-256 digest and checks all 80 certificates. It assumes completeness of the census.

```sh
set -e
corpus=$(mktemp)
trap 'rm -f "$corpus"' EXIT
curl -fsSL --retry 3 https://houseofgraphs.org/data/kchromatic/5chromatic/tf_graphs_22v_5chrom.g6 -o "$corpus"
python3 results/erdos-1011/seven.py "$corpus"
```

The [seven-color lower bound](../results/erdos-1011/SMALL-LIFT.md) uses a self-contained C++20 check of the 43-vertex base. For the [upper bound and cutoff](../results/erdos-1011/DELETIONS.md#3-reproduction), the following commands check all 315,457 entries of the order-23 census and 88 certificates. The digest is for the decompressed file. The proof assumes completeness of this separate census.

```sh
set -eu
tmp=$(mktemp -d)
c++ -O3 -std=c++20 results/erdos-1011/small_lift.cpp -o "$tmp/small"
"$tmp/small"
curl -fsSL --retry 3 https://houseofgraphs.org/data/kchromatic/5chromatic/tf_graphs_23v_5chrom.g6.gz -o "$tmp/graphs.gz"
gzip -dc "$tmp/graphs.gz" > "$tmp/graphs.g6"
printf '%s  %s\n' 478d4a2390b93abf7832a289d46f991c7cb1afb56c64139809a8734f33dc16bb "$tmp/graphs.g6" | sha256sum -c -
c++ -O3 -std=c++20 results/erdos-1011/deletions.cpp -o "$tmp/check"
"$tmp/check" "$tmp/graphs.g6" results/erdos-1011/exceptions23.txt
```

## Tree chromatic Ramsey numbers

Run `python3 results/gyarfas-tree-ramsey/check_linear.py` with assertions enabled. It checks schedules of directed pair requests on up to four vertices and the exact conditioning bounds through tree size 14. See the [audit](../results/gyarfas-tree-ramsey/AUDIT.md#reproduction) for the counts and the [proof](../results/gyarfas-tree-ramsey/PROOF.md) for the general argument.

Run `python3 results/gyarfas-tree-ramsey/check_height.py` to check the reciprocal margins, intersections and constants for the [bounded-depth estimate](../results/gyarfas-tree-ramsey/HEIGHT.md). The [supplementary audit](../results/gyarfas-tree-ramsey/AUDIT.md#bounded-depth-supplement) explains the tests.


## Online bipartite matching in random vertex order

The [finite policy comparison](../results/random-order-online-matching/policy.md) has a small exhaustive cross-check. The other three scripts certify inequalities for the [upper bound](../results/random-order-online-matching/), [advice extension](../results/random-order-online-matching/information.md) and [perfect-matching theorem](../results/random-order-online-matching/perfect.md). See the [audit](../results/random-order-online-matching/audit.md).

```sh
python3 -I -O -B results/random-order-online-matching/check_policy.py
python3 -I -O -B results/random-order-online-matching/certificate.py
python3 -O -B results/random-order-online-matching/check_information.py
python3 -O -B results/random-order-online-matching/check_perfect.py
```

## Zamir’s modular linear hashing problem

Run `python3 -I -B results/modular-linear-hashing/check.py` and `python3 -I -B results/modular-linear-hashing/walk_check.py` with Python 3.12 or later. The first checks the weighted overlaps, 35,728 labeled pairs, 5,192 tests of the translated intervals and 7,056 affine hash maps. The second checks 72,576 rational walks and 2,605 divisor classes. The [proofs and audit](../results/modular-linear-hashing/) give the general inequalities. The small-prime bounds are proved in [`ModularLinearHashing.lean`](../lean/Conjectures/ModularLinearHashing.lean), part of the `scripts/verify_lean.sh` package gate. No independent review.

## Shapiro’s separated generators

Read the [uniform theorem](../results/erdos-951-shapiro/UNIFORM.md) and [signed construction](../results/erdos-951-shapiro/SIGNED.md). Run `python3 results/erdos-951-shapiro/check_uniform.py` for the constant enclosures, finite sieve identities and exact golden-ratio arithmetic. The [audit](../results/erdos-951-shapiro/UNIFORM-AUDIT.md) separates these tests from the infinite arguments.

## Unit-distance colourings in three and four dimensions

Run the four checks from the repository root.

```sh
python3 -I -O -B results/three-space-chromatic/check_four_space.py
python3 -I -O -B results/three-space-chromatic/verify.py
python3 -I -O -B results/three-space-chromatic/check_closures.py
python3 -I -O -B results/three-space-chromatic/check_ten.py
```

The first two scripts check rational reflections, slice profiles, sign counts and transitions for the two sphere radii. The third checks the small persistent complexes and the octahedral signs. The fourth checks loss of sign information under projection, the remaining graphs and 435,474 assignments of their vertices to the two lists and the omitted set. It also verifies the rational estimates for the curved shell. The written proofs are independent of these programs. See the [three-space audit](../results/three-space-chromatic/ten-sources.md), [unit-sphere audit](../results/three-space-chromatic/sources.md) and [four-space audit](../results/three-space-chromatic/fourteen.md).

## Erdős–Hajnal conjecture

Read the [relaxed lift proof](../results/erdos-hajnal-lifts/free-lifts.md) and [purity equivalence](../results/erdos-hajnal-lifts/sparse-reduction.md) with the [source and review notes](../results/erdos-hajnal-lifts/AUDIT.md). Check the pair replay, complement choices in the class descent, trimmed error sums and order of exponent choices. The [ordinary lift theorem](../results/erdos-hajnal-lifts/iterated-lifts.md) has a separate finite game argument. No computation enters the proofs. Both lift theorems are proved in [`ErdosHajnalLifts.lean`](../lean/Conjectures/ErdosHajnalLifts.lean) and its submodules, which are part of the `scripts/verify_lean.sh` package gate; the purity equivalence is not. See the [formalization scope](../results/erdos-hajnal-lifts/FORMALIZATION.md).

## Erdős–Hajnal local triangles and global cliques

Read Sections 1–3 and 6 of the [two-threshold argument](../results/erdos-813-local-triangle/TWO-THRESHOLDS.md) with the [weighted degree proof](../results/erdos-813-local-triangle/WEIGHTED.md). Run `python3 results/erdos-813-local-triangle/check_two_thresholds.py` with assertions enabled. This checks the seven-vertex reduction, the counting estimates on finite examples and the exponent arithmetic. The [author checks](../results/erdos-813-local-triangle/TWO-THRESHOLDS-AUDIT.md) give the limits of this evidence. The asymptotic bound is a written partial theorem with no independent review or Lean formalization.

## Erdős–Szekeres on the least binomial gcd

Read the [counting proof](../results/erdos-700-binomial-gcd/exceptional.md) and [source and proof audit](../results/erdos-700-binomial-gcd/audit.md). Run `python3 results/erdos-700-binomial-gcd/check_digits.py` for the Legendre valuation comparisons and three common-index examples. For the [block estimate](../results/erdos-700-binomial-gcd/loss.md), run `python3 -I -O -B results/erdos-700-binomial-gcd/check_loss.py` to test the exact rational boxes and their boundary cases. The [divisor estimates](../results/erdos-700-binomial-gcd/divisors.md) use the common-index argument and the stated exponential sum theorem. Review the asymptotic arguments separately from the finite checks.

## Mubayi’s non-jump interval question

Read the [proof](../results/mubayi-initial-interval/PROOF.md) and [source comparison](../results/mubayi-initial-interval/REVIEW.md). Run `python3 results/mubayi-initial-interval/interval_check.py` for the rational inequalities, the coefficient box and small examples with expanded edges. The asymptotic argument is a written proof.


## Green 27 and sets without unique sums

Run `python3 -I -B results/green-27-no-unique-sums/check.py`. It checks two independent samples in 2,555 colored cases, short forests on 32,768 rooted graphs and redundant coordinates for 940 minimal sets containing zero. Run `python3 -I -B results/green-27-no-unique-sums/sampling_check.py` as well. The second script checks 3,858 sample moment examples, 729 tables, 4,094 signed paths, 743 parameter and coordinate tests and 1,392 classifications. The [asymptotic proof](../results/green-27-no-unique-sums/proof.md) is written and has no independent review.
## Heinig’s Andrásfai bipartification conjecture

The Lean module [`HeinigAndrasfaiBipartification.lean`](../lean/Conjectures/HeinigAndrasfaiBipartification.lean) proves the theorem from the published dense-tail theorem as an explicit hypothesis and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/heinig-andrasfai-bipartification/FORMALIZATION.md). Read the [written proof](../results/heinig-andrasfai-bipartification/PROOF.md) for the three sector cuts and the six-mass bound. The proof imports the published dense-tail theorem. No finite search is used. The [source and review record](../results/heinig-andrasfai-bipartification/REVIEW.md) identifies the exact assertion and its checks.

## Markov uniqueness conjecture

The Lean module [`MarkovUniquenessPowerBounds.lean`](../lean/Conjectures/MarkovUniquenessPowerBounds.lean) proves both power bounds and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/markov-uniqueness/FORMALIZATION.md). Read the [proof](../results/markov-uniqueness/power-bounds.md) and [scope](../results/markov-uniqueness/power-audit.md). With Python 3.12, run

```sh
python3 results/markov-uniqueness/check_power.py
```

The script checks polynomial identities, both signs in the division argument and numerical constants. The inequalities have a written proof. The full conjecture remains open.

## Primitivity of generalized doubly nonnegative matrices

The Lean module [`GdnPrimitivityWalks.lean`](../lean/Conjectures/GdnPrimitivityWalks.lean) proves the walk theorem and the support-class bound, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/gdn-primitivity/FORMALIZATION.md). The [general bound](../results/gdn-primitivity/general.md) and [support criterion](../results/gdn-primitivity/walks.md) have written proofs. From the repository root use Python 3.12 and a C++17 compiler available as `g++`.

```sh
python3 -I -B results/gdn-primitivity/check_walks.py
python3 -B results/gdn-primitivity/check_general.py
python3 -m pip install python-sat==1.9.dev27
python3 -B results/gdn-primitivity/verify_cover.py
```

The last command is essential for the [computer-assisted upper bounds](../results/gdn-primitivity/finite.md). It recomputes the graph exclusions, generates proposed refutations and checks them by reverse unit propagation. The [review](../results/gdn-primitivity/REVIEW.md) records the scope and the absence of independent review or Lean verification.

## Density Folkman numbers and transversals of maximum independent sets

With Python 3.12 and assertions enabled, run

```sh
python3 results/bollobas-erdos-tuza-maximum-sets/check.py
python3 results/bollobas-erdos-tuza-maximum-sets/check_graph.py
python3 results/bollobas-erdos-tuza-maximum-sets/check_buckets.py
python3 results/bollobas-erdos-tuza-maximum-sets/check_network.py
python3 results/bollobas-erdos-tuza-maximum-sets/check_assignment.py
python3 results/bollobas-erdos-tuza-maximum-sets/check_regular.py
python3 results/bollobas-erdos-tuza-maximum-sets/check_coloring.py
python3 results/bollobas-erdos-tuza-maximum-sets/check_lines.py
```

The first three scripts check the earlier constructions, including every five-vertex deletion in a 52-vertex example. The next two test the [network, damaged certificates and assignment estimates](../results/bollobas-erdos-tuza-maximum-sets/network-review.md), including a direct graph test on 88 vertices. The sixth script tests [the tuple inequalities and regular completions](../results/bollobas-erdos-tuza-maximum-sets/regular-review.md). The last two check [the modified senders, incidence identities, lifting and sampling](../results/bollobas-erdos-tuza-maximum-sets/lines-review.md) in the [density Folkman disproof](../results/bollobas-erdos-tuza-maximum-sets/density-folkman.md). The [Lean modules](../lean/Conjectures/DensityFolkman.lean) prove the density Folkman upper bound, the disproof of Hàn–Rödl–Szabó Conjecture 1, the uniform hitting and Erdős–Rogers bounds, the coloring lemma and the Valiant–Brebner routing lemma unconditionally; see the [formalization scope](../results/bollobas-erdos-tuza-maximum-sets/FORMALIZATION.md). The separate fixed-ratio and regular [asymptotic proofs](../results/bollobas-erdos-tuza-maximum-sets/logarithms.md) remain written. See the [scope and sources](../results/bollobas-erdos-tuza-maximum-sets/audit.md) for the distinction between maximum and inclusion-maximal sets.

## Fixed off-diagonal Ramsey numbers

Run `python3 results/off-diagonal-ramsey-order/check_smoothing.py`, `python3 results/off-diagonal-ramsey-order/check_projection.py` and `python3 -B results/off-diagonal-ramsey-order/check_flags.py` with Python 3.12 and assertions enabled. They check Poisson identities numerically, finite covariance and ordering examples, projective cuts, incidences, subspace intersections, weighted variance, group thinning, restrictions to earlier neighborhoods and the label separation argument on small examples. See the [written proof](../results/off-diagonal-ramsey-order/proof.md) and the [scope of the tests](../results/off-diagonal-ramsey-order/review.md).

## Soukup’s complementary graph products

Run `python3 results/soukup-complementary-graph-product/verify_components.py` to check the component description on all 65,536 labelled four-by-four bipartite relations. The [review](../results/soukup-complementary-graph-product/REVIEW.md) records the separate mathematical checks for the forcing and order arguments.

Run `python3 results/soukup-complementary-graph-product/verify_boolean_orders.py` to exhaust the 16 symmetric Boolean truth tables obtained from three orders. The [independent review](../results/soukup-complementary-graph-product/BOOLEAN-ORDERS-REVIEW.md) covers the uncountable restriction and the sharp four-color bound.

Run `python3 results/soukup-complementary-graph-product/verify_grid_patterns.py` to check both grid orientations, every permutation pair through arity six and a finite construction of reserved rational intervals. Run `python3 results/soukup-complementary-graph-product/verify_ordinal_decoders.py` to check the two-sign certificates on six vertices, disjoint-rectangle tests and the six-cycle obstruction. [Grid review](../results/soukup-complementary-graph-product/GRID-REVIEW.md) · [Ordinal comparison review](../results/soukup-complementary-graph-product/ORDINAL-REVIEW.md)

## Fallat–Xing rank-two spread conjecture

Run `python3 -I -B results/fallat-xing-spread/check_patterns.py` and `python3 -I -B results/fallat-xing-spread/check_split.py`. These standard-library scripts certify nine masks over 25 rational intervals and four Bernstein boxes with 33,462 coefficients each. Both are essential parts of the proposed computer-assisted proof. The [audit](../results/fallat-xing-spread/REVIEW.md) distinguishes the imported preprint results and auxiliary tests from the local certificates. No independent review or Lean verification.

## Kovalev’s linear Lipschitz clustering questions

The Lean module [`KovalevLipschitzClustering.lean`](../lean/Conjectures/KovalevLipschitzClustering.lean) proves the [retraction theorem](../results/kovalev-lipschitz-clustering/PROOF.md) for every real or complex normed space. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/kovalev-lipschitz-clustering/FORMALIZATION.md).

## Kostrykin–Makarov–Motovilov subspace perturbation conjectures

Lean proves [both theorems](../lean/Conjectures/KMMResult.lean) for possibly unbounded operators and their [sharpness](../lean/Conjectures/KMMSharp.lean). The shared check runs through `scripts/verify_lean.sh`. See the [scope](../results/kmm-subspace-perturbation/README.md#verification).

The [written proofs](../results/kmm-subspace-perturbation/proof.md) are analytic. Neither uses a computational step. The following optional checks use SymPy 1.14.0 and NumPy 2.2.6 in CI.

```sh
python3 -I -B results/kmm-subspace-perturbation/check_identities.py
python3 -I -B results/kmm-subspace-perturbation/stress.py
```

The first checks nine algebraic identities and rational examples of the reciprocal sum bound. The second tests the two local inequalities and the combined lower bound for 1024 matrices in each perturbation class. The [audit](../results/kmm-subspace-perturbation/REVIEW.md) records hypotheses and verification limits. No independent mathematical review.

## Sharp GTZ bound for six equal-norm rows

The [written proof](../results/gtz-real-submatrices/sharp.md) includes an attaining frame. Run `python3 -I -B results/gtz-real-submatrices/check_sharp.py` for the rational estimates and `python3 -I -B results/gtz-real-submatrices/check_identities.py` with SymPy 1.14.0 for the paired block identities. These checks cover the algebra and bounds. [Lean](../results/gtz-real-submatrices/FORMALIZATION.md) covers the sharp bound and its attainment, not the equality classification, and is part of the `scripts/verify_lean.sh` package gate. There has been no independent review.

## Bourin’s crossed-Heinz inequality

The [bounded-input-rank review](../results/bourin-crossed-heinz/INPUT-RANK-REVIEW.md) records two independent rational checks of the resolvent and the comparison budget. Run `python3 results/bourin-crossed-heinz/verify_fixed_input_rank.py` and `python3 results/bourin-crossed-heinz/verify_input_rank_schur.py`.

The [finite-witness and computation proofs](../results/bourin-crossed-heinz/FINITE-WITNESS-REVIEW.md) have exact arithmetic checks. Run `python3 results/bourin-crossed-heinz/verify_finite_witness.py` for the compressed test frames and `python3 results/bourin-crossed-heinz/verify_gap_grid.py` for the endpoint, threshold and grid identities.

Run `python3 results/bourin-crossed-heinz/verify_arbitrary_centres.py` for 225 exact rational resolvent comparisons and 80 complementary divided-difference checks in the [arbitrary-centre theorem](../results/bourin-crossed-heinz/ARBITRARY-CENTRES.md).

Run `python3 results/bourin-crossed-heinz/verify_common_shift.py` for the exact quadratic coefficients and spectral-block conjugations used in the proof. The [common-shift expansion](../results/bourin-crossed-heinz/COMMON-SHIFT.md) and the [dimension-free spectral interval](../results/bourin-crossed-heinz/UNIFORM-BAND.md) have written proofs.

## Sylver Coinage after 16

Run `python3 -I -B results/sylver-coinage-16/check_layers.py` for the two tables and the transition bound in the [finite-memory obstruction](../results/sylver-coinage-16/memory.md). This check does not decide the winner.

Run `python3 results/sylver-coinage-16/check_columns.py` with assertions enabled. The [column argument](../results/sylver-coinage-16/columns.md) is general. This [finite check](../results/sylver-coinage-16/audit.md) tests all periodic matchings for 94 small pairs of coprime generators and detects ten feasible pairs. It does not play out the game. [Lean](../results/sylver-coinage-16/FORMALIZATION.md) proves the headline theorems as part of the `scripts/verify_lean.sh` package gate.

## Erdős–Lovász Property B problem

For the [capped second moment](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-901-property-b/CAPPED.md), run `python3 -I -B -O results/erdos-901-property-b/check_capped.py`. For each of three scales expect 1,024 derivative identities and 59,049 nested pairs. The Fano plane calculation checks the adaptive coupling on 2,187 configurations with 3,664 outcomes. The asymptotic inequalities use the written argument. See the [review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-901-property-b/CAPPED-AUDIT.md).

Run `python3 results/erdos-901-property-b/check_codegrees.py`. It checks the deletion and adaptive exposure argument on an eight-vertex example and compares two exact computations of the rank integral. The [proof](../results/erdos-901-property-b/CODEGREES.md) establishes the asymptotic codegree theorem. [Scope and sources](../results/erdos-901-property-b/AUDIT.md) record the limits of the finite checks. [Lean](../results/erdos-901-property-b/FORMALIZATION.md) proves the internal codegree theorem as part of the `scripts/verify_lean.sh` package gate; the exact intersection theorems are not formalized.

For the [exact intersection results](../results/erdos-901-property-b/CONTACT-AUDIT.md), the following examples check saturation and sampling probabilities, repeated labels and deletion counts, and the balanced restriction and load estimates.

```sh
python3 -I -B -O results/erdos-901-property-b/check_dense_contacts.py
python3 -I -B -O results/erdos-901-property-b/check_cross_centers.py
python3 -I -B -O results/erdos-901-property-b/check_spread.py
```

## Komjáth’s stable-core reduction

Run `python3 results/komjath-property-b/verify_core_repair.py` to check each legal recoloring choice on the finite test families, including initially split edges whose coloring changes. The transfinite deletion and limit-stage protection arguments are in the [proof](../results/komjath-property-b/LOW-CODEGREE-PEELING.md). [Independent review](../results/komjath-property-b/PEELING-REVIEW.md)

## Mean independent-set size at given average degree

The Lean module [`BuysOccupancyAsymptotic.lean`](../lean/Conjectures/BuysOccupancyAsymptotic.lean) proves the asymptotic Conjecture 12. The Lean module [`BuysOccupancyLambert.lean`](../lean/Conjectures/BuysOccupancyLambert.lean) proves the pointwise theorem. Both are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/buys-van-den-heuvel-kang-occupancy/FORMALIZATION.md). Run `python3 results/buys-van-den-heuvel-kang-occupancy/verify.py` from the repository root. It enumerates 443 triangle-free graphs at four fugacities and checks the score covariances and conditional star probabilities exactly. The variance and free-energy bounds are also checked numerically. For the [pointwise proof](../results/buys-van-den-heuvel-kang-occupancy/POINTWISE.md), run `python3 results/buys-van-den-heuvel-kang-occupancy/verify_pointwise.py` to replay the exact rational certificate and the finite-graph checks. The asymptotic conclusion also follows from the [written proof](../results/buys-van-den-heuvel-kang-occupancy/PROOF.md). [Review](../results/buys-van-den-heuvel-kang-occupancy/REVIEW.md)

## Balan–Jiang factorization constant

Use Python 3.12 or later from the repository root.

```sh
python3 -I -O -B results/balan-jiang-factorization/verify.py
python3 -I -O -B results/balan-jiang-factorization/check_paths.py
python3 -B results/balan-jiang-factorization/check_order.py
```

The [path checks](../results/balan-jiang-factorization/paths-audit.md) verify the trace pairing on three rational examples, 32 Gaussian powers and two families of moving cuts. They do not certify the [mixing estimate](../results/balan-jiang-factorization/mixing.md) or the [asymptotic argument](../results/balan-jiang-factorization/path-order.md).

The [exact checks](../results/balan-jiang-factorization/REVIEW.md) cover coefficient bounds, the trace pairing and the Gram matrix for the sparse test at selected degrees. The [uniform estimates](../results/balan-jiang-factorization/random.md) and [limiting argument](../results/balan-jiang-factorization/lower.md) are written proofs without Lean formalization or independent review.

## Higher-dimensional cube covering

The Lean module [`DallaraDumitrescuCubeCovering.lean`](../lean/Conjectures/DallaraDumitrescuCubeCovering.lean) proves the bound in every dimension $`d\ge3`$ and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/dallara-dumitrescu-cube-covering/FORMALIZATION.md). From the repository root run the two commands below. They compute the planar area and its loss when bottom tiles are excluded, check the closed-fiber weights, and replay the three-dimensional witness. The proof treats every dimension. [Proof](../results/dallara-dumitrescu-cube-covering/PROOF.md) · [Review](../results/dallara-dumitrescu-cube-covering/REVIEW.md)

```sh
python3 results/dallara-dumitrescu-cube-covering/verify-planar-gadget.py
python3 results/dallara-dumitrescu-cube-covering/verify_lift.py
```

## Disjoint-type guessing

Run `python3 results/lambie-hanson-uhrik-disjoint-type-guessing/check_flags.py` to compare full binary types with their exact flags, model-cut truncations and guard conditions for widths two through four. The infinite ladder construction, strong properness and independence argument are in the [proof](../results/lambie-hanson-uhrik-disjoint-type-guessing/PROOF.md) and [independent review](../results/lambie-hanson-uhrik-disjoint-type-guessing/REVIEW.md).

Run `python3 results/lambie-hanson-uhrik-disjoint-type-guessing/check_tail_flags.py` for the forward cutoff, model bounds and proxy tests. Run `python3 results/lambie-hanson-uhrik-disjoint-type-guessing/check_tail_coordinates.py` for both assignments of chronological roles and the first possible cofinal coordinate in all types through width nine. The [tail review](../results/lambie-hanson-uhrik-disjoint-type-guessing/TAIL-REVIEW.md) distinguishes these finite checks from the transfinite arguments.

## Erdős–Galvin–Hajnal’s repeated-pair partition problem

The Lean module [`EGHRepeatedPairPartition.lean`](../lean/Conjectures/EGHRepeatedPairPartition.lean) proves the conditional positive direction and the forcing-poset combinatorics, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-galvin-hajnal-repeated-pair-partition/FORMALIZATION.md). Run `python3 results/erdos-galvin-hajnal-repeated-pair-partition/verify_amalgamation.py` to enumerate the placements of both forbidden configurations in a finite amalgam, including one newly added marked triple. The infinite forcing, preservation and positive consistency arguments are in the [negative-model proof](../results/erdos-galvin-hajnal-repeated-pair-partition/NEGATIVE-MODEL.md), [independence proof](../results/erdos-galvin-hajnal-repeated-pair-partition/PROOF.md) and [independent review](../results/erdos-galvin-hajnal-repeated-pair-partition/REVIEW.md).

## Erdős–Galvin–Hajnal’s four-configuration avoidance problem

The Lean module [`EGHFourConfiguration.lean`](../lean/Conjectures/EGHFourConfiguration.lean) proves the ZFC theorem behind the CH witness and the reduction of the negative side to a rainbow partition principle. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-galvin-hajnal-four-configuration-avoidance/FORMALIZATION.md). Read the [CH proof](../results/erdos-galvin-hajnal-four-configuration-avoidance/CH-WITNESS.md), the [one-Cohen proof](../results/erdos-galvin-hajnal-four-configuration-avoidance/ONE-COHEN.md) and the [independent review](../results/erdos-galvin-hajnal-four-configuration-avoidance/REVIEW.md). Run `python3 results/erdos-galvin-hajnal-four-configuration-avoidance/check_path_selection.py` to check, on every ordered system of up to seven vertices, that the base and top selection rules with unique paths exclude all four configurations (2,268 systems), plus 5,000 seeded record-selection tests. `check_amalgamation.py` checks free unions and marked-triple extensions on small supports, and `check_sealed_projections.py` checks the projection union used in the Cohen-product note. None of them tests a stationary-set, forcing or transfinite step.

## Erdős–Galvin–Hajnal’s link-path partition problem

The Lean module [`EGHLinkPathPartition.lean`](../lean/Conjectures/EGHLinkPathPartition.lean) proves the ZFC pair-coloring lemma and the conditional partition relation, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-galvin-hajnal-link-path-partition/FORMALIZATION.md). Read the [proof](../results/erdos-galvin-hajnal-link-path-partition/PROOF.md) and [review of the two consistency directions](../results/erdos-galvin-hajnal-link-path-partition/REVIEW.md). Run `python3 results/erdos-galvin-hajnal-link-path-partition/verify_encoding.py` to check the bounded encoding on every path-free labeled triple system of orders one through six. The [shadow transfer](../results/erdos-galvin-hajnal-link-path-partition/SHADOW-TRANSFER.md) has a [separate load and sharpness checker](../results/erdos-galvin-hajnal-link-path-partition/verify_shadow.py). Run `python3 results/erdos-galvin-hajnal-link-path-partition/density/verify_density.py` for the six-point matching and top-pair constructions in the [density review](../results/erdos-galvin-hajnal-link-path-partition/density/DENSITY-REVIEW.md).

## Zhang’s uncountable triple rainbow problem

Read the [proof](../results/zhang-uncountable-triple-rainbow/PROOF.md) and the [independent review](../results/zhang-uncountable-triple-rainbow/REVIEW.md). Run `python3 results/zhang-uncountable-triple-rainbow/check_ordered_matching.py` to check, exhaustively for 896 matching instructions and on 5,000 seeded cases, that the grouped triples are disjoint, every colour class has at most two members, and appending larger points preserves this. It does not test Todorčević’s square-bracket theorem or any infinite step.

## Sparse random Cayley graphs and forbidden sums

Run `python3 -I -B results/random-cayley-independence/check_thinning.py`, `python3 -I -B results/random-cayley-independence/check_layers.py` and `python3 -I -B results/random-cayley-independence/check_sharing.py`. Keep assertions enabled. The scripts check finite identities and examples. The [written proofs](../results/random-cayley-independence/) give the asymptotic bounds. See the [audit](../results/random-cayley-independence/AUDIT.md) for limitations. [Lean](../results/random-cayley-independence/FORMALIZATION.md) proves the main theorems as part of the `scripts/verify_lean.sh` package gate.

## Erdős–Galvin–Hajnal’s half-overlap hypergraph problem

Run `python3 results/erdos-galvin-hajnal-half-overlap-hypergraphs/verify_rectangles.py` from the repository root. The checks cover mixed-width intersections, single-vertex trimming and finite row-color witnesses. The infinite cardinal and strong-coloring arguments are in the [proof](../results/erdos-galvin-hajnal-half-overlap-hypergraphs/PROOF.md) and [independent review](../results/erdos-galvin-hajnal-half-overlap-hypergraphs/REVIEW.md).

## Erdős–Galvin–Hajnal’s rainbow-star girth problem

Read the [countable theorem](../results/erdos-galvin-hajnal-rainbow-star-girth/PROOF.md) and [mathematical review](../results/erdos-galvin-hajnal-rainbow-star-girth/REVIEW.md). From the repository root run `python3 scripts/check_rainbow_star.py`. The list-color replay checks the missing-label invariant on finite instances. The infinite construction and obstruction follow from the written proof.

## Erdős–Galvin–Hajnal’s continuum rainbow-star problem

Run `python3 scripts/check_rainbow_star.py` to replay finite template profiles and label codes. The infinite-cardinal result uses the [written proof](../results/erdos-galvin-hajnal-continuum-rainbow-star/PROOF.md). The [independent review](../results/erdos-galvin-hajnal-continuum-rainbow-star/REVIEW.md) also covers the balanced-biclique exclusion and the connected abelian Cayley witness.

## de Joannis de Verclos’s projective rigidity conjecture

Run `python3 results/de-verclos-projective-rigidity/check_geometry.py` for exact secant determinants and transverse cross-ratio identities. The [review](../results/de-verclos-projective-rigidity/AUDIT.md) distinguishes these checks from the full written argument.

## Blázsik–Lemons one-intersection conjecture

Use Python 3.12 with NetworkX 3.6.1 for the graph enumeration. The [proof audit](../results/blazsik-lemons-one-intersection/AUDIT.md) gives expected counts and the limits of each check. The [strong coloring argument](../results/blazsik-lemons-one-intersection/strong-blocks.md) and [rank theorem](../results/blazsik-lemons-one-intersection/bounded-rank.md) use written proofs. The scripts below do not check the asymptotic estimates in the rank theorem. The [reconfiguration test](../results/blazsik-lemons-one-intersection/check_reconfiguration.py) enumerates four-vertex hypergraphs to check the two extension lemmas on small instances.

```sh
python3 results/blazsik-lemons-one-intersection/check_balance.py
python3 results/blazsik-lemons-one-intersection/check_four.py
python3 results/blazsik-lemons-one-intersection/check_two.py
python3 results/blazsik-lemons-one-intersection/check_reconfiguration.py
```

## Fernandes et al.’s two-token chromatic conjecture

Read the [cycle-factor counterexample](../results/fernandes-two-token-chromatic/PROOF.md).
Run `python3 results/fernandes-two-token-chromatic/verify.py` from the repository root.
The checker verifies the pair partition, the triangle-free complement,
and all token adjacencies directly, also checking five mixed joins up to
order 58. It does not need a SAT solver.

## de Berg–Sadhukhan–Spieksma’s stable domination threshold

Read the [online stretching reduction, threshold proof and local block algorithm](../results/de-berg-sadhukhan-spieksma-stable-domination-threshold/PROOF.md).
See the [independent review receipt](../results/de-berg-sadhukhan-spieksma-stable-domination-threshold/REVIEW.md).
Run `python3 results/de-berg-sadhukhan-spieksma-stable-domination-threshold/verify.py` from the repository root.
It checks the path interface, lifted optima, the block scheme on all specified small graphs, and 10,000 mixed updates. The written proof covers arbitrary lengths and graph orders.

## de Berg–Sadhukhan–Spieksma’s one-stable domination conjecture

Read the [deterministic counter algorithm and its proof](../results/de-berg-sadhukhan-spieksma-one-stable-domination/PROOF.md).
See the [independent review receipt](../results/de-berg-sadhukhan-spieksma-one-stable-domination/REVIEW.md).
Run `python3 results/de-berg-sadhukhan-spieksma-one-stable-domination/verify.py` from the repository root.
It checks every prefix of 33,867 ordered graphs. The bound is proved in general by the incidence budget; the finite check is supplementary.

## Gajser–Mohar’s polynomial normal-cover conjecture

Read the [two upper proofs and the matching-degree construction](../results/gajser-mohar-polynomial-normal-cover/PROOF.md).
See the [independent review receipt](../results/gajser-mohar-polynomial-normal-cover/REVIEW.md).
Run `python3 results/gajser-mohar-polynomial-normal-cover/verify.py` from the repository root.
It checks over two million tree-cover intersections and all rectangle
partitions of the specified small matrices. These checks are supplementary
to the written general proof.

## Even orders in the Erdős–Herzog–Piranian distance product problem

Run both commands from the repository root with assertions enabled.

    python3 -I -B results/erdos-1045-even/check_trace.py
    python3 -I -B results/erdos-1045-even/check_fourier.py

The [algebra check](../results/erdos-1045-even/check_trace.py) tests the trace and elimination identities on 248 rational point and origin pairs. The [Fourier check](../results/erdos-1045-even/check_fourier.py) verifies the new polynomial and rational estimates, including the strict final bound. These scripts do not rerun the external chord-layer entropy proof. See the [audit and dependency record](../results/erdos-1045-even/audit.md).

## Erdős’s arbitrary-cardinal bipartization conjecture

Read the [proof](../results/erdos-arbitrary-cardinal-bipartization/PROOF.md) and the
[independent mathematical review](../results/erdos-arbitrary-cardinal-bipartization/REVIEW.md).
Run the two Python standard-library replays from the repository root:

    python3 results/erdos-arbitrary-cardinal-bipartization/check_shift_orientation.py
    python3 results/erdos-arbitrary-cardinal-bipartization/check_shift_bridges.py

They check the finite orientation recurrence, the sliding-window map
and the odd-period queue identities, not the infinite cardinal argument.


## Chen’s prescribed-parity exact-one-marker conjecture

Run `python3 results/chen-prescribed-parity-exact-one-marker/verify_annulus.py` to check simple paths, disjoint connections within each demand, and congestion at most two in the annular grid routing. It exhausts 3,036 one-demand arrangements and samples 2,900 mixed arrangements through 30 demands. The full packing–cover theorem for arbitrary finite graphs follows from the [written proof](../results/chen-prescribed-parity-exact-one-marker/PROOF.md). [Independent review](../results/chen-prescribed-parity-exact-one-marker/REVIEW.md)

## Chen’s parity-free exact-one-marker conjecture

Read the [proof](../results/chen-parity-free-exact-one-marker/PROOF.md) and [independent review](../results/chen-parity-free-exact-one-marker/REVIEW.md).
With NetworkX 3.6.1, run `python3 results/chen-parity-free-exact-one-marker/verify.py --seed 1011 --trials 900`.
The seeded replay tests the residual-flow step, not the entire theorem. No Lean verification was performed.

## Prescribed dice tournaments and recurring ties

The Lean modules `JeffriesDiceTournaments/Ties*.lean` prove the recurrence theorem of [ties.md](../results/jeffries-dice-tournaments/ties.md) as `JeffriesDiceTournaments.Ties.jeffries_dice_ties`; they are imported by the module below. The Lean module [`JeffriesDiceTournaments.lean`](../lean/Conjectures/JeffriesDiceTournaments.lean) proves the finite construction and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/jeffries-dice-tournaments/FORMALIZATION.md). Run `python3 results/jeffries-dice-tournaments/verify.py` with Python 3.12. The [checker](../results/jeffries-dice-tournaments/verify.py) compares integer counts from convolutions of fixed dice at several roll counts, including ties after strict results. Both [the construction](../results/jeffries-dice-tournaments/proof.md) and [the result on infinite recurrence](../results/jeffries-dice-tournaments/ties.md) are proved without computation. See the [examples and review limits](../results/jeffries-dice-tournaments/review.md).

## Jeffries’s hypertournament conjecture

The Lean module [`JeffriesHypertournamentsPolynomial.lean`](../lean/Conjectures/JeffriesHypertournamentsPolynomial.lean) proves the polynomial face bound. The Lean module [`JeffriesHypertournaments.lean`](../lean/Conjectures/JeffriesHypertournaments.lean) proves Conjecture 6.27. Both are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/jeffries-hypertournaments/FORMALIZATION.md). Run `python3 results/jeffries-hypertournaments/verify.py` with Python 3.12. The [checker](../results/jeffries-hypertournaments/verify.py) counts all pair and triple wins on four dice and checks isolated transfers in groups through size five. The [general proof](../results/jeffries-hypertournaments/proof.md) is independent of the code. See the [verification record](../results/jeffries-hypertournaments/review.md) for the exact instances and limitations.

## Finite planar subtraction games

Run `python3 results/planar-subtraction-games/check_planar_game.py` to verify the complete residue table and compare direct legal play on 397,440 positions with the binomial formula. The [proof](../results/planar-subtraction-games/PROOF.md) and [independent review](../results/planar-subtraction-games/REVIEW.md) cover the nonperiodic rational line and both nonsemilinearity conclusions. The contributor’s external Lean build is described in the [source receipt](../results/planar-subtraction-games/AUDIT.md).

## Cameron–Clow path-perfectness with a forbidden path and three isolates

Read the [cut criterion](../results/cameron-clow-path-perfect-cut/TRACEABILITY-CUT.md), [forced forest](../results/cameron-clow-path-perfect-cut/OMISSION-FOREST.md) and [ten-color theorem](../results/cameron-clow-path-perfect-cut/TEN-COLORS.md). The [finite checks](../results/cameron-clow-path-perfect-cut/AUDIT.md#reproduction) test the crossing detours and the two final partition counts. They leave the unrestricted classification open.

```sh
python3 -I -O -B results/cameron-clow-path-perfect-cut/verify.py
```

## Cameron–Clow’s co-diamond path-perfect conjecture

Read the [critical-graph and connectivity proof](../results/cameron-clow-co-diamond-path-perfect/PROOF.md), [constructive Hall proof](../results/cameron-clow-co-diamond-path-perfect/HALL-CONSTRUCTION.md), and [independent review](../results/cameron-clow-co-diamond-path-perfect/REVIEW.md).
Run `python3 results/cameron-clow-co-diamond-path-perfect/verify.py` from the repository root.
It checks every admissible four-path endpoint pattern and 3,000 larger promised near-join Hamilton paths, plus 24,832 checks around the Hamilton-cycle extension. The general proof does not depend on the finite checks.

## Cameron–Clow’s claw-free path-perfect conjecture

Read the [three-branch obstruction and the line graph proof](../results/cameron-clow-claw-free-path-perfect/PROOF.md) and the [independent review receipt](../results/cameron-clow-claw-free-path-perfect/REVIEW.md).
Run `python3 results/cameron-clow-claw-free-path-perfect/verify.py` from the repository root.
It reconstructs the 35-vertex root, verifies its three branch cuts and checks the chromatic index and all 52 edge-deletion colorings. The written proof is independent of these finite checks.

## Cameron–Clow’s 2K₂-free path-perfect conjecture

Read the [transversal obstruction and the vertex-criticality proof](../results/cameron-clow-twok2-free-path-perfect/PROOF.md).
Run `python3 results/cameron-clow-twok2-free-path-perfect/verify.py` from the repository root.
It reconstructs three witnesses, checks all induced four-sets and palette choices, and verifies a coloring after every vertex deletion. The infinite-family proof does not rely on computation.

## Shelah-graph avoidance on the first uncountable ordinal

The Lean module [`EGHShelahGraphAvoidance.lean`](../lean/Conjectures/EGHShelahGraphAvoidance.lean) proves the ZFC reduction without hypotheses and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-galvin-hajnal-shelah-graph-avoidance/FORMALIZATION.md). The [written proof](../results/erdos-galvin-hajnal-shelah-graph-avoidance/PROOF.md) and [review](../results/erdos-galvin-hajnal-shelah-graph-avoidance/REVIEW.md) give the transfinite argument and the precise consistency assumptions. Review the two cited models and check how each slot handles an immediately preceding interval. Run `python3 results/erdos-galvin-hajnal-shelah-graph-avoidance/verify_slots.py` to replay the finite partition and coloring steps. The model existence assertions use the cited set-theoretic results.

## Erdős–Hajnal’s ordinal-square chromatic problem

For the [order classification](../results/erdos-hajnal-ordinal-square-chromatic/MIXED-ORDER-SPECTRUM.md), verify the Milner–Rado covering obstruction at both cardinals, the edge between two full sets in the constructed graph, and the separate colorings of full and partial rows. The [independent review](../results/erdos-hajnal-ordinal-square-chromatic/MIXED-ORDER-REVIEW.md) checks the limit-power cutoff, the case of a single block and the chromatic number of the product.

The new step is a written graph transfer, not a numerical test. Check the cofinal row-color lower bound and the small projected-component upper bound in the [proof](../results/erdos-hajnal-ordinal-square-chromatic/PROOF.md). The [audit](../results/erdos-hajnal-ordinal-square-chromatic/AUDIT.md) records the original statement, the forcing references and an alternate local proof. The [review](../results/erdos-hajnal-ordinal-square-chromatic/REVIEW.md) gives an internal independent check and the finite-power extension. No Lean verification is claimed.

## Tree reconstruction after long subdivisions

Run `python3 docs/research-results/stanley-tree-subdivisions/verify_core_splits.py` to check recovery of the full labeled core and its internal lengths from oriented cut sizes across 267 reduced trees. Two controls exercise cuts into equal halves. [Verifier](research-results/stanley-tree-subdivisions/verify_core_splits.py) · [Mathematical review](research-results/stanley-tree-subdivisions/ARBITRARY-CORE-REVIEW.md)

The [free-length check](research-results/stanley-tree-subdivisions/verify_two_hub_free_lengths.py) independently recovers arm lengths from exact boundary coefficients. The [dominant-arm check](research-results/stanley-tree-subdivisions/verify_dominant_arm.py) tests signed cut counts, length swaps and regrouping divisibility.

Run `python3 docs/research-results/stanley-tree-subdivisions/verify_bare_root.py` to reconstruct the rooted forest counts from ordinary forest coefficients for the [single bare vertex theorem](research-results/stanley-tree-subdivisions/BARE-ROOT.md). The checker also exhausts all edge subsets of 26 small expanded trees.

Run `python3 docs/research-results/stanley-tree-subdivisions/verify_proper_diameter_six.py` to reconstruct weighted diameter-four cores, verify the transformation of the ordinary forest polynomial, and invert the joint subset counts. [Verification scope](research-results/stanley-tree-subdivisions/PROPER-DIAMETER-SIX-REVIEW.md)

Run `python3 docs/research-results/stanley-tree-subdivisions/verify_decorated_subdivision_density.py` and `python3 docs/research-results/stanley-tree-subdivisions/verify_decorated_endpoint_windows.py` for independent checks of oriented edge cuts, assigned lengths and rooted cap recovery. [Verification scope](research-results/stanley-tree-subdivisions/DECORATED-SUBDIVISION-REVIEW.md)

Run `python3 docs/research-results/stanley-tree-subdivisions/verify_height_relation_kernel.py` and `python3 docs/research-results/stanley-tree-subdivisions/verify_distance_cancellation.py` to check the signed path equations, deletion and change of mark, and the ordinary histogram cancellation ranks. [Verification scope](research-results/stanley-tree-subdivisions/DISTANCE-NULLITY-REVIEW.md)

Run `python3 docs/research-results/stanley-tree-subdivisions/verify_parity_root_transfer.py` to check the star classification, the sparse parity relations, recovery of signed leaf profiles, and pendant attachment in the [linear leaf-surplus reduction](research-results/stanley-tree-subdivisions/LINEAR-LEAF-SURPLUS.md).

Run `python3 docs/research-results/stanley-tree-subdivisions/verify_marked_two_surplus.py` for the marked pruning and endpoint checks. Run `python3 docs/research-results/stanley-tree-subdivisions/verify_two_surplus_tail.py` for the exhaustive unmarked degree-and-rank certificate. It excludes all records with at least 30 rival leaves after the analytic upper bound, and checks four boundary profiles at 29. [Theorem and bounds](research-results/stanley-tree-subdivisions/TWO-SURPLUS-TAIL.md)

Run `python3 docs/research-results/stanley-tree-subdivisions/verify_one_extra_leaf.py` to reproduce the exhaustive terminal degree and rank screen. It asserts that the sole surviving profile has six and seven leaves and exactly two possible rank pairs. The final two contradictions are in the [written proof](research-results/stanley-tree-subdivisions/ONE-EXTRA-LEAF.md).

Run `python3 docs/research-results/stanley-tree-subdivisions/verify_leaf_surplus.py` to replay 1,086,975 admissible degree-profile comparisons and truncated negative weights and pendant-coordinate ranks on 264 actual tree histograms. The [proof](research-results/stanley-tree-subdivisions/LEAF-SURPLUS-KERNEL.md) establishes the finite comparison principle and one-high-hub bounds. [Independent review](research-results/stanley-tree-subdivisions/LEAF-SURPLUS-REVIEW.md)

Run `python3 docs/research-results/stanley-tree-subdivisions/verify_leaf_deck_length.py` to verify the full cherry-sum description against all admissible labelled assignments for twelve reduced tree shapes through six leaves. The checker also recovers total tree length independently from a shortest leaf tour. [Proofs and research scope](research-results/stanley-tree-subdivisions/LEAF-DECK-REVIEW.md)

Run `python3 docs/research-results/stanley-tree-subdivisions/verify_marked_visibility.py` to check signed path weights and indecomposable edge lengths on all 66 reduced topologies through order twelve, 320 rational quotient tests and 18 cases attaining the four-label support bound. The [proof](research-results/stanley-tree-subdivisions/ROBUST-HUB-DISTANCES.md) gives the arbitrary-degree theorem. [Review and independent replay](research-results/stanley-tree-subdivisions/ROBUST-HUB-REVIEW.md)

The [marked-tree checker](research-results/stanley-tree-subdivisions/verify_marked_quartic.py) constructs 720 pairs with equal signed root profiles and tests all three distinguishing arguments. The [pendant-coordinate checker](research-results/stanley-tree-subdivisions/verify_quartic_rows.py) checks 56 identification patterns and 24,000 three-hub metrics. [Review and instructions](research-results/stanley-tree-subdivisions/QUARTIC-DISTANCE-REVIEW.md)

The [fixed-excess checker](research-results/stanley-tree-subdivisions/verify_fixed_excess_pruning.py) tests signed deletion identities and recovers the point of reattachment on each of 269 trivalent pendant deletions among the 108 reduced shapes through order 13. [Independent review](research-results/stanley-tree-subdivisions/FIXED-EXCESS-REVIEW.md)

The [path-distance verifier](research-results/stanley-tree-subdivisions/verify_path_distance_certificate.py) enumerates all nontrivial trees through order 13, tests competing histograms, and reconstructs length-labelled line graphs on 816 subdivisions and all 108 small reduced topologies. [Mathematical review](research-results/stanley-tree-subdivisions/PATH-DISTANCE-REVIEW.md)

The [two-hub checker](research-results/stanley-tree-subdivisions/verify_two_hub_subdivisions.py) enumerates folded profiles, spanning forests and connected vertex sets. It verifies the short-arm detection, cap matching, grouping and transposition formulas. [Two-hub review](research-results/stanley-tree-subdivisions/TWO-HUB-SUBDIVISIONS-REVIEW.md)

Run `python3 docs/research-results/stanley-tree-subdivisions/check_centroid_layers.py` and `python3 docs/research-results/stanley-tree-subdivisions/check_edge_rejoining.py` for the [centroid and common-deletion supplement](research-results/stanley-tree-subdivisions/CENTROID-AUDIT.md). The first compares forest derivatives and connected-set counts and checks the interpolation formula. The second tests the joining identity and equal quotients by integer polynomial arithmetic. Both are finite checks of written proofs.

The standard-library [Stanley checkers](research-results/stanley-tree-subdivisions/README.md#reproduction) check independent hub subdivisions using complete small-tree forest polynomials, folded arm sizes and mixed-cap assignments. They also compare ordinary cut polynomials, balanced-edge reconstruction and fringe counts, pendant-leaf statistics, subdivision factors and competing branch configurations. [Balanced-edge review](research-results/stanley-tree-subdivisions/BALANCED-ARMS-REVIEW.md) · [Leaf-centroid review](research-results/stanley-tree-subdivisions/LEAF-HUB-REVIEW.md)

## Frankl–Gehér–Sagdeev–Tóth’s strictly convex coloring conjecture

The Lean module [`FranklGeherSagdeevTothStrictConvexity.lean`](../lean/Conjectures/FranklGeherSagdeevTothStrictConvexity.lean) proves the counterexample in five-space. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/frankl-geher-sagdeev-toth-strict-convexity/FORMALIZATION.md). Run `python3 results/frankl-geher-sagdeev-toth-strict-convexity/verify_dim5.py` for exact height identities and rational curvature and support bounds. The [review](../results/frankl-geher-sagdeev-toth-strict-convexity/AUDIT.md) distinguishes these checks from the full written argument.

## Bonfioli’s double-angle tiling conjecture

Run `python3 -I -O -B results/erdos-634-double-angle/verify.py` at the repository root. The [integer checks](../results/erdos-634-double-angle/REVIEW.md) cover all 1,600 and 5,577 tiles in two examples, including pairwise separation and coverage. The [general dissection](../results/erdos-634-double-angle/) has a [Lean proof](../lean/Conjectures/DoubleAngleDisproof.lean). No independent review.

## Cosimple zonotope containment

The Lean module [`CosimpleZonotopeFamily.lean`](../lean/Conjectures/CosimpleZonotopeFamily.lean) proves the general statement for every generator excess at least two. The Lean module [`CosimpleZonotopeContainment.lean`](../lean/Conjectures/CosimpleZonotopeContainment.lean) proves the 36-dimensional counterexample. Both are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/cosimple-zonotope-containment/FORMALIZATION.md). Read the [width and grouping proof](../results/cosimple-zonotope-containment/PROOF.md). Run `python3 -I -O -B results/cosimple-zonotope-containment/check.py` with standard Python to cross-check the grid of half-sides 3 and 5. The [audit](../results/cosimple-zonotope-containment/AUDIT.md) explains the 530 triples, the coverage of all 76 signed points and the exclusion of primitive differences with at most two ordered representations. The proof for arbitrary generator excess is independent of computation.

## Circular windows in convex tilings

Run `python3 results/langi-wang-convex-tiling/check_sectors.py` with standard Python. The script checks one stage with 512 polygon sides, including sector convexity, inball clearance, diameter bounds, annular areas and which tiles lie inside the test disk. The all-scale estimates and the logarithmic-density bound have written proofs. [Construction](../results/langi-wang-convex-tiling/PROOF.md) · [Logarithmic density](../results/langi-wang-convex-tiling/LOG-DENSITY.md) · [Review](../results/langi-wang-convex-tiling/REVIEW.md)

## Universal Gaussian cold spots of dual type A

Run `python3 docs/research-results/dual-a-universal-cold-spots/verify.py` with standard Python. The verifier compares thirty degrees of the exact theta and product series in ranks one through ten. Direct lattice sums separately check the value, the directional Hessian and a displaced point for nine choices of rank and parameter. [Mathematical proof](research-results/dual-a-universal-cold-spots/PROOF.md) · [Review and reproduction details](research-results/dual-a-universal-cold-spots/REVIEW.md)

## Gaussian cold spots of type-A root lattices

Run `python3 -I -O -B docs/research-results/root-a-high-rank-cold-spots/check_universal.py` to check the scalar inequalities in the all-rank proof using rational arithmetic. The [self-review](research-results/root-a-high-rank-cold-spots/ALL-RANK-REVIEW.md) explains the analytical steps and scope. The scripts below test the earlier results.

Run `python3 docs/research-results/root-a-high-rank-cold-spots/check_central.py` and `python3 docs/research-results/root-a-high-rank-cold-spots/check_displaced.py`. The first script certifies 700 strict central-class comparisons across ranks 4 through 23 and ten more in ranks 4 and 5 at large scales that test both parities. The second compares four noncentral translates and two origin translates with the deep classes in ranks 5 and 9 at four times the natural logarithm of two. Both use explicit bounds on omitted Gaussian tails. The uniform all-translation theorem has a written proof. [Combined theorem](research-results/root-a-high-rank-cold-spots/README.md) · [Small-scale review](research-results/root-a-high-rank-cold-spots/SMALL-SCALE-REVIEW.md) · [Half-line review](research-results/root-a-high-rank-cold-spots/HALF-LINE-REVIEW.md)

Run `python3 docs/research-results/root-a-high-rank-cold-spots/check_central_order.py` for 605 adjacent scalar comparisons in ranks 1 through 21 at five scales, and 32 complete Gaussian-mass comparisons in ranks 3 through 6 on the two restricted families. This verifier uses unshifted integer coefficient enclosures for the consecutive levels and the existing rational tail routine for displaced points. [Proof](research-results/root-a-high-rank-cold-spots/ALL-CENTRAL.md) · [Independent review](research-results/root-a-high-rank-cold-spots/ALL-CENTRAL-REVIEW.md)

## Leech lattice cold-spot coefficients

Run `python3 docs/research-results/leech-cold-spots-asymptotics/verify.py` with standard Python. Integer bisection bounds the optimized leading coefficient for each of the 23 deep-hole types. The verifier checks that $`E_8^3`$ has the smallest coefficient and $`D_{24}`$ the second smallest. The localization of the Gaussian minimizers is proved analytically. [Proof](research-results/leech-cold-spots-asymptotics/PROOF.md) · [Review](research-results/leech-cold-spots-asymptotics/REVIEW.md)

From `docs/research-results/leech-cold-spots-asymptotics`, run `python3 check_leech.py` for rational enumeration in Shimada’s lattice basis and `python3 check_resonance.py` for the finite numerical models. The first checks the two coefficients at $`A_{24}`$. The second tests the signs below, at, and above the equality threshold for later unbalanced shells. [Mixed-hole proof](research-results/leech-cold-spots-asymptotics/MIXED-HOLES.md) · [Reproduction and numerical scope](research-results/leech-cold-spots-asymptotics/MIXED-HOLES-REVIEW.md)

## Permutation digraph general position conjecture

Run `python3 results/permutation-digraph-general-position/verify.py` to check the marker constructions and reversal geodesics by BFS. Add `--extended` for all six test pairs including word length five. [Written proof](../results/permutation-digraph-general-position/PROOF.md) holds throughout the conjectured range.

## General position number of oriented trees

Run `python3 results/general-position-oriented-trees/verify.py` to compare the five-state recurrence and its witnesses against exact directed-distance oracles. Add `--atlas` with NetworkX available for all orientations of the nonisomorphic trees through order nine. [Written proof](../results/general-position-oriented-trees/PROOF.md).

## Mobile general position complexity

The Lean module [`MobileGPComplexity.lean`](../lean/Conjectures/MobileGPComplexity.lean) proves the correctness of the reduction for all four variants and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/mobile-general-position-complexity/FORMALIZATION.md). Run `python3 results/mobile-general-position-complexity/verify.py` to compare source recolouring reachability with actual host moves checked by ordinary graph distances. Add `--extended` for more source graphs and endpoint pairs. The [written proof](../results/mobile-general-position-complexity/PROOF.md) applies to every input.

## Second adjacency eigenvalues and Seidel spread

The Lean module [`AbreuBrondaniEqualityCase.lean`](../lean/Conjectures/AbreuBrondaniEqualityCase.lean) proves the characterization of equality. The Lean module [`AbreuBrondaniAdjacencyNG.lean`](../lean/Conjectures/AbreuBrondaniAdjacencyNG.lean) proves the conjectured bound and the sharp Seidel spread bound. Both are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/abreu-brondani-adjacency-nordhaus-gaddum/FORMALIZATION.md). Run `python3 results/abreu-brondani-adjacency-nordhaus-gaddum/verify.py`. It checks all 1,098 labeled graphs of orders two through five, all 1,022 threshold creation words through order ten and the 256 switching sign choices of the order-eight extremal Seidel matrix. Characteristic polynomials and rational root counts certify the comparisons. [Proof](../results/abreu-brondani-adjacency-nordhaus-gaddum/PROOF.md) · [Independent review](../results/abreu-brondani-adjacency-nordhaus-gaddum/REVIEW.md)

## Normalized Nordhaus–Gaddum upper gap

The Lean module [`NormalizedNordhausGaddum.lean`](../lean/Conjectures/NormalizedNordhausGaddum.lean) proves the full theorem and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/normalized-nordhaus-gaddum/FORMALIZATION.md). Run `python3 results/normalized-nordhaus-gaddum/verify.py`. It uses rational arithmetic to bracket normalized adjacency eigenvalues and test projected neighborhood estimates for a graph and its complement. It checks all labelled graph inputs of orders two through five, nine members of the authors’ focus family, and a reproducible sample on larger orders. [Proof](../results/normalized-nordhaus-gaddum/PROOF.md) · [Independent review](../results/normalized-nordhaus-gaddum/REVIEW.md)

## Barrett–Evans–Hall–Kempton’s spectrally extreme graph conjecture

Run `python3 results/barrett-evans-hall-kempton-se/check_small_parameters.py` for exact integer comparator checks. The [audit](../results/barrett-evans-hall-kempton-se/AUDIT.md) explains how to generate the small simple endpoints using nauty and certify their strict inequalities using an integer C++ checker. The proof for orders at least 36 and weighted interpolation are analytic.

## Barrett–Evans–Hall–Kempton’s dandelion conjecture

The [sharp-maximum checker](../results/barrett-evans-hall-kempton-dandelion/check_sharp_maximum.py) checks all 1,098 labelled graphs of orders two through five, including the twelve labelled copies of the four-vertex path. The [proof and reproduction guide](../results/barrett-evans-hall-kempton-dandelion/PROOF.md) combines a comparison for complementary leaves with exact certificates for the remaining graph families. The [connected-complement checker](../results/barrett-evans-hall-kempton-dandelion/verify_connected_dandelion.py) compiles the finite verifier, tests all 50 order/template pairs and checks their expected multiplicities. A [separate rational superlevel inequality](../results/barrett-evans-hall-kempton-dandelion/check_form_two_cut.py) covers one template at all ten orders. The [lower-endpoint receipt](../results/barrett-evans-hall-kempton-dandelion/SMALL-REMAINDER.md) gives the graph6 enumeration for orders 4–10. The finite checks use rational arithmetic and verified integer bounds on Laplacian eigenvalues. [Independent review](../results/barrett-evans-hall-kempton-dandelion/REVIEW.md)

## Liang’s slice-period conjecture

Run `python3 results/liang-slice-period/check.py` for the exact recurrence on 684 transfer representatives. The [audit](../results/liang-slice-period/AUDIT.md) gives instructions for the independent labeled C++ evaluator. The [all-three-heap supplement](../results/liang-slice-period/THREE-HEAPS.md) has its own [exact checker](../results/liang-slice-period/all_three.py).

The scoped Lean gate rebuilds `Conjectures.LiangSlicePeriod` with warnings as errors, audits every owned declaration for the three standard axioms, and replays the closure in the stock kernel. It does not certify the repository-wide gate. [Lean scope](../results/liang-slice-period/README.md#lean-verification) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/liang-slice-period/verification/receipt.json)

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.LiangSlicePeriod \
  --require LiangSlicePeriod.bulk_formula_and_failure \
  --require LiangSlicePeriod.exact_periods \
  --require LiangSlicePeriod.not_diagonalPeriod_five \
  --out /tmp/liang-slice-period-check
```

## Liang’s 0.3123 slice problem

Run `python3 results/liang-03123-slice/verify.py` for the exact recurrence closure and 169 bulk cases. The [audit](../results/liang-03123-slice/AUDIT.md) gives instructions for the independent C++ verifier.

## Plambeck–Siegel infinite quotient conjecture for 0.3312

Run `python3 results/plambeck-siegel-03312/verify.py` to check the 9,570-state transfer certificate and witness bits. [The proof](../results/plambeck-siegel-03312/PROOF.md) extends this finite closure calculation to heaps of arbitrary sizes. [The audit](../results/plambeck-siegel-03312/AUDIT.md) includes instructions for the independent C++ checker. The [four-heap supplement](../results/plambeck-siegel-03312/FOUR-HEAPS.md) has its own [exact checker](../results/plambeck-siegel-03312/check_four.cpp).

## Misère Domination Game

The Lean module [`MisereDominationGame.lean`](../lean/Conjectures/MisereDominationGame.lean) proves the path and cycle classification for every order and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/misere-domination-game/FORMALIZATION.md). Run `python3 results/misere-domination-game/verify.py` for exact minimax on octal partitions, direct graph outcomes, and parameter-family witnesses. The [written proof](../results/misere-domination-game/PROOF.md) applies to every path, every cycle, and every sum of octal 0.337 heaps.

## Builder–Blocker general position complexity conjecture

Run `python3 results/builder-blocker-general-position-complexity/verify.py` to compare both host games with the source optimization Node Kayles games by exact minimax. Add `--atlas` with NetworkX available to include the independent graph atlas. [Written proof and scope](../results/builder-blocker-general-position-complexity/PROOF.md).

## Fractional general position conjecture for square grids

Run `python3 results/fractional-general-position-square-grids/verify.py --limit 110 --also 199 200` to check the rank marginals, legal mass couplings and primal longest paths in exact rational arithmetic. The [written proof](../results/fractional-general-position-square-grids/PROOF.md) treats every even and odd order.

## Bukh’s algebraically independent distance conjecture

The Lean modules [`BukhRate`](../lean/Conjectures/BukhRate.lean) prove the exact rate and [`BukhIndependentDistances`](../lean/Conjectures/BukhIndependentDistances.lean) the finite proof in dimension three. They are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/bukh-independent-distances/FORMALIZATION.md). Run `python3 -I -O -B results/bukh-independent-distances/verify.py` for the sign involutions, a number-field example, height counts and numerical inequalities. The [finite proof in dimension three](../results/bukh-independent-distances/finite.md) is self-contained. The [plane argument](../results/bukh-independent-distances/planar.md), [real-distance transfer](../results/bukh-independent-distances/transfer.md) and [exact exponential rate](../results/bukh-independent-distances/growth.md) have written proofs using the one-parameter rigidity theorem of Plasma AI. See the [author review](../results/bukh-independent-distances/REVIEW.md).

## Erdős’s one-third pinned-distance conjecture

The Lean audit includes `erdos_1987_general_position` for sets with no three collinear, `erdos_654_one_third` for sets with no four cocircular, and `meanGap` for the uniform mean bound under either hypothesis. Summing the single-pin upper bounds would contradict the strict mean bound, so the same constants give both conclusions. The proof correspondence lists the replay commands. [Proof correspondence](../results/erdos-general-position-pinned-distances/FORMALIZATION.md).

Run `python3 results/erdos-general-position-pinned-distances/verify.py` to check the radius-class identities, the six pair-multiplicity bounds and the diameter argument on 4,675 grid sets and two additional configurations. The [proof](../results/erdos-general-position-pinned-distances/PROOF.md) and [independent review](../results/erdos-general-position-pinned-distances/REVIEW.md) give the separate compactness and covariance argument for arbitrarily large sets. The [arbitrary-collinearity review](../results/erdos-general-position-pinned-distances/UNRESTRICTED-REVIEW.md) documents the added incidence, sampling and limiting arguments. Run `python3 results/erdos-general-position-pinned-distances/verify_farthest_conflicts.py` for the exact finite geometric checks.

Run `python3 results/erdos-general-position-pinned-distances/check_circle_concentration.py` for mixed isosceles triples and `python3 results/erdos-general-position-pinned-distances/check_bisector_moments.py` for axis nominations, co-farthest pairs and the arc sampling construction. The [written review](../results/erdos-general-position-pinned-distances/BISECTOR-REVIEW.md) identifies which parts of the asymptotic argument the finite tests exercise.

Run `python3 results/erdos-general-position-pinned-distances/check_sparse_trapezoids.py` to compare two definitions of a trapezoid on 512 subsets of a lattice grid and check the pin–base incidence bounds on 262,144 choices. The [written review](../results/erdos-general-position-pinned-distances/SPARSE-TRAPEZOIDS-REVIEW.md) covers the asymptotic argument.

Run `python3 results/erdos-general-position-pinned-distances/check_sparse_pair_moments.py` for the regular-polygon example in the lower-moment extension. It checks the reflection count and dense-subset inequality on all 43,688 subsets of odd regular polygons through 15 vertices and counts every qualifying quadruple in three polar arrays. [Theorem and incidence proof](../results/erdos-general-position-pinned-distances/THIN-EXCEPTIONAL-PAIRS.md) · [Independent review](../results/erdos-general-position-pinned-distances/THIN-EXCEPTIONAL-PAIRS-REVIEW.md)

Run `python3 results/erdos-general-position-pinned-distances/check_atomic_limits.py` to check marked carrier intersections on 300 circle triples, 592 exact Jacobians for the two continuous models, and the heavy-fiber count. [Atomic-limit proof](../results/erdos-general-position-pinned-distances/ATOMIC-LIMITS.md) · [Independent review](../results/erdos-general-position-pinned-distances/ATOMIC-LIMITS-REVIEW.md)

Run `python3 results/erdos-general-position-pinned-distances/check_atomic_children.py` to test the diameter-neighbor and reflected-partner arguments, including 66,418 diameter graphs and 3,370 weighted pentagon targets. [Atom-cloud proof](../results/erdos-general-position-pinned-distances/ATOMIC-CHILDREN.md) · [Independent review](../results/erdos-general-position-pinned-distances/ATOMIC-CHILDREN-REVIEW.md)

Run `python3 results/erdos-general-position-pinned-distances/check_radial_profiles.py` to reproduce the 1,800 exact annular rank comparisons, 1,300 dyadic-bin checks and 31,250 hull subsamples. [Recursive proof](../results/erdos-general-position-pinned-distances/RADIAL-SCALE-TREE.md) · [Independent review](../results/erdos-general-position-pinned-distances/RADIAL-PROFILES-REVIEW.md)

Run `python3 results/erdos-general-position-pinned-distances/check_cone_expansion.py` for the [active bisector theorem](../results/erdos-general-position-pinned-distances/CONE-EXPANSION.md). The [author audit](../results/erdos-general-position-pinned-distances/CONE-EXPANSION-AUDIT.md) identifies which steps are tested by the 6,600 carrier comparisons, 5,040 permutations, nested squares, ball covers and rational exponent checks. The mean gaps are conditional. The logarithmic hull estimate takes the site limit before growing the sample.

Run `python3 results/erdos-general-position-pinned-distances/check_four_grids.py` to enumerate circles and active pairs on rational four-grid examples with 23, 58 and 109 sites. Each example attains the site-centered cap of three and the global cap of four. The [independent review](../results/erdos-general-position-pinned-distances/FOUR-GRIDS-REVIEW.md) checks the general construction.

## Cioba–Savvas shutout number conjecture

Run `python3 results/cioba-savvas-shutout-number/verify.py` to check 127,850 endpoint updates for exact independence polynomials and 432 played games under the stated degree condition. The [written proof](../results/cioba-savvas-shutout-number/PROOF.md) is independent of the finite checks.

The pinned strict source build, all-owned transitive axiom audit (288 declarations, 241 theorems, 54 private declarations, nine required endpoints), and stock-kernel replay passed for the exact four-module Lean closure proving Conjectures 3.2 and 3.3 over arbitrary finite simple graphs. The aggregate repository gate is separate. [Lean scope and receipt](../results/cioba-savvas-shutout-number/FORMALIZATION.md).

## Elizalde–Rivera–Zhuang’s big-descent Schur-positivity conjecture

Run `python3 results/erz-big-descent-schur/verify.py` for the direct permutation and Frobenius-coordinate checks. Run `python3 results/erz-big-descent-schur/check_review.py` for the two-variable RSK expansion through degree nine and the higher-Durfee transforms. The [review](../results/erz-big-descent-schur/AUDIT.md) explains how the proof covers every degree.

## Opposite edges in Conway’s 99-graph problem

The Lean module [`ConwayNinetyNineTransport.lean`](../lean/Conjectures/ConwayNinetyNineTransport.lean) proves the edge connectivity theorems and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/conway-99-transport/FORMALIZATION.md). Run `python3 results/conway-99-transport/check.py` with assertions enabled. The [finite checks](../results/conway-99-transport/check.py) test the parity argument, degree ranges and signs in the proof. They also test the three-step counts, all 64 unions of opposite-edge classes in the rook graph and all 288 transfers in a double cover. The [square rank proof](../results/conway-99-transport/RANK.md) has controls for cyclic groups of orders two through seven and rank checks on the 27-point Hamming graph. See the written arguments for [edges](../results/conway-99-transport/PROOF.md), [directions](../results/conway-99-transport/DIRECTED.md) and [finite covers](../results/conway-99-transport/COVERS.md). Conway’s existence problem remains open. [Sources and self-audit](../results/conway-99-transport/REVIEW.md)

For the [fixed transport and solvability proofs](../results/conway-99-transport/holonomy/README.md) run `python3 results/conway-99-transport/holonomy/check.py` and `python3 results/conway-99-transport/holonomy/cover_check.py`. The first checks the grids, the 27-point obstruction and the multiplier orders. The second checks the group-algebra calculation in the symmetric group on four letters and the local volume and cube counts on small examples. These are controls for written arguments.

For the [binary bounds](../results/conway-99-transport/binary-incidence/README.md), run `python3 results/conway-99-transport/binary-incidence/check.py`. This checks the polynomial and the finite shortened-code profiles in the argument. For the [improvement to rank 89](../results/conway-99-transport/binary-incidence/FOUR-WORDS.md), run `python3 results/conway-99-transport/binary-incidence/check_four.py`. It enumerates the small weight and edge profiles and checks the final inequalities. See [sources and reproduction](../results/conway-99-transport/binary-incidence/SOURCES.md).

For the [even-set size bound](../results/conway-99-transport/binary-incidence/WEIGHT-60.md), run `python3 results/conway-99-transport/binary-incidence/check_sixty.py`. The integer checker covers connected triangle-free cubic graphs on sixteen vertices with repetitions. It tests binary rank, the second eigenvalue and coverage of edge pairs by matchings. The [audit](../results/conway-99-transport/binary-incidence/SCREEN-60.md) includes a second calculation with a different graph generator.

## Conway’s 99-graph two-cross-edge triangle-pair lower bound

Run `python3 docs/conway-99-crossings/check_all.py` (requires Python 3.12+ and a C++20 compiler). It verifies the finite degree-profile, fiber-derangement, red-row, and endpoint checks across [verify_base.py](conway-99-crossings/verify_base.py), [refinement.py](conway-99-crossings/refinement.py), and [crossings.py](conway-99-crossings/crossings.py), and compiles and runs [check_labeled.cpp](conway-99-crossings/check_labeled.cpp) over all $`2^{21}=2{,}097{,}152`$ labeled seven-vertex graphs (`1,142,968` without degree five). These check the finite local inequalities and arithmetic; the geometric and double-counting steps are written arguments with no independent review or Lean verification. [Research notes](conway-99-crossings/README.md) · [Stronger crossing bound](conway-99-crossings/CROSSINGS.md).

## Fishburn’s regular-polygon threshold

Run `python3 -I -O -B results/fishburn-polygon-rigidity/verify.py` to check the interwoven regular polygons and single deletions. The [eventual lower bound](../results/fishburn-polygon-rigidity/proof.md) is a written argument.

## Ruzsa’s finite attainment problem

Run `python3 results/ruzsa-periodic-attainment/verify_criterion.py` for the Fourier comparisons, cycle counts and binary maxima. Run `python3 results/ruzsa-periodic-attainment/verify_period.py` for exact local congruence and signed density checks. See the [general audit](../results/ruzsa-periodic-attainment/criterion-checks.md) and [source comparison](../results/ruzsa-periodic-attainment/criterion-sources.md). The [criterion](../results/ruzsa-periodic-attainment/criterion.md) involves an infinite sequence.

Run `python3 results/ruzsa-periodic-attainment/verify.py` for the constructions, original congruences and exact small maxima. Run `python3 results/ruzsa-periodic-attainment/verify_bounds.py` for rounding checks and finite tests of the parity lemma. See the [explicit formula](../results/ruzsa-periodic-attainment/) for $`x+y=kz`$ and the [family audit](../results/ruzsa-periodic-attainment/checks.md).

## Sidon products, pattern packings and the four-cycle threshold

The [Byrne–Tait verification instructions](../results/byrne-tait-odd-sidon/README.md#lean-verification) reproduce the strict proof build, axiom audit and kernel replay. Run `python3 results/byrne-tait-odd-sidon/verify.py` for the two finite group actions, `python3 results/blitvic-kammoun-steingrimsson-packing-cutoff/check.py` for direct enumeration from packing windows, and `python3 results/erdos-85-four-cycle-threshold/check_affine_paths.py` for the affine path and charging tests. Each of these earlier proofs has a separate review identifying the arguments that cover its unrestricted parameters.

For the [rigidity and extension theorems](../results/erdos-85-four-cycle-threshold/EXTENSIONS.md), run `python3 results/erdos-85-four-cycle-threshold/check_extensions.py` with assertions enabled. It checks the constant inequalities, examples of the paired construction, the one-vertex matching test at degree four and two Baer deletions. The [author audit](../results/erdos-85-four-cycle-threshold/RIGIDITY-AUDIT.md) distinguishes these checks from the proof for all stated parameters. There is no independent review of this addition.

## Wang–Yang’s Eulerian square conjecture

Run `python3 docs/research-results/wang-yang-eulerian-square/check_normalized.py` and `python3 docs/research-results/wang-yang-eulerian-square/check_order_three.py` with standard Python. The first checks permutation counts, a recurrence on 2,769 minors, and the failure of general factorial preservation. The second reproduces the coefficient table in the [proof](research-results/wang-yang-eulerian-square/order-three.md) and checks 27,225 three-by-three minors. Neither computation establishes the open all-orders assertion.

## Erdős’s cube-dissection upper bound

Run `python3 docs/research-results/erdos-769-cube-dissection/check_two_way.py` with ordinary Python 3 and assertions enabled. The [checker](research-results/erdos-769-cube-dissection/check_two_way.py) verifies the rational estimates, nine finite cases and example placements for the [written upper bound](research-results/erdos-769-cube-dissection/two-way-cutoff.md). Run `python3 docs/research-results/erdos-769-cube-dissection/check_nearest_integer.py` for the [planar inequality checks](research-results/erdos-769-cube-dissection/check_nearest_integer.py).

## Book domination roots and monophonic circulants

With SymPy 1.14.0 installed, run `python3 docs/research-results/rather-book-domination-roots/check.py` to enumerate dominating sets, isolate real roots over the rationals and verify the sign constants. Run `python3 docs/research-results/tuite-thomas-chandran-circulants/check.py` with standard Python to check finite border graphs, the uniform jump families and the order-15 exception. [Book review](research-results/rather-book-domination-roots/REVIEW.md) · [Circulant review](research-results/tuite-thomas-chandran-circulants/REVIEW.md)

## Oriented general position spectrum nonconstancy conjecture

Run `python3 results/oriented-general-position-spectrum-nonconstancy/verify.py` to check the two orientation certificates on all 33,868 labeled simple graphs of orders zero through six. The [proof](../results/oriented-general-position-spectrum-nonconstancy/PROOF.md) does not depend on finite computation.

## The lower oriented general position NP-hardness conjecture

Run `python3 results/lower-oriented-general-position-np-hardness/verify.py` to compare exact Hamilton-path counts to all 511,102 orientations of the 8,555 labelled graphs on up to six vertices with at least two leaves. The [proof](../results/lower-oriented-general-position-np-hardness/PROOF.md) is uniform and does not use this regression.

## Welton–Khudairi–Tuite lower general position product conjecture

Run `python3 results/welton-khudairi-tuite-lower-gp-product/verify.py`. It builds the actual factors and Cartesian products and checks all twin profiles, all six-vertex-base supports, and an endpoint witness for every outside product vertex at parameters 7, 8, 11 and 15. The [written disproof](../results/welton-khudairi-tuite-lower-gp-product/PROOF.md) holds uniformly, independently of the finite checks.

## Bollobás–Erdős–Tuza conjecture (Erdős 611)

Run `python3 results/erdos-611-clique-transversals/check_linear_transversals.py` with Python 3.10 or newer and assertions enabled. It tests the colored selections, the cyclic shifts, the transfer of maximality along hyperedges and the sampling bound. See the [review and exact counts](../results/erdos-611-clique-transversals/LINEAR-REVIEW.md). The [first construction](../results/erdos-611-clique-transversals/LINEAR-TRANSVERSALS.md), [probability lemma](../results/erdos-611-clique-transversals/PIN-PROBABILITY.md) and [threshold theorem](../results/erdos-611-clique-transversals/THRESHOLD.md) have written proofs. The examples in the checker have small parameters. There is no independent review of these arguments. A [Lean proof](../lean/Conjectures/Erdos611AllCliques.lean) checks both conclusions, including the convention on singleton cliques.

Run `python3 results/erdos-611-clique-transversals/check_phase_construction.py` to test the multipartite lift, the two grid separation properties, the choice of blocks and the final maximal independent sets with and without a selector. The [intermediate audit](../results/erdos-611-clique-transversals/PHASE-AUDIT.md) records the model sizes. The asymptotic bounds use the [written proof](../results/erdos-611-clique-transversals/TWO-MEASURES.md).

Run `python3 results/erdos-611-clique-transversals/check.py`, `python3 results/erdos-611-clique-transversals/check_recursive.py` and `python3 results/erdos-611-clique-transversals/check_structure.py`. These check the base graphs, the substitution formula, 150 exact recurrence steps and the independent-block counting identity. The [review](../results/erdos-611-clique-transversals/AUDIT.md) identifies the arguments giving the asymptotic bounds.

## Alexandersson’s graphical dist conjecture

The Lean proof is in [`GraphicalDistFamily.lean`](../lean/Conjectures/GraphicalDistFamily.lean) and the modules it imports. Run `python3 results/alexandersson-graphical-dist/check.py` and `python3 results/alexandersson-graphical-dist/check_unions.py`. Subset inversion and direct vertex insertion yield identical coefficients. Both verifiers also compare with literal enumeration on small ordered graphs. [Exact counting proof](../results/alexandersson-graphical-dist/proof.md) · [Independent review](../results/alexandersson-graphical-dist/review.md). Lean proves both counterexamples with no assumed theorem: connected chordal graphs of width two with at least $`r`$ distinct nonreal zeros for every even $`r\ge2`$, and the 71-vertex graph with its full orientation count. [Formal scope](../results/alexandersson-graphical-dist/FORMALIZATION.md).

## Chandran–Di Stefano–Haritha–Thomas–Tuite general-position conjecture

The Lean module [`GeneralPositionNordhausGaddum.lean`](../lean/Conjectures/GeneralPositionNordhausGaddum.lean) proves both general-position bounds and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/general-position-nordhaus-gaddum/FORMALIZATION.md). Run `python3 results/general-position-nordhaus-gaddum/verify.py` to check all labelled graphs through order six and 2,000 seeded larger graphs. The [written proof](../results/general-position-nordhaus-gaddum/PROOF.md) is uniform; the [audit](../results/general-position-nordhaus-gaddum/AUDIT.md) separates the geodesic and induced-path targets.

## Brown–Cameron’s independence-root sector and stability problems

The Lean module [`BrownCameronStability.lean`](../lean/Conjectures/BrownCameronStability.lean) proves both lower bounds without hypotheses and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/brown-cameron-stability/FORMALIZATION.md). Run `python3 results/brown-cameron-stability/verify.py` for exact moment and avoidance checks on all 1,024 labelled graphs on five vertices at three edge densities, plus six finite rational probability certificates. This is the standard-library check run in CI. For an optional local Z3 check of four algebraic claims, install `z3-solver==4.16.0.0` and run `python3 results/brown-cameron-stability/verify_z3.py`. The [written proof](../results/brown-cameron-stability/PROOF.md) establishes the asymptotic bounds without either script. [Review and local replay output](../results/brown-cameron-stability/REVIEW.md) · [Source audit](../results/brown-cameron-stability/AUDIT.md).

## Gawron–Ulas’s partition-sign nonperiodicity conjecture

The [Lean verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/gawron-ulas-partition-signs/verification/receipt.json) covers the four-module closure for Conjecture 4.3. The [formalization page](../results/gawron-ulas-partition-signs/FORMALIZATION.md) gives the statement, scope, and commands for strict compilation, all-owned axiom auditing, and stock-kernel replay.

## Chandran–Di Stefano–Haritha–Thomas–Tuite monophonic product conjecture

Run `python3 results/monophonic-product-nordhaus-gaddum/verify.py` to verify all triples in the 45-vertex witness, enumerate 262,144 possible star-center sets, and check exact optimal independent monophonic colorings with 20 and 27 colors. The [written proof](../results/monophonic-product-nordhaus-gaddum/PROOF.md) covers the infinite family without the enumeration. [Source and review](../results/monophonic-product-nordhaus-gaddum/AUDIT.md). Lean verifies the whole counterexample family for every prism length $`s\ge3`$, with both exact color counts. [Formal proof and verification receipt](../results/monophonic-product-nordhaus-gaddum/FORMALIZATION.md).

## Gyárfás’s nearly bipartite graph conjecture

The [five-vertex proof](../results/gyarfas-nearly-bipartite/PROOF.md) uses the first two checks below. Run from the repository root with Python assertions enabled. The [audit](../results/gyarfas-nearly-bipartite/AUDIT.md) separates the computations from the geometric arguments.

| Command | What it checks |
| --- | --- |
| `python3 results/gyarfas-nearly-bipartite/check_eleven.py` | Four subdivision witnesses and 2,048 boundary words. |
| `python3 results/gyarfas-nearly-bipartite/check_splits.py` | Disk routings, 200,446 visits to normalized sets of splits, the seven surviving words and their path and parity checks. |
| `python3 results/gyarfas-nearly-bipartite/check_grid.py` | Earlier special case with 68 subdivisions, 408 paths and 136 forbidden patterns. |

## Written results from the November 26 group

The [partial-results catalogue](../CONTENTS.md#partial-results-on-open-problems) links the statements, proofs, primary sources and open cases. The [independence-ratio package](../results/erdos-hajnal-szemeredi-independence/) now includes the [CH example](../results/erdos-hajnal-szemeredi-independence/continuum-tree.md), [forcing proof](../results/erdos-hajnal-szemeredi-independence/iteration.md) and [audit](../results/erdos-hajnal-szemeredi-independence/coloring-audit.md). The original grid certificate now appears with [the full five-vertex proof](../results/gyarfas-nearly-bipartite/). The checks below reproduce finite parts of the other arguments, including the 45-color sail constructions and matching bounds. The forcing and consistency arguments are checked in writing. Their conclusions and scope are described on the individual result pages.

| Problem | Run from the repository root | Exact checks |
| --- | --- | --- |
| [Erdős–Purdy conjecture](../results/erdos-block-size-multiplicity/) | `python3 results/erdos-block-size-multiplicity/check_field.py` | All 65,536 subsets of the field of order 16, with four subplane calculations. |
| [Erdős–Purdy polynomial families](../results/erdos-block-size-multiplicity/polynomial-layers.md) | `python3 results/erdos-block-size-multiplicity/check_polynomial_layers.py` | Small line families, 71,056 tangent identities, split lines and mixed quadratic layers. |
| [Erdős–Purdy dense subsets](../results/erdos-block-size-multiplicity/quadratic-subsets.md) | `python3 results/erdos-block-size-multiplicity/check_quadratic_subsets.py` | Parabola differences, 1,971,984 slope identities, 1,742,400 phase tests and direct pair counts. |
| [Erdős–Hajnal–Szemerédi independence ratio](../results/erdos-hajnal-szemeredi-independence/) | `python3 results/erdos-hajnal-szemeredi-independence/check_trees.py` and `python3 results/erdos-hajnal-szemeredi-independence/check_repetitions.py` | All rooted forests on up to six labeled points, all 8,191 nonempty subsets of the two-step example, and directed patterns on up to three labels with weights up to two through six blocks. |
| [Erdős–Hammer convex-subset problem](../results/erdos-hammer-838/) | `python3 results/erdos-hammer-838/check_binary.py` | 65,808 nonempty planar subsets and 43 exact probability coefficients. |
| [Erdős–Hammer lower bound](../results/erdos-hammer-838/LOWER.md) | `python3 results/erdos-hammer-838/check_lower.py` | Rational covering certificate on 128 states, exact threshold counts and 337,479 hull joins in 760 configurations, with bounds on 155,336 nonempty fibres. |
| [Interleaved cluster trees](../results/erdos-hammer-838/CLUSTERS.md) | `python3 results/erdos-hammer-838/check_clusters.py` | Rational comparisons for 388,800 marked pairs and 95,592 chain substitutions, including 26,760 interleaved cases. |
| [Erdős’s bounded blocking-set problem](../results/erdos-bounded-blocking-set/) | `python3 results/erdos-bounded-blocking-set/check_spread.py` | All 4,161 lines of the example, plus a Pappus witness in the non-Desarguesian plane. |
| [Multicolor Steiner sails](../results/multicolor-steiner-sail/mixed-fields.md) | `python3 results/multicolor-steiner-sail/check_mixed.py` | Cell labels, interpolation, matching admissibility on small spaces and all 29,161 translated pairs for the separating forms |
| [Sails at growing moduli](../results/multicolor-steiner-sail/large-modulus.md) | `python3 results/multicolor-steiner-sail/check_modulus.py` | Score intervals, bit rule, translations and admissibility |
| [Sails with common labels](../results/multicolor-steiner-sail/common-labels.md) | `python3 results/multicolor-steiner-sail/check_common_labels.py` | First-coordinate substitutions and common-value antichains |
| [Sail products and tuples](../results/multicolor-steiner-sail/MATCHING-AUDIT.md) | `python3 results/multicolor-steiner-sail/check_products.py` | Noncommutative differences, matching products, Fano palettes and tuple collisions |

## Asgarli–Ghioca–Yip blocking-pencil problem

Run `python3 results/asgarli-ghioca-yip-blocking-pencil/verify.py` for 266,184 shift sets over eight fields, 367 regular seed instances, 8,577 graph–line intersections and both squarefree quartic twists without rational roots over the field of order three. A second researcher checked the general proofs and the order-32 hyperplane computation. [Proof](../results/asgarli-ghioca-yip-blocking-pencil/PROOF.md) · [Independent review and source audit](../results/asgarli-ghioca-yip-blocking-pencil/AUDIT.md).

The [complete scoped Lean proof](../results/asgarli-ghioca-yip-blocking-pencil/FORMALIZATION.md) eliminates `RegularOrderingEstimate` as a hypothesis. The [31-module receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/asgarli-ghioca-yip-blocking-pencil/verification/receipt.json) records strict source compilation, the all-owned axiom audit and stock kernel replay. The finite Python checks are supplementary.

## Mallik–Diwan–Kothari degree-count conjecture

Run `python3 results/mallik-diwan-kothari-degree-count/verify.py`. The checker verifies all 3,420 three-edge matchings and all 36 edge deletions on the 16-vertex counterexample directly. Separate Hall checks sample 15 members of the infinite family. The [proof](../results/mallik-diwan-kothari-degree-count/PROOF.md) does not depend on the checker. [Source and audit](../results/mallik-diwan-kothari-degree-count/AUDIT.md). Lean constructs a minimal extendable bipartite counterexample for every stated even order and verifies its exact edge and degree counts. Explicit permutations identify the original 16-vertex search witness with the smallest family member. [Lean theorems and verification receipt](../results/mallik-diwan-kothari-degree-count/FORMALIZATION.md).

## Mihaila–Thornburgh’s APN power exclude-multiplicity problem

The Lean module [`DobbertinExcludeMultiplicities.lean`](../lean/Conjectures/DobbertinExcludeMultiplicities.lean) proves the all-powers theorem and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/dobbertin-exclude-multiplicities/FORMALIZATION.md). Run `python3 -I -B results/dobbertin-exclude-multiplicities/check-power.py` to enumerate APN exponents through dimension nine and verify the [two-square identity](../results/dobbertin-exclude-multiplicities/ALL-POWERS.md) through dimension five. Run `python3 -I -B results/dobbertin-exclude-multiplicities/check.py` for the eight Dobbertin witnesses, the split-coordinate identities on the four-element grid and the sixth moment arithmetic. Both use Python 3.12 or later with assertions enabled. See the [author audit](../results/dobbertin-exclude-multiplicities/AUDIT.md) for the scope of the written proofs. No independent review.

The [exact vertical count](../results/dobbertin-exclude-multiplicities/TRANSFER.md) has two Python cross-checks. Run `python3 -I -B results/dobbertin-exclude-multiplicities/check-axis.py` for direct counts in dimensions ten and twenty and tests of the cubic and quadratic identities. Run `python3 -I -B results/dobbertin-exclude-multiplicities/moment_check.py` for the base-field moments through dimension fifty. The [scope and receipts](../results/dobbertin-exclude-multiplicities/AXIS-AUDIT.md) give the dependencies and expected output.

## Edel–Pott’s APN switching invariant problem

The Lean module [`InverseAPNSwitching.lean`](../lean/Conjectures/InverseAPNSwitching.lean) proves Theorem 1 and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/inverse-apn-switching/FORMALIZATION.md). Run `python3 -I -B results/inverse-apn-switching/check.py` to compute the switching spaces by binary elimination in the [listed fields](../results/inverse-apn-switching/AUDIT.md). The check compares their dimensions and generators with the [written theorem](../results/inverse-apn-switching/PROOF.md). It requires Python 3.12 or later with assertions enabled.

## Mauldin’s circle subgroup problem

The Lean module [`MauldinCircleOrigami.lean`](../lean/Conjectures/MauldinCircleOrigami.lean) proves the main theorem and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/mauldin-circle-origami/FORMALIZATION.md). Run `python3 results/mauldin-circle-origami/check.py` from the repository root. The finite check tests missing labels and local extension counts through six stages with short blocks. The [proof](../results/mauldin-circle-origami/PROOF.md) handles arbitrary scales, countable covers and rational images. See the [self-audit](../results/mauldin-circle-origami/REVIEW.md) for the uses of compactness and prior theorems.

## Degree and girth in Terwilliger’s finiteness conjecture

The [spectral gap argument](../results/terwilliger-graph-finiteness/GAP.md) is analytic. The supplementary check `python3 results/terwilliger-graph-finiteness/check_cycles.py` compares every coefficient in the four [cycle identities](../results/terwilliger-graph-finiteness/CYCLES.md#3-rotating-the-cycles) on ten small graphs. It uses only the Python standard library.

For the [bounds across girths](../results/terwilliger-graph-finiteness/SCALES.md), run `python3 results/terwilliger-graph-finiteness/check_scales.py` with assertions enabled. The [exact comparisons](../results/terwilliger-graph-finiteness/FOUR.md) include 105 pairs at scale three with eight determinant tests, 741 and 292,995 pairs at scale four with two and three choices respectively, and 574 additional tests at odd scales five through seventeen. These are part of the proof in the indicated ranges. The [proof for `(s,2,3,k)` at every degree](../results/terwilliger-graph-finiteness/TWO.md) is analytic.

The [proof](../results/terwilliger-graph-finiteness/PROOF.md) for amply regular graphs with seven common neighbors at distance two uses the [integer comparison](../results/terwilliger-graph-finiteness/CERTIFICATE.md). Compile and run the [checker](../results/terwilliger-graph-finiteness/check.cpp) from the repository root.

```sh
c++ -std=c++17 -O2 -Wall -Wextra results/terwilliger-graph-finiteness/check.cpp -o /tmp/terwilliger-seven
/tmp/terwilliger-seven
```

It checks 60,347 initial clique sizes for adjacent-pair counts below 1,000. For every larger count, the same 21,024 scaled inequalities suffice. See the [expected output](../results/terwilliger-graph-finiteness/CERTIFICATE.md#4-reproduction) and [source record and self-audit](../results/terwilliger-graph-finiteness/REVIEW.md).

For the [six-common-neighbor argument](../results/terwilliger-graph-finiteness/SIX.md), run `python3 results/terwilliger-graph-finiteness/check_six.py`. The [Python check](../results/terwilliger-graph-finiteness/check_six.py) verifies the bounds in the [label comparison](../results/terwilliger-graph-finiteness/LABELS.md), including 55 strict endpoint inequalities and one equality. It tests the ordered counting identity on halved cubes in dimensions 6 through 12. The theorem is asymptotic in the degree and leaves a finite range of parameter pairs unspecified. The general finiteness problem remains open.

## The Steiner triple system sail problem

Run `python3 results/steiner-triple-system-sail/verify.py` to enumerate all 4,224 colorings of the systems of orders seven and nine and check each of the 24,576 disjoint opposite-colored block pairs. Fourteen additional colorings of systems on 87 and 127 points exercise the bound above its sufficient threshold. A second researcher rederived the general argument, checked the packing corollary and reran the verifier. [Proof](../results/steiner-triple-system-sail/PROOF.md) · [Review and source audit](../results/steiner-triple-system-sail/AUDIT.md). Lean proves the uniform count, existence from order 84, the limiting lower density of 1/49, the one-color disjoint packing with limiting lower rate 1/4802, and the fixed disjoint-union Ramsey consequence. [Lean theorems and verification receipt](../results/steiner-triple-system-sail/FORMALIZATION.md).

## En Gad–Yaakobi–Jiang–Bruck constant-weight strong WOM coding problem

Run `python3 results/constant-weight-strong-wom/verify.py` to construct the local labels by exact conditional expectations and test the encoder and decoder. The checker covers 7,252 state–message pairs exhaustively across three examples, all 51 endpoint states in its check, and 12 further round trips with 78-bit messages. A second researcher checked the all-length proof and separately tested the label covering property on 92,159 layer/state pairs. [Proof](../results/constant-weight-strong-wom/PROOF.md) · [Independent review and audit](../results/constant-weight-strong-wom/AUDIT.md).

## Nathanson’s linear-form Sidon systems conjecture

Run `python3 results/nathanson-sidon-systems/verify.py` to enumerate outputs in 119 signed, bilinear and higher-arity fixtures. The [proof](../results/nathanson-sidon-systems/PROOF.md) is for every nonzero integer coefficient vector, independently of the finite checks. [Source and audit](../results/nathanson-sidon-systems/AUDIT.md).

Lean proves all three original questions, the lower bound from the two largest absolute coefficients, the finite upper bound with the common coefficient divisor, and the exact bilinear limit for every choice of nonzero signed coefficients. [Lean scope and receipt](../results/nathanson-sidon-systems/FORMALIZATION.md).

## Fiscus–Hurlbert–Myzelev–Pence grid conjecture

Run `python3 results/fiscus-grid-game/verify_strategy.py` and `python3 results/fiscus-grid-game/check_minimax.py`. The first check replays the published response table; the other independently computes all 16,384 position values. [Proof](../results/fiscus-grid-game/PROOF.md) · [Scope and audit](../results/fiscus-grid-game/AUDIT.md). No Lean proof is claimed.

Lean proves that Player 1 wins on the 14-vertex ladder, verifies all 16,384 positions and identifies all four winning openings. [Theorems and receipt](../results/fiscus-grid-game/FORMALIZATION.md).

## Erdős 158 on infinite sets with at most two representations

The Lean module [`Erdos158TwoRepresentations.lean`](../lean/Conjectures/Erdos158TwoRepresentations.lean) and its submodule prove the construction and the digit restriction. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-158-two-representations/FORMALIZATION.md). Run `python3 -I -B results/erdos-158-two-representations/check_power.py` and `python3 -I -B results/erdos-158-two-representations/check_boxes.py`. The first tests the rounding rule, high-digit coincidences, forced deletion and prime inputs. The second verifies the finite entropy, partition, translate and rectangle inequalities on small instances. The [partial results](../results/erdos-158-two-representations/README.md) use written arguments for the infinite statements.

## Erdős–Pach on rare distances

Run `python3 -I -O -B results/erdos-132-rare-distances/verify.py` to check the determinant and collinear reconstruction calculations in finite examples. The general power lower bound uses the [written proof](../results/erdos-132-rare-distances/rate.md).

Run `python3 -I -B results/erdos-132-rare-distances/check_middle.py` for exact examples testing the [angular count](../results/erdos-132-rare-distances/middle-distances.md), [separation estimates](../results/erdos-132-rare-distances/middle-separation.md) and [shorter-pair theorem](../results/erdos-132-rare-distances/shorter-pair.md). The last check tries every farthest direction on 4,792 configurations and three additional examples below the earlier cutoff. Keep assertions enabled. See the [test scope](../results/erdos-132-rare-distances/middle-audit.md).

## Erdős–Gyárfás point-degree spectrum conjecture

Run `python3 results/erdos-gyarfas-point-degree-spectrum/verify.py` to generate all 8,778 labelled nontrivial linear spaces on three through seven points and reconstruct their degrees from the lines. The checker also tests the central two-set inequality on 10,315 selections. A separate researcher checked every step of the all-order proof and independently tested 50,926 selections. [Proof](../results/erdos-gyarfas-point-degree-spectrum/PROOF.md) · [Review and search record](../results/erdos-gyarfas-point-degree-spectrum/AUDIT.md).

Lean bounds the degree spectrum in every finite linear space, rules out the proposed square-root deficit and proves the same linear bound for real planar point sets. [Theorems and receipt](../results/erdos-gyarfas-point-degree-spectrum/FORMALIZATION.md).

## Zeng’s unscaled interlacing question

Run `python3 results/zeng-unscaled-interlacing/check.py`. The checker runs 224 exact signed remainder chains and 1,120 identities on rational parameters. The independent review also certified 176 indexed comparisons by root isolation. [Proof](../results/zeng-unscaled-interlacing/proof.md) · [Independent review](https://github.com/1337isnot1337/solved-conjectures/issues/792#issuecomment-7192093300)

## Alexandersson’s transportation polytope conjecture

Run `python3 results/alexandersson-transportation/check.py`. The checker reconstructs 25 Ehrhart counts directly from the transportation constraints and verifies the Laguerre violation and the exact real-root count by rational arithmetic. [Proof](../results/alexandersson-transportation/proof.md) · [Independent review](https://github.com/1337isnot1337/solved-conjectures/issues/814#issuecomment-7192093350) Lean proves the full-support counterexample and the square-root-logarithmic growth of nonreal roots, counted with multiplicity, for the Ehrhart numerators of the actual lattice polytopes. [Lean theorems and verification receipt](../results/alexandersson-transportation/FORMALIZATION.md). Run `python3 results/alexandersson-transportation/check_growth.py` for the Rodrigues, energy and Sturm checks.

## Wang–Yang's Fuss–Narayana conjecture

Run `python3 results/wang-yang-fuss-narayana/check.py`. The verifier checks all 82,344 minors of the six leading order-seven matrices at four parameters and 3,168 identities against the published entries. The [proof](../results/wang-yang-fuss-narayana/proof.md) covers arbitrary minors and integer parameters at least two.

The pinned strict source build, all-owned transitive axiom audit (322 declarations, 270 theorems), and stock-kernel replay passed for the exact five-module Lean closure proving all six matrices of Conjecture 4.1 for every integer parameter `m ≥ 2`. The aggregate repository gate is separate. [Lean scope and receipt](../results/wang-yang-fuss-narayana/FORMALIZATION.md).

## Gyárfás’s planar degree-repetition problem

The proof counts secants by their intercepts for every order at least 16. Run `python3 results/gyarfas-planar-degree-repetition/verify.py` to count actual incident lines at 116 sample orders using normalized integer line equations. A separate researcher checked the proof and independently enumerated the orders 16 through 160. [Proof](../results/gyarfas-planar-degree-repetition/PROOF.md) · [Review and search record](../results/gyarfas-planar-degree-repetition/AUDIT.md).

For every order from 16, Lean constructs noncollinear rational points in the real plane, proves optimal maximum degree multiplicity two and determines the entire interval of distinct degrees. [Theorems and receipts](../results/gyarfas-planar-degree-repetition/FORMALIZATION.md).

## The two truncated-square covering examples

Lean proves the exact Lebesgue areas and maximal four-shape covering scales of the parallelogram and rational pentagon, and the strict comparisons with the source’s trapezoid formula. The first comparison also holds near the boundary for every first truncation leg. Identifying this scale with symplectic capacity and proving the full strict bound for every convex body remain open in Lean. [Proof and receipt](../results/meylender-thalmaier-truncated-square/FORMALIZATION.md).

## Upper-half circular chromatic index examples in every degree from eight

For every integer maximum degree from eight, Lean constructs a finite simple graph whose real circular chromatic index is strictly between that degree plus one half and that degree plus one. The proof combines the two insertion families, regular circulants and tomdif’s seven exceptional examples. The three-block theorem gives the degree of every labelled vertex for every permitted packing. [Full theorem and verification](../results/circular-index-upper-half-remaining-deltas/FORMALIZATION.md).

## Bell–Skandera conjecture

The Lean module [`BellSkandera.lean`](../lean/Conjectures/BellSkandera.lean) and its submodules prove the theorem in every degree. See the [formalization scope](../results/bell-skandera/FORMALIZATION.md). Run `python3 -I -O -B results/bell-skandera/check_constants.py` from the repository root. The [checker](../results/bell-skandera/check_constants.py) uses exact rational arithmetic for the two critical points, the interpolation inequalities and the 18 surviving pairs in the last table. The [proof](../results/bell-skandera/PROOF.md) supplies the uniform argument. See the [source and check record](../results/bell-skandera/CHECKS.md) for the earlier shadow bound and other inputs.

## Alexandersson’s border-strip conjecture

The [proof](../results/alexandersson-border-strip/ALL-DEGREES.md) uses four [exact computations](../results/alexandersson-border-strip/VERIFICATION.md). In `results/alexandersson-border-strip/` compile each of `pairs.cpp` and `derangements.cpp` with `g++ -std=c++20 -O2 -Wall -Wextra -Werror` and run the two executables. Then run `python3 -IB interior_bounds.py` and `python3 -IB edge_bounds.py`. The C++ checks cover the two-shape recurrence and unsigned counts. The Python comparisons bound the remaining induction losses and the small-defect discrepancy. No floating-point decision enters the proof.

## Ferroni–Pagaria–Vecchi’s type B real-rootedness conjecture

Run `python3 results/ferroni-pagaria-vecchi-type-b/verify.py` to check 132 rational source-series comparisons and 352 exact cancellation and coefficient-sign identities. The [all-rank proof](../results/ferroni-pagaria-vecchi-type-b/PROOF.md) uses Descartes' rule and a weighted Rolle argument; it does not use the finite checks. [Source and audit](../results/ferroni-pagaria-vecchi-type-b/AUDIT.md).

## The seventeen nonregular graphs of the circulant construction

Lean verifies the maximum degree and the exact real circular chromatic index for every nonregular graph in Section 7.3. An independent table comparison matches all 19,649 edge colours to the original certificates. The two standard replays each checked 27 project modules, 455 declarations, 327 theorem declarations, 70 private declarations and all 17 required endpoints. [Proof and original data](../results/circular-index-upper-half-circulants/FORMALIZATION.md).

## The plane-partition polynomial inequalities

Lean proves the strict Turán inequality for every index at least 12 and every real parameter at least 1. The consecutive roots strictly decrease from index 1 when the parameter exceeds 5 and from index 6 when it is at least 1. [Scope and reproduction](../results/heim-neuhauser-troeger-plane-partition-turan/FORMALIZATION.md).

## Upper-half circular chromatic index in every even degree from eight

For every integer parameter of at least six, Lean constructs both simple graphs with the prescribed order, maximum degree and exact circular chromatic index. It proves the four finite cases of Proposition 2 and the three degree ranges of Corollary 3. Lean also proves that the stated two-matching base has no solution at parameters three, four and five. [Theorems, source data and verification](../results/circular-index-upper-half-delta-2-mod-4/FORMALIZATION.md).

## Finite circular chromatic index certificates

Lean checks 43 finite simple graphs from the published colouring records. All 32 complete graphs with deletions have rigorous density and colouring bounds. Eleven insertion graphs have exact circular index equal to the maximum degree plus two thirds. [Colourings, checks and receipt](../results/circular-index-complete-minus-edges/FORMALIZATION.md).


## Cyrusian–Kaplan’s ordinarization quasipolynomial question

Complete for both written conclusions. The literal count has exact degree `2r` in every residue on all positive genera, and it is eventually strictly increasing for each fixed positive ordinarization number. The exact scoped check includes strict compilation, the complete owned axiom audit, and pinned stock-kernel replay. The stronger all-genus monotonicity conjecture is not asserted. [Scope and receipt](../results/cyrusian-kaplan-ordinarization/FORMALIZATION.md).

## Burstein’s A218225 enumeration conjecture

The pinned strict source build, all-owned transitive axiom audit (815 declarations, 719 theorems), and stock kernel replay passed for the exact six-module closure. The aggregate repository gate is separate. [Lean scope and receipt](../results/burstein-a218225-enumeration/FORMALIZATION.md).


## Erdős–Graham’s integer cutoffs for forbidden subset sums

Run `python3 results/erdos-361-critical/check.py` from the repository root to check the interval and progression arithmetic, check the range obstructions, test the distinct-sum lemma and enumerate small cases including finite exceptions. See the [written proof](../results/erdos-361-critical/PROOF.md) and [verification record](../results/erdos-361-critical/REVIEW.md) for the eventual statements and scope.

## Martins’s sharp counting question for minimal covering systems

The Lean module [`Erdos1188MartinsUpperBound.lean`](../lean/Conjectures/Erdos1188MartinsUpperBound.lean) proves Martins’s upper bounds and both limits. The Lean module [`Erdos1188CoveringSystems.lean`](../lean/Conjectures/Erdos1188CoveringSystems.lean) proves the lower bounds. Both are part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/erdos-1188-covering-systems/FORMALIZATION.md). Run `python3 -I -B results/erdos-1188-covering-systems/check.py` with assertions enabled. This checks the two-group construction by exact congruences, including all 512 individual assignments and 81 private integers after minimization. The [self-audit](../results/erdos-1188-covering-systems/audit.md) describes the finite scope and separately checks the limiting argument. There has been no independent review.

## Klotz’s logarithmic density question for one linear equation

The Lean module [`KlotzLinearEquation.lean`](../lean/Conjectures/KlotzLinearEquation.lean) proves the existence of the limit, both inequalities toward it and the full equality in three special classes; it is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/klotz-linear-equation/FORMALIZATION.md). The [proof](../results/klotz-linear-equation/proof.md) has no computational dependencies. Check the choice of fixed frequencies in the [limit lemma](../results/klotz-linear-equation/scale-limit.md), then the separation of different copies in Section 4 of the proof. The [audit](../results/klotz-linear-equation/audit.md) records the self-check and the [source notes](../results/klotz-linear-equation/prior-art.md) distinguish the question from unweighted density problems.

## Ge–Lê’s polynomial essential-component problem

The Lean module [`GeLeEssentialComponents.lean`](../lean/Conjectures/GeLeEssentialComponents.lean) proves the negative answer to Ge and Lê over every finite field and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/ge-le-essential-components/FORMALIZATION.md). Run `python3 -I -O -B results/ge-le-essential-components/check_polynomial.py` for forced zeros in binary and extension fields and for the transformed weight distributions. Run `python3 -I -O -B results/ge-le-essential-components/components.py` for the explicit integer and vector lists, interval covers and finite density gains. See the [proof](../results/ge-le-essential-components/polynomial.md), [constructions](../results/ge-le-essential-components/) and [coverage](../results/ge-le-essential-components/REVIEW.md). The mathematical argument is independent of these tests.

## Johansen–Helleseth–Kholosha exponential-sum conjectures

Run `python3 -B results/johansen-helleseth-kholosha/check.py`, `python3 -B results/johansen-helleseth-kholosha/check_companion.py` and `python3 -B results/johansen-helleseth-kholosha/check_factors.py` with Python 3.12 or later. The first script checks all spectral and joint trace and norm histograms for eight extensions. The second checks both sums and every projective fibre for all generators in degrees three through twelve and fifteen, with a Walsh transform check of the odd-degree frequencies. The third checks 102 twisted traces and the integer factors through index five. The [audit](../results/johansen-helleseth-kholosha/AUDIT.md) distinguishes these examples from the proofs in arbitrary degree. No Lean verification or independent review.

For the [extension to all limits in the outer thirds](../results/erdos-361-critical/TRANSITIONS.md) run the following checks from the repository root with Python assertions enabled and a C++17 compiler. The Python programs use the standard library and the local modules `gaps.py` and `linear.py`. The two C++ programs and the Python interval and residue calculations are parts of the proof. The [verification record](../results/erdos-361-critical/REVIEW.md) gives the coverage and source dependencies.

```sh
(
  cd results/erdos-361-critical
  out=$(mktemp -d)
  python3 gaps.py
  python3 six.py
  python3 five.py
  python3 four.py
  python3 three.py
  python3 middle.py
  python3 middle-windows.py
  python3 transitions.py
  c++ -std=c++17 -O2 four-windows.cpp -o "$out/four-windows"
  "$out/four-windows"
  c++ -std=c++17 -O2 transitions.cpp -o "$out/transitions"
  "$out/transitions"
)
```

## Pomerance–Sárközy’s fluctuation conjecture

For the single-set conclusion use the [density-one check](verification/shared-lean-20261218.md#pomerancesarkozydensityoneset). The commands below cover the two arithmetic limits it uses.

With the pinned Lean toolchain and Mathlib installed, run the target
check from the repository root. It builds the exact import closure with
warnings as errors, audits all its owned declarations, and replays it
with the stock kernel checker. The aggregate workflow includes the
same endpoint module and requires both declarations.
[Exact replay receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/pomerance-sarkozy-fluctuations/verification/source-fluctuations/receipt.json) · [Lean scope](../results/pomerance-sarkozy-fluctuations/FORMALIZATION.md#headline-arithmetic-limits) · [Aggregate workflow](../.github/workflows/lean.yml).

```bash
python3 scripts/verify_lean_target.py \
  --root Conjectures.PomeranceSarkozySourceFluctuations \
  --require PomeranceSarkozy.source_arithmetic_quarter_gaussian \
  --require PomeranceSarkozy.source_sqrt_converges_in_probability \
  --out /tmp/pomerance-sarkozy-source-fluctuations
```


## Novelli–Thibon's conjecture

Partial. Lean checks the finite commutative monomial product and
actual Jacobi–Trudi/bialternant bridge. The hook coefficients follow
from an explicit stable ordinary Schur expansion; the existence
and stability of that expansion remain outside the check.
[Lean scope and receipt](../results/novelli-thibon/FORMALIZATION.md).

## Gamma moments, log-concavity and real zeros for weighted complete graphs

Complete for the stated equal-variable result. Lean verifies the
literal Laguerre and actual Gamma expectation formulas, the boundary
color formulas, strict ordinary coefficient log-concavity, and the
real-zero count. Schur-log-concavity is outside the stated result.
[Lean scope and receipt](../docs/weighted-complete-graph-moments/FORMALIZATION.md).

## Defant–Engen–Miller’s Lassalle refinement conjecture

Partial. Lean checks the exact 205-box coverage, the 53 base rows,
the Bessel root bracket, and the approximation estimate. The exact
conjecture remains conditional on the original permutation-count bridge
and classical Bessel product data.
[Lean scope and receipt](../results/defant-engen-miller-lassalle/FORMALIZATION.md).

## Sobolewski–Ulas’s binary-partition exception regularity conjecture

Partial. Lean proves exact binary-partition congruences for all inputs, inclusion of the explicit layers in the original exception set, and the layer nonregularity in power-of-two bases. For actual nonregularity, Legendre’s sufficiency direction remains external, together with the Cobham–Durand implication for other bases. [Lean scope and receipt](../results/sobolewski-ulas-exception-regularity/FORMALIZATION.md).

## McNamara–Steingrímsson’s interval rank-unimodality conjecture

Complete for Conjecture 9.4. Lean proves that the actual repeated-sum interval has three consecutive rank sizes 8,598,793,292,661, 8,598,464,986,146 and 8,599,053,474,845. The strict dip refutes rank-unimodality of all classical permutation pattern intervals. [Lean proof and receipt](../results/mcnamara-steingrimsson-rank-unimodality/FORMALIZATION.md).

## Athanasiadis–Chapoton’s polar preorder duality conjecture

The [scoped Lean receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/athanasiadis-chapoton-polar-duality/verification/receipt.json) records strict compilation, the all-owned axiom audit, and stock-kernel replay of the four-module closure. The original exact Python checker also passed. [Lean scope](../results/athanasiadis-chapoton-polar-duality/FORMALIZATION.md)

## Heim–Neuhauser’s ordinary D’Arcais root conjecture

The [finite and central-integral receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/heim-neuhauser-ordinary-darcais-root/verification/receipt.json) and [ordinary Fourier receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/heim-neuhauser-ordinary-darcais-root/verification/fourier-receipt.json) record strict compilation, the axiom audit and stock-kernel replay of their respective proof modules. The exact small-index, GMP, and rational Fourier checkers also replayed successfully. [Lean scope](../results/heim-neuhauser-ordinary-darcais-root/FORMALIZATION.md)

## Rossi’s permutohedron characteristic-polynomial conjecture

The complete stock-kernel checked closure proves the exact finite and analytic sign grids and positivity, simplicity and interval counts for Rossi’s signed characteristic face sum. The literal ordered-face rank enumerator proves the paper’s equivalent conjecture without a Möbius assumption. [Scope and full receipt](../results/rossi-permutohedron-roots/FORMALIZATION.md).


## Shumyatsky’s conjugate prime-spectrum conjecture

The [Lean scope and receipts](../results/shumyatsky-conjugate-prime-spectrum/FORMALIZATION.md) record strict compilation, all-owned axiom audits, and stock-kernel replay for the prime-spectrum reduction, automorphisms of the actual simple-factor product, cyclic gluing, the indexed cycle partition, independent closed-word labels, the conditional multifactor lift, the simultaneous factor adjustments, the abelian reduction, the cyclic quotient normalization, the direct-product structure of the nonabelian socle, the transitive simple factors of each constituent, the Hall and coprime-complement steps, the conditional single-factor lift on the socle quotient, Gaschütz’s finite lifting lemma, the actual factor action of the socle quotient, and the exact conjecture under four explicit finite-simple-group inputs. The [audit](../results/shumyatsky-conjugate-prime-spectrum/AUDIT.md) retains the written review and source credits.


## McNamara–Steingrímsson’s interval rank-unimodality conjecture

Run `python3 results/mcnamara-steingrimsson-rank-unimodality/verify.py` from the repository root. The standard-library checker counts the relevant layered patterns using binomial sums and reproduces the strict dip at relative ranks 44–46. The [proof](../results/mcnamara-steingrimsson-rank-unimodality/PROOF.md) establishes that these coefficients count distinct patterns in the interval.

The same command checks ranks 22–24 of the [length-372 witness](../results/mcnamara-steingrimsson-rank-unimodality/SMALLER_WITNESS.md), using the shared convolution and pointed-downset routines.

## Chen’s diameter bound for neighbor counts

Run `python3 results/chen-diameter-conjecture/check.py` from the repository root. It checks the ball comparison on every directed edge in 14 examples and the variance identities in the regular examples at scales at least three. The [proof](../results/chen-diameter-conjecture/PROOF.md) is analytic. See the [source and scope audit](../results/chen-diameter-conjecture/REVIEW.md) for the empty-layer convention and the limits of the tests.

## Xu–Zhou’s diameter–Laplacian conjecture

The [original bound receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/xu-zhou-laplacian-diameter/verification/receipt.json) and [combined sharpness receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/xu-zhou-laplacian-diameter/verification/sharpness/receipt.json) record strict compilation, the all-owned axiom audit, and stock-kernel replay for the full literal Laplacian and diameter argument and the family attaining the bound for every `c ≥ 0`. [Statement scope](../results/xu-zhou-laplacian-diameter/FORMALIZATION.md).

## Higashitani–Kummer–Michałek conjecture

The [local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/hkm-ehrhart/verification/receipt.json) covers strict compilation, the all-owned axiom audit and stock replay for the `Conjectures.HKMEhrhartDegreeBridge` closure. It includes exact lattice membership, polynomial counting at every dilation, the degree bound, uniqueness, and the off-line root of the literal Ehrhart polynomial. [Lean scope](../results/hkm-ehrhart/FORMALIZATION.md).

## Ferreira–Simon’s diagonal Mittag–Leffler conjecture

The Lean module [`FerreiraSimonPollard.lean`](../lean/Conjectures/FerreiraSimonPollard.lean) proves Pollard’s formula and the complete conjecture. The [local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/ferreira-simon-diagonal/verification/receipt.json) records the strict build, all-owned axiom audit, and stock-kernel replay of the one-module closure of `Conjectures.FerreiraSimonDiagonal`. That module alone is partial. [Lean scope](../results/ferreira-simon-diagonal/FORMALIZATION.md).

## Revised Tan–Zhou conjecture

The [local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/revised-tan-zhou-luroth/verification/receipt.json) covers the strict build, transitive owned-declaration audit, and stock-kernel replay of the eleven-module closure of `Conjectures.RevisedTanZhou`. The [Lean formalization](../results/revised-tan-zhou-luroth/FORMALIZATION.md) gives the scoped command. The new modules and endpoints are registered in the [aggregate workflow](../.github/workflows/lean.yml).


## Nuttall's conjecture

The complete [scoped receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nuttall-cumulants/verification/full/receipt.json) records strict compilation, transitive all-owned axiom verification, and stock-kernel replay of the twenty-module closure. It checks the exact least-order conjecture and the eventual sign-reverse regularity of the literal kernel. The aggregate repository gate is separate. [Lean scope](../results/nuttall-cumulants/FORMALIZATION.md).

## Németh–Seberry–Shu conjecture

The 32-module scoped closure for `Conjectures.NemethSeberryShu` checks strict source compilation, the all-owned transitive axiom audit, and stock-kernel replay. Required endpoints include the prime-order limit, the negation of an eventual linear bound, the quadratic count, and the near-full per-row families. [Lean scope and command](../results/nemeth-seberry-shu/FORMALIZATION.md) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nemeth-seberry-shu/verification/full/receipt.json).

The middle-density endpoint is `Conjectures.NemethSeberryShuCoreInjection`. Its four audit requirements cover the numbered-core cardinality inequality, both permanent-to-determinant estimates and the unconditional per-row families. [Proof scope](../results/nemeth-seberry-shu/FORMALIZATION.md#middle-density-per-row-theorem).

## Burstein’s descent-top shape-Wilf conjecture

The pinned strict source build, all-owned transitive axiom audit, and stock kernel replay passed for the exact one-module closure. The aggregate repository gate is separate. [Lean scope](../results/burstein-descent-top-shape-wilf/FORMALIZATION.md).

## Benfield–Lippard’s stable Waring-gap parity conjecture

The pinned strict source build, all-owned transitive axiom audit, and stock kernel replay passed for the exact one-module closure. The aggregate repository gate is separate. [Lean scope](../results/benfield-lippard-waring-gap-parity/FORMALIZATION.md).

## Cardon–Forgács–Piotrowski–Sorensen–White conjecture

The unchanged original proof and two extension modules passed pinned strict Lean, all-owned transitive axiom audit (68 declarations, nine endpoints) and stock kernel replay. [Exact scope](../results/cardon-zero-sector/LEAN.md). Aggregate CI is separate.

## Ćurgus–Mascioni’s Fréchet root-matching extremizer question

The Lean module [`CurgusMascioniExtremizer.lean`](../lean/Conjectures/CurgusMascioniExtremizer.lean) proves all four parts of the answer. [Scoped checks](../results/curgus-mascioni-frechet/FORMALIZATION.md) for the nonuniqueness counterexample passed: pinned strict compilation, all-owned transitive axiom audit and stock kernel replay. Aggregate CI is separate.

## Ferroni–Morales–Panova’s cylindric Ehrhart-positivity conjecture

[Scoped checks](../results/fmp-cylindric/FORMALIZATION.md) for the exact unpinned counterexamples passed: pinned strict compilation, an all-owned transitive axiom audit, and stock kernel replay. This does not assert an aggregate CI pass.

## Csordas–Vishnyakova conjecture

The exact source of `Conjectures.CsordasVishnyakova` passed pinned strict compilation, all-owned transitive axiom audit and stock replay. [Lean scope](../results/csordas-vishnyakova/FORMALIZATION.md) includes the focused reproduction command and [Exact receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/csordas-vishnyakova/verification/lean-receipt.json) gives the source digest. The repository-wide aggregate gate is separate.

## Ma–Tang’s random subset-sum threshold conjecture

The exact 32-module closure was strict-built and stock-replayed with pinned Lean 4.35.0; the complete transitive axiom gate checked 1,514 declarations and 31 explicit endpoints. The aggregate repository run is separate. [Lean scope](../results/ma-tang-random-subset-sums/FORMALIZATION.md) includes the scoped reproducible command; see the [Exact receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/ma-tang-random-subset-sums/verification/limsup-receipt.json).

## Gravgaard–Lee’s Lüroth diameter question

The [local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/gravgaard-lee-diameter-condition/verification/receipt.json) covers strict compilation, all-owned transitive axiom audit, and pinned stock-kernel replay for the closure of `Conjectures.GravgaardLeeDiameter`. See the [Lean formalization](../results/gravgaard-lee-diameter-condition/FORMALIZATION.md) for the scoped command. The imports and required endpoints are registered in the [aggregate workflow](../.github/workflows/lean.yml).

## Ulas’s disjoint-block square-product conjecture

The [local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/ulas-disjoint-square-blocks/verification/receipt.json) records the strict Lean build, transitive axiom audit, and stock-kernel replay for the nine-module closure of `Conjectures.UlasDisjointSquareBlocks`. The [Lean formalization](../results/ulas-disjoint-square-blocks/FORMALIZATION.md) gives the scoped command. The [aggregate workflow](../.github/workflows/lean.yml) uses the registered imports, audit endpoints, and replay list.


## Arista–Rivero's uniqueness conjecture

The Lean module [`AristaRiveroUniqueness.lean`](../lean/Conjectures/AristaRiveroUniqueness.lean) proves the uniqueness theorem and the stability estimate. See the [formalization scope](../results/arista-rivero-uniqueness/FORMALIZATION.md). The [proof](../results/arista-rivero-uniqueness/proof.md) is analytic. To check the normalization, change variables in the renewal equation and integrate against an exponential density. The same factor from the Jacobian must occur in the conditional integral and the exponent of the survival weight. The [self-check](../results/arista-rivero-uniqueness/audit.md) covers infinite means and a deterministic process with a point-mass law.

## Feldheim–Feldheim’s weighted tail conjecture

From `lean/`, run `lake env python3 ../scripts/verify_feldheim_weighted_tail.py`. The [dedicated workflow](https://github.com/1337isnot1337/solved-conjectures/blob/dd96eeac1ac8abc7822b60ce724c52fdd4d5ccb1/.github/workflows/lean-feldheim-weighted-tail.yml), now retired, ran the same fresh strict source builds, complete all-owned/private transitive axiom audit and exact stock-kernel replay for the registered twenty-module closure. The [proof-lane receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/feldheim-weighted-tail/verification/lane/receipt.json) and [independent final validation](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/feldheim-weighted-tail/verification/FINAL_INDEPENDENT_VALIDATION.json) cover 179 declarations, 161 theorems and all thirty required endpoints. The [publication receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/feldheim-weighted-tail/verification/receipt.json) checks the portable runner and current registrations separately. [Scope and reviews](../results/feldheim-weighted-tail/LEAN_REVIEW.md) retain all laws and all positive weights; higher-dimensional norm and finite-threshold supplements are unformalized. Aggregate verification and current-mode public deployment remain separate obligations in [#563](https://github.com/1337isnot1337/solved-conjectures/issues/563).

## Alon–Pham’s all-density question for random sumsets

Run `python3 -I -B results/random-sumset-progressions/check_witnesses.py` with assertions enabled. It checks the exceptional four-term systems and exact gap and span identities. The probability limits are [written proofs](../results/random-sumset-progressions/). See the [audit](../results/random-sumset-progressions/AUDIT.md) for the scope and dependencies.

## Hajdu–Sárközy’s shifted-product total primitivity conjecture

From `lean/`, run `lake env python3 ../scripts/verify_hajdu_sarkozy_products.py`. The [dedicated workflow](https://github.com/1337isnot1337/solved-conjectures/blob/dd96eeac1ac8abc7822b60ce724c52fdd4d5ccb1/.github/workflows/lean-hajdu-sarkozy-shifted-products.yml), now retired, ran the same full strict source builds, all-owned/private transitive axiom audit, and exact stock-kernel replay. The [frozen proof receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/hajdu-sarkozy-shifted-products/verification/receipt.json) covers all twenty-four modules and fifty-three required endpoints. The [publication binding](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/hajdu-sarkozy-shifted-products/verification/publication-binding.json) separately validates unchanged proof sources, the exact local closure, registrations, and the pinned checker; it does not claim an additional rebuild. [Scope and independent review](../results/hajdu-sarkozy-shifted-products/FORMALIZATION.md) distinguish the complete original/summable-family/two-variable results from the optional more-than-two-variable supplement. Aggregate verification and current-mode public deployment are separate obligations in [#563](https://github.com/1337isnot1337/solved-conjectures/issues/563).

## Gawron–Miska–Ulas’s Thue–Morse sign-density conjecture

The three-module source closure of `Conjectures.ThueMorseSignDensity` passed strict compilation, all-owned axiom audit (250 declarations, 212 theorems, 119 private declarations, 27 required endpoints), and independent stock-kernel replay at `471a5984bb7bd0936cf1b78bc1827ca1d8ff68e2`. The [result-level receipt](../results/gawron-miska-ulas-thue-morse-sign-density/LEAN.md) records exact hashes and the original conjecture scope. Reproduce using `python3 scripts/verify_lean_target.py --root Conjectures.ThueMorseSignDensity --require ThueMorseSignDensity.conjecture_false --require ThueMorseSignDensity.both_counterexamples --out .candidate-artifacts/thue-morse-sign-density`. Package-wide verification is separate.

## Ferroni–Higashitani’s first-three interior Ehrhart question

The [scoped receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-ferroni-higashitani-complete-20261124/receipt.json) covers the full `Conjectures.FerroniHigashitaniEhrhart` closure, including the closed and interior counts, the polynomial reflection identity, and the original inequality. Run `python3 scripts/verify_lean_target.py --root Conjectures.FerroniHigashitaniEhrhart --require FerroniHigashitani.question_5_12a --out /tmp/ferroni-lean` from the repository root with pinned Lean and Mathlib installed. The [aggregate workflow](../.github/workflows/lean.yml) uses the updated imports, audit endpoints, and replay registry. The exact Python checker remains a supplementary independent computation.

## Gravgaard–Lee’s mixed upper/lower Lüroth conjecture

Complete for original Conjecture 2.6 and the stronger exact interval equality, for every k≥2. Lean constructs actual infinite expansions, proves the finite zero-tail repair, and includes the threshold-two boundary. The [scope report](../results/gravgaard-lee-upper-lower-luroth/FORMALIZATION.md) and [independent review](../results/gravgaard-lee-upper-lower-luroth/LEAN_REVIEW.md) record the correspondence. The [complete receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-gravgaard-lee-upper-lower-complete-20261124-162051/receipt.json) covers 12 strict source builds, 664 declarations, 475 theorems, 173 private declarations, 29 required endpoints, and exact stock replay. Only the three allowed standard axioms occur. Aggregate verification and public deployment remain separate in [#563](https://github.com/1337isnot1337/solved-conjectures/issues/563). The two reused previously completed Lüroth modules are not recounted. The mixed bounded-digit dependency retains its original proof already published through [PR #547](https://github.com/1337isnot1337/solved-conjectures/pull/547).

Reproduce the isolated closure with `cd lean && lake env python3 ../scripts/verify_gravgaard_lee_upper_lower.py`. The protected aggregate attempt is preserved with its failed dependency-cache result; it does not assert an aggregate pass.

## Steinerberger’s greedy-energy Fourier conjecture

The [publication receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/steinerberger-greedy-fourier/verification/receipt.json) records the exact four-module closure: fresh strict source builds, the all-owned/private audit of 113 declarations and all 15 required endpoints, and unchanged stock-kernel replay. The only allowed transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`. The [independent review](../results/steinerberger-greedy-fourier/LEAN_REVIEW.md) separately audits the original conjecture and full counterexample.

With the pinned Lean and Mathlib dependencies installed, reproduce the scoped check from `lean/`:

```sh
lake env python3 ../scripts/verify_steinerberger_greedy.py
```

The [dedicated workflow](https://github.com/1337isnot1337/solved-conjectures/blob/dd96eeac1ac8abc7822b60ce724c52fdd4d5ccb1/.github/workflows/lean-steinerberger-greedy.yml), now retired, used that same runner on proof, registration, toolchain and verifier changes. The [original lane receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/steinerberger-greedy-fourier/verification/lane/receipt.json) preserves its three unsuccessful replay attempts and the subsequent passing single-thread replay. The publication receipt is a fresh check of the registered candidate. It does not claim the aggregate repository gate or a public-site deployment has passed; those obligations are tracked in [issue #563](https://github.com/1337isnot1337/solved-conjectures/issues/563).



## Coulangeon–Lazzarini’s two-shell counterexample

The [scoped receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-coulangeon-lazzarini-20261124/receipt.json)
records strict compilation, the all-owned axiom audit and pinned replay
for the integer shell theorem and its full-rank real lattice realization.
The registered endpoints include first-shell order, moment equivalence and
the dimension-ten refutation.

## Gravgaard–Lee’s mixed Lüroth sumset

The [scoped receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-gravgaard-lee-mixed-luroth-20261124/receipt.json)
records strict compilation, an all-owned axiom audit and pinned kernel replay
for both modules in the local closure. The source intervals and every real
residue are covered by the registered endpoints.

## Gravgaard–Lee’s large-digit Lüroth sumset

The [scoped receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-gravgaard-lee-large-luroth-20261124/receipt.json)
records strict compilation, the all-owned axiom audit and stock-kernel replay
for `Conjectures.GravgaardLeeLargeLuroth`. The registered endpoints cover the
source series, the witness expansions and Conjecture 2.12.

## Hajdu–Sárközy’s shifted-power perturbation conjecture

From `lean/`, run `lake env python3 ../scripts/verify_hajdu_sarkozy.py`. The [dedicated workflow](https://github.com/1337isnot1337/solved-conjectures/blob/dd96eeac1ac8abc7822b60ce724c52fdd4d5ccb1/.github/workflows/lean-hajdu-sarkozy-shifted-power.yml), now retired, performed the same strict source builds, complete all-owned/private axiom audit, and exact stock-kernel replay. The [publication receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/hajdu-sarkozy-shifted-power-perturbations/verification/receipt.json) binds all eleven sources and their controls, objects, logs, and declaration inventory. The complete original and general-shift scope, optional unformalized supplement, [independent review](../results/hajdu-sarkozy-shifted-power-perturbations/LEAN_REVIEW.md), original lane receipt, and interrupted-run evidence are retained in the existing entry. The aggregate package gate and hosted deployment remain separate checks.

## An exact power-rank formula for a rank-six recurrence

The [complete closure receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/rowland-20261124/receipt.json), finished 24 November 2026 at 17:09:57 UTC, records 17 fresh strict module builds, the unchanged audit of 286 owned declarations (261 theorems and five private declarations), 11 required endpoints, and complete stock-kernel replay. The only transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`. The `lean-rowland-sistos-barron.yml` workflow, now retired, reproduced the target gate. The whole-repository gate and hosted deployment remain separate. The [exact supplemental checker](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/rowland-20261124/supplementary-check.json) was rerun through exponent 180 and supplies no assumption to the unbounded proof.

## Eriksson’s quantum Schrijver and Bethe conjectures

The Lean module [`QuantumSchrijver.lean`](../lean/Conjectures/QuantumSchrijver.lean) proves the order-two counterexample and, assuming the Anari–Oveis Gharan theorem as a hypothesis, both lower inequalities; it is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/quantum-schrijver/FORMALIZATION.md). Run `python3 -I -B results/quantum-schrijver/check_bounds.py` from the repository root. The script uses the standard library. It computes the two-dimensional counterexample and checks spectra, Hermitian mixed discriminants, inequalities and congruence invariance with exact arithmetic on 16 tuples. For the [order-three supplement](../results/quantum-schrijver/sharp-three.md), run `python3 -I -B results/quantum-schrijver/check_sharp_three.py` to check the adjugate identity, trace inequalities and sharp family on 32 triples. Run `python3 -I -B results/quantum-schrijver/check_cycle.py` for the [cyclic construction](../results/quantum-schrijver/principal-minors.md). It checks 16,368 signed minors and the 20 corresponding sums by exact arithmetic. The [proof](../results/quantum-schrijver/bounds.md) is independent of these examples. See the [source and proof audit](../results/quantum-schrijver/AUDIT.md).

## Johnson's conjecture

The [complete closure receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/johnson-20261124/receipt.json), finished 24 November 2026 at 17:06:28 UTC, records thirty fresh strict module compilations, the unchanged audit of all 1,195 owned declarations (1,006 theorems and 28 private declarations), eight required endpoints, and unchanged stock-kernel replay. It checks the full finite-tuple source statement and the general circular-product theorem. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.

The `lean-johnson.yml` workflow, now retired, reproduced this target check. The target receipt does not assert the repository-wide gate for unrelated entries; hosted and aggregate results remain separate. The existing Python checker is a supplementary diagnostic, not a proof premise.

## Caiolo–Ferroni–Hoster counterexample family

Run the following from `lean/` with its pinned toolchain. The replay checks the
complete local import closure for the all-prime-powers theorem. The standard
`scripts/verify_lean.sh` package gate also includes these modules.

```sh
lake build Conjectures.CaioloFerroniHoster
lake env python3 ../scripts/replay_lean.py --root Conjectures.CaioloFerroniHoster
lake build Conjectures.CaioloFerroniHosterRanks
lake env python3 ../scripts/replay_lean.py --root Conjectures.CaioloFerroniHosterRanks
```

[Source correspondence and axiom audit](../results/caiolo-ferroni-hoster/LEAN_REVIEW.md)

For the [ordinary inverse-KL first-index supplement](../results/caiolo-ferroni-hoster/FIRST-INDEX.md), run both commands from the repository root. The first uses SymPy 1.14.0 for its symbolic sign certificate and checks the integer witness via inverse-$`Z`$ inversion. The second uses only the Python standard library and reconstructs the ordinary KL polynomials before signed incidence inversion. Both check the entire prime-power range. [Independent review](../results/caiolo-ferroni-hoster/FIRST-INDEX-REVIEW.md)

```sh
python3 results/caiolo-ferroni-hoster/verify_first_index.py
python3 results/caiolo-ferroni-hoster/check_first_index_incidence.py
```

For the [rank-four interlacing supplement](../results/caiolo-ferroni-hoster/RANK-FOUR.md), run `python3 -I -B results/caiolo-ferroni-hoster/verify_rank_four.py` from the repository root. It uses only the standard library and exact arithmetic. It checks every spanning subset of PG(3,2) (all 31,232 simple binary rank-four matroids), seeded subsets of PG(3,3) and PG(3,5), the affine identities that give the flag formulas, and the margins for ternary matroids and planes of at most 11 points. These checks support the written proof; they do not replace it.

## Juhnke’s arbitrary-step lattice-path log-concavity conjecture

The [complete target receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/juhnke-20261124/receipt.json) records fresh strict compilation of all 18 project modules, the unchanged audit of all 577 owned declarations (502 theorems and 11 required endpoints), and unchanged stock-kernel replay. The pinned Lean version is 4.35.0; the only allowed transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`. The complete source statement and literal-path bridge were independently reviewed against the original report.

The dedicated `lean-juhnke.yml` workflow, now retired, reproduced the target check with `scripts/verify_lean_target.py`. Its target receipt does not claim repository-wide verification of unrelated entries. The existing exact diagnostic checker also passed dimensions 3 through 62; the Lean theorem has unbounded dimension and step-count parameters.

## Steinerberger’s quantitative Feldheim-tail conjecture

The [complete Lean disproof](../results/steinerberger-feldheim-tail/LEAN-AUDIT.md)
constructs the probability law with survival function exp(−x−x²/200), identifies
its actual mean and median, and bounds the ratio of the original product-space
events for every positive threshold. Both original existence claims fail.
The four-module closure passed strict compilation, the audit of all 103 owned
declarations (92 theorems and six required endpoints), and stock-kernel replay.
The integrator checked the statement against both original primary sources.
The smoothing, all-epsilon family, strict log-concavity, and rate supplements
remain unformalized. This is one completed existing conjecture entry.

## Complex BSS separation research

[Research receipts and replay instructions](https://github.com/1337isnot1337/solved-conjectures/blob/research/docs/verification.md#complex-bss-separation-research). Check out `research` before running the research scripts.

## Boolean Hamiltonicity research lemmas

[Research receipts and replay instructions](https://github.com/1337isnot1337/solved-conjectures/blob/research/docs/verification.md#boolean-hamiltonicity-research-lemmas). These checks do not resolve Boolean P versus NP.

## Weighted counting for bounded-occurrence 3-CNF (conditional research note)

[Proof scope, research receipts, and verification instructions](https://github.com/1337isnot1337/solved-conjectures/blob/research/docs/verification.md#weighted-counting-for-bounded-occurrence-3-cnf-conditional-research-note). The source theorem dependency and exclusion from solved-conjecture counts are unchanged.

## Steinke–Zakynthinou’s agnostic VC learning conjecture

The [Borel selection supplement](../results/steinke-zakynthinou-agnostic-vc/BOREL-AUDIT.md) is a written proof. Run `python3 results/steinke-zakynthinou-agnostic-vc/verify_borel.py` for finite tests of vote support, loss of shattering after restriction, deletion stability and the sharp prefix examples. The script uses only the standard library. It cannot establish the infinite selection argument.

The dedicated workflow described below also checked the [measurable local reconstruction theorem](../lean/Conjectures/AgnosticVC/LocalReconstructionMeasurable.lean), including the [iid rates for the circle-orbit class](../lean/Conjectures/AgnosticVC/OrbitIidRates.lean).

The [dedicated GitHub Actions workflow](https://github.com/1337isnot1337/solved-conjectures/actions/workflows/lean-agnostic-vc.yml), now retired, ran on proof and verifier changes pushed to or proposed against `main`. To reproduce it locally, run `python3 scripts/verify_agnostic_vc.py --fetch-cache` from the repository root with the pinned toolchain on PATH. The command builds the [combined theorem](../lean/Conjectures/AgnosticVC/Theorem.lean) and the [fixed-pairing theorem](../lean/Conjectures/AgnosticVC/FixedPairing.lean), elaborates the full project import closure with warnings as errors, checks the transitive axioms of its declarations and replays the compiled objects with the pinned Lean checker. The [receipt](../results/steinke-zakynthinou-agnostic-vc/verification.json) records the checks. The [proof supplement](../results/steinke-zakynthinou-agnostic-vc/PROOF.md#4-information-in-the-returned-hypothesis) gives the fixed-pairing argument. The [manuscript](../results/steinke-zakynthinou-agnostic-vc/paper.pdf) gives the original proof and its Lean correspondence. Section 6 proves two obstructions to Borel measurability. Their Lean counterparts were included in the same verification workflow.

## Steinke–Zakynthinou threshold proof

Lean verifies the proper real-threshold case with a Borel output kernel, an information bound of 300 nats using Mathlib KL, and an empirical bound against the full source class, including the threshold at infinity. The [review](../results/steinke-zakynthinou-thresholds/LEAN_REVIEW.md) identifies the exact mathematical and formal statements. The [receipt](../results/steinke-zakynthinou-thresholds/verification.json) distinguishes the kernel replay from the supplementary finite checks. The private-tag constants and the efficient and deterministic variants have separate written proofs.

Gröchenig’s upper-density result is excluded after a [checked earlier resolution](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/bounty-continuation-2026-11-21/grochenig-prior-resolution/). Its independent proof and verification receipts remain in [immutable Git history](https://github.com/1337isnot1337/solved-conjectures/blob/628270dc5e07d7924de265d2ac1beee4b5634b80/docs/verification/lean-grochenig-20261121/receipt.json). The reused KVZ results remain active.

[Home](../README.md) · [Catalogue](../CONTENTS.md) · [Lean status](lean-status.md)

## Chen–Khare–Sahi stable Hall local verification

The twelve new modules and seven reused semiring modules form an exact
nineteen-module closure. All nineteen sources passed strict compilation.
The unchanged modern owned/private audit covers eleven modules; the
unchanged complete audit covers 1,489 declarations, 1,294 theorem declarations, 950 private declarations and all 42 required endpoints. Only `propext`,
`Classical.choice` and `Quot.sound` occur. Stock-kernel replay passed for
this exact frozen nineteen-module closure, including all 41 object parts.
The combined repository gate and hosted validation remain separate pending
checks.

The receipt preserves all source commands, raw strict logs and process metrics,
both current raw audit logs and their revalidated inventories, and the complete
stock-replay log. The frozen inventory includes nineteen sources, 33 modern
object parts and eight legacy public objects, the unchanged verification
helpers, pins, generated audits, gate runner and checker binaries. Legacy
private/server facets are required to be absent.

The ten earlier modern helper records contain source and all output-object
hashes plus imported-object hashes. They do not contain historical compiler,
control or dependency-source hashes; those are not invented. The fresh seven
legacy records and the two final single-module receipts include their recorded
pre/post source, dependency and control checks. The full gate independently
freezes and rechecks the complete current source/object closure.

The earlier sixteen-module compatibility receipt remains a separate
checkpoint. Its strict sources and owned/private audit passed, but its
fresh stock replay remains pending. This nineteen-module replay shares
only seven modules with that closure and does not certify its other nine
modules.

See the [stable-Hall receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-cks-hall-20261121/receipt.json).

## KVZ complete local verification

The full gamma-quotient theorem has an exact 15-module closure. The [receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-kvz-20261121/receipt.json)
records all strict source commands, frozen source and object hashes, the
complete owned/private audit, and stock-kernel replay. All 62 required
endpoints passed. The mathematical scope includes arbitrary real translated
node grids, every determinant order, the positive-integer cutoff, and the
parameter-dependent signature.

Historical Wronskian strict receipts are accompanied by a separately dated
post-build frozen inventory; unavailable pre-build hashes are not claimed.
Other historical records retain their actual source/public-object hash
coverage. The convolution records identify their source, direct dependencies,
and every object part. The complete gate freezes and replays all 45 object
parts. No source-only refresh is relabeled as an object rebuild.

The combined repository gate and hosted verification of this checkpoint
remain separate pending checks.

## Chen–Khare–Sahi compatibility checkpoint

All 16 existing modules passed fresh strict Lean 4.35 compilation with warnings treated as errors. The complete owned/private audit checked 1,454 declarations, including 1,254 theorem declarations, 816 private declarations and all 49 required endpoints. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Independent stock-kernel replay of the revised closure and the combined repository gate remain pending. The README badge remains partial.

[Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-cks-compatibility-20261121/receipt.json) and [complete owned audit](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-cks-compatibility-20261121/audit.log). The current endpoints use the standard monic triangular Macdonald eigenfunctions. Stable Hall orthogonality followed by specialization is being formalized separately. The manuscript's literal truncated finite-variable Hall pairing conflicts with that convention; the [degree-three diagnostic](https://github.com/1337isnot1337/solved-conjectures/issues/201#issuecomment-7065320695) must be reconciled before claiming a full literal-source formalization.

## Chow complete local verification

The unweighted strict strengthening and its weak initial case have a checked 11-module closure. The positive-parameter extension remains written only.
The [receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-chow-20261121/receipt.json) records every strict
source command, all source and object hashes, the complete owned/private
axiom audit, and exact stock-kernel replay. All 48 required endpoints passed.
The source bridge uses actual signed permutations and their descent statistic.
The combined repository gate and hosted verification remain separate.

## Oravcová–Soták local verification checkpoint

All nine new modules passed strict compilation with warnings treated as errors. The exact 28-module project closure passed an all-owned audit of 1239 declarations (1084 theorem declarations and 40 required endpoints) and independent stock-kernel replay. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. The [receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/oravcova-receipt.json) binds the exact project sources and objects, the full declaration audit and the kernel replay. [Source records](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/oravcova-source-evidence.json) cover every new file. The [literal data comparison](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/oravcova-literal-data-comparison.json) independently matches the source certificate tables. `R5`–`R8` remain explicit inputs. The combined package gate and hosted validation are separate.

## Vishnyakova complete local verification

The original sampled-sequence and weighted root-radius theorems have a
checked 17-module closure. The
[receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-vishnyakova-20261121/complete-receipt.json)
records source and object hashes, strict source commands, the complete axiom
audit, and stock-kernel replay. The audit covers all 439 declarations,
including 172 private declarations and all 66 required endpoints.
The independent checker replayed the frozen objects without changes.

This checkpoint proves the complete result-level assertions. The combined
repository gate and hosted verification of this checkpoint remain separate.

## Bernardi–Morales local verification checkpoint

The 13-module closure passed strict compilation with warnings treated as errors, an all-owned audit of 269 declarations (205 theorem declarations and 23 required endpoints), and independent replay by the pinned stock kernel. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. The [receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/bernardi-receipt.json) records exact source/object hashes and toolchain pins; [source records](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/bernardi-source-evidence.json) preserve all 13 strict successes; the [kernel log](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/bernardi-kernel.log) covers the exact local module union. The scope is the full fixed-map tree and fixed-surjection event identities, including their source semantics. The combined repository gate is not claimed by this checkpoint.

## Ekhad–Zeilberger’s most unfair bet conjecture

The partial [Lean scope](../results/ekhad-zeilberger-unfair-bet/FORMALIZATION.md) and [receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/ekhad-zeilberger-unfair-bet/verification/receipt.json) cover the exact finite overlap covariance identity and the unrestricted normalized overlap-score optimization, including equality. The asymptotic probability formula is not part of this Lean closure.

Run `python results/ekhad-zeilberger-unfair-bet/verify.py`. It compares squared asymptotic advantages by integer cross-multiplication for all unordered pairs in the listed alphabet and word-length ranges. The all-length variance bound is in the [proof](../results/ekhad-zeilberger-unfair-bet/PROOF.md).

Run `python results/ekhad-zeilberger-unfair-bet/check_full_alphabet.py` to check the full-alphabet formula independently. It enumerates 120,259 ordered-pair classes up to relabeling, checks the upper bound by integer cross-multiplication and verifies that each maximum is attained for every feasible alphabet size at lengths two through five. The [review](../results/ekhad-zeilberger-unfair-bet/REVIEW.md) covers the argument for all lengths.

## Kauers–Koutschan recurrence conjecture

The [Lean scope and receipts](../results/kauers-koutschan-recurrence/FORMALIZATION.md)
include the complete theorem for the original A189281 permutation count
and both published operators. The current import closure verifies the
signed block formula, Schur moment, final extraction and transfer of the
factorized order-thirteen recurrence to the actual count.

With SymPy 1.14 installed, run `python results/kauers-koutschan-recurrence/verify.py`. The checker substitutes the exact Schur sum into both published operators over a rational polynomial ring, verifies the initial indices separately, and compares the count with all permutations through length eight. [Proof](../results/kauers-koutschan-recurrence/PROOF.md) · [Checker](../results/kauers-koutschan-recurrence/verify.py)

## Circular-index local verification checkpoint

The main circulant theorems and C31/C33 regular examples have a checked 19-module closure. The [receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/circular-receipt.json), [all-owned inventory](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/circular-all-owned-inventory.json), and [raw kernel log](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/circular-kernel.log) record the exact source/object hashes, compiler/checker pins, 171 required theorem endpoints, and replay of only that closure. The receipt distinguishes the individual strict source checks from the subsequent combined audit and replay. It does not attest to the complete shared-package gate or to the nonregular Section 7 certificates.

## Requirements

- Python 3.12, matching CI. The Hadamard audit uses NumPy. The Frankl window enumeration uses NumPy and SciPy. The Chow checks use SymPy 1.14.0.
- A C++20 compiler available as `c++` for distance-graph checks and the lonely-runner spectrum/equality verifiers. Some Python entry points compile and launch C++ programs themselves.
- For formal proofs: Lean and Mathlib pinned in [the shared Lean package](../lean/). Use its `lean-toolchain` and `lake-manifest.json`; do not substitute a different toolchain.

Run commands from the repository root with Python assertions enabled (do not use `python -O`). Keep the whole checkout: some verifiers reuse code in sibling result directories.

The [Hadamard order-2396 replay](../results/hadamard-2396/) compares the C++ output with the archived pairs and runs a separate Python audit.

The partial-result entries contain their replay commands for the [Frankl generator theorems](../results/frankl-generator-families/), [two-speed insertion](../results/lonely-runner-two-insertions/) and [abelian cover certificate and sharpness example](../results/erdos-gyarfas-abelian-covers/). Their current formalized scope and remaining dependencies are recorded in the [Lean status](lean-status.md).

For the unranked [four-port residue theorem](../results/erdos-gyarfas-abelian-covers/FOUR-PORT-RESIDUES.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_four_port_residue_splices.py`. The [audit](../results/erdos-gyarfas-abelian-covers/FOUR-PORT-RESIDUES-AUDIT.md) also links the separate repeated-port peeling proof, which requires no search.

The [port-free Pfaffian audit](../results/erdos-gyarfas-abelian-covers/PORT-FREE-PFAFFIAN-BARRIER-AUDIT.md) records the prior theorem inputs and the supplemental `python3 results/erdos-gyarfas-abelian-covers/verify_port_free_pfaffian_barrier.py` replay.

The [isolated-center tight-cut path](../results/erdos-gyarfas-abelian-covers/ISOLATED-CENTER-DECOMPOSITION-BOUND.md) is a separate unranked theorem: in the stated four-isolated-center case a nontrivial decomposition is a path with a bounded clean interior and order at most 214. See [two-cap classification](../results/erdos-gyarfas-abelian-covers/CLEAN-TWO-CAP-BRACES.md) and [thin-run replay](../results/erdos-gyarfas-abelian-covers/CLEAN-TIGHT-CUT-CHAIN-BOUND.md). No independent review, priority claim, or general resolution. Run `python3 results/erdos-gyarfas-abelian-covers/verify_clean_thin_runs.py` for the finite boundary-transition audit.

The [four-defect allowed-component restriction](../results/erdos-gyarfas-abelian-covers/NO-ADJACENT-UNMARKED-CENTERS.md) excludes adjacent degree-two vertices; the [brace refinement](../results/erdos-gyarfas-abelian-covers/SHARPER-ISOLATED-BRACE-BOUND.md) and [overlap-end obstruction](../results/erdos-gyarfas-abelian-covers/MIXED-OVERLAP-END-OBSTRUCTION.md) give the stated component bound and exclude overlapping terminal stars in the nontrivial path case. Unranked partials, no general resolution or independent mathematical review. Run `python3 results/erdos-gyarfas-abelian-covers/verify_mixed_overlap_end.py` for the finite end-interface replay.

For the unranked mixed-seam Erdős–Gyárfás certificate, run `python3 results/erdos-gyarfas-abelian-covers/verify_ring_window.py`. It cross-checks finite integer interval conditions, not the graph proof or the general conjecture. [Scope and audit](../results/erdos-gyarfas-abelian-covers/RING-WINDOW-AUDIT.md).

For the unranked [saturated-arm interval theorem](../results/erdos-gyarfas-abelian-covers/SATURATED-ARM-CYCLE-INTERVALS.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_saturated_arm_intervals.py`. [Scope and replay](../results/erdos-gyarfas-abelian-covers/SATURATED-ARM-CYCLE-INTERVALS-AUDIT.md).

For the [near-saturation extension](../results/erdos-gyarfas-abelian-covers/NEAR-SATURATED-ARM-DEFECT-INTERVALS.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_near_saturated_intervals.py`.

For the [exterior-return interval](../results/erdos-gyarfas-abelian-covers/EXTERIOR-RETURN-CYCLE-INTERVALS.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_exterior_return_intervals.py`.

For the [short-ear block bounds](../results/erdos-gyarfas-abelian-covers/SHORT-EAR-BLOCK-SEPARATION.md) and [ladder excursion theorem](../results/erdos-gyarfas-abelian-covers/SATURATED-STRIP-RETURN-EXCLUSION.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_short_ear_block_separation.py` and `python3 results/erdos-gyarfas-abelian-covers/verify_saturated_strip_excursions.py`.

The [exterior matching audit](../results/erdos-gyarfas-abelian-covers/EXTERIOR-NORMALIZATION-AUDIT.md) lists the three Python replays for the cycle flip, matching descent, and small-cut prefix certificates. This does not verify the full conjecture.

## Checking marked edges and six-defect blocks

The [written proofs](../results/erdos-gyarfas-abelian-covers/README.md#marked-edges-and-six-defect-blocks) give the hypotheses and reductions. Run these commands from the repository root with assertions enabled. They test the Heawood cases, matching patterns and local seam configurations used in the proofs. They do not verify the general conjecture.

```sh
python3 results/erdos-gyarfas-abelian-covers/verify_disjoint_star_retract.py
python3 results/erdos-gyarfas-abelian-covers/verify_overlapping_star_heawood.py
python3 results/erdos-gyarfas-abelian-covers/check_three_mark_hall_cuts.py
python3 results/erdos-gyarfas-abelian-covers/verify_double_short_heawood.py
python3 results/erdos-gyarfas-abelian-covers/verify_3111_final_module_seams.py
python3 results/erdos-gyarfas-abelian-covers/verify_3111_overlap_seams.py
python3 results/erdos-gyarfas-abelian-covers/verify_21111_heawood.py
python3 results/erdos-gyarfas-abelian-covers/verify_21111_one_double_theta.py
python3 results/erdos-gyarfas-abelian-covers/verify_21111_one_double_triple.py
python3 results/erdos-gyarfas-abelian-covers/verify_21111_separated_decagons.py
python3 results/erdos-gyarfas-abelian-covers/verify_21111_split_seam_trisum.py
```

## Checking cuts, conformal cycles and rails

For the separate [exterior matching criterion](../results/erdos-gyarfas-abelian-covers/EXTERIOR-MATCHING.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_exterior_matching.py` for a finite arithmetic replay. [Scope and audit](../results/erdos-gyarfas-abelian-covers/EXTERIOR-MATCHING-AUDIT.md).

For the unranked [four-edge conformal crossing criterion](../results/erdos-gyarfas-abelian-covers/FOUR-EDGE-CONFORMAL.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_four_edge_conformal.py`. [Scope and audit](../results/erdos-gyarfas-abelian-covers/FOUR-EDGE-CONFORMAL-AUDIT.md).

For the [exact cap transfer](../results/erdos-gyarfas-abelian-covers/CONFORMAL-CAP-TRANSFER.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_two_seam_conformal_transfer.py`. [Transfer scope and audit](../results/erdos-gyarfas-abelian-covers/CONFORMAL-CAP-TRANSFER-AUDIT.md).

For the unranked [Pfaffian edge-avoidance theorem](../results/erdos-gyarfas-abelian-covers/PFAFFIAN-EDGE-AVOIDANCE.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_pfaffian_edge_avoidance.py`. [Scope and audit](../results/erdos-gyarfas-abelian-covers/PFAFFIAN-EDGE-AVOIDANCE-AUDIT.md).

For the unranked [odd-subdivision exterior routes](../results/erdos-gyarfas-abelian-covers/ODD-SUBDIVISION-ROUTES.md) result, run `python3 results/erdos-gyarfas-abelian-covers/verify_odd_subdivision_routes.py`. [Scope and audit](../results/erdos-gyarfas-abelian-covers/ODD-SUBDIVISION-ROUTES-AUDIT.md). For the fourth-layer column capacity replay, run `python3 results/erdos-gyarfas-abelian-covers/verify_layer_four_column_capacity.py`.

For the unranked [four-destination exterior exchange](../results/erdos-gyarfas-abelian-covers/FOUR-DESTINATION-EXCHANGES.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_four_destination_exchanges.py`. [Scope and audit](../results/erdos-gyarfas-abelian-covers/FOUR-DESTINATION-EXCHANGES-AUDIT.md).

For the unranked [two-ear core surgery](../results/erdos-gyarfas-abelian-covers/TWO-EAR-CORE-SURGERY.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_two_ear_core_surgery.py`. [Scope and audit](../results/erdos-gyarfas-abelian-covers/TWO-EAR-CORE-SURGERY-AUDIT.md).

For the Erdős–Gyárfás two-permutation strip theorem run `python3 results/erdos-gyarfas-abelian-covers/verify_repeated_strip_cycles.py`. The [author audit](../results/erdos-gyarfas-abelian-covers/TWO-PERMUTATION-STRIP-AUDIT.md) separates physical replay from the written proof.

For the [Erdős–Gyárfás matching-period obstruction](../results/erdos-gyarfas-abelian-covers/MATCHING-PERIOD-COLLAPSE.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_matching_period_collapse.py`. It replays both period-collapse operations at fixed girth cutoffs; the stated all-cutoff result is written, not finite.

For [full rail strips](../results/erdos-gyarfas-abelian-covers/FULL-RAIL-STRIP-CYCLES.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_full_rail_strip.py`. It checks exact switch lengths, disjointness, and actual rail/rung witnesses; the proof is not computational.

For the [asynchronous rail criteria](../results/erdos-gyarfas-abelian-covers/ASYNCHRONOUS-RAIL-CYCLES.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_asynchronous_rails.py`. It checks edge-color extraction and exact physical cycles with nonaligned rungs.

For the [least conformal cycle ear theorem](../results/erdos-gyarfas-abelian-covers/LEAST-CONFORMAL-CYCLE-EARS.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_conformal_cycle_ears.py`. It checks both physical conformal closings, the short-ear interval, and the five-edge gate conditions.

The [ear supplements audit](../results/erdos-gyarfas-abelian-covers/LEAST-CONFORMAL-EAR-SUPPLEMENTS-AUDIT.md) lists the exact replay commands and their limited scope.

## Analytic proofs without computation

- The [Lonely Runner residue stability proof](../results/lonely-runner-two-insertions/RESIDUE-STABILITY.md) uses logarithmic averaging, elementary sieves and Parseval. The [audit](../results/lonely-runner-two-insertions/RESIDUE-AUDIT.md) checks the order of limits and the use of Ren's local theorem for the finite consequence. This written supplement has no computational or Lean component.

- [Tom–Vailaya’s weighted trace conjecture](../results/tom-vailaya-weighted-trace/PROOF.md): the proof of journal Conjecture 74 is algebraic and does not use the supplementary checker. Run `python3 results/tom-vailaya-weighted-trace/verify.py` to compare independent integer evaluations from forest triples and proper multigraph colorings; see the [source audit](../results/tom-vailaya-weighted-trace/AUDIT.md) and [Lean scope and receipt](../results/tom-vailaya-weighted-trace/FORMALIZATION.md) for the finite-color closure trace, multiplication under endpoint gluing, independence of the weighted path rows, the exact weighted path column identities, symbolic color-basis invertibility, endpoint reflection, and the conditional trace comparison.

- [Nuttall's conjecture](../results/nuttall-cumulants/PROOF.md): Complete proposed proof of Conjecture 1 in §4.5: for each finite order r, every sufficiently high repeated-tail cumulant of the Riemann theta kernel is strictly reverse regular through order r on the entire nonnegative node domain. The separate RH-equivalent Toeplitz positivity problem remains unresolved. [Audit](../results/nuttall-cumulants/AUDIT.md).
- [Coffey–Smith conjecture](../results/coffey-smith/PROOF.md): Complete proposed unconditional disproof of Smith’s named conjunction: if RH holds the dyadic coefficient square mass is O(N^(-1/2) log³ N), so both proposed positive-fraction sets have density zero for 0<ε<1/4; without RH the polynomial upper bound fails. The weaker Coffey upper-bound assertion alone is not refuted. [Audit](../results/coffey-smith/AUDIT.md).
- [Merlini–Sala–Sala conjecture](../results/merlini-sala-sala/PROOF.md): Complete proposed unconditional refutation of the logarithmic and all-ε subpower growth conjecture for the tiny Li term: limsup |λtiny(n)|/n^(1/4)=∞. The authors’ weaker linear stability conjecture is not resolved. [Audit](../results/merlini-sala-sala/AUDIT.md).
- [Wang–Yang's conjecture](../results/wang-yang/PROOF.md): Complete proposed disproof of the author-manuscript Conjecture 1.10: for every fixed coefficient index, the signed forward differences of the Xi coefficients have infinitely many values of each strict sign. Final journal wording has not been checked; the adjacent logarithmic conjecture is separate. [Audit](../results/wang-yang/AUDIT.md).

The [residual matched-core audit](../results/erdos-gyarfas-abelian-covers/RESIDUAL-FOUR-DIVISIBLE-CYCLES-AUDIT.md) records the written cactus classification and explicit three-chain witnesses. No computer search is required by that proof.

[Two-mark determinant condensation](../results/erdos-gyarfas-abelian-covers/TWO-MARK-PORT-FREE-CONDENSATION.md) gives a port-free conformal cycle of length divisible by four at both separate contacts. This is a written unranked partial, not an exact power-of-two theorem and not independently reviewed. The proof uses exact matching overlays and determinant identities, not numerical certification. The [two-chain extension](../results/erdos-gyarfas-abelian-covers/TWO-CHAIN-PORT-FREE-CONDENSATION.md) includes a length-three and length-five pair; the [conditional three-mark theorem](../results/erdos-gyarfas-abelian-covers/THREE-MARK-AFFINE-COMPLETION.md) forces a nonzero third sign interaction under its additional hypotheses.

The [two-mark allowed-component chain](../results/erdos-gyarfas-abelian-covers/UNMARKED-MATCHING-COMPONENT-CHAIN.md), [three-mark planar classification](../results/erdos-gyarfas-abelian-covers/THREE-MARK-PLANAR-COMPONENTS.md), [minimal tight shores](../results/erdos-gyarfas-abelian-covers/MINIMAL-UNMARKED-TIGHT-SHORES.md), and [odd runs](../results/erdos-gyarfas-abelian-covers/ODD-RUNS-IN-UNMARKED-COMPONENTS.md) are written, unranked structural partials. In particular the planar classification forces a 4-, 8-, or 16-cycle except for the two stated allowed components, and nontrivial nonplanar survivors need odd degree-two runs. No independent review, Lean formalization, priority claim, or general resolution. The proofs are structural, with no computer certification premise.

The [conformal-contact audit](../results/erdos-gyarfas-abelian-covers/SIGNED-SUPPRESSION-AUDIT.md) records the signed suppression, planar seam argument, one-chain proof, and attribution. No computer search is required by the proofs.

The [Csordas–Vishnyakova](../results/csordas-vishnyakova/PROOF.md) counterexample uses exact entire-function identities and local-uniform-limit arguments. No computation or Lean proof is required for their written mathematics; the source and review limits are recorded in the respective publication audits.

For the [bounded-defect shore theorem](../results/erdos-gyarfas-abelian-covers/BOUNDED-DEFECT-UNIQUE-SHORES.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_bounded_defect_unique_shores.py`. It checks the six-block residual and expanded exact-length return examples. Compactness and component reduction are written arguments.

The [Dospolova–Germanskov–Zaporozhets disproof](../results/dospolova-germanskov-zaporozhets/PROOF.md) is analytic throughout. The strict Gaussian-range argument applies to every nontrivial Gaussian-bounded compact, including bounded discontinuous processes; Vitale's published normalized intrinsic-volume limit excludes every sequence c^k/k! with positive c. Three [independent reviews](../results/dospolova-germanskov-zaporozhets/ROOT_REVIEW.md) check the separability argument, strictness and normalization. The source audit credits Vitale and Long, and actual image inspection resolved an OCR ambiguity in an earlier inequality. There is no numerical verifier or new workflow step for this proof.


The [Ferreira–Simon stochastic-order proof](../results/ferreira-simon-stochastic/PROOF.md) and [diagonal Mittag–Leffler proof](../results/ferreira-simon-diagonal/PROOF.md) establish their full real-parameter statements by integral identities and pointwise comparisons. Neither depends on numerical tests, finite enumeration or computer algebra. Their separate [stochastic audit](../results/ferreira-simon-stochastic/AUDIT.md) and [diagonal audit](../results/ferreira-simon-diagonal/AUDIT.md) reconstruct the argument and check normalization, domains, strictness and convergence. The diagonal result now has a complete Lean verification; the stochastic-order argument is still presented as a written proof. Source and priority review are documented separately in each package.

For [stretched rails](../results/erdos-gyarfas-abelian-covers/STRETCHED-RAIL-STRIP-CYCLES.md), run `python3 results/erdos-gyarfas-abelian-covers/verify_stretched_rail_strip.py`. The replay checks expanded physical edges, exact lengths and the signed parity distinction; it is not a premise of the proof.

The [Simon stable-infimum proof](../results/simon-stable-infimum/PROOF.md) is also analytic. Its [independent audit](../results/simon-stable-infimum/AUDIT.md) verifies the source normalization, prior Mellin transform, Brownian endpoint, positivity and parameter monotonicity of the logarithmic Lévy kernels, exponential integrability and independent mean-one multiplier. Conditional Jensen gives the full convex order. There is no numerical verifier or workflow test for this argument; the [source audit](../results/simon-stable-infimum/SOURCES.md) documents priority separately.

## Johnson's analytic proof and supplementary checks

The [Johnson proof](../results/johnson-pfaffian/PROOF.md) is a finite algebraic argument valid in every even order. Its use of Johnson's published additive-interval endpoint theorem is explicit. Three [independent mathematical reviews](../results/johnson-pfaffian/ROOT_REVIEW.md) check the complement scaling, cyclic Pfaffian signs, closure under deleting adjacent pairs, uncrossing, and nonnegative mixed-difference reconstruction. The separate [priority audit](../results/johnson-pfaffian/PRIOR_AUDIT.md) compares the exact source statement and seven public archives.

```sh
python3 results/johnson-pfaffian/verify.py
```

The standard-library checker uses exact rational arithmetic for supplementary identity and indexing checks. It explicitly records that finite checks do not prove the universal assertion. No Lean formalization is claimed.

## Matching excess and plane-partition inequalities

Run `python3 results/hartke-stolee-west-yancey-matching-excess/verify.py` for an independent exact finite replay of the graph and digit calculations; the proof does not use that replay.

The [plane-partition polynomial Turán proof](../results/heim-neuhauser-troeger-plane-partition-turan/PROOF.md) and [polynomization proof](../results/heim-neuhauser-plane-partition-polynomization/PROOF.md) do use exact arithmetic certificates. Run the `heim-neuhauser-fourier-certificate.py` and `heim-neuhauser-plane-partition-check.py` programs in the Turán result directory without Python optimization. Their assertions certify the rational parameter boxes and the remaining polynomial coefficient signs, respectively.

The [ordinary D’Arcais root proof](../results/heim-neuhauser-ordinary-darcais-root/PROOF.md) uses its own rational Fourier certificate, small-index integer polynomial check, and C++ GMP check. Run all three commands in the proof, with Python assertions enabled.

The [quantitative Feldheim-tail counterexample](../results/steinerberger-feldheim-tail/PROOF.md) is analytic. It uses two elementary integral bounds and no executable certificate.

Run `python3 results/benfield-lippard-waring-gap-symmetry/check.py` for the two exact Waring-gap symmetry defects. The [parity argument](../results/benfield-lippard-waring-gap-parity/PROOF.md) and the [smaller existential Feldheim-tail inequality](../results/steinerberger-feldheim-tail/LINEAR-EXISTENCE.md) are analytic and use no executable certificate.

The [Feldheim–Feldheim weighted-tail proof](../results/feldheim-weighted-tail/PROOF.md) is analytic. Run `python3 results/burstein-descent-top-shape-wilf/check.py` for literal short Ferrers-board fiber counts; the uniform refutation is analytic and does not depend on enumeration.

Run `python3 results/rossi-permutohedron-roots/check.py` for the 8,000 exact finite signs in Rossi’s characteristic-root proof. The uniform large-index argument and [weighted finite-threshold theorem](../results/feldheim-weighted-tail/FINITE-THRESHOLD.md) are analytic.

Run the exact checkers listed in the [leaf-type](../results/chappelon-ramirez-stamate-leaf-type/) and [Ehrhart](../results/ferroni-higashitani-early-interior-ehrhart/) result packages. Their proofs, and the convex-log-tail rate test, are analytic.

Run `python3 results/fan-tringali-power-monoid-lengths/check.py` and `python3 results/burstein-a218225-enumeration/check.py` for the graph-gadget and generating-tree replays. The [Apéry moment threshold](../results/sokal-apery-moment-threshold/) is proved analytically. The [scoped Lean receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/sokal-apery-moment-threshold/verification/receipt.json) records strict compilation, the all-owned axiom audit, and stock-kernel replay for the six-module partial formalization. [Lean scope](../results/sokal-apery-moment-threshold/FORMALIZATION.md)

The two [shifted-power perturbation](../results/hajdu-sarkozy-shifted-power-perturbations/) and [shifted-product](../results/hajdu-sarkozy-shifted-products/) proofs, and the [distinct D’Arcais-zero theorem](../results/darcais-distinct-right-half-plane-zeros/), are analytic and have no executable dependency.

## Pantone–Bóna asymptotic equivalence

Run `python3 results/pantone-bona-asymptotic/verify.py` for literal small permutation counts and exact tableau branching comparisons. The [proof](../results/pantone-bona-asymptotic/PROOF.md) derives the leading constant analytically; finite enumeration is not part of its argument.

The separate [differential-equation certificate](../results/pantone-bona-asymptotic/ode-proof.md) checks identities of rational functions, not truncated coefficients. Run `python3 results/pantone-bona-asymptotic/certify_ode.py` with SymPy 1.14.0.

## Pantone–Bóna second-largest-terminal asymptotic

Run `python3 results/pantone-bona-second-largest-terminal/verify.py` to compare the exact canonical gap formula with literal pattern filtering. The [proof](../results/pantone-bona-second-largest-terminal/PROOF.md) derives the asymptotic equivalence without the finite enumeration.

The [scoped Lean receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/pantone-bona-second-largest-terminal/verification/receipt.json) records strict compilation, the all-owned axiom audit, and stock-kernel replay. The exact Python checker also passed. [Lean scope](../results/pantone-bona-second-largest-terminal/FORMALIZATION.md)

## Pantone–Bóna third-largest-terminal asymptotic

Run `python3 results/pantone-bona-third-largest-terminal/verify.py` for exact finite checks against literal pattern filtering. The [written proof](../results/pantone-bona-third-largest-terminal/PROOF.md) derives the exact constant from fixed-shape RSK interval symmetry and a shared value band; it does not rely on those checks.

## Pantone–Bóna second-smallest-terminal asymptotic

Run `python3 results/pantone-bona-second-smallest-terminal/verify.py` for exact finite checks against literal pattern filtering. The [written proof](../results/pantone-bona-second-smallest-terminal/PROOF.md) derives the exact constant from the decreasing-band constraint and a uniform tableau-walk estimate; it does not rely on those checks.

## Bétermin FCC/BCC cold spots

The Lean module [`BeterminColdSpots.lean`](../lean/Conjectures/BeterminColdSpots.lean) proves the cold-spot theorem for the checkerboard lattices and their duals in every dimension at least three. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/betermin-fcc-bcc-cold-spots/FORMALIZATION.md). The [all-scale proof](../results/betermin-fcc-bcc-cold-spots/PROOF.md) uses parity projection, Jacobi products and a strict concavity argument. The proof does not depend on numerical testing. Run `python3 results/betermin-fcc-bcc-cold-spots/verify.py` for finite Gaussian comparisons and exact rational distance checks, including the corrected BCC representative.

## Coulangeon–Lazzarini two-shell refutation

The [analytic proof](../results/coulangeon-lazzarini-two-shells/PROOF.md) uses parity cosets and does not rely on computation. Run `python3 results/coulangeon-lazzarini-two-shells/verify.py` to enumerate all three shells of the dimension-ten witness and check their second moments.

## Analytic disproofs with supplementary exact checks

The [Brown–Mol disproof](../results/brown-mol/PROOF.md) establishes an infinite tree counterfamily by an analytic local zero argument. Its checker verifies exact polynomial identities, independently enumerates the connected vertex sets of three small trees, and proves a separate Rouché certificate for a 1001-vertex example. The original infinite-family conclusion is analytic. Its [sharp threshold supplement](../results/brown-mol/THRESHOLD.md) uses an argument-principle proof and exact Bernstein bounds on 100 closed cells.

The Lean module [`KovalevHardyDuality.lean`](../lean/Conjectures/KovalevHardyDuality.lean) proves the disproof of Kovalev’s Conjecture 6.1 in every matrix order at least 500001. The development is part of the `scripts/verify_lean.sh` package gate. The [Kovalev disproof](../results/kovalev-hardy-duality/PROOF.md) uses a supporting functional and analytic expectation bounds for every matrix order in its counterfamily. Its two independently written checkers verify the fixed rational comparisons in the proof, including the positive gap above the conjectured constant. They do not approximate Gaussian integrals or perform a finite-dimensional matrix search.

Lean proves the violation in every matrix order at least 500001, for the norms of the source and with no assumed theorem. [Lean scope](../results/kovalev-hardy-duality/FORMALIZATION.md).

```bash
python3 results/brown-mol/check.py
python3 -I -B results/brown-mol/threshold.py
python3 -I -B results/brown-mol/test_threshold.py
python3 results/kovalev-hardy-duality/verify.py
python3 results/kovalev-hardy-duality/review_constants.py
```

These scripts use only the Python standard library and exact integer or rational arithmetic. See the [Lean status table](lean-status.md) for the scope of each formalization.

## Pereira–Plosker and exact countable catalysts

The Lean module [`PereiraPloskerTrumping.lean`](../lean/Conjectures/PereiraPloskerTrumping.lean) and its submodules prove the multiplier and catalyst criteria, the counterexamples and the Dini case. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/pereira-plosker-trumping/FORMALIZATION.md). The [proof](../results/pereira-plosker-trumping/PROOF.md) and [boundary analysis](../results/pereira-plosker-trumping/) are analytic. The [exact check](../results/pereira-plosker-trumping/check.py) covers six signed blocks and 65 rounded catalyst coefficients. It uses the Python standard library. The [audit](../results/pereira-plosker-trumping/audit.md) explains what remains outside those computations.

```bash
python3 results/pereira-plosker-trumping/check.py
```

## Rivero's tail-equivalence conjecture

The Lean module [`RiveroTailOscillation.lean`](../lean/Conjectures/RiveroTailOscillation.lean) and its submodules disprove the conjecture for a compound Poisson process. See the [formalization scope](../results/rivero-tail-equivalence/FORMALIZATION.md). The [profile argument](../results/rivero-tail-equivalence/proof.md) and [occupation estimate](../results/rivero-tail-equivalence/comparison.md) are analytic. The [standard-library check](../results/rivero-tail-equivalence/check.py) uses rational bounds to check the constants in (2) and (7), including the separated limits at offsets −1 and 1. The [audit](../results/rivero-tail-equivalence/audit.md) records the source scope and verification limits.

```bash
python3 results/rivero-tail-equivalence/check.py
```

## Computer-assisted proof of Roos–Seiringer's conjecture

The [Roos–Seiringer package](../results/roos-seiringer-kernel/) proves positivity of the radial Dirichlet kernel on the whole positive real axis, together with its continuous value at zero. Analytic arguments cover arguments at most one and at least forty. On the intervening interval, an analytic derivative bound transfers each exact midpoint enclosure to a whole closed interval.

```bash
python3 results/roos-seiringer-kernel/verify.py
```

The standard-library verifier uses only integers and rational numbers. It retains 160 series terms, encloses pi by signed Machin-series remainders, rounds every operation outward at 384 binary fractional bits, and adds the proved full series-tail allowance. The 184 successful closed intervals cover exactly [1,40], including shared endpoints. Independent full replays reproduce 367 evaluations, maximum subdivision depth eleven, the strictly positive margin in the [proof](../results/roos-seiringer-kernel/PROOF.md), and the [recorded output](../results/roos-seiringer-kernel/check-output.json). The computation is essential, not a finite sample of kernel values. Both [mathematical](../results/roos-seiringer-kernel/ALGEBRA_REVIEW.md) and [root](../results/roos-seiringer-kernel/ROOT_REVIEW.md) reviews passed; no Lean verification is claimed.

## Computer-assisted proof of Lyon's conjecture

The [Lyon package](../results/lyon-gamma-median/) proves the monotonicity assertion on the entire positive half-line. Its exact certificate is an essential part of the proof. Analytic bounds cover the two tails; the [written interval criterion](../results/lyon-gamma-median/PROOF.md) uses known convexity of the gamma median to extend each certified inequality throughout a real cell.

```bash
python3 results/lyon-gamma-median/verify.py
```

The standard-library verifier independently checks 4258 rational median brackets and 4256 cells covering exactly the interval from one tenth to seven. Every sign assertion uses 128-bit-scaled integer intervals with outward rounding, convergent series and explicit signed remainder bounds. The JSON data are proposed brackets, not trusted quantile values. Both independent full replays passed with minimum margin 38316221661991044002598352939471477 divided by 2^128. Typical replay time is one to two minutes. The package has no Lean formalization; the unformalized marker does not erase the essential role of the exact certificate.

## Exact parking-function excedance counterexample

Run `python3 results/alexandersson-parking-excedance/verify.py`. The script checks two exact enumerations through length 17, direct word enumeration through length 6, and the negative Laguerre expression at −1/5. The [proof](../results/alexandersson-parking-excedance/PROOF.md) explains why this refutes the named conjecture. All computations in the Python check are exact. The [Lean receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/alexandersson-parking-excedance/verification/receipt.json) records strict compilation, the all-owned axiom audit, and stock-kernel replay for the five-module closure. [Lean scope](../results/alexandersson-parking-excedance/FORMALIZATION.md)

## Computational checks

The [Claesson–Dukes–Steingrímsson stack-sorting proof](../results/claesson-dukes-steingrimsson-stack-sorting/PROOF.md) uses an exhaustive count of eleven marked values. Run `pwsh -NoProfile -File results/claesson-dukes-steingrimsson-stack-sorting/verify.ps1` from the repository root with PowerShell 7, Python 3 and Node.js. The replay regenerates the integer coefficient table, checks the rational polynomial identity and boundary orders, and directly enumerates the three smallest orders.

[Chaudhary–Khmiri–Mazhouda counterexample](../results/chaudhary-khmiri-mazhouda/PROOF.md): the exact interval certificate uses only Python's standard library. Run:

```sh
python3 results/chaudhary-khmiri-mazhouda/verify.py
```

The certificate proves the real-part difference is less than −3/2. [Review and replay](../results/chaudhary-khmiri-mazhouda/AUDIT.md).

The [Cardon et al. disproof](../results/cardon-zero-sector/PROOF.md) uses a symbolic discriminant and an exact rational witness, replayed with Python Fraction. The [Rowland–Sistos Barrón disproof under the quasipolynomial interpretation](../docs/rank-six-power-ranks/PROOF.md) has an all-exponent symbolic proof; its supplementary verifier checks exact coefficient degrees and independent modular recurrence ranks. These are not Lean checks.

```bash
python3 results/cardon-zero-sector/verify.py
python3 docs/rank-six-power-ranks/verify.py --max-exponent 100
```

The [dual Chow counterexample](../results/caiolo-ferroni-hoster/PROOF.md) uses two exact recursions and a symbolic discriminant sign certificate for all prime powers q ≥ 17. The [Ehrhart counterexample](../results/hkm-ehrhart/PROOF.md) uses integer lattice-point counts, exact polynomial interpolation, a rational Descartes certificate, and a negative Wronskian. Both were replayed on 2026-11-24; these are not Lean checks.

```bash
python3 -m pip install sympy==1.14.0
python3 results/caiolo-ferroni-hoster/verify_counterexample.py
python3 results/caiolo-ferroni-hoster/verify_ranks.py
python3 results/hkm-ehrhart/verify.py
```

The [Chen–Khare–Sahi proof](../results/chen-khare-sahi-macdonald/PROOF.md) reduces every degree-six Muirhead-semiring representation to 38 displayed products and seven pure monomials. An exact rational functional is nonnegative on all of them and negative on the specified normalized Macdonald difference. This exhaustive reduction proves nonmembership in the full semiring. The [independent reviews](../results/chen-khare-sahi-macdonald/ROOT_REVIEW.md) also verify the rectangular-translate and continuous-parameter families.

```bash
python3 results/chen-khare-sahi-macdonald/verify.py
python3 results/chen-khare-sahi-macdonald/independent_cone_check.py
python3 results/chen-khare-sahi-macdonald/independent_orthogonality_check.py
```

All three scripts use only exact integers and fractions from the Python standard library. The main verifier checks the full cone, cleared-denominator Macdonald difference equations, and exact normalized separator value. The other scripts independently regenerate the cone values and derive both polynomials from the Hall inner product on all eleven partitions of six before specialization to three variables. Numerical linear programming was used only during discovery and is not a proof premise.


The [Jack semiring proof](../results/chen-khare-sahi-jack/PROOF.md) uses the column-Schur coefficient. One exact checker constructs both Jack polynomials by their differential equation. The other constructs them from the Jack inner product and checks a second separator on all 77 degree-five products. Both use the Python standard library. The formal counterexample also replays in the pinned Lean kernel. Its rational certificates cover all nineteen source partitions through degree five. [Written review](../results/chen-khare-sahi-jack/REVIEW.md) · [Lean replay and exact scope](../results/chen-khare-sahi-jack/SOURCE_BRIDGE.md)

```bash
python3 results/chen-khare-sahi-jack/verify.py
python3 results/chen-khare-sahi-jack/independent_gram_check.py
python3 results/chen-khare-sahi-jack/lean_certificate.py
```

The Lean module [`SimonTricomiWronskian.lean`](../lean/Conjectures/SimonTricomiWronskian.lean) proves Simon’s Tricomi determinant conjecture and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/simon-tricomi-wronskian/FORMALIZATION.md). The [proof of Simon's Tricomi determinant conjecture](../results/simon-tricomi-wronskian/PROOF.md) is analytic. The [exact regression](../results/simon-tricomi-wronskian/check_identity.py) checks the differentiated determinant identity on 78 rational arrays through order six. The [self-audit](../results/simon-tricomi-wronskian/audit.md) explains the two shifts of the moment index and the boundary cases.

```bash
python3 results/simon-tricomi-wronskian/check_identity.py
```

The Lean module [`FerreiraSimonBetaPrime.lean`](../lean/Conjectures/FerreiraSimonBetaPrime.lean) proves the whole theorem by a different route. [Lean scope](../results/ferreira-simon-beta-prime/FORMALIZATION.md). The [Ferreira–Simon beta-prime proof](../results/ferreira-simon-beta-prime/PROOF.md) is a complete analytic Mellin-transform argument for the full parameter range. Its [two](../results/ferreira-simon-beta-prime/ALGEBRA_REVIEW.md) [independent reviews](../results/ferreira-simon-beta-prime/ROOT_REVIEW.md) check the normalization, domains, positive-series interchanges, and uniqueness step. The standard-library script checks 18 exact identities in formal parameters; these are supplementary algebra checks, not a finite-parameter proof.

```bash
python3 results/ferreira-simon-beta-prime/verify.py
```


The [Han–Sabag–Kostina–Hassibi checker](../results/han-sabag-kostina-hassibi/verify.py) performs 16 exact rational and symbolic checks of the feasible Lyapunov solution, all four sparse power thresholds, the strict objective gap, the determinant factorization and the open family. SymPy supplies only symbolic identity checks. The [written proof](../results/han-sabag-kostina-hassibi/PROOF.md) supplies the exhaustive classification and full disproof.

```bash
python3 results/han-sabag-kostina-hassibi/verify.py
```





The [López Pouso–Segura node disproof](../results/lopez-pouso-segura-quadrature/PROOF.md) has an exact rational comparison at the two-point Gauss–Legendre rule and an all-large-even-degree argument from the Legendre differential equation. The [independent audit](../results/lopez-pouso-segura-quadrature/AUDIT.md) reconstructs the perturbation coefficients, the central normalization, the Gaussian weight conversion and the strictly positive fourth-order term, with analytic remainder justification. Symbolic consistency checks supplement the written proof; no finite root screen or Lean formalization is used.

The [Vishnyakova checker](../results/vishnyakova-root-radius/verify.py) uses SymPy for 73 exact algebraic checks of the generating recurrence, reflection, finite Vandermonde identity, tridiagonal characteristic polynomials, matrix quadratic estimate, reciprocal-segment crossing, and sharpness witness. The [written proof](../results/vishnyakova-root-radius/PROOF.md) covers every degree, every positive weight, and arbitrary independent parameters. The finite checks diagnose algebra and transcription errors; they are not the unrestricted proof.

```sh
python3 results/vishnyakova-root-radius/verify.py
```

The [Novelli–Thibon checker](../results/novelli-thibon/verify.py) independently converts permutation fundamental expansions to Schur coefficients using Kostka numbers. It checks all first-moment identities for 209 partition pairs and all 135 hook coefficients through size six, and exactly matches the source's printed polynomial. These finite checks verify conventions; the [written proof](../results/novelli-thibon/PROOF.md) establishes both identities for every size. The script uses only the Python standard library.

```bash
python3 results/novelli-thibon/verify.py
```

The [López Pouso–Segura checker](../results/lopez-pouso-segura-bessel/verify.py) checks exact polynomial and rational identities used by the analytic proof, with the square of pi treated as a formal variable. The full all-index signs, strict monotonicity, and limits follow from the [written argument](../results/lopez-pouso-segura-bessel/PROOF.md), which has two independent internal reviews. The checker uses only the Python standard library and performs no floating-point root screen.

```bash
python3 results/lopez-pouso-segura-bessel/verify.py
```

The Lean module [`McCreaSingleCrossover.lean`](../lean/Conjectures/McCreaSingleCrossover.lean) proves McCrea’s Conjecture 9.2 for every modulus at least three. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/mccrea-single-crossover/FORMALIZATION.md). The [McCrea checker](../results/mccrea-single-crossover/verify.py) independently enumerates profile words and checks both generating-function rewrites and mean values. It uses only the Python standard library; the full parameter claim is proved in the accompanying note.

```bash
python3 results/mccrea-single-crossover/verify.py
```

The [Chen–Kitaev–Zhang verifier](../results/chen-kitaev-zhang-records/verify.py) checks exact polynomial identities, regenerates the sixteen certificates in the credited tail argument, and checks the class conventions by enumerating separable permutations through length eight. The new result is the full written all-length proof. The [Zhu verifier](../results/zhu-jacobi-stirling/verify.py) independently constructs sparse integer polynomials from the original recurrence and expands the complete determinant by permutations. It verifies the disproof identity, including its negative coefficient. Both scripts use only the standard library.

```bash
python3 results/chen-kitaev-zhang-records/verify.py
python3 results/zhu-jacobi-stirling/verify.py
```

The Fang–Zhang–Zhao infinite-log-convexity and Sun–Zhao iterated-ratio disproofs were already public before this campaign. Their duplicate result packages and computational workflow entries have been removed. The [priority correction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/campaign-20261121/PRIOR_RESOLUTION_CORRECTION.md) links the immutable prior proofs. Existing unique Lean modules are preserved, with their exact previously checked scope in [Lean status](lean-checkpoints-1.md#formalizations-of-previously-resolved-results). The separate prior Sturm reproof remains only as [credited research](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/fang-zhang-zhao-sturm/).

These are the commands in [the verification workflow](../.github/workflows/verify.yml). They include finite tests, exact certificates, and exhaustive searches; their mathematical roles are explained in the corresponding proof notes. A passing computation is not a claim that a full theorem has been formalized.

Every push to `main` or `research` that touches these inputs, a nightly run on `main` and every manual run execute all the steps. A newer push cancels a superseded run on the same branch. A pull request runs only the steps its change can affect, as chosen by [`scripts/select_verify_steps.py`](../scripts/select_verify_steps.py). A step's inputs are the result packages and files its commands name, with the files those packages name. A pull request also runs the earlier steps that install or pin a module the selected code imports, and every step it inserts. A change to an existing step, the workflow's job settings, the selector or a script that a step reads runs every step. Run `python3 scripts/select_verify_steps.py --list` to see each step's inputs.

The older Karp–Vishnyakova–Zhang Bessel-ratio unimodality package was withdrawn after [a complete earlier analytic proof](https://github.com/the-omega-institute/trureturing/issues/25199) was found. Its duplicate verifier and workflow step are removed. The [priority correction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/kvz-bessel-unimodality/PRIOR_RESOLUTION_CORRECTION.md) preserves the exact domain comparison and historical proof links.

The [Wright verifier](../results/ferreira-simon-wright/verify.py) checks
the general curvature identity as an exact polynomial in three variables,
its two parameter-polynomial specializations, and the displayed derivative
values. The [analytic proof](../results/ferreira-simon-wright/PROOF.md) supplies
the uniform convergence and whole intervals of counterexamples.

The [Wright Lean module](../lean/Conjectures/FerreiraSimonWright.lean) now proves
the original universal conjecture false through its continuous beta-zero
family, directly from the infinite series. Strict compilation, the full
owned-declaration axiom audit, and stock-kernel replay passed; the
[receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-wright-20261121/wright-receipt.json) records the
exact source, objects, compiler, audit, and replay. The written positive-beta
refinements are not formalized, and the combined repository gate is pending.

The [gamma-quotient verifier](../results/kvz-gamma-quotient/verify.py)
uses exact rational arithmetic for 115 checks of half-integer determinant
signs, integer rank cutoffs, and gamma-moment normalization. The complete
all-order result follows from the [integral proof](../results/kvz-gamma-quotient/PROOF.md),
not from these finite diagnostics.

The [Fuss–Catalan verifier](../results/alexandersson-fuss-catalan/verify.py)
enumerates small paths directly to check the north/east convention and
both marked factors against the classical formula. Its all-parameter
real-rootedness proof is written separately and uses no numerical roots.

The workflow also regenerates the two compact CUT certificate sources with
`results/cut-arithmetic-periodicity/generate_weight_certificates.py` into a
temporary directory and compares them byte for byte with the checked-in files.
Generation alone does not check a proof. The accepted Lean workflow checks the
finite tables, their collision and lower-option interpretation, and both actual
recursive-game identities through `CutPeriodWeightTheorem`.

```bash
python3 -m pip install sympy==1.14.0
python3 results/ferreira-simon-wright/verify.py
python3 results/kvz-gamma-quotient/verify.py
python3 results/alexandersson-fuss-catalan/verify.py
python3 results/sagan-swanson-normality/verify_model.py
python3 results/bernardi-morales-delta/verify.py
python3 results/bernardi-morales-delta/verify_events.py
python3 results/gilmore-crossing-nesting/verify.py
python3 results/chow-conjecture/verify.py
python3 results/erdos-granville-pomerance-spiro/verify.py
python3 results/hornak-wozniak/verify.py
python3 results/sonntag-teichert/verify.py
python3 docs/nss/sanity_check.py --output /tmp/nss-sanity-results.json
python3 results/l-solitaire-limit-shapes/verify.py
python3 results/pham-denominator-degree/verify.py
python3 results/pham-denominator-degree/verify.py --dual --brute-depth 13
(cd results/pham-denominator-degree && python3 -m unittest discover -s tests -v)
python3 results/graffiti-pc-318/verify.py
python3 results/li-coefficient-sign/verify.py
python3 results/li-coefficient-sign/independent_check.py
python3 results/batista-egyptian-fractions/verify.py
python3 results/erdos-607-line-sizes/verify.py
python3 results/rectangle-partition-asymptotics/verify.py
python3 results/spivey-multiplayer-war/verify.py
python3 results/cut-family-b/verify.py
python3 results/cut-arithmetic-periodicity/verify.py
c++ -std=c++20 -O3 results/distance-graph-densities/verify.cpp -o /tmp/verify-distance-graphs
/tmp/verify-distance-graphs
python3 results/distance-graph-densities/counterexample.py
python3 results/oravcova-sotak/verify.py
python3 results/babai-spectrum-paths/verify.py
python3 results/two-difference-motzkin/verify.py
python3 results/symmetric-four-point-density/verify.py
python3 results/nonmixed-gap-packing/verify.py
python3 results/haralambis-three-differences/verify.py
python3 results/circular-index-upper-half-circulants/verify.py
python3 results/circular-index-upper-half-circulants/verify_part2.py
python3 results/circular-index-upper-half-delta-2-mod-4/verify.py
python3 results/circular-index-upper-half-delta-3-mod-4/verify.py
python3 results/five-speed-spectrum/verify.py
python3 results/tight-six-speeds/verify.py
python3 results/six-speed-spectrum/test_fields.py
python3 results/six-speed-spectrum/verify.py
python3 results/tight-seven-speeds/verify.py
python3 results/tight-eight-speeds/verify.py
python3 results/eight-speed-spectrum/verify.py
python3 results/seven-speed-spectrum/verify.py
python3 results/tight-eleven-to-fourteen/verify.py
python3 results/currie-conjecture-19/verify.py
python3 results/tight-nine-speeds/verify.py
python3 results/zhang-deletion-values/verify.py
python3 results/shifted-lonely-runner-counterexamples/verify.py --quick
python3 results/circular-index-complete-minus-edge/verify.py
python3 results/circular-index-complete-minus-edges/verify.py
python3 results/circular-index-complete-minus-edges/verify_seq.py
python3 results/wild-number-complete-graphs/verify.py
```

The latest workflow is the executable reference when new checks are added.
Give each new step the scope condition `if: ${{ !contains(steps.scope.outputs.skip, ',vNNN,') }}`
under its name, with an unused key; `python3 scripts/select_verify_steps.py --list`
names the next free one. A step without a key runs on every pull request.

## Circulants in the upper half of the circular chromatic index

Run `python3 results/circular-index-upper-half-circulants/verify.py` and `python3 results/circular-index-upper-half-circulants/verify_part2.py` with assertions enabled. The first standard-library script checks the `(2n,3)`-edge-colourings of Theorem 1 for `g = 2..30` (partition into classes, matchings, the window condition per vertex and per window, `α' = (n-1)/2` and `|E|/α' = 2n/3`), the vertex connectivity `4g` for `g <= 8` with its own max-flow routine, and the `(75,4)`-edge-colouring and connectivity of Theorem 2. The second rebuilds every certificate of Section 7 from `data/part2_certificates.json` and checks that it is a perfect colouring of a simple graph with the stated `Δ` and `χ'_c`, and the connectivity of the regular circulants. The scripts in `review/` (which need `networkx`) and in `search/` (most need `python-sat`) are not run by CI. The [Lean proof](../results/circular-index-upper-half-circulants/FORMALIZATION.md) covers the main theorems and all 17 stored nonregular examples.

## Graphs with circular chromatic index in the upper half for Δ ≡ 2 mod 4

Run `python3 results/circular-index-upper-half-delta-2-mod-4/verify.py` with assertions enabled. The standard-library script builds the base matchings of Section 3 for `6 <= g <= 60` (the `g = 6` base from `certificates.json`), checks their lengths, the partition of the circulant into `2n` classes, the windows of the base colouring and the two insertion blocks, and then checks for both final graphs simplicity, `Δ`, the `(p,3)`-colouring per vertex from the definition and `|E|/((n-1)/2) = p/3 = Δ+2/3`. Part 2 rechecks the `(3n-1,3)`-colourings of `K_n-tK_2` for `n = 11, 15, 19, 23, 27`, and five negative controls must be rejected. The referee scripts in `review/` are not run by CI; `indep_check.py` and `mut_test.py` need `numpy` and `networkx`. The [Lean proof](../results/circular-index-upper-half-delta-2-mod-4/FORMALIZATION.md) covers the infinite one- and two-block families and the explicit degree-21 example.

## Graphs with circular chromatic index in the upper half for Δ ≡ 3 mod 4

Run `python3 results/circular-index-upper-half-delta-3-mod-4/verify.py` with assertions enabled. The standard-library script builds the base matchings and the three insertion blocks of Sections 4 and 5 for `15 <= g <= 60` and checks the claimed lengths. For each graph it checks that the base matchings are perfect on `W_0`, `W_1` with `2g` distinct lengths, that every block class is a matching on the vertex set it copies, simplicity, that the graph contains `C_n(S)`, `Δ = 4g+3`, `|E| = 2gn+9g`, the `(2n+9,3)`-colouring per vertex from the definition and `|E|/((n-1)/2) = p/3 = Δ+2/3`. It runs the same checks on the nine certificates of Proposition B (`6 <= g <= 14`) from `certificates.json`, and six negative controls must be rejected. The independent re-check `indep_check.py` and the referee scripts in `review/` use only the standard library but are not run by CI. The [Lean proof](../results/circular-index-upper-half-delta-3-mod-4/FORMALIZATION.md) covers the uniform construction, all nine finite witnesses and the small forward-insertion exclusions.

## Jalan–Moshkovitz’s constant-bias problem

Run `python3 -I -O -B results/jalan-moshkovitz-abelian-bias/check_construction.py` to test the scalar lists, mixed-radix phases, group coordinates, quotient packing and local expansion estimates. Run `python3 -I -O -B results/jalan-moshkovitz-abelian-bias/check_walk.py` to check the schedule, register images, trace identities, word recovery and collision conditions. These are finite tests. The [Lean modules](../lean/Conjectures/JalanMoshkovitzAbelianBias.lean) prove the constant-bias existence theorem, the $`G^n`$ corollary, the generating property and the logarithmic lower bound unconditionally, plus selected amplification lemmas; see the [formalization scope](../results/jalan-moshkovitz-abelian-bias/FORMALIZATION.md), [construction](../results/jalan-moshkovitz-abelian-bias/construction.md), [amplification proof](../results/jalan-moshkovitz-abelian-bias/amplification.md) and [author audit](../results/jalan-moshkovitz-abelian-bias/REVIEW.md).

## Expanding generators for arbitrary permutation groups

Run `python3 -I -O -B results/permutation-group-expanders/check.py` to test recovery of Johnson coordinates, orbit growth, dependent simple factors and the spectral effect of removing repetitions. Run `python3 -I -O -B results/permutation-group-expanders/check_accuracy.py` to test word collisions, inversion weights and rational trace estimates. The [Lean modules](../lean/Conjectures/PermExpandersMain.lean) prove the linear-size constant-gap and prescribed-bias set theorems conditionally on explicit published hypotheses, together with unconditional proofs of the Gabber–Galil bound, cyclic-product bias and the $`\lfloor n/2\rfloor`$ lower bound; see the [formalization scope](../results/permutation-group-expanders/FORMALIZATION.md), [construction](../results/permutation-group-expanders/), [prescribed-accuracy proof](../results/permutation-group-expanders/accuracy.md) and [author audit](../results/permutation-group-expanders/REVIEW.md). These tests cover small examples.

## Eriksson’s dimension-free Bapat–Gurvits stability question

The Lean module [`BapatGurvitsStability.lean`](../lean/Conjectures/BapatGurvitsStability.lean) and its submodules prove the mixed-discriminant bound and the permanent bound. See the [formalization scope](../results/bapat-gurvits-stability/FORMALIZATION.md). Run `python3 -I -B results/bapat-gurvits-stability/check_stability.py` from the repository root. The script uses the standard library. It checks the trace identities, rescalings and constants, computes mixed discriminants of complex Hermitian tuples by inclusion-exclusion, and tests elementary symmetric examples. The [proof](../results/bapat-gurvits-stability/stability.md) works in all dimensions and is independent of the examples. See the [source and proof audit](../results/bapat-gurvits-stability/AUDIT.md).

## Searles’ Fibonacci conjecture

Read the [proof](../results/searles-counterexample/PROOF.md) and [review](../results/searles-counterexample/PUBLICATION-REVIEW.md). Run `python3 -I -B results/searles-counterexample/verify.py` to check the translated adjacencies and 35 flipped orders. Then run `python3 -I -B results/searles-counterexample/check_walls.py` to check 3280 oriented comparisons at each of the 35 wall points. Both scripts require assertions enabled and use the [same witness table](../results/searles-counterexample/witnesses.csv). The facet theorem is proved in [`SearlesFacets.lean`](../lean/Conjectures/SearlesFacets.lean), part of the `scripts/verify_lean.sh` package gate.

## Saxton–Yu’s permanent conjecture

Read the [proof](../results/saxton-yu/PROOF.md) and [source and proof audit](../results/saxton-yu/AUDIT.md). Run `python3 -I -B results/saxton-yu/check.py` with assertions enabled. The standard-library script checks squarefree coefficients, the logarithmic wedge test in strict cases and sharp covers through dimension 12. The written proof has an [internal review by a second AI worker](https://github.com/1337isnot1337/solved-conjectures/pull/2439#issuecomment-7718608657). No external refereeing. The [Lean proof](verification/shared-lean-20261218.md#saxtonmain) proves the weighted statement and its matrix and cover consequences by a separate algebraic argument.

## Perron root of permanental compounds

The [finite-tape algorithm](../lean/Conjectures/CompoundTraceFpras.lean) includes a matching sampler, exact zero detection and a polynomial bound on binary and indexed operations for every tape. The shared check runs through `scripts/verify_lean.sh`. See the [proof and checks](../results/perron-root-permanental-compounds/README.md).

Run `python3 results/perron-root-permanental-compounds/verify.py` with assertions enabled. It uses only the Python standard library and checks 126 exact cyclic-permanent identities, 81 Newton inequalities and 2,048 support/zero-root comparisons. These finite checks validate the reduction formulas. The [written proof](../results/perron-root-permanental-compounds/proof.md) cites Gurvits’s theorem and the Jerrum–Sinclair–Vigoda theorem. The [earlier Lean reduction](../lean/Conjectures/CompoundTraceMain.lean) assumes accuracy of the permanent calls. The [full algorithm](../results/perron-root-permanental-compounds/README.md#lean-verification) supplies the matching sampler and proves a polynomial bound on binary and indexed operations for every tape.

## Malek's conjecture

Run `python3 results/malek-subpermanent/verify.py` with assertions enabled. The standard-library checker verifies the exact scalar upper constants, the two expansions used to compute them, the positive cubic certificate, the all-order shifted polynomial, and the remaining small-degree coefficient. These are algebraic checks of the [written proof](../results/malek-subpermanent/proof.md), not a finite matrix search. The unbounded statement rests on the analytic argument and its cited inputs. Two internal review receipts and a bounded source audit accompany it. A [Lean proof](../lean/Conjectures/MalekSlice.lean) checks the scalar estimates.

## Currie's complexity 2n+1 conjecture

Run `python3 results/currie-conjecture-19/verify.py` with assertions enabled. The standard-library script checks the morphism identities of the reduction, exact factor sets of the fixed point, the hypotheses of the insertion lemmas and the short bispecial factors, and the critical-exponent inequality for the 72 families by exact arithmetic in `Q(λ)`. As cross-checks it compares the bispecial factors with an exhaustive enumeration up to length 300, checks the complexity `2n+1` up to length 300 for all twenty words, and searches long prefixes for repetitions. It takes about 15 to 50 seconds. The standard-library scripts in `review/` are the independent referee pass's checks and are not run by CI. The [written proof](../results/currie-conjecture-19/PROOF.md) covers all lengths; no Lean verification is included.

## Pula–Song–Wanless conjecture

Run `python3 results/pula-song-wanless/verify.py` with assertions enabled and SymPy 1.14.0 installed. The script audits generic derivative/crossing identities, 72 coefficient ODE/variance cases, 48 direct permanent counts and 42 exact barycenter inequalities. The full proof, including the real-rooted-minor reduction repair and independent uniqueness argument, is [written separately](../results/pula-song-wanless/proof.md). These finite checks do not establish the unbounded statement on their own. No Lean verification is included.

## Mazák–Zrubák complete graphs minus an edge

The [Lean formalization](../results/circular-index-complete-minus-edge/FORMALIZATION.md) proves the conjecture in full. Run `python3 results/circular-index-complete-minus-edge/verify.py` with assertions enabled. The standard-library script enumerates the 2160 proper 5-edge-colourings of `K_5-e`, checks Lemmas 2, 3, 4 and 5(1) on the 180 with acyclic digraph, and shows that no edge ordering with the properties of Lemma 3 exists for `d=6`. The optional `verify_sat.py` and `review/sat_levels.py` check `d=6` directly from the definition, need `python-sat`, and are not run by CI; the other `review/` scripts are the referee pass's independent checks. The [written proof](../results/circular-index-complete-minus-edge/PROOF.md) covers every even `d >= 6`; no script completed `d=8`. The [scoped Lean receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/circular-index-complete-minus-edge/verification/steps-1-3/receipt.json) covers Steps 1–3. The [Step 4 receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/circular-index-complete-minus-edge/verification/step-four/receipt.json) covers actual run rigidity. The [paired-column receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/circular-index-complete-minus-edge/verification/paired-columns/receipt.json) checks the first two Step 5 assertions. The [occurrence-interval receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/circular-index-complete-minus-edge/verification/actual-table/receipt.json) checks the third. The final module [`CircularCompleteMinusEdgeIndex.lean`](../lean/Conjectures/CircularCompleteMinusEdgeIndex.lean) proves Steps 6–8 and the equality. The receipts do not cover it.

## Circular chromatic index of complete graphs minus a few edges

Run `python3 results/circular-index-complete-minus-edges/verify.py` and `python3 results/circular-index-complete-minus-edges/verify_seq.py` with assertions enabled. The first standard-library script checks the 32 explicit `(p,q)`-edge-colourings of `K_n-F` in `colourings.json` from the definition and prints the matching lower bound `N/m`. The second searches exhaustively for perfect sequencings of `K_5-e`, `K_7-e`, `K_9-e`, `K_7-P_3` and `K_7-2K_2` and checks Lemmas A2 to A4 and the class counts of A5 on those of `K_5-e`; it takes about 25 seconds. The optional `verify_sat.py` and `drat/mkproof.py` need `python-sat` and are not run by CI, nor are the referee scripts in `review/`. The [written proof](../results/circular-index-complete-minus-edges/PROOF.md) of Theorem A covers every odd `n >= 7`; the exact values for small `n` also rest on exhaustive searches and SAT runs. No Lean verification is included.

## Wild number of complete graphs at orders 37 and 38

Use Python 3.12+, Git, tar and a C++20 compiler with 128-bit integers and the undefined-behaviour sanitizer. The four wild-number checks below can use the same clone of the external counting dependency.

```sh
git clone --no-checkout https://github.com/NOELOO6/wild-number.git wild-number
python3 results/wild-number-complete-graphs/order-37/verify_37.py wild-number
```

The [checker](../results/wild-number-complete-graphs/order-37/verify_37.py) uses only the pinned dependency revision `94729409d8ef452d4998e4e6e83ae3c95839bf37`. It checks 297 cycle types and 152,024 parameter boxes across all 445 rooted-triple counts. The minimum gap is 948,421,824 units of 10^−12. See the [proof](../results/wild-number-complete-graphs/order-37/) and [audit](../results/wild-number-complete-graphs/order-37/audit.md).

## Wild number of complete graphs at orders 39 and 40

Use the same pinned wild-number checkout as for 37 and 38. This run also needs GCC with C++20 and its undefined-behaviour sanitizer runtime, about 1 GiB of memory and several minutes of CPU time.

```sh
python3 results/wild-number-complete-graphs/order-39/verify_39.py wild-number
```

The [checker](../results/wild-number-complete-graphs/order-39/verify_39.py) rebuilds the [frame inequalities](../results/wild-number-complete-graphs/order-39/frames.md) and the [marked-triple sums](../results/wild-number-complete-graphs/order-39/marks.md) using integers and rationals. It checks all 385 rooted cycle types and 256,985 triple orbits. The [audit](../results/wild-number-complete-graphs/order-39/audit.md) gives the exact coefficient gaps and source information.

## Wild number of complete graphs at orders 43 and 44

Use the same dependency and build requirements as at order 37. With the clone above, run

```sh
python3 results/wild-number-complete-graphs/order-43/verify_43.py wild-number
```

The [checker](../results/wild-number-complete-graphs/order-43/verify_43.py) extracts the `cases` tree at commit `94729409d8ef452d4998e4e6e83ae3c95839bf37` and executes the pinned counting routines. It checks 144 inequalities, enumerates 627 alternating-cycle types and verifies the strict probability gap at all 603 counts. See the [proof](../results/wild-number-complete-graphs/order-43/) and [audit](../results/wild-number-complete-graphs/order-43/audit.md). No Lean run is involved.

## Wild number of complete graphs at orders 19–20, 25–26, 31–32 and 45–46

Use Python 3.12+, Git and tar. With the clone above, run

```sh
python3 results/wild-number-complete-graphs/subdivision/verify.py wild-number
```

The [checker](../results/wild-number-complete-graphs/subdivision/verify.py) rebuilds the identities, inequalities and Gram matrices in [four certificates](../results/wild-number-complete-graphs/subdivision/audit.md#certificates). It covers 1,005 cycle types and 1,288 counts. See the [proof](../results/wild-number-complete-graphs/subdivision/) and [audit](../results/wild-number-complete-graphs/subdivision/audit.md) for the pinned revision, exact margins, attribution and checks. No optimizer is needed.

## Wild number of complete graphs at orders 51 and 52

Use the same dependency and build requirements as at order 43. With the clone above, run

```sh
python3 results/wild-number-complete-graphs/order-51/verify_51.py wild-number
```

The [checker](../results/wild-number-complete-graphs/order-51/verify_51.py) checks the integer cover from 1,051 to 1,275 and rebuilds all 187 bounds on twelve intervals. It uses the same pinned commit and no optimizer. The [proof](../results/wild-number-complete-graphs/order-51/) cites the earlier bounds through 1,050 and the finite blocking census as inputs. See the [verification record](../results/wild-number-complete-graphs/order-51/audit.md) for the scope and the [quantitative lemma](../results/wild-number-complete-graphs/surviving-subdivisions.md) for the lower bound on the fraction of successful partitions.

## Shallit’s divisibility problem for finite automata

Run `python3 results/shallit-divisibility/check_regular_divisors.py` with assertions enabled to check divisor loops, row congruences and small modular orbits. The [written proof](../results/shallit-divisibility/regular-divisors.md) gives the general equivalence. The [source audit](../results/shallit-divisibility/source-and-checks.md) explains the role of the shorter residue representatives and the literature on divisibility tests.

## Černý’s conjecture for swaps and directed three-cycles

The Lean module [`CernyTwoPositions.lean`](../lean/Conjectures/CernyTwoPositions.lean) proves the reset bound and the two-position theorem and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/cerny-two-positions/FORMALIZATION.md). Run `python3 -I -B results/cerny-two-positions/check_two_positions.py`. The [checker](../results/cerny-two-positions/check_two_positions.py) searches forward from every occupied set of size at least two for each minimal connected family on two through five labeled states. It checks 275,985 set and target choices, and verifies equality on path examples. The [proof](../results/cerny-two-positions/TWO-POSITIONS.md) is independent of this calculation.

## The binomial equation conjecture of Deng, Tidor and Zhao

Run `python3 -I -B results/binomial-sidon/verify.py`. The [checker](../results/binomial-sidon/verify.py) reconstructs all 31,250 triples in two small six-term models and 200 longer samples. An exact difference-set test checks the ten-term example on 1,048,576 ordered inputs. The [proof](../results/binomial-sidon/proof.md) is independent of these tests.

## Wild number of complete graphs for n ≥ 155

Run `python3 results/wild-number-complete-graphs/verify.py` with assertions enabled. The standard-library script checks in exact rationals the counting inequality for the fixed block, condition (*) of Theorem B for every odd `n` from 155 to 189 with the author's coefficients and with the second referee's independent coefficients, the lopsided local-lemma condition of Theorem A for every odd `n` from 189 to 1201, and the first referee's monotone tail bound at `n = 1201`. It takes a few seconds. The counts themselves are proved in the [written notes](../results/wild-number-complete-graphs/); the scripts in `improvement/`, `review/` and `review2/` are optional cross-checks, and `theorem-a/verify.py` needs NumPy and SciPy. None of these checks decides any `n` in the open range `13 <= n <= 154`. No Lean verification is included.

## Zhang's Question 8.4

Run `python3 results/zhang-deletion-values/verify.py` with assertions enabled. The standard-library script checks the closed deletion-value formula in all 779 cases with `3 <= n <= 40`, the strict inequality in all 740 cases with `n >= 4` and `r <= n-2`, and the witness time used in the second case. The [elementary proof](../results/zhang-deletion-values/PROOF.md) is unconditional; the finite check confirms the formula in the stated range. No Lean verification is included.

## Upper-half circular chromatic index: the seven remaining degrees

Run `python3 results/circular-index-upper-half-remaining-deltas/verify.py`.
The [certificate note](../results/circular-index-upper-half-remaining-deltas/README.md)
gives tomdif’s seven graphs and exact bounds. Together with the earlier
construction notes they cover every maximum degree at least eight.
The optional SAT search is not needed for verification. The [scoped Lean replay](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/circular-index-upper-half-remaining-deltas/verification/real-index/receipt.json) checks the real circular-index result for the seven new literal graphs.

## Zhang's Question 8.5: shifted lonely runner counterexamples


```sh
python3 -I -O -B results/shifted-lonely-runner-counterexamples/check_minimizers.py
python3 -I -O -B results/shifted-lonely-runner-counterexamples/check_six_small.py
g++ -std=c++20 -O3 -Wall -Wextra -Werror results/shifted-lonely-runner-counterexamples/check_six.cpp -o /tmp/shifted-six
/tmp/shifted-six
```

Run `python3 results/shifted-lonely-runner-counterexamples/check_new_covers.py` to check the [81- and 84-runner certificates](../results/shifted-lonely-runner-counterexamples/ANCHORS.md). It verifies the exact maximum by closed coverage and attainment, and checks every right endpoint at the target radius with integers. These two cases have no Lean verification.

Run `python3 results/shifted-lonely-runner-counterexamples/generate_lean.py --check` to compare the Lean witnesses with all 40 records in the published JSON. The [target replay command](../results/shifted-lonely-runner-counterexamples/FORMALIZATION.md) rebuilds the proof of the real-time maxima, audits every declaration and replays the stock kernel. For an independent rational calculation run `python3 results/shifted-lonely-runner-counterexamples/verify.py --full`. Its `--quick` option checks arc coverage for every record and recomputes the exact maximum for $18\le n\le24$ and $n=41$.

Run `python3 results/shifted-lonely-runner-counterexamples/verify_frozen_extension.py` to check the exact optimum, the full interval of optimal phases and the stability margin for adding one runner to the fixed 57-runner seed. [Statement and proof](../results/shifted-lonely-runner-counterexamples/FROZEN_EXTENSION.md).

Run `python3 results/shifted-lonely-runner-counterexamples/check_ma_profile.py` to verify the [exact phase perturbation bounds](../results/shifted-lonely-runner-counterexamples/MA_PROFILE.md) for Ma’s 64- and 66-runner counterexamples.

## Baricz–Pogány coefficient positivity

The existing result package's standard-library diagnostic is `python3 results/baricz-pogany-coefficients/verify.py`. It checks the formal-series identities and finite source fixtures described in its [landing page](../results/baricz-pogany-coefficients/). The full coefficient theorem and source-recurrence endpoint are Lean-verified; the [local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/baricz-receipt.json) records strict source compilation, the all-owned axiom audit, and stock-kernel replay.

## Oravcová–Soták distance-graph classification

Run `python3 results/oravcova-sotak/verify.py` with assertions enabled. The standard-library script checks the 65 spectrum-table sets and their exact `L(D)`, the 62 periodic colourings, the three exceptional sets, the 37 loop certificates for the four one-parameter families, the two-parameter family, and the small cases of the clique lemma. The classification is [proved relative to](../results/oravcova-sotak/PROOF.md) the repository's five- to eight-speed spectrum classifications. The optional SAT scan in `search/` is independent of those classifications and is not run by CI. The [Lean checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/oravcova-receipt.json) verifies all explicit coloring certificates and the full relative deduction; `R5`–`R8` remain unproved inputs.

Run `python3 results/oravcova-sotak/check_packing.py` for the [multiple-colouring and local-reduction supplement](../results/oravcova-sotak/PACKING.md). It checks all sum-free complements for $`5\le k\le 10`$, sharp interval obstructions for 25 exceptional sets, and 1,716 clique rotations.

## Johnson–Kaya–Matzke path spectra

Run `python3 results/babai-spectrum-paths/verify.py` with assertions enabled. The standard-library script computes the chromatic number of every distance graph of `P_n` with `2 <= n <= 14`, 16,369 distance sets in all, and checks that each `Spec(P_n,k)` is the interval from `ceil(n/(n-k))` to `k+1`. It also checks the independence bound by exhaustive search for `n <= 10` and the integer `m` of Johnson–Kaya–Matzke's Theorem 2.3. The [Lean formalization](../lean/Conjectures/BabaiPathSpectrum.lean) proves both bounds and every realization for all admissible `n,k`; [local validation](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/babai-receipt.json) passed strict sources, all-owned axioms, and stock-kernel replay. The finite Python check is supplementary.

## Lean proofs

When reviewing a Lean verification claim, compare the source question with the actual statement and definitions of the exported theorem. Check what it quantifies over, which hypotheses remain, and what the conclusion implies. For an explicit formula, inspect the comparison expression as well as the proved limit. Asymptotic equivalence is reflexive, so the original extremum itself is a trivial witness. For an algorithm, check the required inputs and the scope of termination. Kernel replay verifies the proposition that was formalized, so report any remaining source interpretation or independent formula requirement alongside the receipt.

The [28 November 2026 statement audit](verification/statement-audit-20261128/README.md) records coverage of the published catalogue and supplemental problem records.

```bash
bash scripts/verify_lean.sh
```

The script builds each accepted module sequentially, builds the shared root imports, runs `ProofAudit.lean` with warnings treated as errors, and independently rechecks the listed compiled modules with `leanchecker`. The audit covers private declarations as well as public theorems, and rejects project axioms even when unused. Sequential builds keep large finite reductions from competing for memory. [The Lean workflow](../.github/workflows/lean.yml) runs the same audit in CI.

The full CI run uses eight runners for the module builds. Modules that share
a local import stay together, and each runner builds its group one module at a
time. It then runs the stock checker on that group, also one module at a time, and
requires that every module was replayed exactly once. Each group uploads only its project
build directory. The final job requires all eight groups from the same run and
stops if any file would overwrite another. It builds the aggregate roots, runs
the complete audit and checks that the groups contain every accepted module.
Each stage must pass before the full check can succeed. The aggregate build and audit use a
12 GiB limit without changing the checked-in Lake configuration.

`scripts/replay_lean.py` checks that the replay list exactly matches the project
source-import closure. It stages those compiled objects, including their server
and private data, and replaces only the project entry in Lean's import path.
The unchanged pinned `leanchecker` then replays the two project namespaces.
This avoids repeated dependency-directory scans and excludes unfinished cached
modules. It does not change the kernel or omit any accepted proof module.

After building and auditing a separate candidate, replay its exact local import
closure from `lean/` with:

```bash
lake env python3 ../scripts/replay_lean.py --root Conjectures.DenominatorTheorem
```

The helper derives the closure from the selected source, requires every project
source and compiled object, stages only that closure, and propagates checker
failure. Cross-namespace candidates use the complete accepted-module mode.
`python3 scripts/test_replay_lean.py` checks the closure, staging, missing-object,
and failure-propagation rules with isolated fixtures. The kernel executable is
unchanged in both modes.

The [status report](lean-status.md) records the exact statements checked and dependencies that remain. Partial certificates do not establish the full conjecture. Accepted proofs permit only `propext`, `Classical.choice`, and `Quot.sound` as transitive axioms, as required by [the repository instructions](../AGENTS.md).

## What the checks establish

The two `results/bernardi-morales-delta/` verifiers use only the Python standard library. `verify.py` directly constructs the delta process and checks all membership coefficients for 71 fixed maps and 111,721 process pairs, including nonsurjective maps. It also checks 25 arbitrary-matrix determinant identities in sizes two through six. `verify_events.py` builds the source's cyclic I/J event matrices literally and compares every membership coefficient for 342 marked-surjection profiles and 438,952 exact determinants. These are independent finite checks of the [tree proof](../results/bernardi-morales-delta/PROOF.md) and [event proof](../results/bernardi-morales-delta/EVENT_PROOF.md), which cover every admissible parameter.

`results/gilmore-crossing-nesting/verify.py` compares the literal matrix product and the independently implemented recurrence through row seven, and compares the first column with all perfect matchings on at most twelve vertices. All four variables remain formal. The [written proof](../results/gilmore-crossing-nesting/PROOF.md) proves the identity in every row. The complete Lean proof and its [local validation receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/gilmore-receipt.json) cover every row; the finite Python checks are supplementary.

`results/chow-conjecture/verify.py` compares signed-permutation enumeration with the refined recurrence through rank six, checks the separate Stembridge identity through rank 32, and checks exact degree, squarefreeness, consecutive gcd, and cutoff identities. These are finite consistency checks. The [written proof](../results/chow-conjecture/PROOF.md) uses Savage–Visontai's published theorem and a separate strictness argument for every rank.

`results/sonntag-teichert/verify.py` enumerates the minimal dominating sets of every labelled tournament through order six and every labelled oriented graph through order five. It also checks the two-star construction. The [proof](../results/sonntag-teichert/PROOF.md) covers every order.

The Lean module [`HornakWozniakAVD.lean`](../lean/Conjectures/HornakWozniakAVD.lean) proves both conjectures of Horňák and Woźniak and the existence theorem. See the [formalization scope](../results/hornak-wozniak/FORMALIZATION.md). `results/hornak-wozniak/verify.py` compares the five arithmetic tests against direct allocation of prescribed parts on small trees and checks the local transfer lemma by enumerating allocations. The [written proof](../results/hornak-wozniak/PROOF.md) covers both conjectures. The optional [symbolic check](../results/hornak-wozniak/verify_symbolic.py) uses `z3-solver` for the local endpoint implications.

`results/erdos-granville-pomerance-spiro/verify.py` checks finite instances of the quadratic-root bounds, the bilinear congruence lift and local sieve counts, and the cofactor identities in the [written partial result](../results/erdos-granville-pomerance-spiro/). The asymptotic statements use the analytic proofs.

`results/graffiti-pc-318/verify.py` uses only the Python standard library. It checks all 419,235 labeled graphs on 2–7 vertices with at most `n+1` missing edges; 7,337 satisfy the original hypothesis and each passes the total-domination test. A sharp five-vertex counterexample to a one-unit relaxation is separately verified. See [the all-order proof](../results/graffiti-pc-318/PROOF.md), **credited to [@JesterInABarrel](https://x.com/JesterInABarrel/status/2123233964827812334)**. This is not a Lean proof.

`results/l-solitaire-limit-shapes/verify.py` is the original embedded PDF attachment, extracted byte-for-byte. The finite search checks all pick-layer sets and integer partitions for deck sizes 1 through 14 and separately verifies the specific counterexample for sizes 1 through 1000. Exhaustive tests do not replace the general argument in the PDF.

`results/pham-denominator-degree/verify.py` checks a finite certificate of 26 coefficients and applies Pham's *proved* degree bounds to deduce the entire rational-function identity. Optional `--dual` checks a second exact identity.

The Li verifier also checks all 6,842 partition types of 31 and the coefficient `+29` using exact edge-cut and coloring calculations. Its independent parity-based check is included. The original PDF has the verifier embedded as an attachment.

## Reporting a check

Record the commit, command, toolchain, and result. Distinguish computational tests, source builds, axiom audits, kernel replay, and hosted CI. Do not infer that an unrun check passed.

## Loneliness on a fixed hyperplane

The complete original note is formally verified in the exact 72-module
`LonelinessHyperplaneMain` closure. The fresh gate checks strict sources,
every owned declaration including raw private declarations, all 106 named
theorem endpoints, and every exact stock-kernel target. The original
[statements and evidence](../results/loneliness-on-a-hyperplane/LEAN.md)
include the uniform-over-shifts estimate, exact positive-N counts and degree
bound, Haar-shift law, endpoint formula and sharpness.

Run `python3 results/loneliness-on-a-hyperplane/verify.py` for the additional
finite circle maxima, endpoint congruences and shifted examples.

## Complete rectangle proof and finite plane certificates

The accepted Lean root includes the full growing-rectangle theorem, including
its real-position tiling interpretation and uniform quantifiers over `w ≥ h`.
Its 46 proof modules passed source checks and independent kernel replay; the
final rectangle audit checked 587 theorem declarations. See the
[exact statement and receipt](../results/rectangle-partition-asymptotics/LEAN.md).

The accepted plane development includes all 64 finite certificate blocks and
their normalization and geometric soundness proofs. The matrix checks all
122,880 indexed cases by kernel reduction. The two complete hosted matrix
runs passed; [the source receipts](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/five-speed-spectrum/plane-certificate-receipts.json)
bind their sources and generator. Run `python3 scripts/verify_plane_certificates.py --row N` for one row, with `0 ≤ N < 8`. The full accepted package is checked
by `scripts/verify_lean.sh`.

The accepted four-speed coordinate cutoff 5,832 is unconditional. The plane
classification and five-speed cutoff 279,841 retain `FourSpeedGap` as an
explicit premise. Neither the finite matrix nor that conditional cutoff is
a proof of the exhaustive five-speed classification.

## Selecting accepted-package checks

For a pull request that only adds accepted Conjectures modules and
appends their imports, required declarations and replay entries, CI checks
the complete registration graph first. It builds the new modules and their
local dependencies from source, audits every declaration in that closure,
checks the new required names and runs the stock kernel checker. This
does not certify the combined package. After merge the push repeats the same
scoped check. The nightly run does the full build, axiom audit and kernel
replay on the combined roots, so a conflict between two additions that each
passed alone can stay on `main` until that run.

Edits to existing accepted proofs, pinned configuration changes, unrecognized
proof edits, missing diffs, manual runs and nightly runs use the full gate.
Changes confined to the scoped workflow controls get a smoke test using
Liang’s slice-period proof. A malformed registration fails before the build.
A newer push or pull-request commit cancels a superseded run on the same
branch. The nightly run checks all of `main` and opens an issue if it fails.

A skipped job is not a new proof receipt. Modules outside the accepted
closure have no hosted check; their focused verifiers in `scripts/` run
locally. Negative controls check transitive public imports, missing-source
handling, newly registered candidates, and stale dependent-object rejection
after a candidate source error.

## Frankl high-girth theorem

Run `python3 scripts/verify_frankl_high_girth_theorem.py --jobs 4` from the
repository root after preparing the pinned Lean package. This focused gate
rebuilds the exact 64-module theorem closure with warnings treated as errors,
audits every owned declaration against the standard three-axiom whitelist,
requires 35 named endpoints, and replays every project module with the
unchanged stock checker. It rejects changed source, object, compiler,
checker, or gate hashes.

[Successful hosted run](https://github.com/1337isnot1337/solved-conjectures/actions/runs/44516856625) ·
[Original receipt](verification/frankl-components-44516856625/high-girth-theorem.json).
This verifies the complete high-girth frequency theorem. The cyclic
span-four theorem has separate finite graph, transport, coverage, and final
assembly gates. The registered full package is checked by
`scripts/verify_lean.sh`.

## Complete two-speed insertion gate

From the repository root with the pinned toolchain and Mathlib cache:

```sh
python3 scripts/verify_two_insertions_exact.py --plan
python3 scripts/verify_two_insertions_exact.py
```

The exact source model fixes all 27 project modules, 49 required theorem
endpoints, the toolchain configuration, and all transitive gate helpers.
The gate rebuilds every project source with warnings treated as errors and
no linter override, audits all owned declarations and raw private names,
then replays each of the 27 modules as an exact singleton target with the
unchanged stock checker in a fresh one-worker process. It rehashes the
sources, helpers, compiler, checker, every compiled facet, and proof
evidence before writing a passing receipt.

[Run 44524198858/job 135562276051](https://github.com/1337isnot1337/solved-conjectures/actions/runs/44524198858/job/135562276051)
passed for source snapshot `9f51470529423e8135c08de881cd56f5b1fd9a95`.
It checked 563 owned declarations, including 424 theorems and 11 private
declarations. The [original receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/two-insertions-exact-44524198858/receipt.json)
and [authenticated original evidence](https://github.com/1337isnot1337/solved-conjectures/tree/8ee7de041cd5/docs/verification/two-insertions-exact-44524198858)
are public. Receipt preservation performs byte and policy validation;
it is not an additional Lean proof run. This component pass is separate
from the full merged-package gate.

## Six-speed spectrum realization

```sh
python3 scripts/verify_six_spectrum_realization.py --plan
python3 scripts/verify_six_spectrum_realization.py
```

This dedicated gate rebuilds the exact 11-module closure, treats all source
warnings as errors without disabling linters, audits every owned declaration
and raw private name, requires theorem kind for all 15 endpoints, and replays
all 11 modules as exact singleton stock-kernel targets. Source, configuration,
transitive helper, compiler, checker, object and process-evidence hashes are
fixed and rechecked.

The [passed original receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/six-spectrum-realization-44527134869/receipt.json)
and [authenticated evidence](https://github.com/1337isnot1337/solved-conjectures/tree/8ee7de041cd5/docs/verification/six-spectrum-realization-44527134869)
cover 392 owned declarations, 306 theorems and 30 private declarations.
The gate establishes realization of the proposed six-speed values; universal
classification and the full accepted-package verification are separate.

## Complete fixed-hyperplane theorem

All original statements of the fixed-hyperplane note are registered. They
use the original ordered positive, pairwise-distinct integer sample and
the actual time maximum. The general normal is primitive and real-admissible;
the endpoint formula alone additionally requires every normal coordinate
to be nonzero.

The theorem closure proves the deterministic bound and exact containing-torus
maximum, the uniform `O(1/N)` probability error over all shifts, fixed-shift
and independent Haar-shift laws, the exact finite proper-subspace description,
the denominator quasipolynomial, the actual subthreshold numerator at every
`N≥1` with degree at most `k−2`, the endpoint frequency including `k=2`,
and the sharp `(1,2,3)` example. No density, finite-fan, Ehrhart, counting
or classification statement is an unproved premise.

[Run 44531509741/job 135585736594](https://github.com/1337isnot1337/solved-conjectures/actions/runs/44531509741/job/135585736594)
freshly checked the exact 72-module closure at `ee1f018fef258cdd54f73af31cdaf6485fd151cb`.
Sources used warnings as errors with no linter override. The all-owned audit
checked 1,403 declarations, including 1,149 theorems and 44
private declarations, and confirmed theorem kind for all 106 required
endpoints. Only `propext`, `Classical.choice` and `Quot.sound`
were allowed. All 72 modules passed exact singleton stock-kernel replay in
fresh one-worker processes.

The [unchanged raw receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hyperplane-main-exact-44531509741/receipt.json)
has SHA-256 `1c0d6a6fbe2ea16bbcfa88808ec8d83f0e412217e76c03803780ff0737fa1c15`.
The [preservation record](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hyperplane-main-exact-44531509741/preservation.json)
authenticates the actual original source, object, audit, log and progress
bytes. Artifact `14535236819` has ZIP SHA-256 `27d65f3b5d667260dfad8d639f6d1182a3b5e54c032a2e2954d7764e060fe638`.

Registration adds 63 previously unregistered proof modules and 102 new
required endpoints, with all 72 checked source blobs guarded. The accepted
list has 969 proof modules plus two roots. This completes the fixed-hyperplane
result; verification of the merged accepted package remains a separate gate.
The [result-level scope](../results/loneliness-on-a-hyperplane/LEAN.md)
records the precise sample, formulas and distributional formulation.

## Conditional nine-through-thirteen speed norm reduction

The 81-module closure of `LonelinessTightNormBounds` is checked and
registered. For a positive primitive `k`-tuple with `9≤k≤13` and actual
loneliness value at most `1/(k+1)`, it proves the literal squared-norm
cutoff and a listed prime dividing no speed, under the explicit hypothesis
`∀ m, 1≤m → m<k → LonelyRunnerBound m`. The basis geometry,
nearest-plane bounds, all 7,936 KZ subset rows and prime-product margins
are proved internally.

[Run 44530735399/job 135583044214](https://github.com/1337isnot1337/solved-conjectures/actions/runs/44530735399/job/135583044214)
passed at `8162a5dfbe89e441600e7a3bbcc03b573df0880e`: all 81 strict source checks, the all-owned
audit of 1,696 declarations (1,445 theorems and 538 private declarations),
all 25 required theorem endpoints, and all 81 exact singleton stock-kernel
replays. Sources and audit used warnings as errors without a linter override;
the only allowed axioms were `propext`, `Classical.choice` and `Quot.sound`.

The [unchanged receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/loneliness-large-norm-exact-44530735399/receipt.json)
has SHA-256 `fba4b952a87271f9691e983dd69dafc0be5c07617e412884eb82f2894ec2fef5`.
The [preservation record](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/loneliness-large-norm-exact-44530735399/preservation.json)
authenticates the actual original sources, objects, audit and process records.
Artifact `14535137698` has ZIP SHA-256
`b6678fb2e27c872d01a2bbd6bea9982abc42411e79999b6c4113961195ab3366`.

Registration adds 64 proof modules and 25 required endpoints. The accepted
list then contains 1,033 proof modules plus two roots. The merged-package
gate remains separate. Lower-runner assumptions, exhaustive modular
classification and final uniqueness remain open, so no result directory
becomes complete from this reduction.
[Exact hypotheses, cutoffs and scope](loneliness-large-norm-lean.md).






## Chern–Fu–Lin’s three-statistic equidistribution conjecture

The [formalization page](../results/chern-fu-lin-three-statistic/FORMALIZATION.md) gives the target build, all-owned axiom audit, stock-kernel replay, and a separate literal statement check for Conjecture 6.1. The [original audit](../results/chern-fu-lin-three-statistic/AUDIT.md) records the finite checks and symbolic certificate for the written proof.

## Chern–Fu–Lin joint Eulerian exact certificate

With Python 3, SymPy 1.14, a C++ compiler, and GMP development libraries installed, run

```sh
python3 results/chern-fu-lin-joint-eulerian/joint-certificate.py
```

The two polynomial pseudo-remainders must both report exact zero. The program bounds the degrees and coefficient sizes before encoding, so neither a sampled variable substitution nor a finite series truncation is used. This is an exact algebraic certificate, not a Lean proof.

## Dukes revstack interlacing exact bridge

The Lean module [`DukesRevstackAllOrders.lean`](../lean/Conjectures/DukesRevstackAllOrders.lean) proves Dukes’s Conjecture 5.6 for every order from three on. The development is part of the `scripts/verify_lean.sh` package gate. Run `python3 results/dukes-revstack/check.py` from the repository root. Exact rational sign isolation establishes all transitions 3→4 through 127→128. The [analytic proof](../results/dukes-revstack/PROOF.md) proves all later transitions.

Lean proves strict interlacing for every order from three on, with no assumed theorem. Exact finite checks cover the transitions through 127→128 and an analytic estimate covers the later ones. [Lean verification](../results/dukes-revstack/FORMALIZATION.md).

## Chow type-D Eulerian exact bridge

Run `python3 results/chow-conjecture/check_dyadic.py` from the repository root. It certifies every strict transition into degree 128 using exact dyadic signs. The [analytic proof](../results/chow-conjecture/ALTERNATIVE-PROOF.md) handles all subsequent transitions.

## Gravgaard–Lee mixed Lüroth interval certificate

Run `python3 results/gravgaard-lee-mixed-luroth/check.py` from the repository root. The checker verifies the fifteen containments with exact rational arithmetic. The [proof](../results/gravgaard-lee-mixed-luroth/PROOF.md) establishes the graph-directed infinite expansions.

## Cylindric skew and truncated-square exact witnesses

Run `python3 results/fmp-cylindric/check.py` to reproduce the exact negative coefficient and boundary diagnostics, and `python3 results/meylender-thalmaier-truncated-square/check_pentagon.py` to replay the rational pentagon comparison. The corresponding proofs describe their full scope and the distinct conclusions left open.

## Juhnke arbitrary-step path checker

Run `python3 results/juhnke-lattice-paths/check.py` to replay the independent exact finite checks supporting the all-dimensional written proof.

## Lassalle first-value log-concavity enclosure

Run `python3 results/defant-engen-miller-lassalle/interval_check.py` to verify the finite integer rows and the 205 outward-rounded interval boxes in the all-order proof. The mathematical bridge from those boxes to every later row appears in the proof.

## Higashitani–Kummer–Michałek exact witnesses

Run `python3 results/hkm-ehrhart/check_sturm.py` and `python3 results/hkm-ehrhart/check_interlace.py` to reproduce the two exact complete-multipartite counterexamples. The [proof](../results/hkm-ehrhart/STURM-CERTIFICATE.md) and [interlacing supplement](../results/hkm-ehrhart/INTERLACING-CL.md) give the mathematical derivation.

## Sagan–Swanson conjecture

The Lean module [`SaganSwansonNormality.lean`](../lean/Conjectures/SaganSwansonNormality.lean) proves the [asymptotic normality theorem](../results/sagan-swanson-normality/PROOF.md) for all four families. The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/sagan-swanson-normality/FORMALIZATION.md). Run `python3 results/sagan-swanson-normality/verify_model.py` for separate exact checks of the conditional models.

## Sagan–Wilson’s plactic centralizer conjecture

The Lean module [`SaganWilsonPlacticStability.lean`](../lean/Conjectures/SaganWilsonPlacticStability.lean) proves both clauses of the [stability theorem](../results/sagan-wilson-plactic/PROOF.md). The development is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/sagan-wilson-plactic/FORMALIZATION.md). Run `python3 results/sagan-wilson-plactic/check.py` for separate finite diagnostics.

## Sagan–Wilson coefficient mode certificate

The Lean module [`SaganWilsonPlacticModeLimit.lean`](../lean/Conjectures/SaganWilsonPlacticModeLimit.lean) proves the asymptotic mode theorem. [Lean scope](../results/sagan-wilson-plactic-mode/FORMALIZATION.md). The receipt linked below covers only the counterexample at length ten. Run `python3 results/sagan-wilson-plactic-mode/check.py` to verify the exact length-ten witness. The [proof](../results/sagan-wilson-plactic-mode/PROOF.md) also gives the general asymptotic position independently of the finite check. The [Lean receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/sagan-wilson-plactic-mode/verification/receipt.json) records strict compilation, the complete axiom audit and stock-kernel replay. Run `python3 results/sagan-wilson-plactic-mode/check_tableaux.py` for the direct insertion comparison.

## Bicyclic facets and complete-graph specialization

The [joint Lean verification](../results/braun-bruegge-bicyclic-facets/FORMALIZATION.md) checks the sharp bicyclic maximum and exact theta optimizer on the geometric facet counts. It includes the finite comparisons and the uniform bounds for all larger path lengths.

Run `python3 results/braun-bruegge-bicyclic-facets/check.py` and `python3 results/braun-bruegge-bicyclic-facets/check_maximizer.py` for the exact finite parts of the two graph theorems. Run `python3 docs/weighted-complete-graph-moments/check_complete.py` for the independent exact recurrence comparisons of complete graphs.

## Sharp matching-number facet bound

The two global minimum clauses have a complete scoped Lean gate for the actual geometric facets. The [formalization page](../results/braun-bruegge-minimum-facets/FORMALIZATION.md) gives the command and links the source, all-owned axiom audit and kernel replay evidence.

Run `python3 results/braun-bruegge-minimum-facets/check.py` for exact independent polar-vertex and maximum-matching counts on small graphs. Compile and run the optional exhaustive C++ checker for all graphs through order six. The two written proofs give the general results without enumeration.

## Xu–Zhou diameter–Laplacian conjecture

Run `python3 results/xu-zhou-laplacian-diameter/check.py` for exact rational inertia through all small ordered layer compositions and the sharp example family. The [analytic proof](../results/xu-zhou-laplacian-diameter/PROOF.md) establishes all parameters.

## Random subset sums and simultaneous spherical harmonics

The [mixed-group threshold proof](../results/ma-tang-random-subset-sums/PROOF.md), its [remainder supplement](../results/ma-tang-random-subset-sums/BOUNDED-REMAINDER.md) and [Han’s simultaneous saturation proof](../results/han-spherical-harmonic-saturation/PROOF.md) are analytic arguments independently checked against their primary sources. No finite-range search or Lean proof is used.

## Bencs–Csikvári’s Tutte limit for regular graphs

The Lean module [`RandomClusterRegular.lean`](../lean/Conjectures/RandomClusterRegular.lean) and its submodules prove that the limit exists, including the axes, with bridgeless graphs required on $`x=0`$. See the [formalization scope](../results/random-cluster-regular/FORMALIZATION.md). Read the [theorem](../results/random-cluster-regular/), [signed argument](../results/random-cluster-regular/signed.md) and [source and proof audit](../results/random-cluster-regular/AUDIT.md). Run `python3 -I -B results/random-cluster-regular/check.py` from the repository root. It uses rational arithmetic to check root deletions, derivatives, a domain correction, terminal partitions and pin comparisons. It also checks the activity argument on every tree and order of a square with a diagonal. The explicit formulas rest on the written proofs.

## Realizable limit shapes in planar first-passage percolation

Read the [proof](../results/fpp-limit-shapes/PROOF.md) and [audit](../results/fpp-limit-shapes/AUDIT.md). Check that the box exits retained after loop erasure give a lower bound, that rounding preserves the same moment class, and that one class index works through the compactness argument. The proof establishes termination without executing the enumerations. A [second worker](https://github.com/1337isnot1337/solved-conjectures/pull/2474#issuecomment-7718621145) checked the written argument. The [Lean proof](../results/fpp-limit-shapes/FORMALIZATION.md) is part of the `scripts/verify_lean.sh` package gate. No external refereeing.

## Féray’s cycle limits for positive non-power words

Read the [proof](../results/feray-nonpower-words/PROOF.md) together with the [source and argument audit](../results/feray-nonpower-words/AUDIT.md). The theorem covers the two cycle limits. Its proof uses the unit-mass split–merge uniqueness theorem after accounting for possible missing mass.

Run `python3 -I -B results/feray-nonpower-words/check.py` from the repository root. The [script](../results/feray-nonpower-words/check.py) checks the ordered switch identity, the successor and gap reconstruction, finite entropy equality cases with periodic controls, and split–merge weights and drift through size 10. These finite checks supplement the proof.

Run `python3 scripts/verify_feray_nonpower_candidate.py` with the pinned toolchain. The [scoped checker](../scripts/verify_feray_nonpower_candidate.py) builds the 140-module import closure, requires 658 theorems, audits every declaration and replays the kernel. The [Lean guide](../results/feray-nonpower-words/FORMALIZATION.md) explains the direct uniqueness argument, the [two cycle limits](../lean/Conjectures/NonpowerWordConclusions.lean) and [convergence in the sum norm](../lean/Conjectures/NonpowerWordNormLimit.lean). The full-library workflow includes these modules through `scripts/verify_lean.sh`.

For the [joint cycle law](../results/feray-nonpower-words/JOINT-CYCLES.md), run `python3 -I -B results/feray-nonpower-words/check_joint.py`. The [finite verifier](../results/feray-nonpower-words/check_joint.py) tests phase refinement, inverse switches, residue counts, cut lengths and powers. The [supplement audit](../results/feray-nonpower-words/JOINT-AUDIT.md) records the limits of those checks.

Run `python3 scripts/verify_feray_joint_candidate.py` from the repository root. The [joint checker](../scripts/verify_feray_joint_candidate.py) strictly compiles the 331 modules needed for [`joint_cycles`](../lean/Conjectures/JointWordFreeGroup.lean), requires 712 theorems, audits all project declarations in that closure and replays the kernel. See the [verification record](../results/feray-nonpower-words/JOINT-LEAN.md#scope-and-reproduction). There has been no independent mathematical review.

## Permutation word mixing and small eigenfunction norms

[Féray’s word-measure proof](../results/feray-conjugate-power-word/PROOF.md) and its [sharp-rate supplement](../results/feray-conjugate-power-word/SHARP-RATE.md), as well as the [spherical basis construction](../results/steinerberger-small-average-eigenfunction-norms/PROOF.md) and its [per-mode extension](../results/steinerberger-small-average-eigenfunction-norms/POINTWISE.md), are analytic arguments with independent source and proof audits.

For Féray’s word, run `python3 scripts/verify_feray_word_fibers_candidate.py` from the repository root with the pinned Lean toolchain. It checks all four theorems, audits the transitive axioms and replays the 74 modules with the stock kernel. Next run `python3 scripts/check_feray_word_statements.py` to check the exact word, eight definition identities and all four posted statements in that environment. Run `python3 scripts/check_feray_word_degrees.py` for separate exact checks of character tables, stabilizer averages and the weighted subset counts in degrees six through fourteen. [Theorems and verification](../results/feray-conjugate-power-word/MIXING-REDUCTION.md#unconditional-conclusions).

## Fractional powers of geometric sums and sharp coefficient-segment bounds

Run `cd lean && lake env python3 ../scripts/verify_kovalev_zero_free.py` for the full registered 21-module closure. It freshly builds the sources with warnings as errors, audits all owned declarations including private ones, and replays the exact project closure with the pinned stock kernel. The [receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-kovalev-zero-free-complete-20261124-162051/receipt.json) and [scope review](../docs/kovalev-fractional-taylor-sections/LEAN_REVIEW.md) cover the full original square-root conjecture. The general-exponent and segment supplements are not claimed. The scoped gate does not replace the aggregate repository command or certify public deployment.
## Thue–Morse valuation conjecture

The [Lean proof](../lean/Conjectures/ThueMorseValuation.lean) checks the original general clause’s disproof, the exponent-17 witness and the uniform family for k ≥ 11. The integer packing certificate is checked by ordinary kernel reduction. The [local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-thue-morse-valuation-publication-20261124/receipt.json) records source hashes, the complete owned/private axiom audit and stock-kernel replay.

From the repository root, build and replay the exact local closure with the pinned toolchain.

```sh
cd lean
lake build Conjectures.ThueMorseValuation
lake env python3 ../scripts/replay_lean.py --root Conjectures.ThueMorseValuation
```

## Hartke–Stolee–West–Yancey matching-excess conjecture

The complete 22-module closure passed fresh strict source builds, the all-owned/private audit (505 declarations, 435 theorems, 32 private declarations, 42 required endpoints), and exact stock-kernel replay. The [receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-hartke-matching-excess-complete-20261124-162051/receipt.json), [statement correspondence](../results/hartke-stolee-west-yancey-matching-excess/FORMALIZATION.md), and [independent review](../results/hartke-stolee-west-yancey-matching-excess/LEAN_REVIEW.md) bind the checks to the original all-count tail-minimum conjecture. Only the three allowed standard axioms occur. The portable command is `cd lean && lake env python3 ../scripts/verify_hartke_matching_excess.py`; the dedicated workflow preserves its result separately. The aggregate dependency-artifact and public-site obligations remain tracked in [#563](https://github.com/1337isnot1337/solved-conjectures/issues/563).

## First short-proof Lean batch

- Lean proves Question 4.8, all six parts of Question 4.13 under the stated normalization, and the sharp two-generator thresholds. [Wilf-module proof and replay](../results/almiron-moyano-wilf-module-questions/LEAN.md).
- [Cardon et al.](../results/cardon-zero-sector/LEAN.md): exact negative answer to Question 6.1.
- [Chappelon–Ramírez Alfonsín–Stamate](../results/chappelon-ramirez-stamate-leaf-type/LEAN.md): exact disproof of Conjecture 4.4.

The [scoped verification receipt](verification/first-short-proof-lean-batch.md) records the pinned compiler, all-owned axiom audit, and stock kernel replay. The original conjecture disproofs do not certify the stronger written supplements.

## Benfield–Lippard’s stable Waring-gap symmetry conjecture

`WaringGapSymmetryCore.source_symmetry_counterexample` proves the counterexample at each of exponents 64 and 128 with the paper’s uniform cutoff. The [source-matched receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/benfield-lippard-waring-gap-symmetry/verification/source-symmetry-receipt.json) records the exact strict build, all-owned axiom audit and stock-kernel replay. Reproduce using `python3 scripts/verify_lean_target.py --root Conjectures.WaringGapSymmetryUniform --require WaringGapSymmetryCore.source_symmetry_counterexample --out .candidate-artifacts/waring-gap-symmetry`.

The seven-module source closure of `Conjectures.WaringGapSymmetry` passed strict compilation, all-owned axiom audit (335 declarations, 248 theorems, 108 private declarations, 14 required endpoints), and stock-kernel replay at `1229c35ae49d53008b91239b105c2dd15fdde6af`. The [result-level receipt](../results/benfield-lippard-waring-gap-symmetry/LEAN.md) records the source hashes and exact conjecture scope. Reproduce using `python3 scripts/verify_lean_target.py --root Conjectures.WaringGapSymmetry --require WaringGapSymmetryCore.not_conjecture10_1 --require WaringGapSymmetryCore.not_reflection_conjecture --out .candidate-artifacts/waring-gap-symmetry`. Package-wide verification is separate.

## The separable derangement limit

Partial. Lean verifies the displacement shift under arbitrary finite
direct and skew sums, an exact decomposition of their diagonal
fibers, and the strict separation of distinct child displacement
intervals at skew nodes. It also checks the same-diagonal ancestor
property, the finite spine-record counts, the critical offspring and
spine weights, the exact Schröder enumeration, and the conditional transfer from hit records to the
finite-instance probabilities.
[Lean scope and receipt](../results/separable-derangements-limit/FORMALIZATION.md).

### Structured BEC extensions

The [written BEC audit](../results/bec-matched-triangle-factors/AUDIT.md#prescribed-quotas-sharp-overflow-and-no-carrier-supply) describes the direct checks of the exact asymmetric, mean-deficit, and surplus packing arguments. These are written structured results, not independent mathematical review, Lean verification, or a solution of the full conjecture. The repository Markdown, GitHub math rendering, and public-site verification gates apply to the publication tree.

### Fractional-interface BEC and all part-count regimes

Direct audit: two-sided floor surplus and small-cut estimates; concentrated deficits and protected marked cells; quota-first water-fill, bounded-list conflict repair, few-overflow grid, and normalized injection charges. Seven written partial proofs, no independent mathematical review, no Lean certification or priority claim. The [owner exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication without independent proof review through its stated deadline. See the [direct audit](../results/bec-matched-triangle-factors/AUDIT.md#all-part-counts-deficits-and-fractional-interfaces).

### Balanced red block palettes for BEC

[Direct audit](../results/bec-matched-triangle-factors/AUDIT.md#balanced-red-block-palettes). Structural partial; repository checks do not constitute independent mathematical review.

### Residue-free red block palettes for BEC

[Direct audit](../results/bec-matched-triangle-factors/AUDIT.md#residue-free-red-block-palettes). Structural partial; repository checks do not constitute independent mathematical review.

### Perturbed blue parts and balanced donors for BEC

[Direct audit](../results/bec-matched-triangle-factors/AUDIT.md#perturbed-blue-parts-and-balanced-donors). Structural partial; repository checks do not constitute independent mathematical review.

### Paired blue perturbations against arbitrary red for BEC

[Direct audit](../results/bec-matched-triangle-factors/AUDIT.md#paired-blue-perturbations-against-arbitrary-red). Structural partial; repository checks do not constitute independent mathematical review.

### Behzad–Vizing total colouring (structural partial)

[Written proof and direct scope audit](../results/behzad-vizing-total-coloring/AUDIT.md). Direct written self-audit only; no independent mathematical review, Lean verification, or priority claim.

### Behzad–Vizing reserved edge palettes

[Direct audit](../results/behzad-vizing-total-coloring/AUDIT.md#reserved-edge-palettes). An independent side and a bipartite induced remainder admit ordinary total colouring with Delta+2 colours under the stated reserved-edge flow and matching conditions. Includes the automatic regular-remainder family of arbitrary internal degree. Unrestricted TCC remains open.

### Behzad–Vizing edge-only colour gluing

[Direct audit](../results/behzad-vizing-total-coloring/AUDIT.md#edge-only-colour-gluing). An edge-only internal total colour lifts across the stated bipartite reserve, including monopolar graphs with the specified crossing degrees. Unrestricted TCC remains open.

### Behzad–Vizing independently permuted palettes

[Direct audit](../results/behzad-vizing-total-coloring/AUDIT.md#independently-permuted-palettes). Independent palette permutations give a sufficient colouring condition and an asymptotically sharp logarithmic obstruction for the two-palette method on odd clique cores. Unrestricted TCC remains open.

### Behzad–Vizing typed clique crossing repairs

[Direct audit](../results/behzad-vizing-total-coloring/AUDIT.md#typed-clique-crossing-repairs). A joint flow selects all typed crossing repairs and the extra crossing-colour matching. The exact conclusion preserves the stated palette roles; it does not claim an unconstrained large-degree result.

### Behzad–Vizing fixed-palette clique attachments

[Root-edge audit](../results/behzad-vizing-total-coloring/AUDIT.md#root-edge-clique-attachments), [successive clique audit](../results/behzad-vizing-total-coloring/AUDIT.md#successive-edge-attached-clique-palettes), and [coset-port audit](../results/behzad-vizing-total-coloring/AUDIT.md#coset-port-type-1-theorem). An exact fixed-palette scheme on cliques attached to a root clique is equivalent to edge-colouring a weighted attachment multigraph. Successive gluing handles inherited colour conflicts, and compatible coset ports give a finite Type 1 theorem. None is an unrestricted or priority claim.

### Behzad–Vizing saturated and even ports

[Saturated-core audit](../results/behzad-vizing-total-coloring/AUDIT.md#saturated-core-ports) and [even-port omission audit](../results/behzad-vizing-total-coloring/AUDIT.md#even-port-colour-omissions). The classical complete-graph embedding supplies a new saturated-core attachment certificate; prescribed omissions handle even clique attachments in exact finite Type 1 regimes. No unrestricted or priority claim.

### Behzad–Vizing clique-hole crossing routes

[Clique-hole audit](../results/behzad-vizing-total-coloring/AUDIT.md#clique-hole-crossing-routes) and [two-sided Hall audit](../results/behzad-vizing-total-coloring/AUDIT.md#two-sided-clique-hall-theorem). Finite crossing certificates use prescribed clique holes, a Hall flow, and local-size lists with either common or movable right vertex colours. These are constrained palette extensions, not an unrestricted resolution.

### Behzad–Vizing logarithmic two-sided Hall

[Direct audit](../results/behzad-vizing-total-coloring/AUDIT.md#logarithmic-two-sided-hall). Two-sided finite palette routing gives Type 1 under the stated logarithmic bounds, and examples delimit the leading threshold of the fixed common palette method. This is not an unrestricted resolution.

### Bermond–Thomassen: adaptive incidence packing and local conflicts

[Adaptive incidence packing](../results/bermond-thomassen-digons/ADAPTIVE-INCIDENCE-PACKING.md), [Local cycle-conflict transversals](../results/bermond-thomassen-digons/LOCAL-CYCLE-CONFLICT-TRANSVERSALS.md), and [audit](../results/bermond-thomassen-digons/AUDIT.md#adaptive-incidence-packing-and-local-conflicts). The graph-input algorithm is proved only for the stated incidence-width class or its certificate alternative; the obstruction is necessary, not sufficient, in the general conjecture. [Planar sparse incidence](../results/bermond-thomassen-digons/PLANAR-SPARSE-INCIDENCE.md) gives the exact threshold for planar incidence of girth at least twelve, including cases of unbounded treewidth. [Closed-set contraction](../results/bermond-thomassen-digons/CLOSED-SET-CONTRACTION.md) constrains first exact counterexamples. [Fractional return-path repair](../results/bermond-thomassen-digons/FRACTIONAL-RETURN-PATH-REPAIR.md) gives a quadratic minimum-order bound and the exact repair cost for the stronger fractional problem. [Paired conflict colors](../results/bermond-thomassen-digons/PAIRED-CONFLICT-COLORS.md) proves the exact threshold whenever the minimal-cycle conflict graph is four-colorable, with arbitrary module capacities and no incidence-degree restriction. [Balanced cycle blocks](../results/bermond-thomassen-digons/BALANCED-CYCLE-BLOCKS.md) can replace four-colorability with a two-block balanced incidence partition and provides a labelled graph-input algorithm. [Arbitrary quotient amplification](../results/bermond-thomassen-digons/ARBITRARY-QUOTIENT-AMPLIFICATION.md) gives the exact threshold at sufficiently large degree for all acyclic quotient templates, even with one-sided missing cross-arcs. [Outgoing neighborhood types](../results/bermond-thomassen-digons/OUTGOING-NEIGHBORHOOD-TYPES.md) uses transition demands and bounded adjacency rank without requiring identical incoming neighborhoods. [Promise recognition hardness](../results/bermond-thomassen-digons/CYCLE-PROMISE-RECOGNITION-HARDNESS.md) separates the promised algorithms from recognizing their hypotheses, even for oriented triangle gadgets. [Arc rectangles](../results/bermond-thomassen-digons/ARC-RECTANGLE-AMPLIFICATION.md) compresses arbitrary overlapping covers using circulation and integer allocation. [Feedback rectangles](../results/bermond-thomassen-digons/FEEDBACK-RECTANGLES.md) gives an exact all-degree theorem for two complete feedback rectangles or one rectangle with a single missing target per row. [Minimal outgoing cores](../results/bermond-thomassen-digons/MINIMAL-OUTGOING-CORES.md) preserves every weighted minimum out-degree while reducing the relevant neighborhood types and rank.

### Bermond–Thomassen: weighted modules and sparse cycle incidence

[Virtual module profiles](../results/bermond-thomassen-digons/CYCLE-PACKING-PROFILES.md), [Weighted feedback pivots](../results/bermond-thomassen-digons/WEIGHTED-TRANSVERSAL-SUBSTITUTION.md), [Quotient avoidance](../results/bermond-thomassen-digons/WEIGHTED-QUOTIENT-AVOIDANCE.md), [Pseudoforest rounding](../results/bermond-thomassen-digons/PSEUDOFOREST-FRACTIONAL-ROUNDING.md), and [Incidence treewidth two](../results/bermond-thomassen-digons/INCIDENCE-TREEWIDTH-TWO.md) with [audit](../results/bermond-thomassen-digons/AUDIT.md#packing-profiles-and-weighted-quotient-transversals). The exact minimum-degree applications have separate structural hypotheses. No independent review.

### Bermond–Thomassen: safe substitution and completion complexity

[Substitution closure](../results/bermond-thomassen-digons/SUBSTITUTION-CLOSURE.md), [Packing-safe completion complexity](../results/bermond-thomassen-digons/PACKING-SAFE-COMPLETION.md), and [audit](../results/bermond-thomassen-digons/AUDIT.md#safe-substitution-and-completion-complexity). Cycle counts are preserved on induced subsets in the recognized substitution class; hardness applies to detecting a completion certificate only.

### Bermond–Thomassen: conservative closure and domination

[Digon-deletion domination](../results/bermond-thomassen-digons/DIGON-DOMINATION.md) and [Triangle-preserving completion](../results/bermond-thomassen-digons/TRIANGLE-PRESERVING-CLOSURE.md), with [written audit](../results/bermond-thomassen-digons/AUDIT.md#conservative-closure-and-domination). These are sufficient certificates for the cycle packing result at the exact degree threshold. No independent review.

### Bermond–Thomassen: tournament remainders

[Component–block flow](../results/bermond-thomassen-digons/COMPONENT-BLOCK-FLOW.md), [Tournament-remainder complexity](../results/bermond-thomassen-digons/TOURNAMENT-REMAINDER-HARDNESS.md), and [audit](../results/bermond-thomassen-digons/AUDIT.md#componentblock-flow). The exact Hall criterion for clique blocks and the degree-two hardness boundary concern the tournament-remainder certificate only; no independent review.

### Bermond–Thomassen: matched hole covers

[Matched hole covers](../results/bermond-thomassen-digons/MATCHED-HOLE-COVER.md) and [audit](../results/bermond-thomassen-digons/AUDIT.md#matched-hole-covers). A fixed missing-pair cover can be tested by bipartite matching; no algorithm for selecting such a cover or result for unrestricted inputs is claimed.

### Bermond–Thomassen: joint degree and digon structure

[Two-degree digon shell](../results/bermond-thomassen-digons/TWO-DEGREE-DIGON-SHELL.md) and [Exact joint-degree digon profile](../results/bermond-thomassen-digons/JOINT-DEGREE-DIGON-PROFILE.md) and [audit](../results/bermond-thomassen-digons/AUDIT.md#joint-degree-digon-obstructions). The exact obstruction concerns digons only; the ordinary cycle-packing consequence through order three times the target plus two requires the extra degree hypothesis.

### Bermond–Thomassen: heterogeneous two-interface closure

[Heterogeneous two-interface closure](../results/bermond-thomassen-digons/HETEROGENEOUS-TWO-INTERFACE-CLOSURE.md) and [audit](../results/bermond-thomassen-digons/AUDIT.md#heterogeneous-two-interface-closure). Exact worst-case matching for prescribed endpoints and arbitrary four omission profiles, with an explicit sharp uniform-cap formula and a transfer using fixed matchings elsewhere. Written self-audit only.

### Bermond–Thomassen: witness selection and loss barriers

[Private-repair robustness complexity](../results/bermond-thomassen-digons/PRIVATE-REPAIR-ROBUSTNESS-HARDNESS.md) and [Independent-witness label hardness](../results/bermond-thomassen-digons/INDEPENDENT-WITNESS-LABEL-HARDNESS.md) and [audit](../results/bermond-thomassen-digons/AUDIT.md#witness-selection-and-loss-barriers). Includes a polynomial surplus criterion for all-unit deficits, a polynomial test for fixed total private-repair demand, and hardness with one variable deficit or with two identical-neighborhood witness choices. These are decision problems about the supplied suppression cut, not the unrestricted conjecture.

### Bermond–Thomassen: rank-sensitive length-two repair cuts

[Rank-sensitive length-two repair cuts](../results/bermond-thomassen-digons/LENGTH-TWO-REPAIR-FLOW.md) and [audit](../results/bermond-thomassen-digons/AUDIT.md#rank-sensitive-length-two-repair-cuts). Exact flow and cut certificate under the specified length and witness constraints, including a characterization after witness losses; not unrestricted suppression or a general packing theorem.

### Bermond–Thomassen: choosing a shared-port repair

[Shared-port certificate complexity](../results/bermond-thomassen-digons/SHARED-PORT-COMPLEXITY.md) and [audit](../results/bermond-thomassen-digons/AUDIT.md#choosing-a-shared-port-repair). Two listed choices reduce to 2-SAT, while exactly three actual choices are NP-complete in the stated oriented family. The written argument is self-audited; no independent review or conjecture resolution.

### Bermond–Thomassen: shared-path and guarded repairs

[Shared-port suppression](../results/bermond-thomassen-digons/SHARED-PORT-SUPPRESSION.md), [Compatible repair pairs](../results/bermond-thomassen-digons/COMPATIBLE-REPAIR-PAIRS.md), [Guarded repairs](../results/bermond-thomassen-digons/GUARDED-REPAIRS.md). The matching test detects co-occurrence in some packing, while the weighted path criterion is exact only for fractional separate-cycle linkage. The guard test assumes fixed routes and protected cycles. [Audit](../results/bermond-thomassen-digons/AUDIT.md#shared-path-and-guarded-repairs). Written self-audit only.

### Bermond–Thomassen: fractional bounds and rounding

[Strict bound](../results/bermond-thomassen-digons/STRICT-FRACTIONAL.md), [repair costs](../results/bermond-thomassen-digons/FRACTIONAL-REPAIR-COST.md), [local certificate](../results/bermond-thomassen-digons/FRACTIONAL-LOCAL-CERTIFICATE.md), and [thin-support rounding](../results/bermond-thomassen-digons/THIN-FRACTIONAL-ROUNDING.md); see [audit](../results/bermond-thomassen-digons/AUDIT.md#fractional-bounds-and-rounding). Direct self-audit only. No general integer rounding or half-unit fractional gap claimed. The [greedy deletion obstruction](../results/bermond-thomassen-digons/GREEDY-DELETION-OBSTRUCTION.md) refutes an intermediate strategy, not the conjecture.

### Bermond–Thomassen: cut and boundary criteria

[Two-sided cuts](../results/bermond-thomassen-digons/TWO-SIDED-CUT.md), [paid gates](../results/bermond-thomassen-digons/PAID-GATES.md), and [arc-dominated boundaries](../results/bermond-thomassen-digons/ARC-DOMINATED-BOUNDARY.md); see [audit](../results/bermond-thomassen-digons/AUDIT.md#two-sided-cuts-and-paid-gates). Scoped packing restrictions and a characterization of local predecessor positivity. Direct self-audit, no independent review.

### Bermond–Thomassen: deletion budgets and connectivity

[Proof](../results/bermond-thomassen-digons/DELETION-BUDGET.md) and [audit](../results/bermond-thomassen-digons/AUDIT.md#deletion-budgets-and-connectivity). Replacing discarded artificial cycles gives a general degree-repair budget and a 3-strong reduction at the first failing integer. No independent review or unrestricted resolution.

### Bermond–Thomassen: prescribed cycle-factor arcs

[Proof](../results/bermond-thomassen-digons/FACTOR-PINNING.md) and [audit](../results/bermond-thomassen-digons/AUDIT.md#prescribed-factor-arcs). Exact copy-deletion margin and a sink-only criterion for closable paths. Direct self-audit; no independent review or bound on cycle count.

### Bermond–Thomassen: cycle-factor resilience

[Proof](../results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) and [audit](../results/bermond-thomassen-digons/AUDIT.md#cycle-factor-resilience). This is an exact robustness parameter for spanning factors, not a bound on the number of cycles in a factor. No independent review.

### Bermond–Thomassen: stable-return linkage criterion

[Proof](../results/bermond-thomassen-digons/STABLE-RETURN-LINKAGES.md) and [written audit](../results/bermond-thomassen-digons/AUDIT.md#stable-return-linkage-criterion). Exact equality of two structural surplus parameters, not equality of either parameter with the cycle-packing number. No independent review.

### Bermond–Thomassen: sink-boundary reduction

[Proof](../results/bermond-thomassen-digons/SINK-BOUNDARY.md) and [written audit](../results/bermond-thomassen-digons/AUDIT.md#sink-boundary-condition). This is a necessary property of a minimum-order counterexample, not an unrestricted resolution. No independent review.

### Bermond–Thomassen: private-gate suppression

[Proof](../results/bermond-thomassen-digons/PRIVATE-GATE-SUPPRESSION.md) and [written audit](../results/bermond-thomassen-digons/AUDIT.md#private-gate-suppression). This imposes a necessary property of a minimum counterexample; no unrestricted resolution or independent review.

### Bermond–Thomassen: ordered bridge repair

[Proof](../results/bermond-thomassen-digons/ORDERED-BRIDGE-REPAIR.md) and [written audit](../results/bermond-thomassen-digons/AUDIT.md#ordered-bridge-repair). The exact optimization applies to a supplied triangle packing and two-edge detours, not unrestricted cycle packing.

### Bermond–Thomassen: tournament-completion transfer

[Completion proof](../results/bermond-thomassen-digons/TOURNAMENT-COMPLETION.md), [bridge repair](../results/bermond-thomassen-digons/BRIDGE-RESERVOIR.md) and [written audit](../results/bermond-thomassen-digons/AUDIT.md#tournament-completion). No independent review or formalization. The exact threshold here assumes matching control on missing pairs.

### Bermond–Thomassen: exact digon threshold

[Proof](../results/bermond-thomassen-digons/DIGON-DEGREE-ORDER.md) and [written audit](../results/bermond-thomassen-digons/AUDIT.md#exact-degreeorder-threshold). This classifies the all-digon guarantee only. No independent review or formalization.

### Bermond–Thomassen: near-minimum-order bounds

The Lean module [`BermondThomassenDigons.lean`](../lean/Conjectures/BermondThomassenDigons.lean) proves the near-minimum-order theorem, its sharpness and the triangle-rescue range, and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/bermond-thomassen-digons/FORMALIZATION.md). [Proof](../results/bermond-thomassen-digons/PROOF.md) and [direct written audit](../results/bermond-thomassen-digons/AUDIT.md). The unrestricted degree-only conjecture remains open; no independent review.

### Meyniel’s conjecture: stage-mass density and its obstruction

[Density certificate](../results/meyniel-cop-number/STAGE-MASS-DENSITY.md) and [sharp extremal proof](../results/meyniel-cop-number/SHARP-STAGE-MASS-OBSTRUCTION.md). [Written audit](../results/meyniel-cop-number/AUDIT.md#stage-mass-density-and-its-obstruction); no independent review or formalization. The lower bound concerns only the certificate.

### Meyniel’s conjecture: mobile quotient endgames

[Formations](../results/meyniel-cop-number/MOBILE-FORMATIONS.md), [residual components](../results/meyniel-cop-number/MOBILE-RESIDUAL-COMPONENTS.md), [moving shadow guards](../results/meyniel-cop-number/MOBILE-SHADOW-GUARDS.md), and [direct written audit](../results/meyniel-cop-number/AUDIT.md#mobile-results). These structural results do not resolve the unrestricted conjecture. No independent review or Lean formalization.

### Meyniel’s conjecture: capacitated staging

The Lean module [`MeynielGuardedTerritory.lean`](../lean/Conjectures/MeynielGuardedTerritory.lean) proves the two-turn staging bounds and is part of the `scripts/verify_lean.sh` package gate. See the [formalization scope](../results/meyniel-cop-number/FORMALIZATION.md). [Direct written audit](../results/meyniel-cop-number/AUDIT.md). Capacitated staging gives a cop-number bound for already guarded territories, with square-root capture for a common stage and uniformly cheaply dominated residual balls. The unrestricted conjecture remains open. The [one-sided saturation theorem](../results/vizing-representative-projections/ONE-SIDED-SATURATION.md) gives a separate weighted bound and attains factor one when just one factor has fibers at least as large as the other factor’s domination number. The [neighborhood-block theorem](../results/vizing-representative-projections/NEIGHBORHOOD-BLOCK-PACKING.md) gives exact factor-one cases via envelope packing, including twofold expansions against unbounded families of toroidal partners. The [multifactor transfer and rook-graph boundary](../results/vizing-representative-projections/MULTIFACTOR-AND-ROOK-BOUNDARY.md) extend representative projections and delimit the fixed-width block certificate.

[Four-edge cut](../results/erdos-gyarfas-abelian-covers/MATCHABLE-FOUR-CUT-CONFORMAL.md) and [five-/six-edge cut](../results/erdos-gyarfas-abelian-covers/FIVE-SIX-CUT-CONFORMAL.md) are written proofs with direct audits, not numerical verifiers.

The Erdős–Gyárfás [matching-block reduction](../results/erdos-gyarfas-abelian-covers/AT-MOST-TWO-MATCHING-COMPONENTS.md) and [Pfaffian witness](../results/erdos-gyarfas-abelian-covers/ODD-THREE-MARK-PFAFFIAN-WITNESSES.md) are written structural arguments. No Lean verification or independent review is claimed.

[The two-nonplanar-block exclusion](../results/erdos-gyarfas-abelian-covers/NO-TWO-NONPLANAR-BLOCKS-FULL-SUPPORT.md) and [occupied-slot switching](../results/erdos-gyarfas-abelian-covers/EVEN-INTERACTION-WITH-OCCUPIED-PORT-SLOTS.md) are written structural partials. No Lean or independent review.

### Chvátal’s toughness conjecture: two-pole protections

[Written proof](../results/chvatal-toughness/SEPARATOR-THETA-HOST.md) and [Node replay](../results/chvatal-toughness/check_theta_host.js) check the two-channel deletion property and the counting bounds. This is a scoped structural exclusion, not a general resolution or independent review.

### Chvátal: oriented slot trees and exact decompositions

The [orientation-pair audit](../results/chvatal-toughness/check_two_owner_bundles.js), and [decomposition audit](../results/chvatal-toughness/check_slot_decomposition.js) supplement the written Hall and Euler-tour arguments. They are finite replays of general identities and constructions, not independent review.

### Chvátal: universal-label full width

The [full-width replay](../results/chvatal-toughness/check_universal_hub_full_width.js) checks quota assignments, cycle removal, gate reuse and exact flow splitting. The [companion replay](../results/chvatal-toughness/check_universal_hub.js) checks the fan criteria. Neither is independent review.

### Chvátal: connected-core fans

[Proof](../results/chvatal-toughness/SEPARATOR-CONNECTED-CORE-FANS.md) and [Node replay](../results/chvatal-toughness/check_connected_core_fans.js) verify origin-specific return balance and connectivity. Partial theorem only.

### Chvátal: core return repair

[Proof](../results/chvatal-toughness/SEPARATOR-CORE-REPAIR.md) and [Node replay](../results/chvatal-toughness/check_core_repair.js) compare exact cut feasibility to exhaustive repairs. Partial theorem only.

### Chvátal: joint direct routing

[Proof](../results/chvatal-toughness/SEPARATOR-CORE-DIRECT-JOINT.md) and [Node replay](../results/chvatal-toughness/check_core_direct_joint.js) compare exact cut feasibility to exhaustive repairs. Partial theorem only.

### Chvátal: ordered core passages

[Proof](../results/chvatal-toughness/SEPARATOR-CORE-ORDERED-PASSAGE.md) and [Node replay](../results/chvatal-toughness/check_core_ordered_passage.js) compare exact cut feasibility to exhaustive repairs. Partial theorem only.

### Chvátal: inward branching

[Proof](../results/chvatal-toughness/SEPARATOR-CORE-BRANCHING.md) and [Node replay](../results/chvatal-toughness/check_core_branching.js) compare exact cut feasibility to exhaustive repairs. Partial theorem only.

### Chvátal: full-width low-excess separator theorem

[Consolidated proof](../results/chvatal-toughness/SEPARATOR-FIVE-RESERVE-EXCESS.md) and [six Node replays](../results/chvatal-toughness/check_five_reserve_excess.js) cover the balanced model only. The entry is unranked and has no independent mathematical review.

### Chvátal: six-reserve terminal closure

[Written proof](../results/chvatal-toughness/SEPARATOR-SIX-RESERVE-FULL-CLOSURE.md) and [audit](../results/chvatal-toughness/SIX-RESERVE-AUDIT.md). The existing separator workflow step also replays the six-reserve support, isolate and matching checks. No independent review or Lean.

### Chvátal: integral mixed shores and fractional endpoints

[Scope and audit](../results/chvatal-toughness/ENDPOINT-TRANSFERS-AUDIT.md). The existing Chvátal package workflow entry also runs the two direct endpoint replays. The [internal review](../results/chvatal-toughness/ENDPOINT-TRANSFERS-AUDIT.md#review-and-order-restriction) records the order restriction on the recursive theorem. No Lean verification.

The same entry point runs the recursive clique-separator allocation budget replay for the endpoint variants.

### Chvátal: leaf sponsorship and nonclique separators

[Written proof and scope](../results/chvatal-toughness/LEAF-SPONSORED-NONCLIQUE-SEPARATORS.md) and [core replay](../results/chvatal-toughness/check_leaf_sponsored_nonclique.js). The existing Chvátal replay entry runs this explicit protected-cycle and budget check. No independent mathematical review or Lean formalization.

### Chvátal: laminar cut transfers and prescribed forests

[Factor transfer](../results/chvatal-toughness/LAMINAR-TWO-FACTOR-TRANSFER.md), [linear-forest extension](../results/chvatal-toughness/LINEAR-FOREST-TWO-FACTOR-EXTENSION.md), and the [bounded replay](../results/chvatal-toughness/check_laminar_two_factor_transfer.js). The direct replay checks the subdivided-prism blossom obstruction, matching-deletion bookkeeping and representative selections; it is not an independent mathematical review or Lean verification.

### Chvátal: bypass resilience and prescribed factors

[Bypass-reserve proof](../results/chvatal-toughness/BYPASS-RESERVE-FACTOR-EXTENSION.md) with [exhaustive-cut replay on finite fixtures](../results/chvatal-toughness/check_bypass_reserve_factor.js) is written only; no independent review or Lean verification.

[Color-aware bypass resilience](../results/chvatal-toughness/COLOR-AWARE-BYPASS-RESERVES.md) extends the exact-cut fixture replay in the same package. The proof is written only and does not assert a connected factor.

### Chvátal: triangle-free spanning factors

[Absolute toughness partial theorem](../results/chvatal-toughness/TOUGH-TRIANGLE-FREE-TWO-FACTOR.md), [nonuniform cap transfer](../results/chvatal-toughness/CAPPED-SUBTOUR-TRIANGLE-FREE-FACTOR.md), and [finite arithmetic replay](../results/chvatal-toughness/check_triangle_free_factor_charges.js). The proof uses Hartvigsen's min-max criterion as a cited theorem, not an independent review of it. No Lean or independent mathematical review.

[Alternating factor quotients](../results/chvatal-toughness/ALTERNATING-CYCLE-FACTOR-COMPONENTS.md) have a written proof and [finite exact parity replay](../results/chvatal-toughness/check_alternating_factor_quotients.js). No Lean or independent mathematical review.

[Square-splice obstruction](../results/chvatal-toughness/SQUARE-SPLICE-BATCH-OBSTRUCTION.md) includes a [bounded prism cut replay](../results/chvatal-toughness/check_square_splice_obstruction.js), not independent review or formalization.

[Private-cycle bypass factors](../results/chvatal-toughness/PRIVATE-CYCLE-BYPASS-GIRTH-FACTORS.md) use a written resilience argument and [bounded cycle-hitting replay](../results/chvatal-toughness/check_private_cycle_bypass.js). No independent review or Lean verification.

[Independent-fibre Hamiltonicity](../results/chvatal-toughness/INDEPENDENT-FIBRE-HAMILTON.md) has a written self-audit and a [bounded quotient-cut and Euler-lift replay](../results/chvatal-toughness/check_independent_fibre_hamilton.js). No independent review or Lean verification.

[Simplicial singleton lifts](../results/chvatal-toughness/SIMPLICIAL-SINGLETON-LIFTS.md) have a written self-audit and a [bounded residual replay](../results/chvatal-toughness/check_simplicial_singleton_lifts.js). No independent review or Lean verification.

[Paired fibre linkage](../results/chvatal-toughness/PAIRED-FIBRE-LINKAGE.md) has a written self-audit and a [bounded routing and residual replay](../results/chvatal-toughness/check_paired_fibre_linkage.js). No independent review or Lean verification.

[Per-interface robustness](../results/chvatal-toughness/FIBRE-CONNECTIVITY-RETENTION.md) has a written self-audit and a [bounded cut and sparse-support replay](../results/chvatal-toughness/check_fibre_connectivity_retention.js). No independent review or Lean verification.

[Mixed-module toughness](../results/chvatal-toughness/MIXED-MODULE-TOUGHNESS.md) has a written self-audit and a [bounded quotient-cut and path-cover replay](../results/chvatal-toughness/check_mixed_module_toughness.js). No independent review or Lean verification.

[Exceptional wide cores](../results/chvatal-toughness/EXCEPTIONAL-WIDE-CORE.md) and [distributed path absorption](../results/chvatal-toughness/DISTRIBUTED-PATH-ABSORPTION.md) have a written self-audit with bounded [exception matching](../results/chvatal-toughness/check_exceptional_wide_core.js) and [prescribed path expansion](../results/chvatal-toughness/check_distributed_path_absorption.js) replays. No independent review or Lean verification.

[Oriented blue capacity](../results/chvatal-toughness/ORIENTED-BLUE-CAPACITY.md) has a written self-audit and an [end-to-end bounded replay](../results/chvatal-toughness/check_oriented_blue_capacity.js) of markings, splices, and physical repair. No independent review or Lean verification.

[Saturated interface repair](../results/chvatal-toughness/SATURATED-INTERFACE-REPAIR.md) has a written self-audit, [undirected switch replay](../results/chvatal-toughness/check_undirected_saturated_repair.js), [same-interface repair replay](../results/chvatal-toughness/check_saturated_interface_repair.js) and [scarce-quota replay](../results/chvatal-toughness/check_scarce_interface_reservation.js). [Spectral pairing extension](../results/chvatal-toughness/SPECTRAL-PAIRING-EXTENSION.md) uses a written audit of all hypotheses of the cited directed Hamiltonicity theorem. No independent review or Lean verification.

## Bardakov–Kozlovskaya’s even-order multivalued-group conjecture

Atharvsinh Jadav (`@Atharvsinh-codez`) prepared the original candidate with Gemini 4 Neon Extra High. The [review](https://github.com/1337isnot1337/solved-conjectures/pull/1105#pullrequestreview-6426432039) identified incorrect bounds. The [revisions](../results/bardakov-kozlovskaya-even-coefficients/REVIEW.md) by OpenAI Codex include counterexamples and new derivations. Successful runs check the stated calculations. Separate OpenAI Codex sessions reviewed the analytic argument and its interval bounds. No Lean formalization is registered (⬜).

See the [proof](../results/bardakov-kozlovskaya-even-coefficients/PROOF.md) and [Regime 2 derivations](../results/bardakov-kozlovskaya-even-coefficients/REGIME2_DERIVATIONS.md). The [original audit](../results/bardakov-kozlovskaya-even-coefficients/AUDIT.md) predates these revisions. Use Python 3.10 or later with `mpmath`, `sympy`, `numpy` and `scipy`. Start each command block at the repository root. The programs keep their checks enabled under `python3 -O`.

The first group checks the boundary identities, the circle integral, the Regime 1 estimates and subcases 2A and 2C. The partition program also checks two midpoint counterexamples and classifies the Regime 2 points through degree 300.

```sh
cd results/bardakov-kozlovskaya-even-coefficients
python3 -O verify/check_coverage.py
python3 -O algebra/probe_depressed_cubic.py
python3 -O algebra/verify_c1_and_probe_c2.py
python3 -O algebra/verify_exact_identities_mp.py
python3 -O algebra/verify_regime1_complete.py
python3 -O analyst/certify_R2_1_and_2A_iv.py
python3 -O analyst/certify_R2_3_iv.py
```

The second group checks exact integer coefficients for even degrees through 130, followed by the interval estimates for G2, G1 and G3.

```sh
cd results/bardakov-kozlovskaya-even-coefficients
python3 -O verify/engine.py
python3 -O verify/stress_to_84.py
python3 -O verify/fast_certify_140.py
python3 -O algebra/certify_G2_D0.py
python3 -O algebra/certify_G1_minor.py
python3 -O analyst/check_G3_return.py
python3 -O analyst/certify_G3_ABC_full_iv.py
python3 -O analyst/certify_G3_D_full_iv.py --part all --workers 4
```

For the optional floating-point comparison, run `python3 -O results/bardakov-kozlovskaya-even-coefficients/analyst/verify_G3_empirical_corners.py` from the repository root.
