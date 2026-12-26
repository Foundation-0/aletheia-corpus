# Selected Lean verification receipts

These receipts are reproduced here to keep the [status index](lean-status.md) within GitHub’s preview limit. The original topic headings remain in the index.

## Receipt 1

**Bressoud–Goulden’s unimodality conjecture**

Complete for the disproof of the conjecture as stated, which asserts unimodality for both statistics. `BressoudGoulden.main` proves `¬ BressoudGoulden.Conjecture` from the explicit tournament on five vertices, with the cardinality 1680 and the three coefficients 234, 232, 234 evaluated by the kernel on a duplicate-free enumeration of the words. `BressoudGoulden.family_not_unimodal`, `family_coeff_diff` and `family_coeff_symm` prove Proposition 4 symbolically for every $`m\ge4`$. The four-module closure passed strict compilation, the all-owned axiom audit and stock-kernel replay. Unimodality for the major index alone is neither proved nor refuted. [Lean scope](../results/bressoud-goulden-unimodality/README.md#lean-verification) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/bressoud-goulden-unimodality/verification/receipt.json).

The [major-index supplement](../docs/research-results/bressoud-goulden-major-index/README.md) has two partial theorems with no Lean verification. The effective criterion is a written proof and the one-vertex proof uses an exact finite certificate. Neither has independent review.

## Receipt 2

**Fu–Tang–Han–Zeng’s gamma-positivity conjecture for 123-avoiding derangements**

Complete for Conjecture 5.11 of Fu–Tang–Han–Zeng in its equivalent form: for every $`n`$, the excedance polynomial of 123-avoiding derangements has natural-number $`\gamma`$-coefficients, and the central one is positive for even $`n\ge2`$. `FtzGamma.main` proves `FtzGamma.Conjecture`. The nine-module closure passed strict compilation, the all-owned axiom audit and stock-kernel replay. The written lower bound $`\gamma_{2m,m}\ge C_m^2`$ is not formalized. [Lean scope](../results/fu-tang-han-zeng-gamma/README.md#lean-verification) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/fu-tang-han-zeng-gamma/verification/receipt.json).

## Receipt 3

**Blázsik–Lemons one-intersection conjecture**

The [rank theorem, matroid case, strong coloring extension and minimum-order bound](../results/blazsik-lemons-one-intersection/) have written proofs with finite checks. Neither these partial results nor the earlier transversal theorem have Lean verification. [Scope and checks](../results/blazsik-lemons-one-intersection/AUDIT.md) The [reconfiguration theorem](../results/blazsik-lemons-one-intersection/reconfiguration.md) is a written proof with finite checks and no formalization.

## Receipt 4

**Erdős’s triangle-free bipartization conjecture (three-colour, domination, independent set and Vega partial theorems)**

No Lean formalization. The [three-colour theorem](../results/erdos-23-vega/THREE-COLOURS.md) uses an exact computer-assisted proof. Its [domination extension](../results/erdos-23-vega/DOMINATION-THREE.md) uses that theorem and three link inequalities. The [half-weight case](../results/erdos-23-vega/LARGE-INDEPENDENT-SET.md) and the [independence cap](../results/erdos-23-vega/INDEPENDENCE.md) have exact five-draw certificates. These additions have author checks only. The [Vega proof](../results/erdos-23-vega/PROOF.md) has [independent AI review](../results/erdos-23-vega/REVIEW.md).

## Receipt 5

**Erdős’s triangle threshold at six colors**

The [six-color theorem and sharp deletion bound](../results/erdos-1011/) have written proofs with finite computations. No Lean formalization is included. See the [replay instructions](../results/erdos-1011/CONSTANT.md#6-replay) for the Python and C++ checks. The [seven-color coefficient](../results/erdos-1011/SEVEN.md) uses 80 checked colorings and a published graph census. C++ verifiers check the [87-vertex construction](../results/erdos-1011/small_lift.cpp) and the [order-23 bounds](../results/erdos-1011/deletions.cpp) with 88 further certificates. The additional [support](../results/erdos-1011/SUPPORT.md) and [vertex-cover](../results/erdos-1011/COVERS.md) arguments are written proofs.

## Receipt 6

**Heinig’s Andrásfai bipartification conjecture**

The result has a written proof. No Lean formalization is registered. [Proof and review record](../results/heinig-andrasfai-bipartification/).

The transfinite stable-core reduction for Komjáth’s property B problem has an independently reviewed written proof and finite checks of its recoloring argument. It has no Lean formalization. [Proof](../results/komjath-property-b/LOW-CODEGREE-PEELING.md) · [Review](../results/komjath-property-b/PEELING-REVIEW.md)

## Receipt 7

**Cioba–Savvas shutout number conjecture**

Complete for the global degree inequalities underlying Conjectures 3.2 and 3.3 of Cioba–Savvas (2015). The Lean infima are extended natural numbers. The natural-number corollary assumes a nonempty set of winning host degrees. The source paper supplies finiteness and the local-to-global identification. Lean proves for arbitrary finite simple graphs that Breaker prevents an immediate $s$-shutout whenever $s \ge 2$, $D = \Delta(G) \ge 1$, and $2^{1-s} \le D^D / (D+1)^{D+1}$, and via Bernoulli's inequality deduces $\sigma(s) \ge \tau(s) > 2^{s-3}$ for every $s \ge 3$ and $\sigma(s) \ge 2^s / 8$ for every $s \ge 1$. The four-module closure passed strict compilation, the complete 288-declaration all-owned axiom audit (241 theorems, 54 private declarations), and stock-kernel replay. [Lean scope and receipt](../results/cioba-savvas-shutout-number/FORMALIZATION.md).

## Receipt 8

**Gaussian cold spots of type-A root lattices**

The [all-rank proof](research-results/root-a-high-rank-cold-spots/CONTOUR.md) and its [complementary parameter range](research-results/root-a-high-rank-cold-spots/UNIVERSAL.md) are written arguments with rational checks and no independent review or Lean formalization. The earlier high-rank theorem, both dimension-independent endpoint intervals, the all-rank ordering of scalar levels, the one-outlier classification and the positive Hessian and paired-displacement estimates have internally reviewed written proofs and exact finite comparisons. These results have no Lean formalization. [All central levels](research-results/root-a-high-rank-cold-spots/ALL-CENTRAL.md) · [One-outlier theorem](research-results/root-a-high-rank-cold-spots/ONE-OUTLIER.md) · [Scope and checks](research-results/root-a-high-rank-cold-spots/README.md)

## Receipt 9

**Leech lattice cold-spot limit**

**Lean status:** none. The written proof establishes the limiting deep-hole type. A Python verifier checks the coefficient comparison over all 23 types. [Proof and verification scope](research-results/leech-cold-spots-asymptotics/README.md)

The mixed-hole stability criterion and the local $`A_{24}`$ expansion have written proofs and no Lean formalization. Rational enumeration verifies the two Leech coefficients. [Supplement and checks](research-results/leech-cold-spots-asymptotics/MIXED-HOLES-REVIEW.md)

## Receipt 10

**Erdős’s edge-distance problem**

The [limit formula and general upper bounds](../results/erdos-934-line-diameter/) have written proofs with supplementary checks. The [diameter-three classification](../results/erdos-934-line-diameter/REGULAR-THREE.md) and [higher-diameter bound](../results/erdos-934-line-diameter/POWER.md) for distance-regular graphs use exact computations. These partial results have no Lean formalization.

## Receipt 11

**Pattern packing and four-cycle partial results**

[Packing cutoff](../results/blitvic-kammoun-steingrimsson-packing-cutoff/), [four-cycle rigidity](../results/erdos-85-four-cycle-threshold/), [Eulerian square](research-results/wang-yang-eulerian-square/) and [cube dissection](research-results/erdos-769-cube-dissection/) have written proofs and checks only, without Lean.

## Receipt 12

**Simultaneous Ulam decompositions in higher uniformity (partial result)**

Not formalized. The [written proofs](../results/ulam-multiple-decompositions/) include the [one-fewer-input case](../results/ulam-multiple-decompositions/one-less.md) and use the [dense unavoidable hypergraph theorem](https://github.com/1337isnot1337/solved-conjectures/issues/1731) with [supplemental finite checks](../results/ulam-multiple-decompositions/sources.md). The [growing-gap theorem](../results/ulam-multiple-decompositions/band.md) and its [extension](../results/ulam-multiple-decompositions/half.md) have analytic proofs. The [two-fewer-input case](../results/ulam-multiple-decompositions/two.md) includes computer-assisted ordering lemmas for [five-sets](../results/ulam-multiple-decompositions/five.md) and [six-sets](../results/ulam-multiple-decompositions/six.md).

## Receipt 13

**Ryser–Brualdi–Stein near-transversals**

The [last binary extension theorem](../results/ryser-brualdi-stein/README.md#last-binary-extension) is [formalized in Lean](../results/ryser-brualdi-stein/FORMALIZATION.md): exactly $`2^{m+1}`$ block near-transversals for each omitted cell of a connected 2-plex, four disjoint ones, at least $`2m\cdot 2^{m+1}`$ near-transversals in all, and the cyclic example of prime order. The affine transfer theorem, the Hamiltonian lifts and the towers remain written. The [checks](../results/ryser-brualdi-stein/AUDIT.md) cover small instances and the four witnesses in the [Hamiltonian extension](../results/ryser-brualdi-stein/CYCLES.md). No independent review.

## Receipt 14

**Friedgut–Kalai Fourier entropy–influence conjecture**

[Fourier entropy is bounded by a constant times influence](../results/fei-gated-phase-extensions/incidence/BICLIQUES.md) when each fixed-size set of variables occurs in boundedly many monomials. The constant depends on the set size and the bound. The [gated phase theorem](../results/fei-gated-phase-extensions/PROOF.md) covers bounded interfaces and selectors under an influence budget. The general conjecture remains open. [Author checks and a second AI worker’s review](../results/fei-gated-phase-extensions/incidence/AUDIT.md) cover the incidence argument. No Lean verification.

## Receipt 15

**Reed’s ω, Δ, χ conjecture: substitution surplus**

The [earlier substitution comparison](../results/reed-chromatic-substitution-surplus/PROOF.md), [eventual inheritance theorem](../results/reed-chromatic-substitution-surplus/modules.md), [stability theorem](../results/reed-chromatic-substitution-surplus/exceptional.md) and [effective cutoff](../results/reed-chromatic-substitution-surplus/cutoff.md) are written partial results without formalization. See the [review and scope](../results/reed-chromatic-substitution-surplus/SUBSTITUTION-AUDIT.md) for the supporting lemmas and finite checks.
