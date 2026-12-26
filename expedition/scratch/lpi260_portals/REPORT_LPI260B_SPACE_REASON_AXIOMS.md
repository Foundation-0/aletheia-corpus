# LPI-260B: Space from Reason Alone

## Source and scope

[Max Kanat-Alexander, Space From Reason Alone](https://mkanat.github.io/axioms/space/space_from_reason_alone.html), dated December 14, 2026, proposes a Euclidean representation for finite labels and all legal finite collection descriptions. The accompanying locally captured `reasonspace_PROOF.md` describes the formal statement and proof strategy. We did not independently compile the Lean project or verify the metaphysical interpretation. The source theorem concerns comparisons, not an empirical demonstration that physical space is Euclidean.

SOP-18: the captured index DAG has 11 index/entry nodes and 114 listed outgoing links counting repeated targets; 91 `p_*.html` pages are present. See `fetched/link_dag.txt` for the complete edges and fetch status. Categories include root, complexity, computation, computer, cryptography, math, physics, proof, space, time and the space article. This is an index-link inventory, not proof that all links in every page were traversed.

SOP-9/10: `fetched/gh_repos.json` contains 30 returned public repository records, including `axioms` and `reasonspace`, both with default branch `main`; this is one 30-item response, not a demonstrated complete paginated inventory. The captured records do not establish branch inventories or PR counts; `open_issues_count` is not a PR count. Branch and PR completeness remains unverified.

## Law 2: steelman and adversarial audit

A participant is a finite description of labeled entities combined by binary collection; its share vector is nonnegative, dyadic and sums to one. Swaps and regrouping identify equivalent descriptions. Participation limits questions to distinct participants with distinct supporting labels. Answers are total on permissible questions, absent on forbidden ones, and invariant under regrouping.

- Transitivity orders the alternatives for each subject. It prevents cycles but alone does not give a metric.
- Agreement transfers matching comparison answers from both members to their collection, including the tie case. Its force comes from compatibility with midpoint composition, not from mere preference ordering.
- Separation requires distinct labels to be distinguishable once at least three exist. It rules out certain observationally collapsed models; it is not by itself injectivity of every participant's position.
- Balance makes a collection equally similar to its two members, encoding midpoint symmetry.
- Affinity makes each distinguishable member strictly closer to the collection than to the other member. The strict inequality excludes the displayed ultrametric midpoint tie.
- Stability requires a finite stage at which repeated pairing with one alternative restores a strict preference. This is an Archimedean-style premise; it is not a uniform finite bound across all questions.

The construction and participation rules, finite label set, complete relation over arbitrarily deep finite descriptions, and classical limiting arguments are substantive assumptions. The bounded executable tests sample these assumptions and do not prove the universal forward theorem.

Rational Euclidean drawings in Q^d are compatible with the tests: their real embeddings do not imply that their available points are complete. Finite samples on spheres with chordal distance are Euclidean configurations; intrinsic spherical geodesic distance is a different model and was not tested. Finite-field Hamming samples fail Agreement and Affinity, and the squared Hamming distance matrices have negative Gram minors. The Q_3 example has a midpoint whose p-adic distance to an endpoint ties the full distance, violating strict Affinity; the sampled Q_2 and Q_5 cases also exhibit failures. These do not rule out every ultrametric or every finite-field construction.

The sampled L4 model has no violation among its 17,418 bounded law checks. The former unconditional expectation of a violation was a harness error, not evidence of a global counterexample. For u=(1,0), v=(0,1), both diagonal squared norms are sqrt(2), while the parallelogram identity requires their sum to be 4. Exactly, sqrt(2) differs from 2 because 2 differs from 4. This shows the full L4 norm is not induced by an inner product; it does not identify an axiom failure in the finite sample or establish that its comparison relation has no other Euclidean representation.

The rational 3-4-5 incentre example and its sampled subdivision are Euclidean positive controls, not counterexamples. Arbitrary iterative incentre subdivisions require separate analysis; no convergence or lattice theorem follows from the tests.

## Law 2b: strongest supported repair

For finitely many labels, assume the precise formal rules for all legal finite descriptions and all permissible comparisons, including regrouping, totality, the six laws and unbounded Stability. The source's stated representation theorem supplies an injective Euclidean drawing in dimension at most max(0,n-1), with each collection interpreted by a midpoint, and conversely such a drawing satisfies the rules. This is the source's theorem claim, supported here by finite exact tests and the captured proof guide, not an independently checked proof. It does not assert that finite samples alone determine a unique physical continuum, that all norms are Euclidean, or that the observer can enumerate an infinite completion.

## Turn-0 interpose

`turn0_interpose_260b.json` reports retrieval available, 0 of 7 pillar-matrix hits, and eight candidate RAG records: S97, S85, S79, S110, S90, S37, S263 and S82. A retrieval gate on a returned record is not proof that its operator matches this geometry problem. All seven pillars are marked for deeper checking or confirmation of non-applicability.

## Stage-1 verification

The revised verifier fixes the unjustified L4 expectation, excludes the identically zero Gram row from minor enumeration, uses exact rational halving, and supplies squared Hamming distances. The positive control and both negative Gram witnesses now pass. Output reports 412081 law checks, 681 derived instances and 61 explicit checks. These counts are bounded computational tests, not independent formal proofs. AST inspection found zero float or complex literals and zero assert statements. All three requested modes passed with identical stdout SHA-256 `9a97fbf11874357a3dcd12b52a59e8bc3a7274de12c924ed6a5d0a61ca9ebe19`. A separate isolated normal-mode run took 9.066 seconds; individual timings for the other modes were not measured. See `out_b1.txt`, `out_b2.txt`, and `out_b3.txt`.

## SOP-27 Why-Peel and bridges

T1 observation: finite comparison rules and midpoint descriptions can encode geometry. T2 mechanism: dyadic shares, comparison order, stability and a derived parallelogram identity support an inner-product representation. T3 obstruction: finitely many observed answers, ultrametric ties and non-inner-product norms do not establish the universal premises. T4 test: exhibit exact legal questions and rational witnesses, then independently check the full formal theorem and transfer conditions before any reuse.

Candidate public-safe bridges, all unverified: incentre-lattices could compare exact barycentric subdivision coordinates against midpoint-generated shares; HoloSphere could test chordal versus intrinsic distances on finite spherical samples; point-charges could use a verified Euclidean embedding as geometric input without inferring physical forces; Tidepool spherical geometry could compare geodesic and chordal predicates; math0 could encode share vectors and proof certificates. Each bridge needs an explicit shared operator and domain check before claiming transfer.
