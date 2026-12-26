# Written results without a shared Lean proof

This table tracks written results without a registered proof in the shared Lean package. “Not formalized” refers to that package. [External proofs and mission checks](verification/prior-art-audit-20261214/lean-credit.md) are recorded separately. The third column gives each result's checked scope and what remains open. When Lean work for a result lands, its row moves to the table in [Lean verification status](lean-status.md) with its new status.

| Note | Status | Checked scope and remaining gap |
| --- | --- | --- |
| Bardakov–Kozlovskaya’s even-order multivalued-group conjecture | Not formalized | [Computer-assisted written proof](../results/bardakov-kozlovskaya-even-coefficients/PROOF.md) by Atharvsinh Jadav with [corrections by OpenAI Codex](../results/bardakov-kozlovskaya-even-coefficients/REVIEW.md). It relies on 50-digit interval arithmetic and has been reviewed only by AI systems. [Kornev’s Theorem 6.3.1](https://arxiv.org/html/2612.02364v1#S6.SS3.Thmtheorem1) proves the sign law separately. The external Lean files cover some identities and finite cases. The sign law and separation theorem remain outside the shared Lean package. |
| Erdős’s planar unit-distance problem (partial) | Not formalized | [Written proofs](../results/erdos-unit-distance-moments/) give a finite moment formula, a sublinear error bound for the Gaussian estimate and a degree bound for coordinates. The scripts check small examples. |
| Signed sets with heterogeneous and biased labels | Not formalized | [Written supplements](../results/borg-signed-set-strictness/) on heterogeneous alphabets and biased labels. [Prior work and scope](../results/borg-signed-set-strictness/AUDIT.md). No independent review. |
| Chvátal’s toughness conjecture (partial) | Not formalized | [Port-restricted substitution](../results/chvatal-toughness/) gives exact written cut and cycle criteria with finite cross-checks; [subcubic tree completion](../results/chvatal-toughness/TUTTE-PADDING.md) uses Tutte matching. [Independent-cut and Euler lifting proof](../results/chvatal-toughness/INDEPENDENT-CUT-HYPERTREES.md) and [tight-cut obstruction](../results/chvatal-toughness/TIGHT-CUT-SUPPRESSION.md) are written only. [Outerplanar support](../results/chvatal-toughness/OUTERPLANAR-SUPPORT.md) is a written conditional theorem. [Bounded-rank lifting](../results/chvatal-toughness/BOUNDED-RANK.md) is a written conditional theorem. [Pruned expander cores](../results/chvatal-toughness/PRUNED-EXPANDER-CORE.md) are a written conditional theorem. [Dense receivers and physical ports](../results/chvatal-toughness/DENSE-RECEIVERS.md) are covered by a written conditional theorem. [Simultaneous sparse-core contraction](../results/chvatal-toughness/SIMULTANEOUS-SPARSE-CORES.md) is a written conditional result. [Flexible excursions](../results/chvatal-toughness/FLEXIBLE-EXCURSION-ROUTING.md) and [matched blocks](../results/chvatal-toughness/MATCHED-EXPANDER-BLOCKS.md) are written conditional results. [Separator signature circuits](../results/chvatal-toughness/SEPARATOR-SIGNATURE-CIRCUITS.md) is a written partial result. No independent review. [Two-pole exclusion](../results/chvatal-toughness/SEPARATOR-THETA-HOST.md) is written and self-audited, not independently reviewed. [Slot-tree and decomposition results](../results/chvatal-toughness/SEPARATOR-SLOT-DECOMPOSITION.md) are written with literal replays, not formalized or independently reviewed. [Universal-label full-width proof](../results/chvatal-toughness/SEPARATOR-UNIVERSAL-HUB-FULL-WIDTH.md) are written with literal replays, not formalized or independently reviewed. [Connected-core fans](../results/chvatal-toughness/SEPARATOR-CONNECTED-CORE-FANS.md) have a written proof and replay only. [Core return repair](../results/chvatal-toughness/SEPARATOR-CORE-REPAIR.md) has a written proof and replay only. [Joint direct routing](../results/chvatal-toughness/SEPARATOR-CORE-DIRECT-JOINT.md) has a written proof and replay only. [Ordered core passages](../results/chvatal-toughness/SEPARATOR-CORE-ORDERED-PASSAGE.md) has a written proof and replay only. [Inward branching](../results/chvatal-toughness/SEPARATOR-CORE-BRANCHING.md) has a written proof and replay only. [Low-excess separator package](../results/chvatal-toughness/SEPARATOR-FIVE-RESERVE-EXCESS.md) has a written proof and replay only. [Six-reserve terminal closure](../results/chvatal-toughness/SEPARATOR-SIX-RESERVE-FULL-CLOSURE.md) has a written proof and bounded checks, without independent review or Lean. [Mixed-shore and fractional endpoint proofs](../results/chvatal-toughness/ENDPOINT-TRANSFERS-AUDIT.md) have an internal review by a second Codex worker. No external refereeing or Lean verification. [Recursive stitching](../results/chvatal-toughness/RECURSIVE-CLIQUE-SEPARATOR-SHORES.md) gives Hamiltonicity at toughness two for graphs of order at least three in the stated class, at any finite depth. [Leaf sponsorship and nonclique separators](../results/chvatal-toughness/LEAF-SPONSORED-NONCLIQUE-SEPARATORS.md) are written partial results with bounded replay only. [Laminar factor transfer and forest extension](../results/chvatal-toughness/LINEAR-FOREST-TWO-FACTOR-EXTENSION.md) are written and self-audited only. [Bypass reserve factor extension](../results/chvatal-toughness/BYPASS-RESERVE-FACTOR-EXTENSION.md) is written with bounded cut replay only. [Triangle-free factor theorems](../results/chvatal-toughness/TOUGH-TRIANGLE-FREE-TWO-FACTOR.md) are written with bounded arithmetic replay only. |
| Square-lattice connective constant (partial) | Not formalized | [Two-sided approximation and locality](../results/square-lattice-saw/) with small exact checks. The exact value remains open. |
| Conforti–Cornuéjols replication conjecture (partial) | Not formalized | [Written proof](../results/conforti-cornuejols-rank-three/PROOF.md) of a reduction and three sufficient conditions in rank three. The general conjecture remains open. |
| Erdős–Nešetřil conjecture (partial) | Not formalized | [Written size bounds and coloring extensions](../results/erdos-nesetril/), plus a computer-assisted proof of the 31-color bound in degree five. The cited preprint input and independent finite checks are distinguished in the [audit](../results/erdos-nesetril/AUDIT.md). |
| GNRS conjecture (partial) | Not formalized | [Written edge-sum theorem](../results/gnrs-edge-sums/) for one exceptional vertex per bounded-genus piece, with finite checks. General clique sums remain open. |
| Online bipartite matching in random vertex order | Not formalized | [Partial theorem](../results/random-order-online-matching/) with [integer certificates](../results/random-order-online-matching/audit.md) and a [perfect-matching extension](../results/random-order-online-matching/perfect.md). The exact optimum remains open. |
| Local stability of the Gaussian tetrahedron | Not formalized | [Written local four-cell theorem](../results/standard-simplex/) and [local voting result](../results/standard-simplex/FOUR_VOTE.md) at every positive correlation below one. Global optimality remains open. |
| Mixing profiles from a prescribed vertex of a regular expander | Not formalized | [Gaussian mixtures and covers](../results/transitive-expander-cutoff/radial-profiles.md) and [construction for each delay law](../results/transitive-expander-cutoff/profile-realization.md). The examples use a prescribed start. |
| Ramsey growth, balanced colourings and stability | Not formalized | [Integrated comparison](../results/erdos-77-ramsey-limit/proof.md) and [deletion theorem](../results/erdos-77-ramsey-limit/stability.md). The [finite check](../results/erdos-77-ramsey-limit/check.py) covers orders through five. |
| Shannon capacity and the limits of finite product tests | Not formalized | [Gap reduction](../results/shannon-capacity/INITIAL-POWERS.md), [limits of bounded tests](../results/shannon-capacity/ALL-SPLITS.md) and [bounds for growing tests](../results/shannon-capacity/FINITE-CERTIFICATES.md). |
| Relay channels, initial slope and exponential converse | Not formalized | [Written criterion](../results/relay-initial-slope/PROOF.md) for unit slope and strict linear converse under stochastic degradation and conditional independence. [Exponential converse](../results/relay-initial-slope/TWO-AUXILIARIES.md) for finite relay channels. |
| Erdős–Tuza’s rainbow disjoint-triangles problem | Not formalized | [Computer-assisted proof](../results/erdos-tuza-rainbow-triangles/proof.md) for degree at least 104 per color. The [integer certificates](../results/erdos-tuza-rainbow-triangles/audit.md#verification-receipt) have standalone checks. |
| Green 27 and sets without unique sums | Not formalized | [Written partial bound](../results/green-27-no-unique-sums/proof.md) with finite checks of sampling, forests, signed substitutions and determinants. No independent review. |
| Square-lattice hard-core model (partial) | Not formalized | [Written criteria](../results/hard-core-square/) for a return to uniqueness, with finite checks of disagreement and insertion identities. |
| Periodic De Gregorio regularity | Not formalized | [Written concentration and arc estimates](../results/de-gregorio-circle/). Global smoothness remains open. |
| Binary symmetric channel reliability (partial) | Not formalized | [Decoding and detection](../results/bsc-reliability/) have matching corrected exponents through critical rate. The general low-rate value remains open. |
| Fixed off-diagonal Ramsey numbers | Not formalized | [Written partial bound](../results/off-diagonal-ramsey-order/), [obstruction](../results/off-diagonal-ramsey-order/flag-obstruction.md) and [finite checks](../results/off-diagonal-ramsey-order/review.md). Matching the upper bound in order remains open. |
| Sudakov’s conjecture on degenerate Ramsey numbers | Not formalized | [Written proof](../results/sudakov-degenerate-ramsey/) of a subquadratic exponent, with finite checks of the embedding procedure. |
| Bourin’s crossed-Heinz partial theorems | Not formalized | The [bounded-input-rank decision theorem](../results/bourin-crossed-heinz/FIXED-INPUT-RANK.md) is exact at fixed rational exponents. The [fixed-Ky-Fan-rank computation](../results/bourin-crossed-heinz/EFFECTIVE-GAP.md) gives certified additive accuracy across all finite dimensions and exponents. Local validity at every positive definite centre is independently reviewed in every dimension and for all exponents. [Theorem](../results/bourin-crossed-heinz/ARBITRARY-CENTRES.md). Reviewed written proofs cover a common spectral interval of endpoint ratio at most √2 and give the leading deficit along every common-shift ray. The general conjecture remains open. [Proof](../results/bourin-crossed-heinz/COMMON-SHIFT.md). |
| Stanley’s pure O-sequence conjecture (partial) | Not formalized | [Written theorem](../results/stanley-pure-o-sequence/) for cyclic flat weights, large cogirth and suitable flats with laminar contractions. Finite checks only. General conjecture open. |
| Coffey–Smith conjecture | Not formalized | Complete proposed unconditional disproof of Smith’s named conjunction: if RH holds the dyadic coefficient square mass is O(N^(-1/2) log³ N), so both proposed positive-fraction sets have density zero for 0<ε<1/4; without RH the polynomial upper bound fails. The weaker Coffey upper-bound assertion alone is not refuted. Internally reviewed; no Lean verification. |
| Chaudhary–Khmiri–Mazhouda conjecture | Not formalized | Complete proposed computer-assisted disproof of the universal automorphic Li-coefficient monotonicity claim. The admissible GL1 imaginary norm twist L(s+8i,χ₋₃) has Re(λ(2)−λ(1))<−3/2, certified by rational interval bounds. No GRH assumption. Internally reviewed; no Lean verification. |
| Merlini–Sala–Sala conjecture | Not formalized | Complete proposed unconditional refutation of the logarithmic and all-ε subpower growth conjecture for the tiny Li term: limsup $`\lvert\lambda_{\mathrm{tiny}}(n)\rvert/n^{1/4}=\infty`$. The authors’ weaker linear stability conjecture is not resolved. Internally reviewed. The shared Lean package does not cover it. |
| Strong colorability at fixed partition width | Not formalized | [Written partial theorem](../results/strong-colorability/) and [author checks](../results/strong-colorability/AUDIT.md). No independent review. |
| Wang–Yang's conjecture | Not formalized | Complete proposed disproof of the author-manuscript Conjecture 1.10: for every fixed coefficient index, the signed forward differences of the Xi coefficients have infinitely many values of each strict sign. Final journal wording has not been checked; the adjacent logarithmic conjecture is separate. Internally reviewed. The shared Lean package does not cover it. |
| Pantone–Bóna’s asymptotic conjecture | Not formalized | Full written asymptotic argument with explicit leading constant, checked canonical decomposition and exact independent small counts. |
| Pantone–Bóna’s third-largest-terminal asymptotic conjecture | Not formalized | All-order proof with explicit leading constant. Supplementary exact counts do not enter the proof. |
| Pantone–Bóna’s second-smallest-terminal asymptotic conjecture | Not formalized | All-order proof with explicit leading constant. Supplementary exact counts do not enter the proof. |
| Alon–Pham’s all-density question for random sumsets | Not formalized | Written solution for prime cyclic groups. Exact examples check witnesses and progression gaps. The fixed-count deficit law uses Eskin and Oh. [Audit](../results/random-sumset-progressions/AUDIT.md) |
| Hegarty’s conjecture on essential subsets in integer bases | Not formalized | [Written proof for every fixed size](../results/hegarty-essential-subsets/proof.md), [sharp cyclic diameter estimate](../results/hegarty-essential-subsets/diameter.md), [monoid extension](../results/hegarty-essential-subsets/monoids.md) and [uniform group bounds](../results/hegarty-essential-subsets/universal.md). [Gaps](../results/hegarty-essential-subsets/gaps.md) and [intervals](../results/hegarty-essential-subsets/intervals.md) in prime cyclic groups. [Self-review and finite checks](../results/hegarty-essential-subsets/REVIEW.md). |
| Mauldin’s matrix-ring dimension problem | Not formalized | [Written classification](../results/mauldin-matrix-subrings/PROOF.md) and [self-audit](../results/mauldin-matrix-subrings/REVIEW.md) with a supplementary matrix check. No independent review. |
| Akbari–Ghandehari–Hadian–Mohammadian’s commuting-graph conjecture | Not formalized | Independently reviewed written proof of the 2004 commuting-graph conjecture for all odd primes $`m \ge 3`$ and composite odd $`m = rk`$, completing all $`m \ge 2`$ and all finite fields $`\mathbb{F}_q`$, with exact finite-field and matrix-ring verification. [Proof](../results/akbari-ghandehari-hadian-mohammadian-commuting-graphs/PROOF.md) · [Review and checks](../results/akbari-ghandehari-hadian-mohammadian-commuting-graphs/REVIEW.md). |
| Ackelsberg–Richter’s density sumset stability problem | Not formalized | Complete written answer to Question 16.7. The finite checks illustrate the strict inequalities. No independent review. [Proof](../results/ackelsberg-richter-density-stability/PROOF.md) · [Scope and checks](../results/ackelsberg-richter-density-stability/REVIEW.md) |
| Zhu–Lin’s spectral Turán problem with two extra colors | Not formalized | [Spectral characterization](../results/chromatic-turan-second-layer/SPECTRAL.md) and [edge maximum](../results/chromatic-turan-second-layer/PROOF.md) with [exact polynomial checks](../results/chromatic-turan-second-layer/verify.py). |
| Micheli–Papikian’s Drinfeld isogeny stabilization conjecture | Not formalized | Independently reviewed written proof of Conjecture 3.10 for all ranks $`r \ge 2`$, all primes $`\mathfrak{p}`$, and all prime powers $`q`$ including wild $`p \mid r`$, with exact finite-field skew-polynomial and Bruhat–Tits verification. [Proof](../results/micheli-papikian-drinfeld-isogeny-stabilization/PROOF.md) · [Review and checks](../results/micheli-papikian-drinfeld-isogeny-stabilization/REVIEW.md). |
| Sokal’s little Domb and Domb conjectures | Not formalized | [Low and interior coefficients of arbitrary Hankel minors](../results/sokal-domb/). Written partial theorem with exact diagnostics. |
| Shramov’s p-Jordan exponent conjecture (Kourovka 21.121(b)) | Not formalized | Independently reviewed written CFSG proof of Kourovka Problem 21.121(b) showing $`e(\Gamma) \le 3`$ (with attainment at $`3`$ via a characteristic abelian $`p'`$-subgroup) for every $`p`$-Jordan group $`\Gamma`$, backed by exact eight-suite Python verification across 2,892 Lie-type groups, all 27 sporadic/Tits groups, unipotent matrix laws, and brute-force subgroup lattices. [Proof](../results/shramov-kourovka-21-121b-p-jordan/PROOF.md) · [Review and checks](../results/shramov-kourovka-21-121b-p-jordan/REVIEW.md). |
| Billey–Konvalinka–Swanson’s tableau log-concavity conjecture | Not formalized | [Proposed proof](../results/bks-tableau-log-concavity/PROOF.md) of Conjecture 8.4 for uniformly chosen partitions. [Author checks](../results/bks-tableau-log-concavity/AUDIT.md) include exact finite examples. No independent review. |
| Billey–Konvalinka–Swanson’s tableau local limit conjecture | Not formalized | [Proposed proof](../results/bks-tableau-local-limit/PROOF.md) of the big-O estimate in Conjecture 8.5. [Author checks](../results/bks-tableau-local-limit/AUDIT.md) cover the hook and subset identities. No independent review. |
| Billey–Konvalinka–Swanson on rectangular tableaux | Not formalized | [Proposed computer-assisted proof](../results/bks-rectangular-tableaux/RECTANGLES.md) of Conjecture 8.3(1). [Author checks](../results/bks-rectangular-tableaux/RECTANGLE-AUDIT.md) include two exact recurrences and two interval certificates. No independent review. |
| Bogo–Li’s partial Hasse self-reciprocity conjecture | Not formalized | Independently reviewed written proof of self-reciprocity of $`\mathrm{ph}_{\mathfrak{p},j}^{\Pi_{17}}(J)`$ for all primes $`p \neq 2, 17`$ plus the $`p = 31327`$ apparent-singularity degree-drop theorem, backed by exact finite-field Cartier–Manin and Picard–Fuchs verification. [Proof](../results/bogo-li-pi17-partial-hasse/PROOF.md) · [Review and checks](../results/bogo-li-pi17-partial-hasse/REVIEW.md). |
| Djellout–Yang’s Hayashi–Yoshida large-deviation conjecture | Not formalized | Independently reviewed written disproof of Conjecture 5.4 (`conj:speed`) via explicit two-gap partial overlap mechanisms showing strict failure of the conjectured $`\sqrt{n}`$-speed LDP, backed by exact algebraic and numerical checks. [Proof](../results/djellout-yang-hayashi-yoshida-ldp/PROOF.md) · [Review and checks](../results/djellout-yang-hayashi-yoshida-ldp/REVIEW.md). |
| Parashar’s regular constituent conjecture | Not formalized | Independently reviewed written proof of Conjecture 1.3 for all $`n,\ell\ge2`$ and every finite commutative local principal ideal ring, with exact integer and cyclotomic-ring computational verification. [Proof](../results/parashar-gln-regular-principal-series/PROOF.md) · [Review and checks](../results/parashar-gln-regular-principal-series/REVIEW.md). |
| Friedgut–Kalai Fourier entropy–influence conjecture (partial) | Not formalized | [Incidence theorem](../results/fei-gated-phase-extensions/incidence/BICLIQUES.md) with a constant depending on the two incidence parameters. The [gated phase theorem](../results/fei-gated-phase-extensions/PROOF.md) has separate hypotheses. The unrestricted problem remains open. |
| Tyomkyn–Uzzell’s twin threshold in strong Turán stability | Not formalized | [Written proof](../results/tyomkyn-uzzell-twins/PROOF.md) using [minimal covers](../results/tyomkyn-uzzell-twins/COVERS.md) and [matching constructions](../results/tyomkyn-uzzell-twins/CONSTRUCTIONS.md). [Finite checks](../results/tyomkyn-uzzell-twins/REVIEW.md). No independent review. |
| Yan–Peng linear hypergraph conjecture | Not formalized | [Written proof](../results/yan-peng-linear-perfection/GENERAL.md) for all fixed uniformities at least three, including the ordinary Turán consequence for Steiner systems. [Self-audit and finite checks](../results/yan-peng-linear-perfection/GENERAL-AUDIT.md). No independent review. |
| Erdős’s jump problem for triples | Not formalized | [Computer-assisted partial result](../results/erdos-1075-triples/). |
| Hall–Tenenbaum’s mean minimum conjecture | Not formalized | [Written proof](../results/hall-tenenbaum-minimum/PROOF.md) of the conjectured order for every fixed length. [Self-audit and finite checks](../results/hall-tenenbaum-minimum/REVIEW.md). No independent review. |
| Erdős’s triangle degree-sum problem | Not formalized | [Computer-assisted proof](../results/erdos-1033-triangle-degree-sums/PROOF.md) of the sharp leading coefficient. [Exact checks and mathematical self-audit](../results/erdos-1033-triangle-degree-sums/REVIEW.md). No independent review. White gives an external Lean proof with additive error below five. |
| Erdős’s unit-circle problem | Not formalized | [Written partial results](../results/erdos-104-unit-circles/) for two or three supported sites. No Lean claim. · [Unrestricted theorem](verification/prior-art-audit-20261214/lean-credit.md) |
| Ackelsberg–Richter’s Freiman theorem for density | Not formalized | Written solution of Question 16.10 under both width conventions. [Proof](../results/ackelsberg-richter-density-freiman/PROOF.md) · [Self-audit and finite checks](../results/ackelsberg-richter-density-freiman/REVIEW.md). No independent review. |
| Erdős–Graham’s two-colour prime covering problem | Not formalized | [Written construction](../results/erdos-467-two-prime-covers/smooth-split.md) and [sharp bound under a middle-prime restriction](../results/erdos-467-two-prime-covers/middle-interval.md) for Erdős 467. [Tradeoff for balanced partitions](../results/erdos-467-two-prime-covers/balanced-partitions.md). [Scope and attribution](../results/erdos-467-two-prime-covers/audit.md) |
| Erdős–Hajnal–Szemerédi independence-ratio problem | Not formalized | [Positive direction](../results/erdos-hajnal-szemeredi-independence/continuum-tree.md) and [negative consistency direction](../results/erdos-hajnal-szemeredi-independence/iteration.md) relative to ZFC. [Author checks](../results/erdos-hajnal-szemeredi-independence/coloring-audit.md). No independent review. |
| Erdős–Graham’s integer cutoffs for forbidden subset sums | Not formalized | Written proofs of the integer-cutoff formulas, nonconvergence and the optimal inverse range. A computer-assisted [extension](../results/erdos-361-critical/TRANSITIONS.md) gives all limits in the outer thirds. No independent review. [Proof](../results/erdos-361-critical/PROOF.md) · [Source record](../results/erdos-361-critical/REVIEW.md) |
| Erdős–Graham’s two-set permutation problem | Not formalized | [Written negative answer](../results/erdos-197-two-set-permutations/) to Erdős 197, with an [author audit](../results/erdos-197-two-set-permutations/AUDIT.md) and supplementary finite checks. An [earlier external submission](../results/erdos-197-two-set-permutations/AUDIT.md#earlier-public-submission) predates this argument. Priority remains under review. |
| Minimal bases of orders four and five | Not formalized | [Written proof](../results/erdos-nathanson-simultaneous-orders/) for the pair four and five and uniform order after finite deletions. [Finite checks](../results/erdos-nathanson-simultaneous-orders/check.py) cover selected congruences and pair comparisons. Self-review only. |
| Ruzsa’s two-sided stability question at the proposed sublogarithmic rate | Not formalized | [Written proof](../results/ruzsa-slow-bases/) with author checks for the [proposed rate](../results/ruzsa-slow-bases/endpoint/review.md) and [smaller exponents](../results/ruzsa-slow-bases/audit.md). No independent review. |
| Cilleruelo’s infinite quasi-sum-Sidon question | Not formalized | [Written negative answer](../results/cilleruelo-infinite-quasi-sidon/README.md) for all prefixes of one increasing sequence. [Self-audit and finite checks](../results/cilleruelo-infinite-quasi-sidon/REVIEW.md). No independent review. |
| Johansen–Helleseth–Kholosha exponential-sum conjectures | Not formalized | Written proofs of the [Gold sum](../results/johansen-helleseth-kholosha/PROOF.md) and [companion identity](../results/johansen-helleseth-kholosha/COMPANION.md), with a [moment calculation](../results/johansen-helleseth-kholosha/CORRELATION.md). The [L-polynomial factorization](../results/johansen-helleseth-kholosha/FACTORS.md) holds for every index. Exact finite checks and author review only. |
| Regular-simplex sphere covering conjecture | Not formalized | The [four-dimensional argument](../results/simplex-sphere-cover/global.md) proves sharpness with a [stability estimate](../results/simplex-sphere-cover/stability.md). The [written disproof](../results/simplex-sphere-cover/proof.md) treats every ambient dimension at least five. The [exact script](../results/simplex-sphere-cover/verify.py) checks the constants and graph cases in dimension four, the deformation in dimensions four through nine and the cube construction in the [asymptotic result](../results/simplex-sphere-cover/limit.md). |
| Lambie-Hanson–Uhrik’s disjoint-type guessing problem | Not formalized | Unranked later derivation after Ye’s earlier answer to Question 6.1 (Zenodo, 19 September 2026). The [written proof](../results/lambie-hanson-uhrik-disjoint-type-guessing/PROOF.md) and [independent internal review](../results/lambie-hanson-uhrik-disjoint-type-guessing/REVIEW.md) cover the independence of bounded-depth guessing. A [supplement](../results/lambie-hanson-uhrik-disjoint-type-guessing/STRONG-GUESSING.md) establishes a stationary-fiber form of strong guessing. The [orientation and coordinate thresholds](../results/lambie-hanson-uhrik-disjoint-type-guessing/ROLE-EXCHANGE-TAIL.md) also have reviewed written proofs. [Tail review and finite checks](../results/lambie-hanson-uhrik-disjoint-type-guessing/TAIL-REVIEW.md). Preservation after small and Cohen forcing has a [reviewed written proof](../results/lambie-hanson-uhrik-disjoint-type-guessing/SMALL-FORCING-REVIEW.md). |
| Erdős–Hajnal’s ordinal-square chromatic problem | Not formalized | [Written proof](../results/erdos-hajnal-ordinal-square-chromatic/PROOF.md) gives the exact order-type transfer in ZFC and uses two cited consistency theorems. The [order classification](../results/erdos-hajnal-ordinal-square-chromatic/MIXED-ORDER-SPECTRUM.md) assumes a cardinal-local witness. Existence in ZFC for the smaller chromatic number remains open. |
| Barrett–Evans–Hall–Kempton’s spectrally extreme graph conjecture | Not formalized | [Full proof](../results/barrett-evans-hall-kempton-se/PROOF.md) uses exact finite certificates for small simple endpoint graphs and analytic reduction to arbitrary real weights. |
| Fallat–Xing rank-two spread conjecture | Not formalized | [Proposed proof](../results/fallat-xing-spread/) with essential integer certificates, external computer-assisted dependencies and [self-audit](../results/fallat-xing-spread/REVIEW.md). No independent review. |
| Unit-distance colourings in three and four dimensions | Not formalized | The [three-space proof](../results/three-space-chromatic/ten.md) gives ten and the [four-space proof](../results/three-space-chromatic/fourteen.md) gives fourteen. Written proofs and finite checks. No independent review. |
| Barrett–Evans–Hall–Kempton’s dandelion conjecture and connected-complement minimum | Not formalized | [Computer-assisted proof](../results/barrett-evans-hall-kempton-dandelion/CONNECTED-EXTENSION.md) with exact finite certificates and an all-orders equality classification throughout the connected complementary class. The [sharp-maximum corollary](../results/barrett-evans-hall-kempton-dandelion/SHARP-MAXIMUM.md) has a written deduction and exact small-order checks. [Independent review](../results/barrett-evans-hall-kempton-dandelion/CONNECTED-REVIEW.md). |
| Chen’s prescribed-parity exact-one-marker conjecture | Not formalized | [Written proof](../results/chen-prescribed-parity-exact-one-marker/PROOF.md), [independent mathematical review](../results/chen-prescribed-parity-exact-one-marker/REVIEW.md) and [finite routing checks](../results/chen-prescribed-parity-exact-one-marker/verify_annulus.py). |
| Chen’s parity-free exact-one-marker conjecture | Not formalized | [Written all-graphs proof](../results/chen-parity-free-exact-one-marker/PROOF.md), [independent mathematical review](../results/chen-parity-free-exact-one-marker/REVIEW.md) and [residual-flow replay](../results/chen-parity-free-exact-one-marker/verify.py). |
| Cameron–Clow path-perfectness with a forbidden path and three isolates | Not formalized | [Cut criterion](../results/cameron-clow-path-perfect-cut/TRACEABILITY-CUT.md) and [ten-color partial result](../results/cameron-clow-path-perfect-cut/TEN-COLORS.md) with [finite checks](../results/cameron-clow-path-perfect-cut/verify.py). |
| Chen’s diameter bound for neighbor counts | Not formalized | [Written proof](../results/chen-diameter-conjecture/PROOF.md) and [author audit](../results/chen-diameter-conjecture/REVIEW.md). Finite tests of transport and variance identities. No independent mathematical review. |
| Han’s simultaneous spherical-harmonic saturation question | Not formalized | Constructs one real orthonormal basis per degree attaining both sharp Lᵖ growth regimes for every basis vector simultaneously. |
| Steinerberger’s closed-geodesic compactness problem | Not formalized | [Written hyperbolic nonattainment proof](../results/steinerberger-closed-geodesic-compactness/HYPERBOLIC.md) and positive attainment theorems for flat manifolds, bi-invariant Lie groups and symmetric or Besse products, with an [independent internal review](../results/steinerberger-closed-geodesic-compactness/REVIEW.md). The shared Lean package does not cover it. |
| Steinerberger’s small-average eigenfunction norm question | Not formalized | Refutes the proposed near-linear lower bound and constructs real spherical bases with optimal aggregate and per-mode L¹ sizes. |
| Steinerberger’s one-sided delay rigidity conjecture | Not formalized | Unranked later derivation after Garzón–Madrid (arXiv:2610.24953). The written proof gives an explicit smooth periodic counterexample and the exact least-period classification. The shared Lean package does not cover it. |
| Simmons–Weiss’s Hausdorff-measure question | Not formalized | Proves natural-Hausdorff-almost-sure non-bad approximation after every irrational translate of a bounded continued-fraction Cantor set. |
| Dougherty-Bliss–Galván–Polley–Shuster’s separable derangement asymptotic conjecture | Not formalized | Refutes every proposed fixed power exponent by exact finite two-branch counting and saturation of the occupation loss. |
| Fan’s interval Riesz capacity-ratio conjecture | Not formalized | Proves the full negative-exponent conjecture and the nontrivial one-dimensional Clark–Laugesen range, with equality conditions. |
| Elizalde–Rivera–Zhuang’s big-descent Schur-positivity conjecture | Not formalized | The [all-degree written proof](../results/erz-big-descent-schur/PROOF.md) includes the exact longest-increasing-subsequence refinement. Two [exact checkers](../results/erz-big-descent-schur/AUDIT.md) accompany the proof. |
| Chern–Fu–Lin’s joint Eulerian equidistribution conjecture | Not formalized | Proves the joint descent and inverse-descent equidistribution of Conjecture 6.2 at every length by exact formal generating functions. |
| Claesson–Dukes–Steingrímsson’s stack-sorting conjecture | Not formalized | The [computer-assisted proof](../results/claesson-dukes-steingrimsson-stack-sorting/PROOF.md) covers every order at least eight. The [replay](../results/claesson-dukes-steingrimsson-stack-sorting/verify.ps1) regenerates the finite coefficient table and checks the exact polynomial identity and the small orders. |
| Charlton et al.’s distinct D’Arcais zeros question | Not formalized | Infinitely many distinct right-half-plane zero values via scaled entire limits, with the inverse-index scale on a positive-density family. Prior non-Hurwitz theorem credited. |
| Lángi–Wang’s disk-average question for convex tilings | Not formalized | Written proofs of the disk-average bounds and logarithmic-density theorem. A floating-point check covers one stage of the construction. [Scope](../results/langi-wang-convex-tiling/) |
| de Joannis de Verclos’s projective rigidity conjecture | Not formalized | [Written proof](../results/de-verclos-projective-rigidity/PROOF.md) and [independent review](../results/de-verclos-projective-rigidity/AUDIT.md). Exact arithmetic checks are supplementary. |
| En Gad–Yaakobi–Jiang–Bruck constant-weight strong WOM coding problem | Not formalized | The [written proof](../results/constant-weight-strong-wom/PROOF.md) proves the capacity and polynomial complexity guarantees. A [reference implementation](../results/constant-weight-strong-wom/verify.py) checks exact-weight encoding and recovery. |
| Degree and girth in Terwilliger’s finiteness conjecture | Not formalized | Written [amenable case at girth at least five](../results/terwilliger-graph-finiteness/GAP.md), partial theorems [across girths](../results/terwilliger-graph-finiteness/SCALES.md) and for [two](../results/terwilliger-graph-finiteness/TWO.md), [six](../results/terwilliger-graph-finiteness/SIX.md) and [seven](../results/terwilliger-graph-finiteness/PROOF.md) common neighbors, with [finite checks](../results/terwilliger-graph-finiteness/FOUR.md) and a [self-audit](../results/terwilliger-graph-finiteness/REVIEW.md). No independent review. |
| Fractional general position conjecture for square grids | Not formalized | The [written proof](../results/fractional-general-position-square-grids/PROOF.md) constructs the exact minimum fractional geodesic cover for every square grid. [Exact checker](../results/fractional-general-position-square-grids/verify.py). |
| Builder–Blocker general position complexity conjecture | Not formalized | The [written proof](../results/builder-blocker-general-position-complexity/PROOF.md) establishes PSPACE-completeness for both starters at diameter two. [Exact minimax checker](../results/builder-blocker-general-position-complexity/verify.py). |
| Welton–Khudairi–Tuite lower general position product conjecture | Not formalized | The [written proof](../results/welton-khudairi-tuite-lower-gp-product/PROOF.md) gives an infinite family with unbounded factor lower general position numbers and a six-vertex maximal set in the product. The [exact regression](../results/welton-khudairi-tuite-lower-gp-product/verify.py) checks the construction by shortest paths. |
| Erdős–Pach on rare distances | Not formalized | Written power bound and all-orders criteria under incidence hypotheses, with finite geometric checks. [Power bound](../results/erdos-132-rare-distances/REVIEW.md) and [incidence criteria](../results/erdos-132-rare-distances/middle-audit.md). |
| Gyárfás’s nearly bipartite graph conjecture | Not formalized | [Five-vertex bound](../results/gyarfas-nearly-bipartite/PROOF.md) for all nearly bipartite graphs. Written proof with essential finite [checks](../results/gyarfas-nearly-bipartite/AUDIT.md#reproduction). |
| Alexandersson’s border-strip conjecture | Not formalized | [All-degree proof](../results/alexandersson-border-strip/ALL-DEGREES.md) with a sharp one-third lower bound from degree three. [Four exact computations](../results/alexandersson-border-strip/VERIFICATION.md) are part of the proof. |
| Dukes’s step-two inversion conjecture | Not formalized | [Proposed computer-assisted proof](../results/dukes-involution-inversions/INVERSION.md) of Dukes 4.1(ii). [The verification record](../results/dukes-involution-inversions/AUDIT.md) covers the finite enclosure through size 4,095 and the rational Fourier estimates. No independent review. |
| Kurşungöz’s generalized q-Bessel unimodality conjecture | Not formalized | [Proposed computer-assisted proof](../results/kursungoz-generalized-q-bessel/PROOF.md) for every multiplicity vector, with essential exact arithmetic and interval certificates. [Author checks and scope](../results/kursungoz-generalized-q-bessel/VERIFICATION.md) include the type A involution consequence. No independent review. |
| Sokal’s Boros–Moll conjecture | Not formalized | [Uniform positivity away from the midpoint](../results/sokal-boros-moll/) for arbitrary Hankel minors of sufficiently large degree. Written partial theorem with [supplementary checks](../results/sokal-boros-moll/AUDIT.md). |
| Roos–Seiringer's conjecture | Not formalized | Complete proposed computer-assisted proof of the full radial Dirichlet kernel assertion. Analytic tails and an essential exact certificate over 184 closed intervals cover the entire positive real axis; source scaling covers all positive chemical potentials. Two independent mathematical/code reviews, a separate priority audit and full replays passed. The unaveraged kernel is outside the claim. No Lean formalization is claimed. |
| Lyon's conjecture | Not formalized | Complete proposed computer-assisted proof for every positive real shape. Analytic tails and an essential exact integer certificate covering 4256 real intervals establish the derivative sign. Two independent mathematical/code reviews and full certificate replays passed. No Lean theorem or partial Lean credit is claimed. |
| Simon's stable-infimum conjecture | Not formalized | Complete proposed proof of the full parameterwise convex order, including the Brownian endpoint. The independent review checks the prior Mellin transform, increasing logarithmic Lévy measures, exponential integrability and conditional Jensen argument. No numerical or finite-case inference is used. |
| Pula–Song–Wanless conjecture | Not formalized | Complete written proof of the all-parameter threshold, including its equality case and unique boundary minimizer. Real-rooted minor equalization and van der Waerden completion replace disputed dependencies. Exact identity checks supplement the proof. The full Minc Problems 14 and 15 remain outside its scope. |
| Billey–Konvalinka–Swanson’s skew-tableau normality conjecture | Not formalized | [Written proof](../results/bks-skew-normality/PROOF.md) of the Gaussian criterion for all skew shapes, including the fixed positive aft limit. Author checks only. |
| Currie's conjecture on complexity 2n+1 and critical exponent | Not formalized | Written proof for all twenty words of the journal and arXiv versions, computer-assisted in finitely many described places, after one independent model referee pass. The standard-library verifier checks the morphism identities, exact factor sets, the hypotheses of the insertion lemmas, the short bispecial factors and the exact inequalities in `Q(λ)` for the 72 families; brute-force cross-checks cover bounded lengths and prefixes. The shared Lean package does not cover it. |
| Fishburn’s regular-polygon threshold | Not formalized | [Written proof](../results/fishburn-polygon-rigidity/proof.md), [self-review](../results/fishburn-polygon-rigidity/review.md) and [finite checker](../results/fishburn-polygon-rigidity/verify.py). |
| Shallit’s divisibility problem for finite automata | Not formalized | [Classification](../results/shallit-divisibility/regular-divisors.md) and [obstruction](../results/shallit-divisibility/residue-obstruction.md) for regular languages of divisors. The [finite checks](../results/shallit-divisibility/source-and-checks.md) cover the arithmetic steps. The unrestricted problem remains open. |
| Dawkins–Nappo–Tong–Zimbizi wild-number conjecture with seven orders remaining | Not formalized | [Orders 37 and 38](../results/wild-number-complete-graphs/order-37/) have a computer-assisted proof with an exact [checker](../results/wild-number-complete-graphs/order-37/verify_37.py) and no independent review. [Orders 39 and 40](../results/wild-number-complete-graphs/order-39/) have a computer-assisted proof with an exact [checker](../results/wild-number-complete-graphs/order-39/verify_39.py) and no independent review. [Orders 43 and 44](../results/wild-number-complete-graphs/order-43/) have a computer-assisted proof with an exact [checker](../results/wild-number-complete-graphs/order-43/verify_43.py) and no independent review. [Orders 19–20, 25–26, 31–32 and 45–46](../results/wild-number-complete-graphs/subdivision/) have a computer-assisted proof with a [rational checker](../results/wild-number-complete-graphs/subdivision/verify.py) and no independent review. [Orders 51 and 52](../results/wild-number-complete-graphs/order-51/) have a computer-assisted proof with a separate [checker](../results/wild-number-complete-graphs/order-51/verify_51.py) and no independent review. [Prior results](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37#results-by-graph-size) cover the other orders from 35 on. The written proof for every `n >= 155` received one independent model referee pass per theorem. @NOELOO6 reports a separate Lean theorem for every order at least 77 and additional smaller orders. [Pinned external theorem](https://github.com/NOELOO6/wild-number/blob/1e499a486d3f778e59600c0c92ec9f64357ec25b/cases/sieve/AllLarge.lean#L9) · [Merged submission](https://github.com/1337isnot1337/solved-conjectures/pull/1102). The standard-library verifier rechecks the local-lemma and cluster-expansion conditions in exact rationals. |
| Non-bent components of quadratic APN maps | Not formalized | The [written proof](../results/quadratic-apn-mask-bound/PROOF.md) gives an unbounded factor over the square-root scale in even dimensions. [Finite checks](../results/quadratic-apn-mask-bound/REVIEW.md) cover matrix identities and small Gold maps. |
| Erdős’s common-difference discrepancy problem | Not formalized | The entropy, concentration and automatic-sequence theorems have written proofs and [author checks](../results/erdos-177-discrepancy/CHECKS.md). |
| The arithmetic Kakeya conjecture | Not formalized | Written partial theorem with an [author audit](../results/arithmetic-kakeya/audit.md) and rational arithmetic checks. No independent review. |
| Erdős–Graham on approximation by unit fractions | Not formalized | [Partial bounds and checks](../results/erdos-312-unit-fractions/REVIEW.md). |
| Overlap-one permutation packings | Not formalized | [Written partial theorems](../results/blitvic-kammoun-steingrimsson-overlap-one/) on Stieltjes moments through length six and for long patterns at fixed gap, Hankel positivity and Stieltjes tails for Part II, Conjecture 10.6. Finite author checks only. No independent review. |
| Burr–Erdős–Graham–Li conjecture on powers | Not formalized | [Uniform density and two-part completeness](../results/erdos-124-powers/) are written partial results with a finite check of the comparison paths. The [quadratic](../results/erdos-124-powers/quadratic-growth.md) and [logarithmic](../results/erdos-124-powers/window.md) criteria are written supplements. |
| Erdős–Sárközy–Sós on gaps in Sidon sumsets | Not formalized | Written proofs with finite Python checks and author audits for the [gap distribution](../results/erdos-153-sidon-gaps/tail-review.md), [triple relations](../results/erdos-153-sidon-gaps/transfer-review.md) and [structured subsets](../results/erdos-153-sidon-gaps/pattern-review.md). The unrestricted problem is open. |
| Erdős essential-component conjecture | Not formalized | Written proofs of the density-one digit-change theorem, the [sharp exceptional-count exponent](../results/erdos-1146-expansion/reciprocal-audit.md) and the lower bound on expansion. No independent review. [Checks and scope](../results/erdos-1146-expansion/AUDIT.md). |
| Erdős–Graham on two harmonic intervals | Not formalized | [Growing totals](../results/erdos-288-harmonic-intervals/), written proof with finite checks. |
| Audenaert’s two-row norm-compression conjecture | Not formalized | Written [uniform lower bound through four thirds, signed comparisons in arbitrary width and trace equality theorem](../results/audenaert-norm-compression/). Exact finite checks. The full exponent question remains open. |
| Erdős’s primitive sets at prescribed scales | Not formalized | [Counting and frequency theorems](../results/erdos-primitive-sequence/). |
| Erdős–Ruzsa prime covers and sparse Jacobsthal gaps | Not formalized | [Missing primes and sparse gaps](../results/erdos-ruzsa-prime-covers/). |
| Lehmer and Lehmer’s problem on consecutive power residues | Not formalized | Written partial result for odd prime exponents and a general product criterion. The [finite checks](../results/erdos-436-power-residue-triples/dec-review.md) cover counting and residues. |
| Komornik’s upper gap conjecture | Not formalized | Scaled spectra, universal expansions without exact overlaps and [uniform counts and sharp gaps for Garsia bases](../results/komornik-upper-gaps/expanding-bases.md). [Checks and scope](../results/komornik-upper-gaps/AUDIT.md). |
| Rainbow four-cycles in typical Latin squares | Not formalized | [Written partial theorem](../results/erdos-810-typical-latin/) and [matrix obstruction](../results/erdos-810-typical-latin/COMMUTATION.md) for Erdős 810, with finite checks and an author audit. Arbitrary colorings remain open. |
| Ma’s generalized Zalcman conjecture | Not formalized | [Written partial theorem](../results/ma-zalcman/) with at most finitely many exceptional pairs. [Source and scope audit](../results/ma-zalcman/audit.md) with numerical kernel checks and exact Milin identities. |
| The real van der Waerden radius under an entry bound | Not formalized | [Partial proof](../results/real-van-der-waerden-radius/) with a [rational certificate](../results/real-van-der-waerden-radius/limit/one_side.py) for the [Gaussian bounds](../results/real-van-der-waerden-radius/limit/phase.md). No independent review. |
| Erdős–Herzog–Piranian disk-covering conjecture | Not formalized | [Written partial results](../results/erdos-509-disk-covering/) on inverse power maps, rotational symmetry, quadratic compositions, two components with diametral support and a strip around collinear roots. Finite rational checks only. |
| Erdős’s primorial gap problem | Not formalized | Written proofs of the density-one theorem, exceptional count and initial interval bounds. [Scope and finite checks](../results/erdos-854-primorial-gaps/audit.md) |
| Erdős–Purdy equal-volume simplices | Not formalized | [Written partial theorem](../results/erdos-purdy-simplex-volumes/) with [exact example and endpoint checks](../results/erdos-purdy-simplex-volumes/REVIEW.md). No independent review. |
| Tyomkyn–Uzzell’s question on the number of vertices with twins | Not formalized | Written partial results with finite checks, including the exact triangle-free case. No independent review. [Proofs and checks](../results/tyomkyn-uzzell-tradeoff/). |
| Ryser’s Latin square conjecture (partial) | Not formalized | [Written proof](../results/ryser-latin-square/many.md) of the many-character obstruction for odd orders. [Checks and scope](../results/ryser-latin-square/many-audit.md). The unrestricted conjecture remains open. |
| Abelian planar difference sets (partial) | Not formalized | [Written bounds on multiplier groups](../results/abelian-planar-difference-sets/) and finite arithmetic checks. A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2495#issuecomment-7718495381) reviewed the argument on 15 December 2026. No external refereeing or Lean verification. The prime-power conjecture remains open. |
| Erdős and Graham’s factorial excess | Not formalized | Computer-assisted two-factor asymptotics and written general lower bounds. The finite inequalities use Arb. [Scope and checks](../results/erdos-400-factorial-excess/REVIEW.md). |
| Erdős’s barrier heights | Not formalized | Written partial theorems on typical prime-factor and divisor heights with [finite checks and review record](../results/erdos-barrier-heights/REVIEW.md). Pointwise divergence and infinitely many barriers remain open. |
| Erdős’s Sidon subset problem | Not formalized | Written bound of 95/174. |
| Erdős’s minimum-length unit-fraction conjecture | Not formalized | [Written partial results](../results/erdos-295-unit-fraction-length/short-intervals.md) for Erdős 295. The [finite checker](../results/erdos-295-unit-fraction-length/check_short_intervals.py) covers sieve weights and signed differences. [Scope and attribution](../results/erdos-295-unit-fraction-length/short-intervals-audit.md) |
| Square-free cubes with three endpoint labels | Not formalized | [Computer-assisted bound](../results/erdos-86-ternary/). |
| Exclude multiplicities of plateaued APN maps | Not formalized | Extremal offsets, concentration for quadratic maps and [bounds under scalar symmetry](../results/plateaued-apn-exclude-multiplicities/scalars.md). [Quotient bounds](../results/plateaued-apn-exclude-multiplicities/QUOTIENT.md). [Scope and finite checks](../results/plateaued-apn-exclude-multiplicities/AUDIT.md). |
| Gyires’s inequality under rank, moment or spectral bounds | Not formalized | [Rank-two proof](../results/gyires-rank-two/), [moment theorem](../results/gyires-rank-two/moment/small-entries.md) and [spectral theorem](../results/gyires-rank-two/centered/). Written partial results with [identity checks](../results/gyires-rank-two/moment/AUDIT.md) and [spectral checks](../results/gyires-rank-two/centered/AUDIT.md). No independent review. |
| Balan–Jiang factorization constant | Not formalized | [Written growth bounds](../results/balan-jiang-factorization/) with [polynomial checks](../results/balan-jiang-factorization/REVIEW.md) and [path and Gaussian checks](../results/balan-jiang-factorization/paths-audit.md). No independent review. |
| Even orders in the Erdős–Herzog–Piranian distance product problem | Not formalized | Written proof with an external computer-assisted entropy estimate. No Lean formalization. [Scope and checks](../results/erdos-1045-even/) |
| Erdős’s dissociated-subset problem | Not formalized | Written proofs cover [large sets](../results/erdos-963-dissociated-subsets/DENSE.md), the [uniform estimate](../results/erdos-963-dissociated-subsets/PROOF.md) and the [energy bound](../results/erdos-963-dissociated-subsets/ENERGY.md). The all-size floor bound remains open. Ozols’s external Lean proof covers divergence with stronger quantitative bounds. |
| Consecutive governors and Erdős’s binomial divisibility problems | Not formalized | Written density theorems for two sites. Dai’s external Lean work on arbitrary lengths for 727 uses Elias’s proof of 396. The [proof audit and finite checks](../results/erdos-727-governor-pairs/pair-checks.md) distinguish the analytic input from local arithmetic computations. No independent review. |
| Ruzsa’s finite attainment problem | Not formalized | [Written proofs](../results/ruzsa-periodic-attainment/) of a general analytic criterion and the exact answer for $`x+y=kz`$. [General](../results/ruzsa-periodic-attainment/criterion-checks.md) and [family](../results/ruzsa-periodic-attainment/checks.md) author checks. No independent review. |
| Erdős’s problem on Sidon subsets of cubes | Not formalized | The [infinite construction](../results/erdos-1206-sidon-cubes/infinite.md) has a written proof. The [finite check](../results/erdos-1206-sidon-cubes/check.py) tests collision identities and height bounds. |

## Notes on individual results

### Erdős’s planar unit-distance problem

The [moment formula, Gaussian estimate and anchor theorem](../results/erdos-unit-distance-moments/) have independently reviewed written proofs and no formalization in the shared Lean package. An [external Lean proof](../results/erdos-unit-distance-moments/README.md#external-lean-proof-of-the-mission-goal) covers a form of the Gaussian estimate. The [example checks](verification.md#erdőss-planar-unit-distance-problem) cover finite algebraic and geometric calculations.

### Binary symmetric channel reliability

The [written partial theorem](../results/bsc-reliability/) has finite checks and no Lean formalization. Its [audit](../results/bsc-reliability/AUDIT.md) separates the three unconditional statements from an application using a proposed linear programming bound.

### Hadamard conjecture: sparse cut certificates and compression

[Proof and audit](../results/hadamard-sparse-cut-certificates/PROOF.md). Rank-size weighted cut certificates give exact completion; a one-extra-cut certificate gives a row replacement under its total-weight hypothesis. Minimum residual type count gives compression to a divisor. The unrestricted conjecture remains open. Direct written self-audit only; no independent mathematical review or Lean verification.

### Gilbreath’s conjecture: sieve bounds and lacunary prime windows

[Proof and audit](../results/gilbreath-prime-window-sieve/PROOF.md). A prime-tuple sieve bounds rare fixed-depth blocks at distinct endpoints; lacunary prime tuples give arbitrarily high local windows despite fixed modular constraints. The left-diagonal conjecture remains open. Direct written audit only; no independent review or formal verification.

### Stanley’s pure O-sequence conjecture

The [half-weight, large-cogirth and flat theorems](../results/stanley-pure-o-sequence/) are written partial results with [finite checks](verification.md#stanleys-pure-o-sequence-conjecture). Their status is recorded in the table above.

### Abelian planar difference sets

The [partial theorems](../results/abelian-planar-difference-sets/) are written proofs without Lean verification. The [audit](../results/abelian-planar-difference-sets/AUDIT.md) describes the finite arithmetic checks and the remaining cyclic case.

### Conforti–Cornuéjols replication in rank three

The [rank-three reduction](../results/conforti-cornuejols-rank-three/) and the three sufficient conditions have a written proof only. See the table above.

### Tuza’s conjecture: single-spine triangles

[Proof and audit](../results/tuza-single-spine-triangles/PROOF.md). The factor-two bound holds when each triangle contains at most one edge of triangle multiplicity at least three, with no bound on book sizes or graph degree. Unrestricted conjecture open. Direct written audit only; no independent review or formal verification.

### Mixing profiles from a prescribed vertex of a regular expander

The [profile classification and cover transfer](../results/transitive-expander-cutoff/) have written proofs and an [internal review](../results/transitive-expander-cutoff/AUDIT.md). There is no Lean formalization.

### Ramsey growth, balanced colourings and stability

The [covering and stability theorems](../results/erdos-77-ramsey-limit/) have written proofs and an [internal review](../results/erdos-77-ramsey-limit/audit.md). There is no Lean formalization.

### Shannon capacity and the limits of finite product tests

The [reduction and finite test bounds](../results/shannon-capacity/) have written proofs and an [internal review](../results/shannon-capacity/AUDIT.md). There is no Lean formalization.

### Relay channels, initial slope and exponential converse

The [slope classification](../results/relay-initial-slope/) and [finite-length converse](../results/relay-initial-slope/TWO-AUXILIARIES.md) have no Lean formalization. The [scope audit](../results/relay-initial-slope/AUDIT.md) distinguishes the slope criterion from the general relay capacity problem.

### Five-cycle double cover conjectures: exact cubic boundary replacements

[Ordinary boundary proof](../results/five-cycle-double-cover-universal-boundary/PROOF.md) and [orientable boundary proof](../results/five-cycle-double-cover-universal-boundary/ORIENTABLE-BOUNDARY.md). Exact cubic replacements preserve every prescribed exterior cover. The signed topology works for every palette of at least five members. Both unrestricted conjectures remain open. Direct written audit only; no independent review or formal verification.

### Rota’s basis conjecture: common-reference exchange distance

[Proof and audit](../results/rota-basis-common-reference-distance/PROOF.md). Latin completion and a rank-two repair handle total exchange distance at most n; the local lemma extends to superlinear defects and gives universal last rows under explicit sparsity hypotheses. Direct written audit only; no independent review or formal verification.

### Erdős–Nešetřil conjecture

The [component and extension theorems](../results/erdos-nesetril/) have written proofs. The degree-five bound of 31 colors uses an exhaustive enumeration and overlap check. No Lean verification.

### GNRS conjecture for edge sums

The [partial theorem](../results/gnrs-edge-sums/) has a written proof and [finite checks](../results/gnrs-edge-sums/audit.md). It is not formalized.

### Tutte’s 5-flow conjecture: prescribed short-factor half-flow pairs

[Proof and audit](../results/tutte-five-flow-short-cycle-factors/PROOF.md). Exact local matching-flow criterion, the pentagon-quotient equivalence, and strand and Hall-slot constructions, sharp pentagon thresholds, and odd-cycle routing. Direct written audit only; no independent review or formal verification.

### Erdős–Gyárfás conjecture: mixed triangle blow-ups and fractional cycle double covers

[Proof and audit](../results/erdos-gyarfas-mixed-cycle-double-covers/PROOF.md). No fractional double cover of weight greater than 27n/65 is possible in a cubic skeleton whose mixed blow-up avoids lengths 4, 8 and 16. A claw-free surface theorem removes all facial and width conditions, and a separate turn-core criterion covers arbitrary mixed expansions. Direct audit only; no independent review or formal verification.

### Square-lattice hard-core model

The [two tests for a return to uniqueness](../results/hard-core-square/) have written proofs and finite checks. The table above records the scope. There is no Lean verification.

### Periodic De Gregorio regularity

The [necessary conditions for blowup](../results/de-gregorio-circle/) have written proofs only. The table above records the remaining global question.

### Local stability of the Gaussian tetrahedron

[Written four-cell theorem](../results/standard-simplex/). The proof has no Lean verification or external review. The table above records its local scope.

### Frankl’s conjecture: conditional occupancy along induced paths

[Proof and audit](../results/frankl-conditional-path-occupancy/PROOF.md). Conditional bounds, uniform weighted limits and repeated bipartite strips with arbitrary within-color interfaces, plus an explicit counterexample to a claimed auxiliary heavy-column theorem. The unconditioned rare-vertex existence in this class is already known. Direct written audit only; no formal or independent verification.

### Stanley’s tree-isomorphism conjecture: joint core reconstruction

[Proof and audit](../results/stanley-joint-core-reconstruction/PROOF.md). Joint component weight/order recovery, colored degree and edge-sum recovery, and wedge tests for repeated internal weights. Direct audit, no independent review or formalization.

### Ryser’s Latin square conjecture

The [approximate character theorem](../results/ryser-latin-square/) is a written partial result at odd orders. [Checks and limits](../results/ryser-latin-square/many-audit.md). A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2497#issuecomment-7718494722) reviewed the argument on 15 December 2026. No external refereeing or Lean verification.

### Erdős Matching Conjecture: matroid basis families

[Matroid bases and covers](../results/erdos-matching-matroid-bases/). The written proofs cover matroid bases, thresholds of bounded total cost, Schubert matroid nonbases and unions of two tests. The unrestricted conjecture remains open. A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2470#issuecomment-7718646157) reviewed the arguments. No external refereeing or Lean verification.

### Alon–Tarsi conjecture: fixed autotopism strata

[Proof and audit](../results/alon-tarsi-autotopism-signed-strata/PROOF.md). Structural parity and exact quotient counts for labeled symmetry strata only. No independent review or formalization.

### Kelly–Ulam reconstruction conjecture: non-main spectral width

[Proof and audit](../results/kelly-ulam-nonmain-spectral-width/PROOF.md). Spectral-width and walk-profile constraints turn balanced changes into isomorphic switches. Restricted without independent review or formalization.

### Linear arboricity conjecture: anchored independent blow-ups

[Proof and audit](../results/linear-arboricity-anchored-blowups/PROOF.md). Odd and even fiber constructions with a shared spare forest; restricted anchored templates only, with direct audit and no independent review or formalization.

### Berge’s strong path-partition conjecture: directed cographs

[Proof and audit](../results/berge-strong-directed-cographs/PROOF.md). An orthogonal coloring for each prescribed optimum on directed cographs. Direct written audit only; no independent review or formalization.

### Linial’s path-partition conjecture: joins and substitutions

[Proofs and audit](../results/linial-path-partition-join-closure/README.md). Exact bidirected joins and packing profiles; directed cographs and profile-based module replacement. Restricted partial proofs only, with direct written audit and no independent review or formalization.

### Gallai’s path decomposition conjecture: signed endpoint absorption

[Proof and audit](../results/gallai-uniform-independent-blowups/ENDPOINT-ABSORPTION.md). Exact signed slot allocation for fixed lifts and simultaneous Euler-tour sign balance. Restricted partial result only; no independent review or Lean work.

### Loebl–Komlós–Sós conjecture: high-degree cores

[Proofs and audit](../results/loebl-komlos-sos-high-degree-cores/README.md). Multiple rounds of leaf absorption, exact high-core boundary via Erdős–Sós rigidity, and a long-arm nonedge relay. Partial only; no independent mathematical review, Lean formalization, or priority claim.

### Gallai’s path decomposition conjecture: uniform independent blow-ups

[Proof and audit](../results/gallai-uniform-independent-blowups/PROOF.md). No Lean formalization or independent review. Restricted result only.

### Online bipartite matching in random vertex order

The [upper bound](../results/random-order-online-matching/) and [perfect-matching theorem](../results/random-order-online-matching/perfect.md) have written proofs with [integer certificates](../results/random-order-online-matching/audit.md). The optimal competitive ratio remains open. A second AI worker reviewed the argument. No Lean verification.

### Strict illumination from a nearly cubical projection

[Strict illumination from a nearly cubical projection](../results/illumination-smooth-planar-products/CUBICAL-PROJECTIONS.md). The projection theorem and its qualitative stability corollary are written proofs. No external review or Lean formalization. The unrestricted conjecture remains open.

### Illumination conjecture: mixed smooth products

[Proof and audit](../results/illumination-smooth-planar-products/PROOF.md). No Lean formalization or independent review. Restricted product result only.

[Fractional product rates and angle-scheme limits](../results/illumination-smooth-planar-products/FRACTIONAL-PRODUCT-RATES.md). No Lean formalization or independent review.

### Gyárfás–Lehel tree packing conjecture: nested-label recognition

[Proof and audit](../results/gyarfas-lehel-nested-label-packing/PROOF.md). No Lean formalization or independent review. Structural result only.

[Double brooms, spiders, and rooted switches](../results/gyarfas-lehel-nested-label-packing/LARGEST-DOUBLE-BROOMS-AND-SPIDERS.md). No Lean formalization or independent review.

### Woodall’s conjecture: balanced single-sink interfaces

[Proof and audit](../results/woodall-balanced-sink-interfaces/PROOF.md). No Lean formalization or independent review. Exact structural reduction; the unrestricted conjecture remains open.

### Cereceda’s conjecture: weighted recoloring fibers

[Proof and audit](../results/cereceda-weighted-recoloring-fibers/PROOF.md). No Lean formalization or independent review. Unrestricted Cereceda remains open.

[Chordal substitution theorem](../results/cereceda-weighted-recoloring-fibers/CHORDAL-SUBSTITUTION.md). No Lean formalization or independent review.

### Vizing’s domination conjecture: representative-cross projections

[Written proof and audit](../results/vizing-representative-projections/PROOF.md). No Lean formalization or independent review. Exact restricted theorem, not an unrestricted resolution.

### Self-avoiding walks on the square lattice

The [finite box bounds](../results/square-lattice-saw/) and [locality comparison](../results/square-lattice-saw/LOCALITY.md) have written proofs with small exact checks. A [second worker](https://github.com/1337isnot1337/solved-conjectures/pull/2480#issuecomment-7718594878) reviewed the proof and corrected the long-piece estimate. No Lean formalization or external review. The exact connective constant remains open.

### List Edge-Coloring (method barrier)

[Written proof and audit](../results/list-edge-coloring/PROOF.md); no Lean formalization. The [absorbing-bands theorem](../results/list-edge-coloring/ABSORBING-BANDS.md) and [prefix-slack theorem](../results/list-edge-coloring/PREFIX-SLACK.md) are written only as well. The full conjecture remains open.

### Hajós cycle decomposition (partial theorem)

[Written proof and audit](../results/hajos-cycle-decomposition/PROOF.md); no Lean formalization. The full conjecture remains open.

### Tuza's shared-edge interface criterion (partial theorem)

[Written proof and audit](../results/tuza-conjecture/PROOF.md); no Lean formalization. Unrestricted Tuza remains open.
