# History

## 25 December 2026 — Strong edge coloring in degree five

OpenAI Codex and Cinna Davis give a computer-assisted proof that 31
colors suffice for every finite simple graph of maximum degree at
most five. This reaches the original Erdős–Nešetřil bound at five.
The parity-refined bound of 29 and the general problem remain open.

https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nesetril/degree-five-31.md

## 25 December 2026 — A lower bound for the Property B problem

For sufficiently large $n$, every $n$-uniform hypergraph without a proper two-coloring has more than $`10^{-12}\,2^n\sqrt{n/\log\log n}`$ edges. OpenAI Codex and Cinna Davis give a [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-901-property-b/CAPPED.md) by integrating a capped second moment over the random order. This strengthens the general lower bound while leaving the order in [Erdős 901](https://www.erdosproblems.com/901) open. The [review and finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-901-property-b/CAPPED-AUDIT.md) cover a written proof. The existing Lean formalization covers the separate codegree result.

## 24 December 2026 — Lean proofs for order-three symmetry in quadratic 3-to-1 functions

[@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the Lean proofs with Claude Sonnet 5.6 in [PR #2881](https://github.com/1337isnot1337/solved-conjectures/pull/2881). The [formalization](results/quadratic-triplicate-functions/FORMALIZATION.md) proves the two-bit projection theorem and the compatible-neighbour criterion. The implication from a good input to a symmetry in the radical test remains a written proof. Both conjectures of Budaghyan, Ivkovic and Kaleyski remain open.

## 24 December 2026 — Lean proof of the four-vertex routing fact for path-pairable planar graphs

New Lean modules by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2882](https://github.com/1337isnot1337/solved-conjectures/pull/2882) prove the [four-vertex routing fact](results/planar-path-pairable-degree/FORMALIZATION.md) used in the four-hub bound $`n/2+3`$, with no assumed theorem. For supply and demand multigraphs on four vertices, if every cut has at least as much supply as demand and every combined degree is even, then edge-disjoint paths in the supply graph meet all demands. The degree bounds are not formalized, and the exact minimum degree remains open. The modules use only the standard axioms.

## 24 December 2026 — Lean proofs of the Green 12 spectral and low-moment bounds

New Lean modules by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2878](https://github.com/1337isnot1337/solved-conjectures/pull/2878) prove the [spectral and low-moment bounds](results/green-12-abelian-mobius-ladder/FORMALIZATION.md) for the ten-vertex Möbius ladder, with no assumed theorem. A set of density $`p`$ in an abelian group of order $`N`$ has at least $`p^{15}N^{10}`$ labelled ladders if every nonconstant Fourier coefficient has magnitude at most $`7p^2/10`$, or if a condition on three low moments holds. The spectral theorem covers finite weighted biregular hosts and every odd ladder length from five. The quarter-density theorem, the rooted bound and the sparse examples are not formalized, and Green’s Problem 12 remains open. The modules use only the standard axioms.

## 24 December 2026 — Lean proof of the Property B internal codegree theorem

New Lean modules by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2876](https://github.com/1337isnot1337/solved-conjectures/pull/2876) prove the [internal codegree theorem](results/erdos-901-property-b/FORMALIZATION.md) for small families without a proper two-coloring, its asymptotic form and the large intersection of two edges, with no assumed theorem. The exact intersection theorems are not formalized, and the minimum size in Erdős Problem 901 remains open. The modules use only the standard axioms.

## 24 December 2026 — Lean proof of the Sylver Coinage fixed-reply and finite-memory theorems

New Lean modules by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2875](https://github.com/1337isnot1337/solved-conjectures/pull/2875) prove the [restrictions on strategies after the opening 16](results/sylver-coinage-16/FORMALIZATION.md): the classification of fixed replies for two generators with even gcd, the three-round obstruction, and the failure of every finite-memory strategy within 100 rounds. Hutchings’s theorem is proved, not assumed. The winner after 16 remains open. The modules use only the standard axioms.

## 24 December 2026 — Lean proof of almost-all routing for hypercube permutations

New Lean modules by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2874](https://github.com/1337isnot1337/solved-conjectures/pull/2874) prove the [almost-all routing theorem](results/szymanski-almost-all/FORMALIZATION.md): for every permutation of the $`n`$-cube, one distribution on routings serves each request with probability at least $`1-Cn^{-1/1000000}`$, with an absolute constant $`C`$. The weighted and partial-permutation forms are included. The side notes are not formalized, and Szymanski’s conjecture remains open. The modules use only the standard axioms.

## 24 December 2026 — Lean proof of the random Cayley graph and forbidden-sums theorems

New Lean modules by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2872](https://github.com/1337isnot1337/solved-conjectures/pull/2872) prove the [forbidden-sums theorem, the random-generator bounds and the resampling estimates](results/random-cayley-independence/FORMALIZATION.md). The low-degree inequality (5) takes the projection identity as a hypothesis. The application to sets that are not sumsets is not formalized, and both full conjectures remain open. The modules use only the standard axioms.

## 24 December 2026 — Lean proof of the large-sample local transversal bounds

New Lean modules by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2870](https://github.com/1337isnot1337/solved-conjectures/pull/2870) prove the [sharp large-sample asymptotic](results/erdos-local-transversals/FORMALIZATION.md) for local transversals of every fixed size and the witness theorem behind it, with no assumed theorem. The two-point bound, the partition construction and the fixed-seven theorem are not formalized, and the fixed-sample questions of Erdős 644 remain open. The modules use only the standard axioms.

## 24 December 2026 — Lean proof of the sharp six-row GTZ bound

New Lean modules by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2869](https://github.com/1337isnot1337/solved-conjectures/pull/2869) prove the sharp bound for [six equal-norm rows](results/gtz-real-submatrices/FORMALIZATION.md), its attainment and a strict improvement when no two rows are orthogonal. The classification of equality cases is not formalized, and the general conjecture remains open. The modules use only the standard axioms.

## 24 December 2026 — Lean proof of the facet count in the Searles counterexample

A new Lean module by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2865](https://github.com/1337isnot1337/solved-conjectures/pull/2865) proves that the eight-atom order has [exactly 35 flippable pairs and 35 chamber facets](results/searles-counterexample/FORMALIZATION.md), with no assumed theorem. Both counts exceed the predicted 34. The exact maxima on eight atoms are not determined. The counterexample and its integer certificate are by [@farilyaz](https://github.com/farilyaz). The module uses only the standard axioms.

## 24 December 2026 — Lean proof of the full monophonic product counterexample family

New Lean modules by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2863](https://github.com/1337isnot1337/solved-conjectures/pull/2863) prove the [color count for every prism length](results/monophonic-product-nordhaus-gaddum/FORMALIZATION.md), so the whole counterexample family to the monophonic product conjecture is formalized with no assumed theorem. The general subdivision lemma and the bound for arbitrary 3-connected cubic graphs are not formalized. The modules use only the standard axioms.

## 24 December 2026 — Lean proof of the small-prime bounds for modular linear hashing

A new Lean module proves the [small-prime bounds](results/modular-linear-hashing/FORMALIZATION.md) for the expected maximum load, with explicit constants and only the standard axioms. The large-prime and real-hashing bounds are not covered. [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the proof in [PR #2861](https://github.com/1337isnot1337/solved-conjectures/pull/2861).

## 24 December 2026 — Lean proof of the superlinear lower bound for Koiran’s two-product problem

New Lean modules by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2857](https://github.com/1337isnot1337/solved-conjectures/pull/2857) prove that two products of unit binomials can differ by a polynomial with [order $`k\log k`$ positive roots](results/koiran-real-tau/FORMALIZATION.md), with only the standard axioms. The upper bounds and the conjecture are not covered.

## 24 December 2026 — Lean proof of the general bound for switching main eigenvalues

New Lean modules by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2852](https://github.com/1337isnot1337/solved-conjectures/pull/2852) prove the [general bound](results/switching-main-eigenvalues/FORMALIZATION.md): one switching misses at most half of the simple integer eigenvalues. The finite reductions, the tree theorem and the conjecture itself are not covered. The modules use only the standard axioms.

## 23 December 2026 — Lean proof of the partial theorem on Erdős–Graham 349

New Lean modules by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2847](https://github.com/1337isnot1337/solved-conjectures/pull/2847) prove the [partial theorem](results/erdos-349-geometric-completeness/FORMALIZATION.md) on completeness of geometric floor sequences below the plastic constant, with only the standard axioms and no assumed theorem. Erdős–Graham 349 remains open.

## 23 December 2026 — Lean proofs of two lift theorems for the Erdős–Hajnal conjecture

New Lean modules by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2846](https://github.com/1337isnot1337/solved-conjectures/pull/2846) prove the [relaxed lift theorem](results/erdos-hajnal-lifts/FORMALIZATION.md) used in the purity reduction for the Erdős–Hajnal conjecture and its companion for ordinary lifts, with only the standard axioms and no assumed theorem. The equivalence of purity with the polynomial bound is not formalized, so the entry’s Lean status is partial.

## 23 December 2026 — Lean proof of the lower bound for Grekos’s typical order problem

New Lean modules prove the [lower-bound construction](results/grekos-typical-order/FORMALIZATION.md) of Grekos’s typical order problem, so that $`S(3)=5`$ holds for subsets of $`\mathbb N`$ with no assumed theorem. The conditional statement of the root module is superseded. The reduction from integer sets bounded below and the extension to infinite abelian groups are not formalized. The modules use only the standard axioms. [FarzanAhmedHossain](https://github.com/1337isnot1337/solved-conjectures/pull/2836) contributed the Lean proof with Claude Sonnet 5.5.

## 23 December 2026 — Lean proof of the recurrence theorem for dice ties

New Lean modules prove the [recurrence theorem](results/jeffries-dice-tournaments/FORMALIZATION.md): for a finitely supported probability law on the integers, infinitely many roll counts with equal chances of a positive and a negative sum force the law to be symmetric and force a tie at every roll count. The eventual sign on each residue class is not formalized. The proof follows the written argument, with a local argument in place of the continuation for two special phases. The reduction from two dice to their difference law is not part of the Lean statement. The modules use only the standard axioms. [FarzanAhmedHossain](https://github.com/1337isnot1337/solved-conjectures/pull/2826) contributed the Lean proof with Claude Sonnet 5.5.

## 23 December 2026 — Lean proof of the Tutte limit for regular graphs

New Lean modules prove that [the growth rate of the Tutte polynomial exists](results/random-cluster-regular/FORMALIZATION.md) on regular graphs with few short cycles and does not depend on the sequence, for $`x,y\gt0`$, on the axes for bridgeless graphs, and at the origin. No theorem is assumed. The explicit formulas are not formalized. The modules use only the standard axioms. [FarzanAhmedHossain](https://github.com/1337isnot1337/solved-conjectures/pull/2817) contributed the Lean proof with Claude Sonnet 5.6.

## 23 December 2026 — Lean proof of Dukes’s parity conjectures for signed involutions

New Lean modules [prove Conjecture 4.1(iv) and (v)](results/dukes-signed-involutions/FORMALIZATION.md) for every $`n\ge4`$, with no assumed theorem. Ranks up to 160 are checked by kernel computation and larger ranks by a Fourier estimate whose constants differ from the written proof. The type B statements are not formalized. The modules use only the standard axioms. [FarzanAhmedHossain](https://github.com/1337isnot1337/solved-conjectures/pull/2808) contributed the Lean proof with Claude Sonnet 5.6.

## 23 December 2026 — Lean disproof of Rivero's tail-equivalence conjecture

New Lean modules [disprove the conjecture](results/rivero-tail-equivalence/FORMALIZATION.md) with no assumed theorem. For a compound Poisson process that drifts to minus infinity, the ratio of the two tails has limits below 13 and above 131 along two sequences. The process is simpler than the written one: it has no Brownian part and its jump law is discrete. The process with Brownian noise and the general two-sided bound are not formalized. The modules use only the standard axioms. [FarzanAhmedHossain](https://github.com/1337isnot1337/solved-conjectures/pull/2806) contributed the Lean proof with Claude Sonnet 5.6.

## 23 December 2026 — Lean proof of the near-complete unavoidable hypergraph estimate

A new Lean module proves the [two-sided estimate](results/unavoidable-near-complete/FORMALIZATION.md) for the largest unavoidable r-uniform hypergraph near complete density, with no assumed theorem. This answers Question 6.5 of Bucić, Draganić, Sudakov and Tran. The written proof quotes a graph theorem of Bucić, Draganić and Sudakov; the Lean proof replaces the needed case by a direct argument. The complementary estimate is not formalized. The module uses only the standard axioms. [FarzanAhmedHossain](https://github.com/1337isnot1337/solved-conjectures/pull/2805) contributed the Lean proof with Claude Sonnet 5.6.

## 22 December 2026 — Lean proof of the triangular quadruple conjecture

New Lean modules prove [Conjecture 1.3 of Filipin, Fujita and Jurasić](results/filipin-fujita-jurasic-triangular-dn-quadruples/FORMALIZATION.md) with no assumed theorem. For every odd positive integer $`k`$ with $`p=4k\pm1`$ prime and $`n=(p^2-1)/8`$, no triangular $`D(n)`$-quadruple contains $`n`$ and $`2n`$. The proof keeps the written plan of Pell descent, Padé–Rickert approximation and strong divisibility. The finite cases are checked by the Lean kernel and do not use the Python verifier. The composite supplement is not formalized. The modules use only the standard axioms. [FarzanAhmedHossain](https://github.com/1337isnot1337/solved-conjectures/pull/2801) contributed the Lean proof with Claude Opus 5.6.

## 22 December 2026 — Lean proof of the dimension-free Bapat–Gurvits stability bound

New Lean modules prove the [stability bound for mixed discriminants](results/bapat-gurvits-stability/FORMALIZATION.md) with constant 1/50 in every dimension at least two, with no assumed theorem. This answers Eriksson’s question. The permanent bound for doubly stochastic matrices is proved too. The written proof quotes a theorem on ternary determinantal representations. The Lean proof replaces it by a convexity statement for the roots of stable forms. The more general bound for balanced real stable polynomials is not formalized. The modules use only the standard axioms. [FarzanAhmedHossain](https://github.com/1337isnot1337/solved-conjectures/pull/2800) contributed the Lean proof with Claude Opus 5.6.

## 22 December 2026 — Nine Lean proofs on the mission definitions

[Jaaaayden](https://github.com/Jaaaayden) contributed [nine proofs](https://github.com/1337isnot1337/solved-conjectures/pull/2799) written with Claude Opus 5.6. The [mission proof index](integrations/mission-proofs/README.md#proofs-checked-against-the-mission-definitions) links each proof to its precise statement. All 17 entries passed the type and axiom checks, a joint import and separate kernel replays. The shared Lean package and its verification badges are unchanged.

## 22 December 2026 · Matijasevick’s odd-target conjecture

[ahrazzle](https://github.com/1337isnot1337/solved-conjectures/pull/2804) used Kneser’s theorem to prove the sparse case of Freiman’s lemma. The [Lean proof of Conjecture 9.4](results/erdos-361/FORMALIZATION.md) now holds without that extra hypothesis.

## 22 December 2026 — Twenty-seven contributed Lean formalizations

[FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the next 27 formalizations with Claude Opus 5.6. They complete 25 entries. The Erdős–Galvin–Hajnal independence result and Weetman’s finiteness conjecture remain partially formalized.

The original pull requests are [#2762](https://github.com/1337isnot1337/solved-conjectures/pull/2762), [#2763](https://github.com/1337isnot1337/solved-conjectures/pull/2763), [#2764](https://github.com/1337isnot1337/solved-conjectures/pull/2764), [#2767](https://github.com/1337isnot1337/solved-conjectures/pull/2767), [#2768](https://github.com/1337isnot1337/solved-conjectures/pull/2768), [#2770](https://github.com/1337isnot1337/solved-conjectures/pull/2770), [#2771](https://github.com/1337isnot1337/solved-conjectures/pull/2771), [#2772](https://github.com/1337isnot1337/solved-conjectures/pull/2772), [#2773](https://github.com/1337isnot1337/solved-conjectures/pull/2773), [#2774](https://github.com/1337isnot1337/solved-conjectures/pull/2774), [#2775](https://github.com/1337isnot1337/solved-conjectures/pull/2775), [#2776](https://github.com/1337isnot1337/solved-conjectures/pull/2776), [#2777](https://github.com/1337isnot1337/solved-conjectures/pull/2777), [#2778](https://github.com/1337isnot1337/solved-conjectures/pull/2778), [#2779](https://github.com/1337isnot1337/solved-conjectures/pull/2779), [#2780](https://github.com/1337isnot1337/solved-conjectures/pull/2780), [#2781](https://github.com/1337isnot1337/solved-conjectures/pull/2781), [#2782](https://github.com/1337isnot1337/solved-conjectures/pull/2782), [#2783](https://github.com/1337isnot1337/solved-conjectures/pull/2783), [#2784](https://github.com/1337isnot1337/solved-conjectures/pull/2784), [#2785](https://github.com/1337isnot1337/solved-conjectures/pull/2785), [#2786](https://github.com/1337isnot1337/solved-conjectures/pull/2786), [#2787](https://github.com/1337isnot1337/solved-conjectures/pull/2787), [#2788](https://github.com/1337isnot1337/solved-conjectures/pull/2788), [#2793](https://github.com/1337isnot1337/solved-conjectures/pull/2793), [#2794](https://github.com/1337isnot1337/solved-conjectures/pull/2794) and [#2796](https://github.com/1337isnot1337/solved-conjectures/pull/2796).

## 22 December 2026 — Lean proof of the Bell–Skandera conjecture

New Lean modules prove the [Bell–Skandera conjecture](results/bell-skandera/FORMALIZATION.md) in every degree with no assumed theorem. If a polynomial has natural number coefficients, constant term one and only real zeros, its coefficients count the faces of a finite simplicial complex. The sufficiency half of the Kruskal–Katona theorem, Newton’s inequalities, a trace bound of Smyth’s type and bounds in the style of Shing and Xie are proved in the form needed. A finite check of cells replaces the interpolation. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of Arista and Rivero’s uniqueness conjecture

A new Lean module proves [Arista and Rivero’s uniqueness conjecture](results/arista-rivero-uniqueness/FORMALIZATION.md) with no assumed theorem. For a real Lévy process that is killed at an independent exponential time or not killed, a probability measure on the positive half-line solves the renewal equation exactly when the exponential functional is almost surely finite and has this law. So two probability densities that solve the density equation agree almost everywhere. The module also proves the stability estimate for Laplace transforms. It uses only the standard axioms.

## 22 December 2026 — Lean proof of Weetman’s finiteness conjecture for one local common neighbor

New Lean modules prove that a connected [locally strongly regular graph](results/weetman-locally-strongly-regular/FORMALIZATION.md) with local parameter $`\mu=1`$ is finite, for every $`\lambda`$ and with no assumed theorem. This includes the case $`\lambda\gt0`$ of the written proof. For $`\mu\ge2`$ they prove finiteness when $`\lambda\le\mu`$ or $`\lambda^2\le k`$, and under a condition on the local eigenvalues. The remaining parameters with $`\mu\ge2`$, settled in Chen’s paper, are not formalized, so the entry’s Lean status is partial. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the Horňák–Woźniak conjectures

A new Lean module proves [both conjectures of Horňák and Woźniak](results/hornak-wozniak/FORMALIZATION.md) with no assumed theorem: admissible tripods, and admissible four-arm trees with a one-edge arm whose tripod is admissible, are arbitrarily vertex decomposable. It also proves the existence theorem for every prescribed shortest arm. The earlier modules left open the case where every part is small and the four-arm case. The new one replaces the quoted reduction by a proved one. It uses only the standard axioms.

## 22 December 2026 — Lean proof of the concentration estimate for Erdős’s square-modulus question

A new Lean module proves [Theorem 2 and Corollaries 3 and 4](results/erdos-676-square-density/FORMALIZATION.md) with no assumed theorem. They are the uniform bound for the number of hitting bases of a random integer, the strong law for a random profinite integer, and the count of one-sided approximations with square denominators for almost every real number. Theorem 1 was formalized earlier, so all numbered results of the written proof are now covered. The module uses only the standard axioms.

## 22 December 2026 — Lean disproofs of Conjectures 2.8 and 5.1 of Alon, Friedgut, Kalai and Kindler

A new Lean module completes the [formalization](results/afkk-random-induced-subgraphs/FORMALIZATION.md) with no assumed theorem. It disproves Conjecture 2.8 for the positively associated laws, for the strictly positively associated laws and for the binomial law alone. It disproves Conjecture 5.1, also with a cover in place of a partition. It proves the version for regular graphs of degree half their order. An earlier module disproved Conjecture 2.9. The new module uses only the standard axioms.

## 22 December 2026 — Lean proof of the counterexamples to Alexandersson’s graphical dist conjecture

Lean modules now prove both parts of the [counterexample to Alexandersson’s graphical dist conjecture](results/alexandersson-graphical-dist/FORMALIZATION.md) with no assumed theorem. For every even $`r\ge2`$ a connected chordal graph of width two has a graphical dist polynomial with at least $`r`$ distinct nonreal zeros. The orientation count of the 71-vertex graph is proved in full, and its polynomial has exactly two nonreal zeros. Both had been verified only in part. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of attainment for the Ćurgus–Mascioni root-matching distance

A new Lean module proves all four parts of the [answer to the question of Ćurgus and Mascioni](results/curgus-mascioni-frechet/FORMALIZATION.md) with no assumed theorem. For every differential operator with constant coefficients and nonzero constant term, the largest root-matching distance over polynomials of bounded degree is attained. The limit at infinite root diameter is the optimum in lower degree. The quadratic example of nonuniqueness and the value and extremizers of the cubic example are proved too. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of the Mazák–Zrubák conjecture on complete graphs minus an edge

A new Lean module proves [Conjecture 2 of Mazák and Zrubák](results/circular-index-complete-minus-edge/FORMALIZATION.md) with no assumed theorem. For every even $`d\ge6`$ the complete graph on $`d+1`$ vertices with one edge removed has circular chromatic index $`d+1`$. Earlier modules proved Steps 1–4 and Lemma 5. The new one proves the boundary comparisons, the contradiction and the final equality. It uses only the standard axioms.

## 22 December 2026 — Lean proof of the beta-prime convolution identity

A new Lean module proves [Ferreira and Simon’s beta-prime identity](results/ferreira-simon-beta-prime/FORMALIZATION.md) with no assumed theorem. For every $`a\gt0`$ and $`0\lt b\lt1/2`$ the sum of two independent beta-prime variables with parameters $`a,b`$ has the law stated in their conjecture. The Lean proof compares moments of negative order and uses no hypergeometric function. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of the diagonal Mittag–Leffler conjecture

A new Lean module proves [Ferreira and Simon’s diagonal conjecture](results/ferreira-simon-diagonal/FORMALIZATION.md) with no assumed theorem. The value $`E_{a,a}(-1)`$ of the Mittag–Leffler function is strictly increasing in $`a`$ on $`(0,1)`$. The module proves Pollard’s integral formula, which the earlier module assumed, and the limits $`0`$ and $`1/e`$ at the ends of the interval. It uses only the standard axioms.

## 22 December 2026 — Lean proof of the asymptotic modes of plactic centralizer coefficients

A new Lean module proves the [asymptotic position of every mode](results/sagan-wilson-plactic-mode/FORMALIZATION.md) of the plactic centralizer coefficients with no assumed theorem. Every mode $`k_n`$ satisfies $`k_n/n\to1/(2\log2)`$, both for the coefficients of Sagan and Wilson and for the numbers of packed centralizer words. Their Conjecture 7.3(d) therefore fails for all sufficiently large $`n`$. The failure at length ten was proved earlier. The module proves the facts about the plactic monoid that the written proof cites. It uses only the standard axioms.

## 22 December 2026 — Lean proof of the revstack interlacing conjecture for every order

New Lean modules prove [Dukes’s Conjecture 5.6](results/dukes-revstack/FORMALIZATION.md) for every $`n\ge3`$: the negative roots of consecutive penultimate-pass revstack descent polynomials are simple and strictly interlace. Earlier modules cover the enumeration, the transitions through $`127\to128`$ and the induction step. The new ones prove the analytic estimate for every $`n\ge128`$, with the pole expansion taken from the modules on Rossi’s permutohedron conjecture. They use only the standard axioms and no assumed theorem.

## 22 December 2026 — Complete Lean proof of the Kovalev disproof

A new Lean module completes the [disproof of Kovalev’s Conjecture 6.1](results/kovalev-hardy-duality/FORMALIZATION.md). In every matrix order at least 500001, and in fact at least 1001, a positive diagonal matrix violates the lower of the two conjectured inequalities. The norms are averages over the uniform measure on the sphere, and the dual norm ranges over all real matrices. The Lean proof uses a different family of matrices from the written one, which avoids the Bessel-function estimates. It uses only the standard axioms and no assumed theorem. The upper inequality is not decided.

## 22 December 2026 — Lean proof of cosimple zonotope examples of every excess

A new Lean module proves the general part of the [answer to Question 1.17 of Blanco, Criado and Santos](results/cosimple-zonotope-containment/FORMALIZATION.md). For every $k\ge2$ there are cosimple lattice zonotopes with $d+k$ generators in arbitrarily large dimensions $d$ that contain no strong lonely runner zonotope of dimension $d$, even after translation. Every spanning cosimple list of nonzero lattice vectors whose zonotope has a translate inside consists of the original generators up to signs and order. The 36-dimensional example was proved earlier. The module uses only the standard axioms and no assumed theorem.

## 22 December 2026 — Complete Lean proof of the strong and weak order ratio

A new Lean module proves the whole [theorem on the ratio of strong and weak orders](results/le-qiu-order-ratio/FORMALIZATION.md) with no assumed hypothesis. For every order $`n\ge10`$ the maximum over subsets of the cyclic group is $`(n-1)/D(n)`$, where $`D(n)`$ is the least weak order of a consecutive pair. Every maximizer is a pair with generating difference, and noncyclic abelian groups of the same order have a smaller maximum. Orders two to nine and the asymptotic are included. Kneser’s theorem, an assumption of the earlier module, comes from the module on Plagne’s conjecture. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of the FCC/BCC cold-spot theorem

A new Lean module proves the [cold-spot theorem](results/betermin-fcc-bcc-cold-spots/FORMALIZATION.md) for the checkerboard lattices $`D_n`$ and their duals in every dimension $`n\ge3`$: at every positive Gaussian scale the minimizing translations are exactly the deep holes, and both are listed explicitly. In dimension three these are the FCC and BCC lattices of Bétermin’s conjecture. The case of $`D_n`$ with $`n\ge4`$ was proved earlier by Yu Li and Qihang Wang ([doi:10.5281/zenodo.23567522](https://doi.org/10.5281/zenodo.23567522)). The module uses only the standard axioms and no assumed theorem.

## 22 December 2026 — Lean proof of the polynomial face bound for hypertournament dice

A new Lean module proves the polynomial face bound of the [hypertournament dice theorem](results/jeffries-hypertournaments/FORMALIZATION.md). For fixed $`r`$, dice with $`O_r(n^r)`$ faces realize any prescribed weak orders of win counts on every group of two to $`r`$ players. The number of faces does not depend on the prescription. Together with the earlier module, which proves the count $`g(r)\cdot n!`$, both face counts of the written theorem are now verified. The module uses only the standard axioms and no assumed theorem.

## 22 December 2026 — Lean proof of the equality case of the adjacency Nordhaus–Gaddum bound

A new Lean module proves the equality case of the [adjacency Nordhaus–Gaddum bound](results/abreu-brondani-adjacency-nordhaus-gaddum/FORMALIZATION.md) of Abreu, Brondani, de Lima and Oliveira. For a simple graph on $`n\ge2`$ vertices, equality holds exactly when $`n=4t`$ and the graph consists of four classes of size $`t`$ along a path, with cliques at the ends and independent sets inside. The module also determines the Seidel matrices of maximum spread at every order. A determinant calculation replaces the classification theorem of Haemers and Topcu that the written proof cites. With the inequality proved earlier, Conjecture 17 now has a complete Lean proof. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the sharp constants for minimal covering systems

A new Lean module proves Martins’s upper bounds for [minimal covering systems with distinct moduli](results/erdos-1188-covering-systems/FORMALIZATION.md), which the earlier Lean proof took as a hypothesis. For every integer $`x\ge2`$ it gives $`k(x)\le(1-\log2)x+24x/\log x`$ and $`\log F(x)\le(1-\log2)x\log x+25x`$. With the lower bounds proved earlier, both limits in Martins’s Question 6.7 now hold in Lean with no hypothesis. The module also proves that systems omitting at least $`\varepsilon x`$ of the eligible moduli are rare, which is the first consequence in the last section of the written proof. The statement there on prescribing large moduli is not formalized. The modules use only the standard axioms.

## 22 December 2026 — unconditional Lean proof of the reciprocal growth theorem

A new Lean module proves the divisor estimate that the [reciprocal growth theorem](results/erdos-consecutive-reciprocal-growth/FORMALIZATION.md) took from a paper of Ford. With $`\delta=1-(1+\log\log2)/\log2`$ there is a constant $`C`$ such that at most $`CZ/(\log y)^\delta`$ positive integers up to $`Z`$ have a divisor in $`(y,8y]`$, for all $`y\ge2`$ and $`Z\ge y^2`$. The proof is elementary and does not use Ford’s theorem. Together with the earlier construction, the theorem now holds in Lean with no hypothesis: some increasing sequence of positive integers, no term of which is a sum of two or more consecutive terms, has reciprocal sum of exact order $`(\log\log x)^2`$. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the cyclic orbit code results at half dimension

A new Lean module proves the consequences of the [nonexistence theorem for binary Sidon spaces](results/binary-sidon-spaces/FORMALIZATION.md) for cyclic codes. Let $`E`$ be the field with $`2^{2k}`$ elements and let $`k\ge4`$. The only cyclic code of $`k`$-dimensional binary subspaces of $`E`$ with distance at least $`2k-2`$ consists of the scalar copies of the subfield with $`2^k`$ elements, and it has $`2^k+1`$ members. The largest minimum distance of a full-length orbit is $`2k-4`$. The module also proves that $`E`$ has a binary Sidon space of dimension $`k`$ exactly when $`k\le3`$. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the augmented pentagon density bounds

A new Lean module completes the proof of the [density theorem](results/turan-augmented-pentagon/FORMALIZATION.md) for augmented graphs. For every finite graph of chromatic number three and every uniformity $`r\ge2`$, the Turán density of the augmented hypergraph exists and lies between $`1/(728r)`$ and $`1/r`$. The density of the augmented pentagon therefore has order $`1/r`$, which answers the question of Pikhurko, Yang and Zhu. The lower bound comes from the construction that was formalized earlier. The facts that the written proof recalls for the upper bound are proved as well. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the asymptotic average-degree occupancy conjecture

A new Lean module proves [Conjecture 12](results/buys-van-den-heuvel-kang-occupancy/FORMALIZATION.md) of Buys, van den Heuvel and Kang with no assumed theorem. For every $`\varepsilon\gt0`$, the average size of an independent set in a triangle-free graph with $`n`$ vertices and sufficiently large average degree $`d`$ is at least $`(1-\varepsilon)n\log(d)/d`$. The same bound is proved for the hard-core model, uniformly for all fugacities up to one. The proof starts from the pointwise bound that was formalized earlier. The free-energy argument, a second proof of the same statement, is not formalized. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of McCrea’s single-crossover conjecture

A new Lean module proves [Conjecture 9.2](results/mccrea-single-crossover/FORMALIZATION.md) of McCrea’s paper on fixed-perimeter Franklin statistics, with no assumed theorem. For every $`k\ge3`$ there is exactly one transition density between $`2^{-k-1}`$ and $`1/(4k)`$. Within this interval, more partitions of perimeter $`n`$ are eventually counted by the multiplicity statistic at each fixed density below the transition, and by the divisibility statistic at each fixed density above it. The Lean proof needs only the exponential growth rates of the two counts. It replaces the local limit argument of the written proof with elementary bounds. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of the Sagan–Swanson normality conjecture

A new Lean module proves [Conjecture 7.8](results/sagan-swanson-normality/FORMALIZATION.md) of Sagan and Swanson’s paper on $`q`$-Stirling numbers in type B, with no assumed theorem. Let $`n,k\to\infty`$ with $`k/n\to\alpha\in(0,1)`$. The coefficient distributions of $`S[n,k]`$, $`c[n,k]`$, $`S_B[n,k]`$ and $`c_B[n,k]`$, standardized by their own means and standard deviations, converge to the standard normal distribution. The four polynomials are defined by their recurrences. The Lean proof follows the written one, but takes the limit of the moment generating functions. The uniform local limit in the supplement is not formalized. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of the CH witness for the four-configuration avoidance problem

A new Lean module proves the [positive half of the answer to Problem 9/C](results/erdos-galvin-hajnal-four-configuration-avoidance/FORMALIZATION.md) of Erdős, Galvin and Hajnal from CH, with no other hypothesis. In ZFC there is a triple system of chromatic number $`\aleph_1`$ on $`2^{\aleph_0}`$ vertices that contains none of $`T_1,T_3,T_4,T_9`$. Under CH it lives on $`\omega_1`$. The module also proves that no such system exists on $`\omega_1`$ if every pair coloring that uses each color at most twice admits a partition of $`\omega_1`$ into countably many rainbow sets. The consistency of that principle, the Cohen constructions and so the independence statement are not formalized, and the entry’s Lean status is partial. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of linear-size expanding sets for permutation groups

Eighteen new Lean modules formalize the [linear-size expanding generating set theorems for arbitrary permutation groups](results/permutation-group-expanders/FORMALIZATION.md). `PermExpanders.perm_group_good_list` and `perm_group_linear_expander_set` construct $`O(n)`$-size good lists and inverse-closed sets with two-sided eigenvalue gap below $`(1+\sqrt{3/4})/2\lt19/20`$ for every subgroup of $`\mathop{\mathrm{Sym}}(n)`$, taking Kassabov’s grid-shift Kazhdan bound and Maróti’s primitive group classification as explicit `Prop` hypotheses while proving `gabberGalilBound_holds` (via `Conjectures.JalanMoshkovitzMargulis`), the cyclic-product constant-bias theorem and the $`\lfloor n/2\rfloor`$ generator lower bound unconditionally. `perm_group_prescribed_bias_set` and `perm_group_quarter_expander_set` obtain arbitrary fixed bias $`\epsilon\gt0`$ and the headline $`1/4`$ bound under three additional explicit `Prop` hypotheses (`GoldenThompsonIneq`, `FeitThompsonOddOrder` and `PrescribedWalkScaffold`). Polynomial-time bounds and explicit variable-$`\epsilon`$ asymptotics remain written, so the entry’s Lean status is partial. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the density Folkman disproof and uniform hitting theorem

Twenty-one new Lean modules prove the [Hàn–Rödl–Szabó density Folkman disproof and uniform hitting theorem](results/bollobas-erdos-tuza-maximum-sets/FORMALIZATION.md) with no assumed theorem. `DensityFolkman.densityFolkman_main` gives an absolute constant $`B\gt0`$ such that for all integers $`r,k\ge2`$, some $`K_{k+1}`$-free graph on $`n`$ vertices with $`r\mid n`$ and $`r(k-1)+1\le n\le B r^3 k(\log(2k))^B`$ contains a $`K_k`$ in every $`1/r`$-fraction of its vertices, and `han_rodl_szabo_conjecture1_disproof` derives $`n\lt k^{2-\epsilon}`$ for every fixed $`r\ge2`$ and $`0\lt\epsilon\lt1`$. The modules also prove the uniform hitting and Erdős–Rogers bounds via symplectic generalized quadrangles $`W(p)`$, the Valiant–Brebner butterfly routing lemma and the low-chromatic deletion-resistant graph unconditionally using polynomial hashes and Horner evaluation circuits. The separate fixed-ratio and regular Bollobás–Erdős–Tuza supplements remain written. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the seven-cycle density curve and exact odd-cycle thresholds

Twenty-nine new Lean modules prove all five questions and the exact odd-cycle threshold in [`results/rainbow-seven-cycle/`](results/rainbow-seven-cycle/FORMALIZATION.md) with no assumed theorem. Spectral cleaning (`scarce_walks_lemma` and `walk_to_cycle_cleaning`) avoids Szemerédi’s regularity lemma, using spectral coordinates, Prokhorov compactness, an $`L^2`$ kernel and dyadic martingale convergence. Above edge density $`1/4`$, both the minimum rainbow palette and the minimum largest pairwise-compatible family divided by $`n^2`$ converge to $`q-s^3`$ where $`q=1/2-3s^2+4s^3`$. At $`\lfloor n^2/4\rfloor+1`$ edges, linear stability holds uniformly for all odd $`7\le\ell\le c_0 n`$, yielding the $`O(n)`$ palette error, qualitative stability and compatible-family bound. For $`1\le j\le cn`$ extra edges and odd $`7\le\ell\le cn`$, `exact_odd_cycle_threshold` determines both exact minima and characterizes all extremal graphs as the balanced two-clique cut-vertex hosts. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of constant-bias sets for finite abelian groups

Twelve new Lean modules prove the [constant-bias existence theorem and logarithmic lower bound](results/jalan-moshkovitz-abelian-bias/FORMALIZATION.md) for Jalan–Moshkovitz’s constant-bias problem with no assumed theorem. There are absolute constants $`0\le\rho\lt1`$ and $`C\gt0`$ such that every nontrivial finite abelian group $`H`$ contains a nonempty symmetric generating subset $`S`$ of size at most $`C\log\lvert H\rvert`$ whose bias on every nontrivial character is at most $`\rho`$, yielding size at most $`C n\log\lvert G\rvert`$ on $`G^n`$. The modules also formalize the Gabber–Galil bound, lossless-expander family, recursive encoder, invariant-factor decomposition and several lemmas from the variable-error amplification argument. Polynomial-time complexity bounds, permutation-input conversion and the end-to-end $`\epsilon\to0`$ amplification assembly remain written, so the entry’s Lean status is partial. The modules use only the standard axioms.

## 22 December 2026 — Moments for planar unit distances

A [polynomial moment formula](results/erdos-unit-distance-moments/) recovers the maximum number of unit pairs among any given number of distinct planar points. A fixed Gaussian interaction gives an estimate with sublinear error after adding back the number of points. In each extremal configuration, fixing a small set of points determines the rest from the unit pairs. This also gives a subexponential bound on the degree of a common coordinate field. The classical growth gap remains open. A separate Codex session [reviewed the arguments](results/erdos-unit-distance-moments/SOURCES.md).

## 22 December 2026 — Marbles on a self-avoiding walk

The [unranked aside on xkcd 2529](https://github.com/1337isnot1337/solved-conjectures/tree/main/asides/xkcd-2529) gives the exact distribution for four marks after sixteen steps, a transfer calculation and bounds for longer walks. The probability law is uniform over completed walks. The sharp growth rate remains open.

## 22 December 2026 — Lean proof of the exact rate for forbidden distances

New Lean modules prove the [exact exponential rate](results/bukh-independent-distances/FORMALIZATION.md) for the number of colours that $`k`$ dilates of a compact set of distances can force, in every dimension from two up and with no assumed theorem. Bukh’s question on algebraically independent distances therefore has a complete Lean disproof, with $`m^{-k}`$ colours on a finite set of points. The rigidity theorem is adapted from Plasma AI’s formalization of Erdős problem 173, which extends work of OpenAI. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the criterion for planar limit shapes

New Lean modules prove the [criterion for limit shapes](results/fpp-limit-shapes/FORMALIZATION.md) of planar first-passage percolation with no assumed theorem. A compact convex set occurs for independent, identically distributed edge times exactly when it passes finite rational tests at every precision, for one fixed class. The lists of polygons come from an executable definition, and Lean proves that its search stops. The shape theorem is adapted from the Lean Pool project of Scott Armstrong, Ahmed Bou-Rabee and Justin Leder. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the two-summand theorem for the Erdős similarity problem

A new Lean module proves the [partial result on Erdős 120](results/erdos-120-similarity/FORMALIZATION.md) with no assumed theorem. Suppose $`X`$ contains arbitrarily large finite blocks whose points are not too close together, in the precise sense stated there, and let $`Y`$ be any infinite set of reals. For every $`\eta\gt0`$ one compact subset of $`[0,1]`$ of measure greater than $`1-\eta`$ contains no translate of $`t(X+Y)`$ or $`t(X-Y)`$ for any real $`t\ne0`$. The module also proves both examples, including $`X=\{1/n!:n\ge1\}`$. The similarity problem remains open. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of Sagan–Wilson’s plactic centralizer conjecture

A new Lean module proves [both clauses of the conjecture](results/sagan-wilson-plactic/FORMALIZATION.md) with no assumed theorem. Let $`u`$ be a word on the positive integers with largest letter $`m`$. The words that commute with $`u^k`$ in the plactic monoid are the same for all $`k\ge m(m+1)/2+2`$, and they are the words that commute with some positive power of $`u`$. The module also proves the facts about Johnson and Kambites’s tropical representation that the written proof cites. It uses only the standard axioms.

## 22 December 2026 — Lean proof of linear Lipschitz clustering

A new Lean module proves the [answer to Kovalev’s clustering questions](results/kovalev-lipschitz-clustering/FORMALIZATION.md) with no assumed theorem. For every real or complex normed space and all $`1\le k\lt n`$, there is a retraction from the nonempty sets of at most $`n`$ points to those of at most $`k`$ points. It sends each set into its convex hull and has Lipschitz constant at most $`2+32(n-1)`$ for the Hausdorff distance. The Lean proof also gives the constant $`1+28(n-1)`$. The cited lower bound and the extension to spaces with a barycenter are not formalized. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of the two-representation construction for Erdős 158

New Lean modules prove the [main partial results on Erdős problem 158](results/erdos-158-two-representations/FORMALIZATION.md) with no assumed theorem. One infinite set of positive integers has at most two representations of every integer and counting function between $`x^{\sqrt6-2}\exp(-C\sqrt{\log x})`$ and $`x^{\sqrt6-2}`$ for all large $`x`$. The digit restriction on a counterexample at square-root density is also proved. The box estimate in several coordinates is not formalized, so the entry’s Lean status is partial. The square-root question remains open. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the strictly convex coloring counterexample

A new Lean module proves the [counterexample to the conjecture of Frankl, Gehér, Sagdeev and Tóth](results/frankl-geher-sagdeev-toth-strict-convexity/FORMALIZATION.md) with no assumed theorem. There are a strictly convex norm on real five-space and a bounded countably infinite set such that every coloring by the natural numbers has an isometric copy of the set that misses a color. Adam Benazouz contributed the written proof. The Lean proof makes every parameter explicit and builds the norm from an $`\ell^4`$ term and a supremum of linear functionals. The notes on strictly convex planes and polynomial norms are not formalized. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of the power saving for perfect difference sets

New Lean modules prove the [endpoint bound for Erdős problem 1194](results/erdos-1194-perfect-differences/FORMALIZATION.md) with no assumed theorem. One set of positive integers represents every $`n\ge1`$ exactly once as a difference, with larger endpoint $`O(n^{2.9999})`$. The Lean proof uses fixed polynomial projections and finite counting in place of random fields and isomorphisms. The counting function of the set is not formalized, so the entry’s Lean status is partial. The optimal exponent remains open. The modules use only the standard axioms.

## 22 December 2026 — Lean proof that no uniform width gives four colors

New Lean modules prove the negative answer to [Hutchinson, Richter and Seymour’s question](results/hutchinson-richter-seymour/FORMALIZATION.md) with no assumed theorem. For every width $`r\ge3`$ and chromatic number $`k\ge5`$, all large genera have triangulations with exactly these values and all degrees divisible by six. The proof replaces Thomassen’s five-list-color theorem with a direct coloring in layers. The upper bounds on a sufficient width remain written proofs. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of Erdős’s spanning hypercube theorem

New Lean modules prove the [positive answer to Erdős 1035](results/erdos-1035-spanning-hypercube/FORMALIZATION.md) with no assumed theorem. One constant $`c\gt 0`$ works in every dimension $`d`$: minimum degree above $`(1-c)2^d`$ on $`2^d`$ vertices forces a spanning hypercube. The modules follow the argument in [Howe, Huffman, Kohlmeyer and Kruer’s paper](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/paper/Spanning_Hypercubes.pdf), which differs from the written proof here. The entry’s Lean status is now full. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the strict star theorem for double partitions

New Lean modules prove the [main theorem of the Holroyd–Talbot entry](results/holroyd-talbot/FORMALIZATION.md) with no assumed theorem. In every disjoint union of at least three complete multipartite graphs with at least two parts each, a heaviest intersecting family of independent sets is a full star up to and including the boundary $`2r=\mu`$. The independent-trace inequality, the signed-lift theorems and the near-extremal construction are also proved. The clique-tree and recognition theorems are not formalized, so the entry’s Lean status is partial. The unrestricted conjecture remains open. The modules use only the standard axioms.

## 22 December 2026 — Prove2Me proofs

The [mission archive](integrations/mission-proofs/) now links 132 solutions for 130 completed goals to 126 results. It also includes [36 supporting proofs](integrations/mission-proofs/SUPPORT.md). Each result links the submitted statement and Lean source, with separate credit for ports of earlier proofs. Prove2Me checked these submissions. The shared Lean package and its verification badges are unchanged.

## 22 December 2026 — One rank for each result

Every result in the [Results table](README.md) now has its own rank from 1 to 343. The table previously had 52 distinct ranks, with as many as 55 results sharing one. Results that shared a rank were ordered by the completeness and generality of the answer, the standing of the problem, consequences beyond the source paper and sharpness. No result moved past one that already had a different rank. The visible table now holds the first 50 entries. The README checker and the site builder reject tied ranks.

## 22 December 2026 — Twenty contributed Lean proofs

[FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the twenty Lean proofs described in the next twenty entries, in pull requests [#2715](https://github.com/1337isnot1337/solved-conjectures/pull/2715), [#2716](https://github.com/1337isnot1337/solved-conjectures/pull/2716), [#2717](https://github.com/1337isnot1337/solved-conjectures/pull/2717), [#2718](https://github.com/1337isnot1337/solved-conjectures/pull/2718), [#2719](https://github.com/1337isnot1337/solved-conjectures/pull/2719), [#2720](https://github.com/1337isnot1337/solved-conjectures/pull/2720), [#2722](https://github.com/1337isnot1337/solved-conjectures/pull/2722), [#2723](https://github.com/1337isnot1337/solved-conjectures/pull/2723), [#2724](https://github.com/1337isnot1337/solved-conjectures/pull/2724), [#2725](https://github.com/1337isnot1337/solved-conjectures/pull/2725), [#2726](https://github.com/1337isnot1337/solved-conjectures/pull/2726), [#2727](https://github.com/1337isnot1337/solved-conjectures/pull/2727), [#2728](https://github.com/1337isnot1337/solved-conjectures/pull/2728), [#2729](https://github.com/1337isnot1337/solved-conjectures/pull/2729), [#2730](https://github.com/1337isnot1337/solved-conjectures/pull/2730), [#2731](https://github.com/1337isnot1337/solved-conjectures/pull/2731), [#2732](https://github.com/1337isnot1337/solved-conjectures/pull/2732), [#2733](https://github.com/1337isnot1337/solved-conjectures/pull/2733), [#2734](https://github.com/1337isnot1337/solved-conjectures/pull/2734) and [#2735](https://github.com/1337isnot1337/solved-conjectures/pull/2735). Ten cover everything their entry states. The other ten cover part of it.

## 22 December 2026 — Lean proofs for 50 more results

Lean covers 33 of these entries in full and 17 in part. The [report](docs/verification/shared-lean-20261218.md) gives the exact scope, sources and checking command for each. Among the complete ones are the arbitrary-cardinal [bipartization conjecture](results/erdos-arbitrary-cardinal-bipartization/), the [Lassalle refinement](results/defant-engen-miller-lassalle/), [Pomerance and Sárközy’s fluctuation conjecture](results/pomerance-sarkozy-fluctuations/), the [double-angle tiling](results/erdos-634-double-angle/) and the [binomial equation exponents](results/binomial-sidon/). For [Erdős 1035](results/erdos-1035-spanning-hypercube/) the shared proof still takes the large-dimension construction as a hypothesis.

The [Lean status](docs/lean-status.md) page now links to its older checkpoints instead of listing each one.

## 22 December 2026 — Lean proof of the countable trumping criterion and boundary counterexamples

New Lean modules prove the [main results on Pereira and Plosker’s trumping conjecture](results/pereira-plosker-trumping/FORMALIZATION.md) with no assumed theorem. They cover the exact criterion for a countable catalyst between probability vectors of finite entropy, the multiplier criterion for Dirichlet series, the counterexamples for a continuous boundary derivative, and the positive Dini and holomorphic cases. The note on the entropy of catalysts is not formalized, so the entry’s Lean status is partial. The modules use only the standard axioms.

## 22 December 2026 — Lean disproof of Chae and Lee’s dense sumset conjecture

New Lean modules prove that [Chae and Lee’s Conjecture 5.1](results/chae-lee-threefold-sumsets/FORMALIZATION.md) is false, with no assumed theorem. For every odd $`k\ge3`$ and every large elementary abelian 2-group of order $`n`$, all subsets missing at most $`n^{2/(k+1)}`$ points, up to a power of $`\log n`$, are $`k`$-fold sumsets. The conjectured exponent is $`1/k`$. Even $`k`$ and the other families of groups are not formalized, so the entry’s Lean status is partial. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of Yan–Peng’s disjoint-union conjecture

New Lean modules prove the [disjoint-union theorem for Lagrangian-perfect hypergraphs](results/yan-peng-disjoint-unions/FORMALIZATION.md) with no assumed theorem. The union of two perfect $`r`$-graphs of orders at least $`r`$ is perfect whenever the total order is large in terms of $`r`$. The modules also prove the splitting theorem, the description of equality and the small-component corollary. The entry’s Lean status is now full. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the coloring for Cohen’s question

New Lean modules prove the [negative answer to Cohen’s logarithmic question](results/erdos-187-cohen/FORMALIZATION.md) in Erdős problem 187. One two-coloring of the integers has monochromatic progressions of length $`O(\log d/\log\log d)`$ for every large common difference $`d`$. No external theorem is assumed, and the entry’s Lean status is now full. The optimal rate remains open. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the edge-polytope Ehrhart counterexamples

New Lean modules prove the [disproof of Ferroni–Higashitani’s Conjecture 4.9(i)](results/ferroni-higashitani-edge-polytope-ehrhart/FORMALIZATION.md), including for connected graphs. The connected family has a negative linear Ehrhart coefficient for every $`a\ge15`$ and $`4K_a`$ for every $`a\ge14`$. The lattice counts are proved for every dilate of the real convex hull. The entry’s Lean status is now full. Conjecture 4.9(ii) remains open. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the weighted fourth moment for trifferent codes

A new Lean module proves the [weighted fourth-moment estimate](results/trifference/FORMALIZATION.md) for trifferent codes with no assumed theorem, together with the bounds on the signed triple sum and the off-diagonal polynomial. The entry’s Lean status is now full for this partial result. No new rate bound follows, and the growth rate remains open. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of the fixed-start bound for factorial sums

New Lean modules prove the [fixed-start theorem for Erdős problem 404](results/erdos-404-factorial-sums/FORMALIZATION.md) with no assumed theorem. For large primes $`p`$ and every first term up to $`p/2`$, some sum of distinct factorials has $`p`$-adic valuation larger than any fixed power of $`p`$. The density theorem for varying starts is not formalized, so the entry’s Lean status is partial. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the rank-1,673 disproof of Volkmann’s formula

A new Lean module proves this project’s [disproof of Volkmann’s small Davenport formula](results/extraspecial-davenport/FORMALIZATION.md) at rank 1,673 and the lower bound $`4s+2r+3`$ for $`s\ge2`$ and $`s+r\ge1675`$. The kernel checks the finite certificate. The exact value takes Volkmann’s upper bound as an explicit hypothesis, so the entry’s Lean status is partial. Volkmann independently disproved the formula, later at rank 31. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of two orientation bounds for high-chromatic graphs

A new Lean module proves [two bounds on Erdős problem 761](results/erdos-761-orientations/FORMALIZATION.md) with no assumed theorem: the sublogarithmic order bound for every fixed number of acyclic colours, and the near-linear bound for graphs defined by equalities between coordinates. The limitation construction is not formalized, so the entry’s Lean status is partial. The Erdős–Neumann-Lara conjecture remains open. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of logarithmic subcubic growth for a greedy sequence

A new Lean module proves the [greedy-sequence theorem](results/erdos-357-distinct-consecutive-sums/FORMALIZATION.md) for distinct consecutive sums with no assumed theorem. The sum of $`a_n/n^4`$ up to $`X`$ is $`O(\log\log X)`$, and the indices with $`a_n\ge\eta n^3`$ have logarithmic density zero. The finite lower bound and the other notes on Erdős problem 357 are not formalized, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of the unit-fraction density theorem

New Lean modules prove the [density theorem for Erdős problem 301](results/erdos-301-density/FORMALIZATION.md) with no assumed theorem: the upper limit equals the infimum of the finite divisor bounds, and the exceptional sizes have finite logarithmic weight. The theorem covers every hereditary condition preserved by common division. The removal, transfer and numerical results are not formalized, so the entry’s Lean status is partial. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the polynomial graph energy theorem

New Lean modules prove the [graph theorem for Erdős problem 1192](results/erdos-1192-quadratic-energy/FORMALIZATION.md) with no assumed theorem: the energy lower bound near quadratic images, matching polynomial graphs at every number of nonquadratic coordinates, and the cubic refinement. The signed translates theorem is not formalized, so the entry’s Lean status is partial. The modules use only the standard axioms.

## 22 December 2026 — Lean proof of the growing-facets Turán density

A new Lean module proves that any $`k`$ facets on $`r+1`$ vertices ([scope](results/turan-growing-facets/FORMALIZATION.md)) have Turán density asymptotic to $`k/r`$ as $`k`$ grows, uniformly for $`k\le r+1`$ and with relative error $`O(k^{-1/10})`$. It assumes no theorem: a direct construction covers the range where the written proof cites Pikhurko, Yang and Zhu. The corollary on prime multiples is not formalized, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 22 December 2026 — Lean proof of Simon’s Tricomi determinant conjecture

A new Lean module proves [Simon’s conjecture](results/simon-tricomi-wronskian/FORMALIZATION.md) with no assumed hypotheses: for every order and all positive parameters above the staircase, the weighted Tricomi determinant is positive and strictly decreasing on the positive half-line. The derivative identity is proved algebraically for Hankel matrices, without analytic continuation. The entry’s Lean status is now full. The module uses only the standard axioms.

## 21 December 2026 — Lean proof of the Erdős 554 partial results

New Lean modules prove the [odd-cycle Ramsey results](results/erdos-554-odd-cycle-ratios/FORMALIZATION.md) with no assumed theorem: the triangle lower bound $`(c\sqrt k/(\log k)^3)^k`$, the vanishing ratio for every fixed odd cycle of length at least seven, and the five-cycle bound $`\sqrt{k!}\exp(O(\sqrt k))`$. The five-cycle ratio remains open. The modules use only the standard axioms.

## 21 December 2026 — Lean proof of the minimum-overlap moment theorem

New Lean modules prove the [window-moment theorem](results/erdos-36-minimum-overlap/FORMALIZATION.md) for the continuous minimum-overlap constant with no assumed hypotheses: the two-sided estimate, the $`n^{-2/3}`$ rate, the reconstruction and the two-prefix test. Kernel-checked integer computations exclude every reweighting of the 262 published profiles at cap 0.382. The value of the constant remains open. The modules use only the standard axioms.

## 21 December 2026 — Lean proof of edge transport in Conway’s 99-graph problem

New Lean modules prove that in any strongly regular graph with parameters $`(99,14,1,2)`$ parallel moves across squares [connect all 1,386 ordered edges](results/conway-99-transport/FORMALIZATION.md). They also prove that the real matrices supported on edges and the diagonal and commuting with adjacency are the combinations of adjacency and the identity. The covers, ranks and binary incidence results are not formalized, so the entry’s Lean status is partial. The modules use only the standard axioms.

## 21 December 2026 — Lean proof of the Erdős 616 upper bound

A new Lean module proves the [local transversal bound](results/erdos-616-local-transversals/FORMALIZATION.md) $`\lceil(r+2)/(5+10^{-8})\rceil`$ for every $`r\ge3`$, with no unproved hypotheses and for families of any size. The optimal bound remains open. The module uses only the standard axioms.

## 21 December 2026 — Lean proof of Klotz’s logarithmic density classification

A new Lean module proves the [exact range](results/klotz-logarithmic-density/FORMALIZATION.md) of the three logarithmic densities for nonempty homogeneous systems, $`0\le a\le b\le c\lt1`$, with no unproved hypotheses. Both the existence of the finite limit and the realization of every triple by forbidden pairs are included. The module uses only the standard axioms.

## 21 December 2026 — Lean proof for Mauldin’s circle subgroup problem

A new Lean module proves the [quantitative theorem](results/mauldin-circle-origami/FORMALIZATION.md) with no unproved hypotheses: a circle subgroup that forces lower box dimension one in every countable cover, while the field it generates has Hausdorff dimension zero in every finite power. The ring and origami statements are included. The closing consequence, which rests on theorems of other authors, is not formalized. The module uses only the standard axioms.

## 21 December 2026 — Verify the five-colour sphere

The [Lean proof](results/malen-five-sphere/README.md#verification) shows that the two-sphere has measurable chromatic number five for unit distance at every radius in an interval that ends at $`1/\sqrt3`$. It also covers the statement about four measurable colours at all larger radii except $`1/\sqrt2`$, and Straus’s five-colouring.

## 21 December 2026 — Verify both bounds for locally Ramsey graphs

The [Lean proof](results/erdos-805-local-ramsey/README.md#verification) covers the lower bound that settles the fixed-power question, the coefficient $`65/24`$ in the upper bound and the order of the smallest possible global clique and independence numbers. The lower bound rests on Abhishek Methuku’s Lean proof of a stronger estimate by Balogh, Bucić, Luo and Methuku, ported under Apache-2.0.

## 21 December 2026 — Verify the subspace perturbation thresholds

The [Lean proof](results/kmm-subspace-perturbation/README.md#verification) establishes the thresholds $`d/2`$ and $`\sqrt3\,d/2`$ of Kostrykin, Makarov and Motovilov for possibly unbounded self-adjoint operators. It constructs the spectral projections, proves that they are unique and gives a two-dimensional example of sharpness for each threshold.

## 20 December 2026 — Verify Grinshpan’s coefficient inequalities and the permanental compound algorithm

The [coefficient proof](results/goodman-multivalent/README.md#lean-verification) supplies the analytic estimates required by the earlier reduction and establishes Grinshpan’s inequalities.

The [permanental compound algorithm](results/perron-root-permanental-compounds/README.md#lean-verification) now includes the permanent sampler, support test and a polynomial bound on the counted operations.

## 20 December 2026 — Verify the eight-cycle thresholds and four-critical degree order

The [four-critical construction](results/erdos-1032-order/REVIEW.md#lean-proof) matches Ethan Yang’s upper bound in order of growth and gives attainment at each sufficiently large order.

The [eight-cycle proof](results/fox-sudakov-eight-cycles/audit.md#lean-checks) verifies both exponent classifications. It includes Li’s ordinary positive theorem and determines the sparse order through the transition at three quarters.

## 20 December 2026 — Verify fixed-radius Moore bounds and the fixed-degree progression in Lean

The [Moore bounds](results/moore-fixed-radius/README.md#lean-verification) include the positive-gap cases at girths eight and twelve, the exclusion of equality at ten, and the power bounds at higher even girths. They also cover bipartite diameter, the uniform odd-girth and diameter estimates, and the four-fifths defect bound at diameter three. The linear defect question remains open.

At fixed degree the [progression proof](results/bermond-bollobas-cages/README.md#lean-verification) verifies the exponential gap for even girth and bipartite diameter and rules out a constant excess at every girth. The arbitrary-girth result in BB3 remains written.

## 21 December 2026 — Lean proofs for seven results at rank 10

- For [perturbed squares](results/erdos-perturbed-squares/), Lean proves the sharp lower limit 1 and total primitivity.
- The [covering product proof](results/ceg-covering-extrema/) determines both extrema and characterizes equality for all n ≥ r ≥ 3.
- The [two-stamp proof](results/rohrbach-finite-bases/) gives both limits for Erdős 791 and rules out π/8 for the range ratio.
- The [sumset proofs](results/erdos-819-quasi-sidon/) cover Erdős 819, Erdős 840 and Pikhurko’s limit for every positive density parameter.
- For [Erdős 66](results/erdos-66-logarithmic-bases/), one set has the prescribed logarithmic limit along all integers. This extends Chengyi Fang’s proof to one-sided approach.
- For [Erdős 611](results/erdos-611-clique-transversals/), the shared package now includes dumbjack’s proof of both published questions.
- The [critical graph proof](results/erdos-917-critical-graphs/) gives the coefficient 2/5 at nine colors.

The [report](docs/verification/shared-lean-20261218.md) lists the theorems, commands and source digests, and credits the ported proofs.

## 21 December 2026 — Lean proofs for the remaining results at ranks 1 and 5

All nine results at ranks 1 and 5 now have Lean proofs of their stated theorems. These six are new.

- For [Erdős 176](results/erdos-176-proportional/), one signing works for every sufficiently large length up to the stated exponential bound on the step.
- The [fast Johnson–Lindenstrauss proof](results/fast-johnson-lindenstrauss/) covers all dimensions and sparsities, with the arithmetic cost.
- The [Costello–Elvin proof](results/costello-elvin-interval-limit/) gives the two-color limit for every homogeneous integer equation.
- The [odd-length theorem](results/odd-linear-equations/) gives one balanced coloring for a finite list of equations.
- The [Saxton–Yu proof](results/saxton-yu/) gives the weighted theorem, the minimum essential cover of the cube and the sharp term-rank bound.
- The [Faust–Tait proof](results/faust-tait-postage-limit/) gives convergence at each fixed order for integer and nonnegative denominations.

The [report](docs/verification/shared-lean-20261218.md) lists the theorems, commands and source digests, and the parts that remain written.

## 20 December 2026 — Lean proof of Gyárfás–Sumner for set-defined classes

Lean proves the [theorem for arbitrary set-defined classes](results/gyarfas-sumner-set-defined/FORMALIZATION.md), including the directed-test variant. For graphs on distinct $`d`$-tuples whose adjacency depends only on the cross-equality pattern, excluding a fixed induced forest gives $`\chi\le C\,\omega^{2^d-1}`$. The other cases remain outside Lean.

## 20 December 2026 — Lean proof of the Erdős–Szekeres cluster gluing formulas

The Lean proof of the [exact gluing formulas](results/erdos-szekeres-ordered-cluster-profiles/FORMALIZATION.md) determines the maximum convex-position, cap and cup sizes using the representative quotient, block profiles and mixed-orientation neighbour tests. The threshold corollary assumes the Baek–Balko profile bound. The recursive profiles, quotas and arbitrary slopes remain outside Lean.

## 20 December 2026 — Lean proof of Conjecture 12 redux

The new [pointwise occupancy theorem](results/buys-van-den-heuvel-kang-occupancy/FORMALIZATION.md) applies to finite nonempty triangle-free graphs of average degree $`d`$ at fugacity $`0\lt t\le1`$. The occupancy fraction is at least $`(W(td)-W(2t))/(d-2)`$ when $`d\ne 2`$. For $`d=2`$ the bound is $`t e^{-W(2t)}/(1+W(2t))`$. The asymptotic deduction remains outside Lean.

## 20 December 2026 — Lean proof of the Erdős 934 limit theorem

Lean proves the [limit theorem](results/erdos-934-line-diameter/FORMALIZATION.md) for both the edge count and the marked-edge count. Each normalized count converges to its own supremum over finite examples. For $`t\ge3`$ the proof assumes the order bound in the Cames van Batenburg–Korsky construction at diameter $`t-1`$. The case $`t=2`$ is unconditional. The strict saving remains outside Lean.

## 20 December 2026 — Lean proof of the two-turn staging bound for Meyniel’s conjecture

Lean proves the [integral and fractional two-turn staging bounds](results/meyniel-cop-number/FORMALIZATION.md). Once the stages cover their parts within distance two and the robber is confined to the territory, the stated number of additional cops suffices for capture within two cop turns. The construction of the guards and the longer horizon remain outside Lean.

## 20 December 2026 — Lean proof of the prescribed-block criterion for Rota’s basis conjecture

The Lean proof gives the sharp [prescribed-block criterion](results/rota-flag-block-tilings/FORMALIZATION.md) for positive order and the separate-budget variant. It also proves the flag transfer for bases already split into layers, assuming the square Rota statement on each nonunit quotient layer. The other tiling notes remain outside Lean.

## 20 December 2026 — Lean proof of the seven-summand reduction

Lean proves the general comparisons for both summand conventions. The seven-summand [reduction](results/erdos-866-pairwise-sums/FORMALIZATION.md) assumes the published lower bound for seven summands. The rigidity results remain outside Lean.

## 20 December 2026 — Lean proof of the high-dimensional ruler bound

Lean proves the [main lower bound](results/eriksson-high-dimensional-rulers/FORMALIZATION.md) for boxes of radius $`N\ge1`$. It also proves the explicit rate in Eriksson’s Conjecture 4.3 assuming the fixed-dimensional limits exist. Existence of the limits remains outside Lean.

## 20 December 2026 — Lean proof of the Brown–Cameron stability counterexamples

For each fixed $`0\lt p\lt1`$, the Lean proof of the Brown–Cameron [theorem](results/brown-cameron-stability/FORMALIZATION.md) gives both limsup lower bounds, for roots in the right half-plane and for failures of log-concavity. This completes the Lean verification of the stated result.

## 20 December 2026 — Lean proof of bounded gaps with Poissonian correlations

The [main theorem](results/poisson-correlations-bounded-gaps/FORMALIZATION.md) now has a Lean proof. The explicit sequence has gaps strictly below 3 with limsup 3, and Poissonian pair and triple correlations. The finite-order bounds remain outside Lean.

## 20 December 2026 — Lean proof of the GDN walk theorem

Lean proves the [walk theorem and the support-class bound](results/gdn-primitivity/FORMALIZATION.md) for irreducible entrywise nonnegative matrices of order $`n\ge2`$ with nonnegative real spectrum. A walk from $`u`$ to $`v`$ of length $`d`$ visiting $`s`$ vertices forces $`(A^m)_{uv}\gt0`$ for every $`m\ge d+2(n-s)`$. The arbitrary-order bound and the computer-assisted maxima remain outside Lean.

## 20 December 2026 — Lean proof of the Bermond–Thomassen near-minimum-order theorem

Lean proves the [near-minimum-order theorem](results/bermond-thomassen-digons/FORMALIZATION.md) for digraphs of order $`d+r`$ and minimum out-degree at least $`d=2k-1`$. The sharp condition $`r(r-1)\lt 2d`$ gives $`k`$ disjoint digons. For $`d\ge9`$ and $`r(r-1)\lt 4d-6`$, one of the cycles may instead be a triangle. The companion notes remain outside Lean.

## 20 December 2026 — Lean proof of the symmetric Kusner bound

The [commuting-symmetry theorem](results/kusner-l1/FORMALIZATION.md) now has a Lean proof. For a transitive group of signed coordinate permutations with commuting invariant matrices, an equilateral set has at most $`2d`$ points, with equality only for the cross-polytope up to translation and scaling. The general upper bound remains outside Lean.

## 20 December 2026 — Lean proof of the reflected-patterns theorem

Lean proves the [reflected-patterns theorem](results/erdos-turan-additive-basis/FORMALIZATION.md) for the self-cap-four and self-cap-six sets. The grammar and branching-program theorems remain outside Lean.

## 20 December 2026 — Lean proof of the Berge–Fulkerson forest criterion

The new Lean proof of the [forest criterion](results/berge-fulkerson/FORMALIZATION.md) completes four packed matchings of the doubled graph to a Berge–Fulkerson cover given a copy-disjoint, parity-balanced forest of switches. The other results remain outside Lean.

## 20 December 2026 — Verify Ulam decompositions for triples and odd uniformities

The [triple-system proof](results/ulam-triple-decompositions/README.md) gives both bounds for every fixed multiplicity at least two and a common-piece estimate for two systems.

The [odd-uniform proof](results/ulam-odd-decompositions/README.md) covers two systems of each fixed odd uniformity at least five, including the common-piece estimate at every feasible positive edge count.

## 20 December 2026 — Verify the sharp Fourier dimension bound and adaptive parity saving in Lean

The [Fourier proof](results/fourier-sparsity-dimension/README.md#lean-verification) removes the logarithm from the dimension bound and proves the adaptive parity bound. The proof includes matching address examples and the exact fixed query and deterministic one-way costs.

## 20 December 2026 — Verify graph packing at all orders under triangle and codegree conditions

The [triangle-free packing proof](results/abss-triangle-free-packing/AUDIT.md#lean-proof) handles both orders of the degree bounds and includes the explicit large-order estimate and the balanced case.

The [bounded-codegree proof](results/packing-bounded-codegree/FORMALIZATION.md) adds the all-orders estimate under bounded triple codegree to the existing bound under bounded pair codegree.

## 20 December 2026 — Verify the path-pairable degree and sparse hypergraph bounds in Lean

The [path-pairable degree theorem](results/path-pairable-degree/REVIEW.md#lean-proof) gives the leading constant one at every sufficiently large even order. It also gives the leading term in the logarithm of the maximum order at degree k.

The [Yan–Peng extension](results/yan-peng-sparse-perfection/FORMALIZATION.md) proves optimality of the sparse exponent, computes the second value and its asymptotic gap, and gives the exact Turán theorem. Uniqueness here concerns the extremal graph.

## 20 December 2026 — Lean proof of strict growth for rectangular density

A new Lean module proves the [growth bound](results/bulinski-rectangular-density/FORMALIZATION.md) of the rectangular density entry for finite and growing boxes, from Bulinski’s truncated Plünnecke inequality, an explicit hypothesis, and the density comparison with no hypotheses. The entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of the mean matching upper bound

A new Lean module proves the [upper bound](results/erdos-pomerance-mean-matching/FORMALIZATION.md) of the Erdős–Pomerance mean matching entry and its tail estimate, from a Banks–Ford–Tao sieve consequence and a Mertens product bound, explicit hypotheses. The lower bound and the prime asymptotic are not formalized, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of the prescribed dice tournaments

A new Lean module proves the [finite construction](results/jeffries-dice-tournaments/FORMALIZATION.md) of the prescribed dice tournament entry with no hypotheses, including exact realization of small rational margins. The recurrence theorem is not formalized, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of the double-torus example

A new Lean module proves that the [18-triangle example](results/grunbaum-even-double-torus/FORMALIZATION.md) of the double-torus coloring entry is an even, loopless triangulation of Euler characteristic −2 with a nonseparating digon and no Grünbaum coloring. Minimality and uniqueness are not formalized, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Verify sharp correspondence packing and proper conflict-free list coloring in Lean

The [packing theorem](results/triangle-free-correspondence-packing/README.md#lean-verification) achieves the asymptotic constant one. The triangle restriction is on the graph of forbidden pairs. The graph of parts may contain triangles.

The [proper conflict-free coloring proof](results/proper-conflict-free-coloring/README.md#lean-verification) gives the list extension and both ordinary bounds in Conjectures 7 and 11.

## 20 December 2026 — Verify non-jump intervals and the ten-cycle threshold in Lean

The [proof for triples](results/liu-mubayi-nonjump/FORMALIZATION.md) gives non-jumps throughout a left neighborhood of 4/9 and two further intervals. Inside (5/12, 3/7) this strengthens the earlier construction of infinitely many examples.

The [ten-cycle proof](results/duke-erdos-rodl-ten-cycles/FORMALIZATION.md) establishes both sides of the threshold. The power loss applies even to 2-connected subgraphs of diameter at most five.

## 20 December 2026 — Lean proof of the squarefree-sumset energy bound

A new Lean module proves the [energy bound](results/erdos-1109-squarefree-sumsets/FORMALIZATION.md) of the Erdős–Sárközy squarefree-sumset entry with no hypotheses, and the size bound from a large-sieve estimate and Yu’s four-fraction count, explicit hypotheses. The entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of the distinct-multiples prime reduction

A new Lean module proves the [prime reduction](results/erdos-711-distinct-multiples/FORMALIZATION.md) of the Erdős–Pomerance distinct-multiples entry with no hypotheses: both bounds and the equivalence of the three subpower statements. The entry’s Lean status is now full. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of the mobile general position reduction

A new Lean module proves that the [reduction](results/mobile-general-position-complexity/FORMALIZATION.md) of the mobile general position entry is correct in both directions for all four variants on finite graphs with two proper four-colourings. The PSPACE statements are not formalized, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of the repeated-pair partition cores

A new Lean module proves the [positive direction](results/erdos-galvin-hajnal-repeated-pair-partition/FORMALIZATION.md) of the Erdős–Galvin–Hajnal repeated-pair entry from the pair-rainbow relation, an explicit hypothesis, and the combinatorics of its new forcing as theorems about the poset. Forcing metatheory is not formalized, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of the Hofstadter omission bound

New Lean modules prove the [omission theorem](results/erdos-423-hofstadter/FORMALIZATION.md) of the Erdős 423 entry and the bound $`a_n-n\gg\log n/\log\log n`$ for Hofstadter’s sequence. A short-interval prime count is an explicit hypothesis and the growth theorem is not formalized, so the entry’s Lean status is partial. The modules use only the standard axioms.

## 20 December 2026 — Lean proof of Sylver Coinage coverage after 4

A new Lean module proves the [coverage theorem](results/sylver-coinage-grundy-four/FORMALIZATION.md) of the Sylver Coinage entry with no hypotheses: every finite ordinal is the Grundy value of a position one move after 4. The finite-state certificates are not part of the theorem and stay in Python. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of the Shelah-graph club decomposition

A new Lean module proves the [ZFC reduction](results/erdos-galvin-hajnal-shelah-graph-avoidance/FORMALIZATION.md) of the Erdős–Galvin–Hajnal Shelah-graph entry with no hypotheses. The model theorems behind the independence conclusion are not formalized, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of the link-path pair-coloring lemma

A new Lean module proves the [ZFC pair-coloring lemma](results/erdos-galvin-hajnal-link-path-partition/FORMALIZATION.md) of the Erdős–Galvin–Hajnal link-path entry and derives the positive partition relation from the rainbow partition statement, an explicit hypothesis. The consistency results are not formalized, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Lean proofs for word representation, correspondence packing and clique partitions

The [half-order theorem](results/kitaev-word-representation/README.md#lean-verification) gives a uniform word with exactly ⌊n/2⌋ copies per vertex for every word-representable graph of order at least four.

The [clique-free packing proof](results/clique-free-correspondence-packing/README.md#lean-verification) constructs a partition into independent transversals for every fixed forbidden clique size.

The [clique-partition ratio proof](results/erdos-faudree-ordman-clique-ratio/FORMALIZATION.md) establishes the matching upper bound and the strict threshold at 1/56.

## 20 December 2026 — Complete Plagne’s typical order theorem in Lean

The [typical order proof](results/grekos-order-growth/FORMALIZATION.md) constructs one basis for each prescribed sequence of deletion orders. It proves that S(h)/h tends to 2 and gives a uniform bound on the number of exceptional deletions.

## 20 December 2026 — Lean proofs for dense unavoidable hypergraphs and strong six-cycles

The [dense unavoidable hypergraph theorem](results/unavoidable-hypergraphs/README.md#lean-verification) gives upper and lower bounds throughout the stated range of edge counts in every fixed uniformity at least two.

The [strong six-cycle construction](results/erdos-584-strong-c6/README.md#lean-verification) gives a power saving for each fixed 0 &lt; β &lt; 1/2.

## 20 December 2026 — Sharper threshold information bound

The [Steinke–Zakynthinou threshold theorem](results/steinke-zakynthinou-thresholds/) now certifies original conditional mutual information at most 3.83 nats or 6 bits for the existing measurable proper learner, retaining the samplewise accuracy bound. The original Lean endpoints remain available as corollaries.

## 20 December 2026 — Earlier submission for Erdős 197 and external Lean proofs

[The two-set permutation argument](results/erdos-197-two-set-permutations/AUDIT.md#earlier-public-submission) leaves the ranked table. A public Lean claim dated 3 December predates our written answer by nine days. Its verification remains under review.

[The comparison with Erdős Ledger](docs/verification/erdos-ledger-20261220.md) records external proofs of the triangle degree-sum bound, the fixed-power result for locally Ramsey graphs and other results. It also identifies which earlier partial results now have general solutions.

## 20 December 2026 — Lean proof of the even-order distinct-products bound

A new Lean module proves the [Erdős 425 even-order bound](results/erdos-425-even-products/FORMALIZATION.md). Janzer’s rainbow cycle theorem and the Naor–Verstraëte bound are explicit hypotheses, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of the Xie–Xu quotient-chain inequality

A new Lean module proves the [weighted quotient-chain inequality](results/xie-xu-matroid-quotients/FORMALIZATION.md) of the Xie–Xu entry without the extra matroid constraint, including the grouped-pair case. Two published Lorentzian-polynomial facts are explicit hypotheses, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of the normalized Nordhaus–Gaddum gap

New Lean modules prove the [normalized Nordhaus–Gaddum theorem](results/normalized-nordhaus-gaddum/FORMALIZATION.md) for every simple graph on at least three vertices, with no hypotheses. The entry’s Lean status is now full. The modules use only the standard axioms.

## 20 December 2026 — Lean proof of Plagne’s Conjecture 28 for large orders

A new Lean module proves [Plagne’s Conjecture 28](results/plagne-exact-order/FORMALIZATION.md) for every $`h\ge48`$ with no hypotheses, including a proof of Kneser’s addition theorem. The smaller orders and the transfer to Conjecture 2 are not formalized, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of the adjacency Nordhaus–Gaddum bound

A new Lean module proves the [conjectured bound](results/abreu-brondani-adjacency-nordhaus-gaddum/FORMALIZATION.md) of the Abreu–Brondani–de Lima–Oliveira entry for every simple graph, together with the sharp Seidel spread bound, with no hypothesis. Only part of the converse of the equality case is formalized, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of Matijasevick’s odd-target conjecture

A new Lean module proves [Conjecture 9.4](results/erdos-361/FORMALIZATION.md) of the Erdős 361 entry: for fixed $`0\lt c\lt 1`$ and all large odd targets, the evens are the unique largest avoiding set. The sparse case of Freiman’s $`3k-3`$ lemma is an explicit hypothesis, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of the Lê–Qiu order-ratio asymptotic

A new Lean module proves the [asymptotic](results/le-qiu-order-ratio/FORMALIZATION.md) $`g(\mathbb{Z}/n\mathbb{Z})=\sqrt{n/3}+O(n^{1/4})`$ of the Lê–Qiu entry. The lower bound is unconditional; the upper bound uses Kneser’s addition theorem as an explicit hypothesis, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 20 December 2026 — Lean proof of the harmonic-denominator gap theorem

A new Lean module proves the [gap theorem](results/shiu-harmonic-denominators/FORMALIZATION.md) of Shiu’s harmonic-denominator entry and the refutation of the two-sided estimate. Kronecker’s theorem is proved in the module; Emsalem’s published hyperplane bound is an explicit hypothesis, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the Niho parity test

A new Lean module proves the [necessary parity test](results/niho-four-values/FORMALIZATION.md) of the four-valued Niho entry from the four-valued Walsh hypothesis. The two infinite classification statements remain written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the simultaneous-congruence threshold for Erdős 789

A new Lean module proves the [partial result](results/erdos-789-simultaneous-congruences/FORMALIZATION.md) of the Erdős 789 entry: simultaneous-congruence certificates certify admissibility, and the greatest length at which they can fail has order $`k^2\log k/\log\log k`$. The Lean proof uses Mathlib’s Chebyshev bounds for both directions. It covers the certificate method in full. Elias disproved the general square-root lower bound.

## 19 December 2026 — Lean proof of the bounded-gap threshold construction

A new Lean module proves the [lower-bound construction](results/hhp-restricted-sumset-gaps/FORMALIZATION.md) of the Hegyvári–Hennecart–Plagne threshold entry unconditionally. It derives the upper bound and the limit $`\log\log k(h)/h\to\log2`$ from the published density theorem of Hegyvári, Hennecart and Plagne and from Gao’s unrefereed progression theorem, both explicit hypotheses, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the quadratic bound for short monochromatic odd cycles

A new Lean module proves the [quadratic bound](results/erdos-609-short-odd-cycles/FORMALIZATION.md) of the Erdős 609 entry: every $`k`$-colouring of the edges of the complete graph on $`2^k+1`$ vertices has a monochromatic odd cycle of length at most $`16384k^2`$. The entry’s Lean status is full; the growth order itself remains open. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the EFX completion theorems for additive goods

A new Lean module proves the [completion theorems](results/efx-additive-goods/FORMALIZATION.md) of the EFX entry in normalized line form: without a crossing obstruction, every partial EFX allocation extends to a complete EFX allocation that weakly improves every agent. The ordered-preference theorem and the main layered results are proved too. The reduction from rank two to the line form is not formalized, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the sharp voter count and fractional Helly order

A new Lean module proves the [two theorems](results/sample-compression-votes/FORMALIZATION.md) of the sample compression entry: the sharp fractional Helly order $`2^d`$ and the voter bounds. The upper voter bounds take the Haussler–Welzl ε-net theorem as an explicit hypothesis, so the entry’s Lean status is partial. The linear sample compression conjecture remains open. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the consecutive-sum reciprocal growth theorem

A new Lean module constructs the [sequence](results/erdos-consecutive-reciprocal-growth/FORMALIZATION.md) of the Erdős reciprocal growth entry: no term is a sum of two or more consecutive terms, and the reciprocal sum has exact order $`(\log\log x)^2`$. A weakened form of Ford’s divisor estimate enters as an explicit hypothesis, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the APN inverse-distance bound

A new Lean module proves the [explicit bounds](results/apn-inverse-distance/FORMALIZATION.md) of the APN inverse-distance entry in every odd dimension $`n\ge3`$: an APN map other than the inverse differs from it in at least $`\ell+2`$ inputs, so Mihaila and Thornburgh’s Theorem 1.3 is never attained. Two special cases of Weil’s bound enter as explicit hypotheses, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of Heinig’s Andrásfai bipartification theorem

A new Lean module proves the [main theorem](results/heinig-andrasfai-bipartification/FORMALIZATION.md) of the Heinig entry, unweighted and with arbitrary vertex weights, for every Andrásfai template. Balogh, Clemen and Lidický’s published dense-tail theorem enters as an explicit hypothesis, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the general-position Nordhaus–Gaddum bounds

A new Lean module proves both [general-position assertions](results/general-position-nordhaus-gaddum/FORMALIZATION.md) of Chandran, Di Stefano, Haritha, Thomas and Tuite’s Conjecture 9.3 for every finite simple graph, together with the mixed inequality (1). Gallai’s lower bound for critical graphs is proved inside the development rather than assumed. The entry’s Lean status is full. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of Yan and Peng’s sparse hypergraph conjecture

A new Lean module proves the [main theorem](results/yan-peng-sparse-perfection/FORMALIZATION.md) of the Yan–Peng entry: for fixed $`r\ge3`$, every sufficiently large $`t`$-vertex $`r`$-graph with at most $`c_r t^{r/(r-1)}`$ edges is Lagrangian-perfect. Yan and Peng’s Conjecture 1.12 follows. Optimality of the exponent and the extension theorem remain written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the pair-codegree packing bound

A new Lean module proves the [pair-codegree bound](results/packing-bounded-codegree/FORMALIZATION.md) of the bounded-codegree packing entry: two $`n`$-vertex graphs with maximum degrees $`D,d`$ pack when every two vertices of the first share at most $`t`$ neighbours and $`n\ge D+30000\,t\,d^2`$. The logarithmic bound under triple codegrees remains written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the prime sumset lower bound

A new Lean module proves the [sumset lower bound](results/green-ruzsa-prime-sumsets/FORMALIZATION.md) that disproves Green and Ruzsa’s prediction: for all large primes $`p`$ there are at least $`c\,p^{2+\alpha}(\log p)^{-2}2^{p/3}`$ distinct sumsets in $`\mathbb Z_p`$, with $`\alpha\gt1/3`$. The difference companion remains written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the finite bound for nearly symmetric two-stamp bases

A new Lean module proves the [finite upper bound](results/kohonen-extremal-symmetry/FORMALIZATION.md) behind the answer to Kohonen’s symmetry question: a basis of size $`K\ge100000`$ with end discrepancy at most $`10^{-6}`$ has range below $`0.402995K^2`$. The asymmetry of extremizers follows with the ordinary lower construction as an explicit hypothesis. The restricted-basis extension remains written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the lower half of the clique-partition ratio

A new Lean module proves the [lower half](results/erdos-faudree-ordman-clique-ratio/FORMALIZATION.md) of the Erdős–Faudree–Ordman answer: the four-periphery graphs give $`R_{7t}\ge1/56+11/(392t)`$, a strict excess for infinitely many orders and $`\liminf R_n\ge1/56`$. The computer-assisted upper bound remains written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the positive ten-cycle direction

A new Lean module proves the [positive direction](results/duke-erdos-rodl-ten-cycles/FORMALIZATION.md) of the ten-cycle threshold: for $`\beta\le1/2`$ one can keep $`\Omega(d^2)`$ edges, every two on a common cycle of length at most ten and incident pairs on one of length at most six. The sampled construction for $`\beta\gt1/2`$ remains written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the non-jump below one third

New Lean modules prove the [chain theorem](results/liu-mubayi-nonjump/FORMALIZATION.md) for Liu and Mubayi’s conjecture: 3-uniform hypergraph densities have a non-jump strictly between $`0.33025`$ and $`0.331`$. The Frankl–Rödl criterion and the polynomial certificate are proved in Lean. The interval results remain written, so the entry’s Lean status is partial. The modules use only the standard axioms.

## 19 December 2026 — Lean proof of the APN power exclude-multiplicity theorem

A new Lean module proves the [all-powers theorem](results/dobbertin-exclude-multiplicities/FORMALIZATION.md): every APN power graph in dimension at least three is a maximal Sidon set, off-graph multiplicities are at least $`2^n/88-1/3`$ away from the vertical axis, and every other APN map differs in at least $`\max\{2,\lceil 2^n/88+2/3\rceil\}`$ positions. The Dobbertin asymptotic remains written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the finite disproof of Bukh’s question

New Lean modules formalize the [finite proof](results/bukh-independent-distances/FORMALIZATION.md): in every dimension from three up, no bound depending only on the dimension colours all distance graphs with algebraically independent forbidden distances. The planar argument and the exact rate remain written, so the entry’s Lean status is partial. The modules use only the standard axioms.

## 19 December 2026 — Lean proof of the reversal in Zhu’s coloring game

New Lean modules prove the [reversal theorem](results/zhu-coloring-game/FORMALIZATION.md): for all $`6\le k\lt L`$ a connected graph has chromatic number and game chromatic number $`k`$, yet Bob wins with every palette from $`k+1`$ through $`L`$. The entry’s Lean status becomes complete. The modules use only the standard axioms.

## 19 December 2026 — Lean proof of the minimum-degree conditions in edge reconstruction

A new Lean module proves the [minimum-degree layers and the four-vertex path](results/edge-reconstruction/FORMALIZATION.md) for a hypothetical pair of nonisomorphic graphs with the same edge deck, after stripping isolated vertices. The spectral conditions remain written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the square-modulus density criterion

A new Lean module proves [Theorem 1](results/erdos-676-square-density/FORMALIZATION.md): the exceptions to $`n=am^2+b`$ with $`0\le b\lt w_m`$ have a natural density, positive exactly when all widths are proper and $`\sum w_m/m^2`$ converges. The concentration estimate remains written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the slowly growing block construction for nearly Sidon sumsets

New Lean modules prove the [construction](results/johnson-nearly-sidon-blocks/FORMALIZATION.md) answering Johnson’s question: for any $`f\to\infty`$, sets of $`n`$ integers have nearly Sidon signed sumsets with at most $`f(n)`$ blocks, simultaneously for all sign patterns of a fixed order. The divergence theorem remains written, so the entry’s Lean status is partial. They use only the standard axioms.

## 19 December 2026 — Lean proof of the Markov power bounds

A new Lean module proves the [power bounds](results/markov-uniqueness/FORMALIZATION.md) for a repeated Markov maximum: its odd part splits into coprime factors above $`M^{12/41}`$, and every odd prime power dividing $`3M\pm2`$ leaves a large cofactor. The entry’s Lean status becomes complete; unrestricted uniqueness remains open. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of Jeffries’s hypertournament conjecture

A new Lean module proves [Conjecture 6.27](results/jeffries-hypertournaments/FORMALIZATION.md): one set of fair dice with $`g(r)\cdot n!`$ faces realizes any prescribed weak orders of win counts on every group of two to $`r`$ players. The polynomial face bound remains written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the 36-dimensional cosimple zonotope counterexample

A new Lean module proves the [explicit counterexample](results/cosimple-zonotope-containment/FORMALIZATION.md): the 36-dimensional cosimple lattice zonotope with 38 generators contains no strong lonely runner zonotope of the same dimension, even up to translation. The families for larger generator excess remain written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the quadratic zero-or-two bound

A new Lean module proves the [finite bound](results/frankl-furedi-zero-two/FORMALIZATION.md): for all $`r\ge2`$ and $`n\ge r+1`$ some $`r`$-graph with at least $`\binom nr/(800r^2)`$ edges has 0 or 2 edges in every $`(r+1)`$-set, with an explicit even-cap extension. The asymptotic constant remains written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the random independent-set counterexample

A new Lean module proves the [construction](results/afkk-random-induced-subgraphs/FORMALIZATION.md): for every $`0\lt p\le1`$, graphs with independence ratio at least $`p/4096`$ keep their independence number under $`p`$-random vertex retention with probability tending to one, which disproves Conjecture 2.9 of Alon, Friedgut, Kalai and Kindler. Conjectures 2.8 and 5.1 remain written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of Černý’s bound for swaps and directed three-cycles

A new Lean module proves the [partial theorem](results/cerny-two-positions/FORMALIZATION.md): when swaps and directed three-cycles have connected supports, any singular letter yields a reset word of length at most $`(n-1)^2`$. The two-position routing theorem is proved as well. The entry’s Lean status becomes complete. The module uses only the standard axioms.

## 19 December 2026 — Lean proof that 3/32 is a non-jump for 4-graphs

A new Lean module proves the [full theorem](results/erdos-1075-uniformity-four/FORMALIZATION.md): the explicit 4-graphs beat $`(N/4)^4`$ edges by a fixed factor while every nonempty $`m`$-set spans fewer than $`\gamma m^4`$ edges, so $`3/32`$ is not a jump for 4-uniform hypergraphs. The entry’s Lean status becomes complete. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the augmented pentagon construction

A new Lean module proves the [finite construction](results/turan-augmented-pentagon/FORMALIZATION.md): for all $`n\ge r\ge2`$ an $`r`$-graph on $`n`$ vertices with at least $`\binom nr/(728r)`$ edges has only bipartite links and so avoids every augmented non-bipartite graph. The density limit and the cited upper bound remain written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the higher-dimensional cube covering bound

A new Lean module proves the [full theorem](results/dallara-dumitrescu-cube-covering/FORMALIZATION.md): in every dimension $`d\ge3`$ some finite family of cubes has disjoint fraction at most $`2^{-d}-\frac1{1088}(2/7)^{d-2}`$, strictly below $`2^{-d}`$. The entry’s Lean status becomes complete. The module uses only the standard axioms.

## 19 December 2026 — Lean proof that binary Sidon spaces do not exist at half dimension

A new Lean module proves the [nonexistence theorem](results/binary-sidon-spaces/FORMALIZATION.md): for every $`k\ge4`$, no $`k`$-dimensional subspace of $`\mathbb F_{2^{2k}}`$ over $`\mathbb F_2`$ is a Sidon space. The cyclic orbit code consequences remain written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of Chae–Lee’s vanishing exponent conjecture

A new Lean module proves the [full theorem](results/chae-lee-large-order/FORMALIZATION.md): the exponent in the number of deletions that always leave a $`k`$-fold sumset tends to zero as $`k`$ grows, uniformly over finite abelian groups. The entry’s Lean status becomes complete. The module uses only the standard axioms.

## 19 December 2026 — Lean proof of the classification of APN switches of inversion

A new Lean module proves [Theorem 1](results/inverse-apn-switching/FORMALIZATION.md) for every odd $`n\ge3`$: the narrow APN switches of inversion form a $`2n`$-dimensional space of explicit trace functions, and each is EA equivalent to inversion. The graph-symmetry invariant remains written, so the entry’s Lean status is partial. The module uses only the standard axioms.

## 18 December 2026 — Lean proof of the lower bounds for minimal covering systems

New Lean modules prove the [new lower bounds](results/erdos-1188-covering-systems/FORMALIZATION.md) $`k(x)\ge(1-\log2-o(1))x`$ and $`\log F(x)\ge(1-\log2-o(1))x\log x`$ for minimal covering systems with distinct moduli, with no hypotheses. Both limits follow from Martins’s published upper bounds, which enter as an explicit hypothesis, so the entry’s Lean status is partial. They use only the standard axioms.

## 18 December 2026 — Lean proof of the negative answer to Ge and Lê

New Lean modules prove the [polynomial theorem](results/ge-le-essential-components/FORMALIZATION.md) over every finite field in Ge and Lê’s truncated form, and hence that the products of powers of $`t`$ and $`t+1`$ do not form an essential component of $`\mathbb F_2[t]`$. The integer and vector-space constructions remain written, so the entry’s Lean status is partial. They use only the standard axioms.

## 18 December 2026 — Lean proof of the negative answer to Draganić and Girão’s linear chord question

New Lean modules prove the [full theorem](results/linear-chord-fraction/FORMALIZATION.md): for every minimum degree, girth bound and $`\varepsilon\gt0`$ there are arbitrarily large bipartite graphs in which every cycle of length $`\ell`$ has fewer than $`\varepsilon\ell`$ chords. The entry’s Lean status becomes complete. They use only the standard axioms.

## 18 December 2026 — Lean proof of the Skolem pivot obstruction and the linear Rosa bound

New Lean modules prove the [negative answer to Question 2](results/rosa-skolem-pivots/FORMALIZATION.md), the deterministic core of Question 1, the necessity of both coverage tests and the linear bound for Rosa’s conjecture at a hub. The last uses the published existence half of Simpson’s theorem as an explicit hypothesis. The exponential decay and the counting formula remain written, so the entry’s Lean status is partial. They use only the standard axioms.

## 18 December 2026 — Lean proof of the lower half of Botsford’s interval-difference count

A new Lean module proves the [lower half](results/botsford-cycle-spectra/FORMALIZATION.md) $`2^{m/2}=O(d(m))`$, the reduction to fixed endpoints and the parity-case count. The upper half is derived from the stability estimate and the interval-case count, which remain written, so the entry’s Lean status is partial. It uses only the standard axioms.

## 18 December 2026 — Lean proof of typical orders in many abelian groups

A new Lean module proves the [upper bound](results/grekos-group-orders/FORMALIZATION.md) $`S_G(h)\le 2h-1`$ in every infinite abelian group and the equality $`S_G(h)=2h-1`$ under the hypotheses of the symmetric construction, including all torsion-free and divisible groups and groups of exponent two. The remaining groups and the semigroup bounds stay written, so the entry’s Lean status is partial. It uses only the standard axioms.

## 18 December 2026 — Lean proof of the limit in Klotz’s linear-equation question

A new Lean module proves, for every homogeneous linear equation, that the [optimal harmonic proportion](results/klotz-linear-equation/FORMALIZATION.md) $`L(N)/\log N`$ converges and bounds both density suprema. It proves the full equality for three special classes of equations. The main mixed-sign case remains written, so the entry’s Lean status is partial. It uses only the standard axioms.

## 18 December 2026 — Lean proof of the upper bound in Plagne’s typical order problem

New Lean modules prove the [upper bound](results/grekos-order-growth/FORMALIZATION.md) $`S(h)\le 2h-1`$ for every $`h\ge2`$ and the cyclic group lemma behind the lower construction. The rest of the lower construction remains written, so the entry’s Lean status is partial. They use only the standard axioms.

## 18 December 2026 — Lean proof of rank obstructions for the Erdős box problem

A new Lean module proves the [four-part rank obstruction](results/erdos-1158-affine-boxes/FORMALIZATION.md) for $`d\ge8`$ over every finite field and for $`d\ge6`$ over fields of odd order, and the odd-characteristic three-part theorem. Even fields with $`d\in\{6,7\}`$ and the even-characteristic classification remain written, so the entry’s Lean status is partial. It uses only the standard axioms.

## 18 December 2026 — Lean proof of the square-factor bound for induced cycles

A new Lean module proves the [square-factor case](results/induced-cycles-short-factors/FORMALIZATION.md) of the induced-cycles theorem for every finite simple cubic graph, together with equality and connectivity for the joined examples on $`12t`$ vertices. The mixed theorem with triangles remains written, so the entry’s Lean status is partial. It uses only the standard axioms.

## 18 December 2026 — Lean proof of the quantum Schrijver counterexample and lower bounds

A new Lean module proves the [order-two counterexample](results/quantum-schrijver/FORMALIZATION.md) to the proposed upper estimate unconditionally. It proves both lower inequalities in every order with the published Anari–Oveis Gharan pairing theorem as an explicit hypothesis, so the entry’s Lean status is partial. It uses only the standard axioms.

## 18 December 2026 — Lean proof of the misère domination game on paths and cycles

New Lean modules prove the [winner classification](results/misere-domination-game/FORMALIZATION.md) of the misère domination game on every path and every cycle, with the game defined directly on Mathlib’s path and cycle graphs. They use only the standard axioms. The entry’s Lean status becomes full; its rank is unchanged.

## 18 December 2026 — Lean proof of the Davies–Kang occupancy theorem

New Lean modules prove the [Davies–Kang occupancy theorem](results/davies-kang-occupancy/FORMALIZATION.md) for every finite simple graph and every positive activity, with the equality case for disjoint unions of cliques and the weighted form. They use only the standard axioms. The entry’s Lean status becomes full; its rank is unchanged.

## 18 December 2026 — Lean proof of the upper bound for Grekos’s typical order

A new Lean module proves the [upper bound](results/grekos-typical-order/FORMALIZATION.md) $`S(3)\le 5`$: at most two single deletions destroy order five in any basis of order at most three. The lower construction remains written, so the entry’s Lean status is partial. It uses only the standard axioms.

## 18 December 2026 — Lean proof of the triangle-free independence ratio bound

A new Lean module proves the [linear bound](results/triangle-free-independence-ratio/FORMALIZATION.md) $`289m\lt n+208a`$ for triangle-free graphs and its four-thirds corollary at independence density at least $`4/35`$. The published Radziszowski–Kreher edge bound is an explicit hypothesis; every other step is proved. It uses only the standard axioms.

## 18 December 2026 — Lean proof of the Caccetta–Häggkvist deficient-vertex theorem

A new Lean module proves the [Caccetta–Häggkvist partial theorem](results/caccetta-haggkvist/FORMALIZATION.md) and its extension to positive minimum outdegree. As in the written proof, Seymour’s second-neighbourhood theorem enters as an explicit hypothesis; its weighted consequence is derived in Lean. It uses only the standard axioms.

## 18 December 2026 — Lean proof of the square-root case of Erdős 263

A new Lean module proves the [smooth square-root example](results/erdos-263-dyadic/FORMALIZATION.md) of the Erdős–Graham dyadic irrationality entry for every real $`c\gt 0`$. It uses only the standard axioms and replaces Ridout’s theorem by a self-contained Liouville bound. The generalizations remain written.

## 18 December 2026 — Lean proof of the plateaued Fourier rank and bent family bounds

New Lean modules prove every theorem of the [plateaued Fourier rank entry](results/plateaued-fourier-rank/FORMALIZATION.md): the sharp inequality between affine rank and the largest scaled Fourier coefficient, the plateaued rank bounds and the maximum dimension $`2^{m+1}-1`$ of affine spaces of bent functions, each with a construction attaining it. They use only the standard axioms. The ranked results are unchanged.

## 18 December 2026 — Lean proof of the last binary extension theorem

A new Lean module proves the [last binary extension theorem](results/ryser-brualdi-stein/FORMALIZATION.md) of the Ryser–Brualdi–Stein entry: the exact count of near-transversals over a connected 2-plex, four disjoint ones and the cyclic example of prime order. It uses only the standard axioms. The transfer and tower theorems remain written.

## 18 December 2026 — Lean proof of Letac’s dice theorem with two representations

A new Lean module proves the [partial theorem on Letac’s dice conjecture](results/letac-unfair-dice/FORMALIZATION.md) for arbitrary finite integer supports and real probabilities. It uses only the standard axioms. The written proof and its review status are unchanged.

## 18 December 2026 — Lean proof of the APN linear-structure theorems

New Lean modules prove all three theorems of the [Carlet linear-structure entry](results/carlet-apn-linear-structures/FORMALIZATION.md) for every dimension: the answer to Carlet’s question, the lower bound on changed entries with its cube-map equality case, and the bent-mask bounds. They use only the standard axioms. The ranked results are unchanged.

## 18 December 2026 — Correction to the Grinshpan proof

The [first version](https://github.com/1337isnot1337/solved-conjectures/pull/1892) missed a factor in the derivative estimate. The [revised argument](results/goodman-multivalent/all-degrees-audit.md#correction-of-18-december-2026) uses the reciprocal square root and changes how two neighboring indices share a penalty. The statement and sharp weights are unchanged.

## 16 December 2026 — Lean verification of Féray’s joint cycle laws

The [joint theorem](lean/Conjectures/JointWordFreeGroup.lean) treats fixed finite families of nonidentity free-group words on the same random permutations. It proves joint convergence of ranked cycle lengths, separation from fixed short-cycle counts and the prescribed-label limit for each word. The [proof guide](results/feray-nonpower-words/JOINT-LEAN.md) explains how powers share a marked partition and records the scoped verification for [#2433](https://github.com/1337isnot1337/solved-conjectures/issues/2433), coordinated by Wade Davis (@WadeDavis) with Lean development assisted by OpenAI Codex.

## 16 December 2026 — Andreas Volkmann’s independent disproof and sharper bounds

Volkmann’s [arXiv submission history](https://doi.org/10.5281/zenodo.25220790) records counterexamples at ranks 1,831 and 166 on 4 and 5 December, respectively. We [published our rank-1,673 construction](https://github.com/1337isnot1337/solved-conjectures/pull/1695) on 12 December. Volkmann released [both manuscripts](https://doi.org/10.5281/zenodo.25151812) on 13 December and [two rank-31 certificates](https://doi.org/10.5281/zenodo.25222814) on 15 December. The [small Davenport conjecture](results/extraspecial-davenport/) entry now credits both disproofs and records the sharper range.

## 13–15 December 2026

[Read the history for 13–15 December](docs/history-2026-12-13-15.md), 214 entries.

## 11–13 December 2026

[Read the history for 11–13 December](docs/history-2026-12-11-13.md), 133 entries.

## 1–8 December 2026

[Read the history for 1–8 December](docs/history-2026-12-01-08.md), including the proof records, attribution changes and verification updates.

## 27–29 November 2026

[Read the history for 27–29 November](docs/history-2026-11-27-29.md), 97 entries.

## 24–26 November 2026

[Read the history for 24–26 November](docs/history-2026-11-24-26.md), 248 entries.

## 18–23 November 2026

[Read the history for 18–23 November](docs/history-2026-11-18-23.md), the earliest entries in this record, including catalogue additions, Lean registrations and removals of previously resolved conjectures.
