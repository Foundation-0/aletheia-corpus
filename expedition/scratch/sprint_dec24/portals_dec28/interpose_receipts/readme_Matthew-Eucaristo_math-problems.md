# Math Problems

Consolidated archive and working repository for proof and verification artifacts for open mathematical problems.

Each directory under `problems/` contains a proof or research note and its verification files. Some were migrated from single-problem repositories. Those original repositories are retained as read-only historical copies and redirect here. Corrections, improved verification and new problems belong here.

Inclusion in this repository is not a claim of peer review. The exact theorem statement, proof status, machine-checking scope, caveats, and reproduction instructions are defined by the README in each problem directory.

## Layout

```text
problems/
  <problem-slug>/
    README.md       # statement, scope, caveats, reproduction
    proof.tex       # when present
    verify.py       # when present
    test_verify.py  # when present
    lean/ or wvc/   # formal artifacts, when present
```

[Search the Proof Index](https://matthew-eucaristo.github.io/math-problems/) by DOI, arXiv ID, question or author. Browse [all Lean-verified answers](https://matthew-eucaristo.github.io/math-problems/?filter=Verified) or [newly covered papers](https://matthew-eucaristo.github.io/math-problems/?filter=New) since [the first ten verified answers](https://github.com/Matthew-Eucaristo/math-problems/tree/744cb786c4ef1737a83de08edc32fd53ec4afca8). Each verified entry identifies the question, theorem and checked source revision. Related questions have their own verification scope.

### 27 December 2026

The [homepage](https://matthew-eucaristo.github.io/math-problems/) lists all 562 entries. Its 220 questions comprise 105 answers including earlier work with attribution, 42 partial results and 73 open questions here. The remaining 342 entries evaluate different series by one theorem. The [paper notes tab](https://matthew-eucaristo.github.io/math-problems/?view=notes) counts 175 notes on 121 papers separately. These views overlap.

[Compare two graphs with the same eigenvalues](https://matthew-eucaristo.github.io/math-problems/explore/q82.html). On a four-by-four board, three centers make 21 visits. The best rook placement covers 15 squares. A different adjacency rule covers all 16. The [Q82 proof](problems/roman-spectral/) derives two bounds and their equality tests. On the Petersen graph both bounds give exactly two new edges.

[Compare one new edge with five](https://matthew-eucaristo.github.io/math-problems/explore/q81.html). The [Q81 partial classification](problems/roman-spread/) gives the maximum difference between minimal repairs, and the extremizers, for $d+3\le n\le 2d+3$. Python and C++ independently check the seven-vertex exception. The exact maximum beyond this range remains open here.

[Test Q178 through 100,000,000,000,000](https://matthew-eucaristo.github.io/math-problems/research.html#profile-blocks). The [proof and certificate checker](problems/profile-blocks/) cover the entire range except one undecided profile at each of two lengths. Try 750,168,042,779 to see how a final increasing block resolves the earlier boundary.

[Test any length through one million in Q178](docs/research.html#profile-cuts). The [expanded partial classification](problems/profile-cuts/) covers all lengths with at most two or at least four distinct prime factors, and all squarefree lengths. The Python and C++ programs agree on every length in the finite range.

[Explore the missing profile at length 30 in Q178](docs/research.html#profile-sums). Try any of 91 tables to see how a 2-root and a 3-root force a 5-root. The [proposed partial classification](problems/profile-sums/) gives all 17 attainable profiles at twice a product of two distinct odd primes.

[Try padding a permutation in Q180 and Q222](docs/research.html#quantified-roots). The [reduction](problems/quantified-roots/) gives a proposed W[1]-hardness result for universal recognition in the largest prime factor of the length. Both quantified problems are NP-complete on 312-avoiding and 231-avoiding inputs even at prime squares. [Count unordered partitions in Q182](docs/research.html#chain-counts) for a partial result on two more classes. Run `python3 scripts/check_padding_widget.py` to verify the examples in both notes.

[Explore a forced partition in Q221](docs/research.html#mixed-staircase). Every class in the construction must use both sides of a 321-avoiding permutation. The [proof and checks](problems/mixed-staircase/) give examples with arbitrarily many mixed classes, even when both sides and all classes may be chosen freely. The recognition problem in Q181 remains open here.

[Join a seven- or nine-row cylinder](docs/research.html#cylinder-weights) and replay every move for circumferences 2 through 25. At height nine, try circumference 15 to see why 36 stacks suffice. The [partial answer to Q25](problems/cylinder-weights/) rules out 35 by checking which configurations can close the seam. It also gives exact recurrences for all heights when the circumference is 2 through 8. Lean checks the ten construction blocks and assembly arithmetic. The lower bounds include separate exhaustive computations. Run `python3 scripts/check_cylinder_widget.py` to check every displayed state.

[Explore five triangular boards](docs/research.html#triangular-stacks) and replay 2,345 legal moves. The [partial answer to Q18](problems/triangular-stacks/) proposes 42, 67, 73, 79 and 113 stacks for boards with 17, 22, 23, 24 and 29 rows respectively. Choose **Proof regions** and widen the side band. The final pass leaves no compatible corners on 23 and 24 rows. On 29 rows one side must have no extra loss, and even that side cannot be filled. Lean checks the constructions from Hocquard’s partitions and five supporting lemmas. The exclusions combine a written argument with [C++](problems/triangular-stacks/exclude.cpp) and an [independent Python search](problems/triangular-stacks/crosscheck.py). Run `python3 scripts/check_stack_widget.py` to test the reader.

[Try 2/11 in Q219](docs/research.html#fixed-parity). With both even digits fixed at 2 the product is possible. With every even digit fixed at 3 it fails. The [partial result](problems/fixed-parity/) includes a [solver](problems/fixed-parity/solve.py) for individual rational targets. Run `python3 -I -B problems/fixed-parity/verify.py` for exact arithmetic checks and `python3 scripts/check_fixed_widget.py` for the 360 examples. Lean checks the local matrix bounds and determinant identities. The general graph proof is written.

[Explore the 32 intervals](docs/research.html#parity-bounds) in the [proposed answer to Q220](problems/parity-bounds/). Even digits at least 5 still allow every real sum. Raising the minimum to 6 rules out 7/10. The product result allows signed integer parts. [Lean](problems/parity-bounds/Cover.lean) checks the finite certificate and local inequalities. The infinite constructions are written proofs. Run `python3 scripts/check_parity_widget.py` to compare the diagram with the [exact replay](problems/parity-bounds/verify.py).

[Follow two continued fractions](docs/research.html#mixed-continued-fractions). A [single argument](problems/mixed-continued-fractions/) gives proposed answers to the mixed sum and product questions of Skarka and Turek. Every positive product occurs, and the sums miss exactly one fractional part. For larger fixed digits the note gives two obstructions in the mixed case. [Lean](problems/mixed-continued-fractions/Refine.lean) checks local interval comparisons. The infinite expansion argument is written. Run `python3 scripts/check_mixed_widget.py` with Playwright and Chromium to check both diagrams against exact calculations.

[Try reusing colors on a path](docs/research.html#four-pair-path). For [Q124](problems/four-pair-path/) the proposed lower bound now covers independent fibers of every size over depth-four bases containing a path on eight vertices. The [two Lean lemmas](problems/four-pair-path/Blocks.lean) verify one part of the proof. The question for general fibers remains open here.

[Browse the illustrated guides](https://matthew-eucaristo.github.io/math-problems/explore/index.html) or [follow the selected guides feed](https://matthew-eucaristo.github.io/math-problems/feed.xml). Each question has its own address. Try [a rook board](https://matthew-eucaristo.github.io/math-problems/explore/q175.html), [two ways of splitting a permutation](https://matthew-eucaristo.github.io/math-problems/explore/q178.html) or [a series slider](https://matthew-eucaristo.github.io/math-problems/explore/A389071.html). A guide can illustrate a paper note or one use of a theorem. Guide counts do not measure independent results.

To reproduce the website, run `python3 scripts/build_research.py` with Pandoc and `python3 scripts/check_reader.py`. Run `python3 scripts/check_homepage.py` with Playwright, Chromium and full Git history to test the filters, source links and path example.

Keep one entry in `scripts/guide_examples.txt` per question number and per paper note without a question. Use the number or slug, short title, figure type, data and reading tip separated by vertical bars. Open questions only need the number and title. Run `python3 scripts/build_guides.py` to regenerate the individual pages, directory, sitemap, homepage map and Atom feed. When the featured selection changes, update the feed release date and run `python3 scripts/build_previews.py` with Playwright and Chromium. Three selections rotate each UTC day. Run `python3 scripts/check_guides.py` to check the pages, previews, links, partial sums, mobile layouts and interactive controls. These tests do not verify the mathematics of every article.

### 26 December 2026

[Move two branches in a tree](https://matthew-eucaristo.github.io/math-problems/research.html#ore-odd-tree). The [proposed answer to Q85](problems/ore-odd-tree/) extends the construction of Wang and Wu to their [nonedge degree-sum question](https://arxiv.org/pdf/2612.41223v1#page=12). The [Python constructor](problems/ore-odd-tree/verify.py) includes a Prüfer check. The [Lean file](problems/ore-odd-tree/Transfer.lean) verifies six local results. The general graph argument is written and awaits review.

At the close of this earlier round, the 105 notes in the [offline reader](docs/research.html) covered 215 questions, including 98 answered entries, 38 partial results and 79 open here. Answered entries include prior solutions with attribution. Another 342 entries use one shared theorem for series.

### Slow coloring and Dyck paths

[Play slow coloring on a 3 by 4 board](https://matthew-eucaristo.github.io/math-problems/research.html#slow-claw-free). A single [Lean proof](problems/slow-claw-free/Strategy.lean) gives the exact sum-color cost on claw-free graphs and answers [Conjectures 3.10–3.12](https://arxiv.org/pdf/2612.32287v1#page=16) about rook boards and Cartesian products. [Read the two-slot strategy and verification instructions](problems/slow-claw-free/).

[The Dyck exchange gap](problems/dyck-exchange-normalization/) was determined by Chen and Peres. The note relates the two random-walk conventions and checks the small matrices using integer arithmetic.

### Long cycles of dice

[Join two dice cycles](docs/research.html#dice-density) and count the wins before and after swapping their destinations. One construction gives proposed answers to the two density questions in Genkin’s [Problem 11.1](https://arxiv.org/pdf/2612.35806v1#page=18). It also gives partial results on exact equality and the attainable lengths. The [argument and checks](problems/dice-density/) include two explicit cycles and seven Lean lemmas. The global proof awaits independent review.

### Profiles, arcs and landmarks

- [Color an arc](docs/research.html#baxter-face-bijection) to see a free direction become a unit arc. The proposed recursive bijection works in both directions.
- [Compare the height curves](docs/research.html#hofstadter-gaussian-rate) for three edited Hofstadter maps. The proposed uniform error is O(log²(k+2)/k) after k half-steps.
- [Place landmarks](docs/research.html#mixed-cycle-obstructions) on three parallel paths. The strict inequality for random mixed resolution covers several classes. The full conjecture remains open here.

See [the research audit](docs/research-audit.md) for the source papers, test commands and precise scope of the Lean lemmas.

### Earlier on 26 December

[Open the offline reader](docs/research.html) for the preceding round. Its 98 notes cover 215 questions, with 89 proposed answers, 39 partial results and 87 still open here. The 342 additional series entries share an evaluation theorem.

[Reflect a cycle](docs/research.html#cycle-reflection) to see a pair of patterns with identical avoidance counts. [Split a binary word](docs/research.html#shortest-palindrome-witness) to see how a suffix can need more palindromes than every prefix. The proposed shortest length is 9n−12 for n ≥ 6.

The other proposed answers give a [Möbius formula for cycle intervals](problems/cycle-mobius/) and a [board model for A347855](problems/ternary-boards/). The [hook inequality](problems/hook-log-concavity/) addresses one part of a broader conjecture. The [research audit](docs/research-audit.md) describes the sources, finite computations and limits of formal verification.

### Earlier updates on 26 December

[Save the offline reader](docs/research.html) and open it in a browser. Its 93 notes cover work on 215 questions, with 85 proposed answers, 38 partial results and 92 questions still open here. Another 342 entries evaluate series using one shared theorem. This earlier round covered five questions.

[Cop numbers](problems/cop-spectrum/) gives a construction for every admissible pair of ordinary and attacking cop numbers. In the [odd clique product diagram](docs/research.html#odd-clique-products), select any cell to see which color is absent there and where that absence can recur. The [construction](problems/odd-clique-products/) attains the regular lower bound. These two answers are proposals for review.

Three results are partial. [Middle moves and periodicity](problems/high-edges/) covers pure periodicity and gives a large example with an independently certified preperiod difference. [Ternary probes](problems/probe-splitting/) separates first observations from observations with prior information. See the [research audit](docs/research-audit.md) for the limits and commands to reproduce each check.

#### Earlier results

Try the [two-walker diagram](docs/research.html#mobile-spans). Switch between one and two moving walkers on the four-cycle at distance two. [The structural test](problems/mobile-spans/) and [the span-one criterion](problems/active-span-one/) address four questions. For [recoloring thresholds](problems/recoloring-threshold/), the path and star on four vertices stabilize at different palette sizes. The other five concern [two permutation counts](problems/confined-shifts/), [consistent comparisons](problems/fixed-arc-orders/) and [counting, gluing and indexing lattices](problems/lattice-layers/). The five formal targets grouped in Q213–215 already have accepted proofs on Left to Solve. The notes link to those proofs and give additional derivations.

An earlier example is [the 2,047-point Steiner system](problems/steiner-2047/README.md). In Q117 choose any pair of points from the last layer and compare the two colorings. **Check every triple** runs the full finite check inside the browser. To replay independently, run `python3 -I -B problems/steiner-2047/check_triples.py certificates/Steiner-2047-factors.bin`. The scope of an earlier negative search remains uncertain.

Related notes cover [fixed doublings](problems/steiner-extensions/), [twisted lifts and products](problems/steiner-products/) and [asymptotic spread](problems/steiner-spread/). The three sequence notes address [Chebyshev rows](problems/triangle-shift/), [consecutive cubes](problems/cube-pairs/) and [automata with corrected recurrence ranges](problems/automaton-tails/).

The [source audit](docs/research-audit.md) records the scope of verification, PDF fingerprints and literature queries. Run `python3 scripts/check_research.py` with Lean 4.37.1 to replay the December checks. Run `python3 scripts/build_research.py` with Pandoc to regenerate the reader from the checked sources and [question list](docs/questions.json).

[Browse the eleven research notes](https://matthew-eucaristo.github.io/math-problems/?q=26dec2026) on recent arXiv questions. Each includes a written argument, a Lean 4.37.1 check and independent Python tests. See the verification section in each note for the precise boundary between formal and written results.

## Index

| Problem | Title | Original repository or index entry |
|---|---|---|
| [`aldous-transition`](problems/aldous-transition/) | The exact Aldous transition ([arXiv:2612.27624](https://arxiv.org/abs/2612.27624)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#aldous-transition) |
| [`almost-symmetric-symmetrization-image`](problems/almost-symmetric-symmetrization-image/) | A finite image test and a universal obstruction for symmetrization (`arXiv:2611.14268`) | [`Matthew-Eucaristo/almost-symmetric-symmetrization-image`](https://github.com/Matthew-Eucaristo/almost-symmetric-symmetrization-image) |
| [`alon-tarsi-ohba-extremal-and-multigraph-gap`](problems/alon-tarsi-ohba-extremal-and-multigraph-gap/) | Exact Extremal Function and Multigraph Gap for the Alon–Tarsi Ohba Number | [`Matthew-Eucaristo/alon-tarsi-ohba-extremal-and-multigraph-gap`](https://github.com/Matthew-Eucaristo/alon-tarsi-ohba-extremal-and-multigraph-gap) |
| [`antimagic-two-weight-criterion`](problems/antimagic-two-weight-criterion/) | Two weights in a local antimagic total labeling ([arXiv:2612.15117](https://arxiv.org/abs/2612.15117)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#antimagic-two-weight-criterion) |
| [`av-3421-4312-cycle-type`](problems/av-3421-4312-cycle-type/) | Cycle Type Is a Graph Invariant for $\mathrm{Av}(3421, 4312)$ | [`Matthew-Eucaristo/av-3421-4312-cycle-type`](https://github.com/Matthew-Eucaristo/av-3421-4312-cycle-type) |
| [`biconnected-rooted-connected-subgraphs`](problems/biconnected-rooted-connected-subgraphs/) | Lower Bound on Rooted Connected Induced Subgraphs in 2-Connected Graphs (`arXiv:2612.00029`) | [`Matthew-Eucaristo/biconnected-rooted-connected-subgraphs`](https://github.com/Matthew-Eucaristo/biconnected-rooted-connected-subgraphs) |
| [`bifix-free-shift-invariant-cycles`](problems/bifix-free-shift-invariant-cycles/) | Cycle Structure of Bifix-Free Shift-Invariant Maps (`arXiv:2611.41513`) | [`Matthew-Eucaristo/bifix-free-shift-invariant-cycles`](https://github.com/Matthew-Eucaristo/bifix-free-shift-invariant-cycles) |
| [`bipartite-even-q-kernels`](problems/bipartite-even-q-kernels/) | Linear-Excess Counterexamples for Even $q$-Kernels in Strongly Connected Bipartite Digraphs | [`Matthew-Eucaristo/bipartite-even-q-kernels`](https://github.com/Matthew-Eucaristo/bipartite-even-q-kernels) |
| [`black-spectrum-counterexample`](problems/black-spectrum-counterexample/) | The dodecahedron refutes the black-spectrum conjecture for cubic graphs | [`Matthew-Eucaristo/black-spectrum-counterexample`](https://github.com/Matthew-Eucaristo/black-spectrum-counterexample) |
| [`bounded-shift-intersections`](problems/bounded-shift-intersections/) | When a common shift controls intersections ([arXiv:2612.27646](https://arxiv.org/abs/2612.27646)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#bounded-shift-intersections) |
| [`bruhat-intervals-polytopal-lean4`](problems/bruhat-intervals-polytopal-lean4/) | Lattice Bruhat Intervals are Polytopal (Lean 4 Formalization) | [`Matthew-Eucaristo/bruhat-intervals-polytopal-lean4`](https://github.com/Matthew-Eucaristo/bruhat-intervals-polytopal-lean4) |
| [`carousel-tournament-cyclic-hamilton`](problems/carousel-tournament-cyclic-hamilton/) | Cyclic Hamilton Cycle Decompositions of Carousel Tournaments | [`Matthew-Eucaristo/carousel-tournament-cyclic-hamilton`](https://github.com/Matthew-Eucaristo/carousel-tournament-cyclic-hamilton) |
| [`cayley-avoidance`](problems/cayley-avoidance/) | Cayley avoidance transfers and bounded pointing ([arXiv:2612.04388](https://arxiv.org/abs/2612.04388)) | — |
| [`chain-counts`](problems/chain-counts/) | Counting equal increasing classes by their free slots ([arXiv:2612.05879](https://arxiv.org/abs/2612.05879v1)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/research.html#chain-counts) |
| [`chromatic-real-logconcavity-classes`](problems/chromatic-real-logconcavity-classes/) | Real Log-Concavity of Chromatic Polynomials Beyond Chordal Graphs (`arXiv:2611.32465`) | [`Matthew-Eucaristo/chromatic-real-logconcavity-classes`](https://github.com/Matthew-Eucaristo/chromatic-real-logconcavity-classes) |
| [`chung-conj-odd-counterexample`](problems/chung-conj-odd-counterexample/) | A counterexample to Conjecture 5.2 of arXiv:2612.11603 | [`Matthew-Eucaristo/chung-conj-odd-counterexample`](https://github.com/Matthew-Eucaristo/chung-conj-odd-counterexample) |
| [`connected-cayley-density-abelian`](problems/connected-cayley-density-abelian/) | Closed Formula for Connected Intersection Density of $(C_{p^u} \times C_{p^v}) \times C_{q^a}$ (`arXiv:2611.26732`) | [`Matthew-Eucaristo/connected-cayley-density-abelian`](https://github.com/Matthew-Eucaristo/connected-cayley-density-abelian) |
| [`constant-sum-gap-partitions-union`](problems/constant-sum-gap-partitions-union/) | Bivariate, Union, and Relaxed-Center Generating Functions for Constant-Sum Gap Partitions (`arXiv:2611.06417`) | [`Matthew-Eucaristo/constant-sum-gap-partitions-union`](https://github.com/Matthew-Eucaristo/constant-sum-gap-partitions-union) |
| [`conversion-gap`](problems/conversion-gap/) | The cost of envy-free conversion ([arXiv:2612.18418](https://arxiv.org/abs/2612.18418)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#conversion-gap) |
| [`cry-index`](problems/cry-index/) | Arithmetic progressions in the CRY index ([arXiv:2612.15223](https://arxiv.org/abs/2612.15223)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#cry-index) |
| [`degree-eccentricity-extrema`](problems/degree-eccentricity-extrema/) | Optimal tree diameters, positive eccentricity exponents and exact minimization ([arXiv:2612.16448](https://arxiv.org/abs/2612.16448)) | — |
| [`degree-forcing-abelian-cayley-hosts`](problems/degree-forcing-abelian-cayley-hosts/) | Nontrivially and Strongly Degree-Forcing Graphs for Abelian Cayley Hosts (`arXiv:2611.38617`) | [`Matthew-Eucaristo/degree-forcing-abelian-cayley-hosts`](https://github.com/Matthew-Eucaristo/degree-forcing-abelian-cayley-hosts) |
| [`directed-weak-coloring-numbers`](problems/directed-weak-coloring-numbers/) | Disproof of the Weak Directed Coloring Number Problems and Resolution of the $k=1$ Case in Li–Nešetřil–Yang (arXiv:2611.33681) | [`Matthew-Eucaristo/directed-weak-coloring-numbers`](https://github.com/Matthew-Eucaristo/directed-weak-coloring-numbers) |
| [`distance-hereditary-odd-chromatic`](problems/distance-hereditary-odd-chromatic/) | Exact Sharp Bound on the Odd Chromatic Number of Distance-Hereditary Graphs | [`Matthew-Eucaristo/distance-hereditary-odd-chromatic`](https://github.com/Matthew-Eucaristo/distance-hereditary-odd-chromatic) |
| [`divisor-mismatch-125`](problems/divisor-mismatch-125/) | Exactly 125 candidates after finding the mismatches ([arXiv:2612.31624](https://arxiv.org/abs/2612.31624)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#divisor-mismatch-125) |
| [`double-star-abelian-cayley-hosts`](problems/double-star-abelian-cayley-hosts/) | Exact Abelian Cayley Hosts of Double Stars (`arXiv:2611.38607`) | [`Matthew-Eucaristo/double-star-abelian-cayley-hosts`](https://github.com/Matthew-Eucaristo/double-star-abelian-cayley-hosts) |
| [`dow-pattern-recurrence-index-two`](problems/dow-pattern-recurrence-index-two/) | Exact Enumeration of Double Occurrence Words with Pattern Recurrence Index Two (`arXiv:2612.00880`) | [`Matthew-Eucaristo/dow-pattern-recurrence-index-two`](https://github.com/Matthew-Eucaristo/dow-pattern-recurrence-index-two) |
| [`dual-server-classes`](problems/dual-server-classes/) | When two servers always suffice ([arXiv:2612.10822](https://arxiv.org/abs/2612.10822)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#dual-server-classes) |
| [`esi-set-interval-graphs-poly`](problems/esi-set-interval-graphs-poly/) | Polynomial-Time Algorithm for Externally Supported Independence on Interval Graphs (`arXiv:2611.28073`) | [`Matthew-Eucaristo/esi-set-interval-graphs-poly`](https://github.com/Matthew-Eucaristo/esi-set-interval-graphs-poly) |
| [`excedance-order-rigidity`](problems/excedance-order-rigidity/) | Detecting order dependence at Eulerian roots ([arXiv:2612.39302](https://arxiv.org/abs/2612.39302)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#excedance-order-rigidity) |
| [`f3-forest-edge-indifference`](problems/f3-forest-edge-indifference/) | Forests are edge indifferent over F_3 | [`Matthew-Eucaristo/f3-forest-edge-indifference`](https://github.com/Matthew-Eucaristo/f3-forest-edge-indifference) |
| [`fault-tolerant-visibility`](problems/fault-tolerant-visibility/) | Two tests for fault-tolerant visibility ([arXiv:2612.20000](https://arxiv.org/abs/2612.20000)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#fault-tolerant-visibility) |
| [`flow-reconfiguration-zk-to-k`](problems/flow-reconfiguration-zk-to-k/) | Group-to-Integer Flow Reconfiguration Connectivity for $k \le 5$ and Sharpness of Single-Step Edge Lifting at $k \ge 6$ | [`Matthew-Eucaristo/flow-reconfiguration-zk-to-k`](https://github.com/Matthew-Eucaristo/flow-reconfiguration-zk-to-k) |
| [`frobenius-joint`](problems/frobenius-joint/) | Frobenius number and genus after adjoining a gap ([arXiv:2612.38981](https://arxiv.org/abs/2612.38981)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#frobenius-joint) |
| [`good-vertex-edge-ideal-regularity`](problems/good-vertex-edge-ideal-regularity/) | Good-Vertex Regularity Bounds and Higher-Degree Obstruction (`arXiv:2611.40114`) | [`Matthew-Eucaristo/good-vertex-edge-ideal-regularity`](https://github.com/Matthew-Eucaristo/good-vertex-edge-ideal-regularity) |
| [`hexagon-three-pieces`](problems/hexagon-three-pieces/) | Three-piece minimum and four-piece Pell classification ([arXiv:2612.12915](https://arxiv.org/abs/2612.12915)) | — |
| [`infinite-cycle-extensions`](problems/infinite-cycle-extensions/) | Extending infinitely many cycles by parity tests ([arXiv:2612.12044](https://arxiv.org/abs/2612.12044)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#infinite-cycle-extensions) |
| [`inherent-two-rooted-leaf-deletion-disproof`](problems/inherent-two-rooted-leaf-deletion-disproof/) | Disproof of the Leaf-Root Edge Deletion Conjecture for Non-Induced Inherent Graphs | [`Matthew-Eucaristo/inherent-two-rooted-leaf-deletion-disproof`](https://github.com/Matthew-Eucaristo/inherent-two-rooted-leaf-deletion-disproof) |
| [`k4-six-goods-efx-menu-number`](problems/k4-six-goods-efx-menu-number/) | Exact EFX Menu Number for Four Agents and Six Goods | [`Matthew-Eucaristo/k4-six-goods-efx-menu-number`](https://github.com/Matthew-Eucaristo/k4-six-goods-efx-menu-number) |
| [`kneser-graph-tameness-classification`](problems/kneser-graph-tameness-classification/) | Complete Classification of Tame and Strongly Tame Kneser Graphs ($2k + 1 \le n \le 3k - 2$) | [`Matthew-Eucaristo/kneser-graph-tameness-classification`](https://github.com/Matthew-Eucaristo/kneser-graph-tameness-classification) |
| [`laplacian-extensions`](problems/laplacian-extensions/) | A diameter path determines a Laplacian extension ([arXiv:2612.21768](https://arxiv.org/abs/2612.21768)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#laplacian-extensions) |
| [`line-graph-randic-two-ninths-bound`](problems/line-graph-randic-two-ninths-bound/) | Simple-Graph Counterexamples and a $2/9$ Upper Bound for the Claw-Free Randic Problem (`arXiv:2612.04870`) | [`Matthew-Eucaristo/line-graph-randic-two-ninths-bound`](https://github.com/Matthew-Eucaristo/line-graph-randic-two-ninths-bound) |
| [`linkstones-split`](problems/linkstones-split/) | A winning strategy for LinkStones on split graphs ([arXiv:2612.31793](https://arxiv.org/abs/2612.31793)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#linkstones-split) |
| [`litt-two-reversals`](problems/litt-two-reversals/) | Two changes of lead in Litt’s game ([arXiv:2612.29309](https://arxiv.org/abs/2612.29309)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#litt-two-reversals) |
| [`mesh-bond-bijection`](problems/mesh-bond-bijection/) | A direct bijection for right big descents ([arXiv:2612.33903](https://arxiv.org/abs/2612.33903)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#mesh-bond-bijection) |
| [`mesh-pattern-fibers`](problems/mesh-pattern-fibers/) | Threshold series and occurrence-preserving bijections ([arXiv:2612.02532](https://arxiv.org/abs/2612.02532)) | — |
| [`mex-color-bijection`](problems/mex-color-bijection/) | A bijection for marked partitions and two colors ([arXiv:2612.09320](https://arxiv.org/abs/2612.09320)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#mex-color-bijection) |
| [`missing-residues`](problems/missing-residues/) | Missing integers in every residue class ([arXiv:2612.30858](https://arxiv.org/abs/2612.30858)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#missing-residues) |
| [`mixed-staircase`](problems/mixed-staircase/) | Equitable increasing partitions can force arbitrarily many mixed classes ([arXiv:2612.05879](https://arxiv.org/abs/2612.05879v1)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/research.html#mixed-staircase) |
| [`non-overlapping-unidomination-thresholds`](problems/non-overlapping-unidomination-thresholds/) | Sharp Complexity Thresholds for Non-Overlapping Uni-Domination | [`Matthew-Eucaristo/non-overlapping-unidomination-thresholds`](https://github.com/Matthew-Eucaristo/non-overlapping-unidomination-thresholds) |
| [`octal-one-counter`](problems/octal-one-counter/) | One counter decides four partizan octal games ([arXiv:2612.33204](https://arxiv.org/abs/2612.33204)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#octal-one-counter) |
| [`one-joined-path-trees-classification`](problems/one-joined-path-trees-classification/) | Complete Classification of Trees Formed by $1$-Joining Labeled Paths (`arXiv:2611.34794`) | [`Matthew-Eucaristo/one-joined-path-trees-classification`](https://github.com/Matthew-Eucaristo/one-joined-path-trees-classification) |
| [`oriented-weak-coloring-gap`](problems/oriented-weak-coloring-gap/) | Unbounded Gap Between Oriented Weak Coloring Numbers and Complete $k=1$ Resolution (`arXiv:2611.33681`) | [`Matthew-Eucaristo/oriented-weak-coloring-gap`](https://github.com/Matthew-Eucaristo/oriented-weak-coloring-gap) |
| [`ornamentation-lattice-min-chains`](problems/ornamentation-lattice-min-chains/) | Minimum Number of Maximum-Length Chains in Ornamentation Lattices (`arXiv:2611.39188`) | [`Matthew-Eucaristo/ornamentation-lattice-min-chains`](https://github.com/Matthew-Eucaristo/ornamentation-lattice-min-chains) |
| [`outerplanar-precursors`](problems/outerplanar-precursors/) | Recognizing outerplanar precursors ([arXiv:2612.05817](https://arxiv.org/abs/2612.05817)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#outerplanar-precursors) |
| [`partition-offsets`](problems/partition-offsets/) | When the partition graphs stabilize ([arXiv:2612.35794](https://arxiv.org/abs/2612.35794)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#partition-offsets) |
| [`perfect-code-edge-repair-bounds`](problems/perfect-code-edge-repair-bounds/) | Perfect Code Edge Repair Bounds | [`Matthew-Eucaristo/perfect-code-edge-repair-bounds`](https://github.com/Matthew-Eucaristo/perfect-code-edge-repair-bounds) |
| [`permutohedron-nmp-failure-thresholds`](problems/permutohedron-nmp-failure-thresholds/) | Failure Thresholds for the Normalized Matching Property on the Permutohedron Face Lattice (`arXiv:2611.34537`) | [`Matthew-Eucaristo/permutohedron-nmp-failure-thresholds`](https://github.com/Matthew-Eucaristo/permutohedron-nmp-failure-thresholds) |
| [`picf-nondegenerate`](problems/picf-nondegenerate/) | Non-degenerate periodic integer continued fractions of √m exist for every period length | [`Matthew-Eucaristo/picf-nondegenerate`](https://github.com/Matthew-Eucaristo/picf-nondegenerate) |
| [`pisano-defective-moduli`](problems/pisano-defective-moduli/) | Which moduli miss Fibonacci block differences? ([arXiv:2612.29266](https://arxiv.org/abs/2612.29266)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#pisano-defective-moduli) |
| [`profile-blocks`](problems/profile-blocks/) | Increasing-root profiles with a shared final block ([arXiv:2612.05879](https://arxiv.org/abs/2612.05879v1)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/research.html#profile-blocks) |
| [`profile-powers`](problems/profile-powers/) | Increasing-root profiles outside two remaining families ([arXiv:2612.05879](https://arxiv.org/abs/2612.05879v1)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/research.html#profile-powers) |
| [`profile-cuts`](problems/profile-cuts/) | Which lengths realize every increasing-root profile? ([arXiv:2612.05879](https://arxiv.org/abs/2612.05879v1)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/research.html#profile-cuts) |
| [`profile-sums`](problems/profile-sums/) | The first missing increasing-root profile occurs at length 30 ([arXiv:2612.05879](https://arxiv.org/abs/2612.05879v1)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/research.html#profile-sums) |
| [`pyranim-isomorphism-collision-limit`](problems/pyranim-isomorphism-collision-limit/) | Collision Probability Limit for Random Pyranim / Dyck-Path Isomorphisms (`arXiv:2611.16153`) | [`Matthew-Eucaristo/pyranim-isomorphism-collision-limit`](https://github.com/Matthew-Eucaristo/pyranim-isomorphism-collision-limit) |
| [`quantified-roots`](problems/quantified-roots/) | Increasing roots at prime powers with a forbidden pattern ([arXiv:2612.05879](https://arxiv.org/abs/2612.05879v1)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/research.html#quantified-roots) |
| [`rajchgot-denominator`](problems/rajchgot-denominator/) | A denominator for every pair of Rajchgot defects ([arXiv:2612.29788](https://arxiv.org/abs/2612.29788)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#rajchgot-denominator) |
| [`reversible-threshold-conversion-bounds`](problems/reversible-threshold-conversion-bounds/) | Universal Lower Bounds and Tree Characterizations for Minimum Conversion Sets of $f$-Reversible Processes | [`Matthew-Eucaristo/reversible-threshold-conversion-bounds`](https://github.com/Matthew-Eucaristo/reversible-threshold-conversion-bounds) |
| [`roman-spectral`](problems/roman-spectral/) | Spectral bounds on Roman reinforcement ([arXiv:2612.33352](https://arxiv.org/abs/2612.33352v1)) | [Q82](https://matthew-eucaristo.github.io/math-problems/explore/q82.html) |
| [`roman-spread`](problems/roman-spread/) | Minimal Roman repairs in the dense range ([arXiv:2612.33352](https://arxiv.org/abs/2612.33352v1)) | [Q81](https://matthew-eucaristo.github.io/math-problems/explore/q81.html) |
| [`roman-price-threshold`](problems/roman-price-threshold/) | How much price variation can Roman reinforcement tolerate? ([arXiv:2612.33352](https://arxiv.org/abs/2612.33352)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#roman-price-threshold) |
| [`slope-flexibility`](problems/slope-flexibility/) | The flexibility ideal is radical ([arXiv:2612.29105](https://arxiv.org/abs/2612.29105)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#slope-flexibility) |
| [`snapper-hankel-test`](problems/snapper-hankel-test/) | Magic positivity from rational samples ([arXiv:2612.20745](https://arxiv.org/abs/2612.20745)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#snapper-hankel-test) |
| [`spider-arm-transfer`](problems/spider-arm-transfer/) | An exact transfer for spider labelings ([arXiv:2612.16288](https://arxiv.org/abs/2612.16288)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#spider-arm-transfer) |
| [`star-conflict-moments`](problems/star-conflict-moments/) | When disjoint stars preserve the leading moment ([arXiv:2612.13224](https://arxiv.org/abs/2612.13224)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#star-conflict-moments) |
| [`strong-2kernel-split-digraphs`](problems/strong-2kernel-split-digraphs/) | Counterexamples to the Strong 2-Kernel Half-Bound for Split Digraphs | [`Matthew-Eucaristo/strong-2kernel-split-digraphs`](https://github.com/Matthew-Eucaristo/strong-2kernel-split-digraphs) |
| [`subtraction-game-minimum-set-disproof`](problems/subtraction-game-minimum-set-disproof/) | Disproof of the Minimum Subtraction-Set Conjecture and Exact Characterization | [`Matthew-Eucaristo/subtraction-game-minimum-set-disproof`](https://github.com/Matthew-Eucaristo/subtraction-game-minimum-set-disproof) |
| [`subtraction-losing-gaps`](problems/subtraction-losing-gaps/) | Two sharp bounds for losing heaps ([arXiv:2612.36820](https://arxiv.org/abs/2612.36820)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#subtraction-losing-gaps) |
| [`threshold-distance-two-level-inertia`](problems/threshold-distance-two-level-inertia/) | Positive Distance Eigenvalues of Two-Level Threshold Graphs | [`Matthew-Eucaristo/threshold-distance-two-level-inertia`](https://github.com/Matthew-Eucaristo/threshold-distance-two-level-inertia) |
| [`two-degree-reversal`](problems/two-degree-reversal/) | Two degrees, three exact rank reversals ([arXiv:2612.25511](https://arxiv.org/abs/2612.25511)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#two-degree-reversal) |
| [`unicyclic-sqrt-spectral-radius-degrees`](problems/unicyclic-sqrt-spectral-radius-degrees/) | Square-Root Spectral Radii and Maximum Degrees of Unicyclic Graphs (`arXiv:2611.28588`) | [`Matthew-Eucaristo/unicyclic-sqrt-spectral-radius-degrees`](https://github.com/Matthew-Eucaristo/unicyclic-sqrt-spectral-radius-degrees) |
| [`unipolar-cover-complexity`](problems/unipolar-cover-complexity/) | Complexity and Chromatic Bounds for Unipolar and Co-Unipolar Graph Covers | [`Matthew-Eucaristo/unipolar-cover-complexity`](https://github.com/Matthew-Eucaristo/unipolar-cover-complexity) |
| [`universal-efx-draft-classification`](problems/universal-efx-draft-classification/) | Complete Classification of Maximal Universal EFX Drafts on $K_n$ (`arXiv:2611.41596`) | [`Matthew-Eucaristo/universal-efx-draft-classification`](https://github.com/Matthew-Eucaristo/universal-efx-draft-classification) |
| [`vincular-13-24-24-13`](problems/vincular-13-24-24-13/) | Wilf-equivalence of the vincular patterns 13-24 and 24-13 | [`Matthew-Eucaristo/vincular-13-24-24-13`](https://github.com/Matthew-Eucaristo/vincular-13-24-24-13) |
| [`vincular-integrality`](problems/vincular-integrality/) | An integrality test for open patterns ([arXiv:2612.05763](https://arxiv.org/abs/2612.05763)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#vincular-integrality) |
| [`waite-extremal-centres`](problems/waite-extremal-centres/) | How many 321 centres fit? ([arXiv:2612.28050](https://arxiv.org/abs/2612.28050)) | [Proof Index](https://matthew-eucaristo.github.io/math-problems/#waite-extremal-centres) |
| [`weighted-spinal-tree-fiedler-extrema`](problems/weighted-spinal-tree-fiedler-extrema/) | Negative Resolution of Diametral Fiedler Extrema for Weighted Spinal Trees | [`Matthew-Eucaristo/weighted-spinal-tree-fiedler-extrema`](https://github.com/Matthew-Eucaristo/weighted-spinal-tree-fiedler-extrema) |
| [`well-ve-covered-girth-eight`](problems/well-ve-covered-girth-eight/) | No well-ve-covered graph with minimum degree ≥ 2 has girth 8 | [`Matthew-Eucaristo/well-ve-covered-girth-eight`](https://github.com/Matthew-Eucaristo/well-ve-covered-girth-eight) |

## Adding or updating a problem

1. Put the complete artifact in `problems/<problem-slug>/`.
2. State precisely what is proved, what is machine-checked, what is only computational evidence, and what remains open in that directory's README.
3. Add or update the row in the index above.
4. Run the artifact's own verification command before committing when practical.
