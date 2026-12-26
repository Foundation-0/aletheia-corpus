# LPI-129 Wave 2 — 12 full-closure Erdős targets

**Live audit (UTC) 2026-12-18 · 12 targets · A=5, B=4, C=3 · all OPEN_CONFIRMED = true.**
Humanfia mask: #90, #197, #352 (3 unique numbers). Strict-status candidates inspected live: 114. Explicit prior-claim exclusions: 33. Rank reflects the leverage of a proposed attack and the clarity of its certificate, with substantial remaining difficulty acknowledged.

| Rank | Target | Class | Closure direction | Recommended solver | Leverage |
|---:|---|:---:|---|---|---|
| 1 | [#25](https://www.erdosproblems.com/25) — Logarithmic density of one-residue delayed sieves | B | NO — infinite counterconstruction | `gpt-6.3-astra ultra` | Best structural opening |
| 2 | [#1082](https://www.erdosproblems.com/1082) — Global distinct distances with no collinear triple | A | NO — finite planar configuration | `devin fusion` | High-quality finite certificate, difficult search |
| 3 | [#276](https://www.erdosproblems.com/276) — All-composite Fibonacci recurrence without a finite prime cover | C | YES — structural recurrence construction | `claude-opus-5-5 high` | Concrete construction with one missing theorem |
| 4 | [#628](https://www.erdosproblems.com/628) — Erdős–Lovász Tihany chromatic splitting | A | NO — finite graph | `devin fusion` | Strong exact formulation, hard frontier |
| 5 | [#311](https://www.erdosproblems.com/311) — Reciprocal subset-sum gap exponent | B | NO — structural asymptotic obstruction | `gpt-6.3-astra ultra` | Good exact-arithmetic interface |
| 6 | [#647](https://www.erdosproblems.com/647) — Second divisor-function barrier after 24 | A | YES — explicit integer | `devin fusion` | Exact witness, severe search frontier |
| 7 | [#155](https://www.erdosproblems.com/155) — Bounded-window growth of the optimal Sidon size | B | YES — structural eventual gap proof | `claude-opus-5-5 high` | Direct difference-set interface |
| 8 | [#850](https://www.erdosproblems.com/850) — Three consecutive equal prime-support pairs | A | YES — explicit positive integer pair | `gpt-6.3-astra ultra` | Algebraic witness, strong negative evidence |
| 9 | [#1210](https://www.erdosproblems.com/1210) — Uniform reciprocal weight bound for pairwise-coprime sets | B | YES — weighted packing dual bound | `claude-opus-5-5 high` | Good exact LP model, prime-only barrier |
| 10 | [#1142](https://www.erdosproblems.com/1142) — Integers remaining prime after subtracting every smaller power of two | C | NO — complete exclusion beyond 105 | `gpt-6.3-astra ultra` | Strong modular lever, difficult unbounded step |
| 11 | [#1073](https://www.erdosproblems.com/1073) — Growth of composite divisors of factorial plus one | C | YES — subpower counting proof | `claude-opus-5-5 high` | Under-explored exact congruence structure |
| 12 | [#1160](https://www.erdosproblems.com/1160) — Maximal count of finite groups at powers of two | A | NO — finite order comparison | `devin fusion` | Speculative reserve |

## Screening and evidence

- The live [registry](https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml) has 1221 rows. Exact states open=502, falsifiable=27, verifiable=9 (538 total). All other states, including open (Lean) and falsifiable (Lean), were excluded. Registry SHA-256 `a972636f0dbc549cdebb728489691e47da8ae1adc9918170684e99c2164bd213`.
- 114 strict-status candidates received four live requests (problem, thread, discuss, proof-claims); 15 exploratory rows were outside the allowed statuses. Every finalist also received the two individual web searches and current Formal Conjectures source inspection. All 12 tabs display zero proof claims and zero expositions.
- The [Humanfia repo](https://github.com/humanfia/math) root recursive response was truncated. The separately fetched complete `erdos/` tree (680 entries) and root README identify #197 and #352. The README also lists a nonnumeric Lean-Eval workspace proving the unit-distance disproof (#90). The JSON mask deduplicates versions and records source paths.
- The [1337 tree](https://github.com/1337isnot1337/solved-conjectures) contains 12,311 entries and was untruncated. Live CONTENTS and alias research directories were searched. All 10 open PRs and 248 merged PRs in the 300 most recently updated closed PRs were reviewed. The [0thernes account](https://github.com/0thernes?tab=repositories) has 194 public repositories; all 194 recursive trees were fetched without request errors (132,564 returned entries). Broad archive and math repository READMEs were inspected. The only truncated response is the large open-math-agents fork, with the proofs directory in the returned prefix. Its matching files are reduction leaves and scoped variants; no exact finalist main proof path was found. The formal-conjectures fork was behind upstream with zero ahead commits. Other 192 trees had no finalist-name or alias matches.
- Reviewed all 21 open and 466 merged [teorth PRs](https://github.com/teorth/erdosproblems/pulls), all 1560 open [Formal Conjectures PRs](https://github.com/google-deepmind/formal-conjectures/pulls) and 161 merged PRs among the latest 300 closed records, plus merged history search for each exact finalist file. Scoped variants, metadata and statement-only PRs were checked against the unresolved main declarations.
- Excluded all 12 specified Wave 1 numbers, the other three Wave 1 ranked reserves, earlier partial tracker targets and directly identified collaborator partial research lines. For finalist #1082 the pinned subquestion is already settled, so only the still-open global conjecture is routed. #647 has current-work markers and extensive prior partial searches. I treated scoped results as admissible where the original full-resolution question remains open. Both cases are identified explicitly in the catalog.
- **Interpretation.** OPEN_CONFIRMED means no surviving full-resolution claim found for the specified unresolved main question in the stated public search scope. It cannot establish absence of unpublished work or guarantee a one-run solution. A few lower-ranked finite-witness candidates have large search barriers; their placement is a qualitative judgement. The requested class balance is maintained without treating partial computations as closure.

## Explicit prior-claim exclusions

The following exact-allowed-status rows had an identifiable full/main-result claim (including unreviewed proofs). Each was removed from the queue. These are screening decisions, independent of whether a claim will survive eventual peer review.

- [#197](https://github.com/humanfia/math/tree/main/erdos/erdos_197-lean4.36.0) — Humanfia complete disproof project.
- [#352](https://github.com/humanfia/math/tree/main/erdos/erdos_352-lean4.35.0-rc3) — Humanfia complete proof project.
- [#60](https://www.erdosproblems.com/60) — Live main-page affirmative proof claim.
- [#137](https://www.erdosproblems.com/137) — Live claim of stronger theorem implying negative answer.
- [#269](https://www.erdosproblems.com/269) — Live affirmative proof claim.
- [#327](https://www.erdosproblems.com/327) — Live first-part affirmative claim and published second-part negative construction.
- [#348](https://www.erdosproblems.com/348) — Live full classification claim for weaker completeness.
- [#373](https://www.erdosproblems.com/373) — Live unconditional consequence of claimed abc proof and stronger conjecture claim.
- [#389](https://www.erdosproblems.com/389) — Live affirmative claim.
- [#488](https://github.com/google-deepmind/formal-conjectures/pull/5297) — Main finite refutation PR.
- [#561](https://www.erdosproblemaday.com/day/561-star-forest-size-ramsey-formula-lean-proof-checked) — Two complete star-forest formula proof claims, December audit.
- [#617](https://hexagonmath.org/2612.03219v1) — December 17 complete balanced-colouring claim.
- [#713](https://www.erdosproblems.com/713) — Live formalized disproof claim.
- [#774](https://www.erdosproblems.com/774) — Live formalized affirmative claim.
- [#885](https://github.com/max-otc/crx-erdos-885) — December 12 unconditional Lean proof claim.
- [#873](https://www.erdosproblems.com/873) — Live formalized proof of main question.
- [#870](https://github.com/davidturturean/erdos-870) — External paper and full formalization claim.
- [#324](https://hexagonmath.org/pdf/2612.00882v1) — December polynomial Sidon existence claim.
- [#653](https://www.erdosproblems.com/653) — Live affirmative claim of near-full distinct pinned-count values.
- [#993](https://www.erdosproblems.com/forum/thread/993/proof-claims) — Claim covering all forest sizes on proof-claims tab.
- [#279](https://github.com/google-deepmind/formal-conjectures/pull/4674) — Main affirmative proof PR.
- [#326](https://github.com/google-deepmind/formal-conjectures/pull/8631) — Main affirmative proof PR.
- [#364](https://github.com/google-deepmind/formal-conjectures/pull/10590) — Claimed proof via powerful progression theorem.
- [#943](https://github.com/google-deepmind/formal-conjectures/pull/10746) — Main subpower proof PR.
- [#1002](https://github.com/google-deepmind/formal-conjectures/pull/8914) — Exact main distribution proof PR.
- [#1068](https://github.com/google-deepmind/formal-conjectures/pull/9143) — Main disproof PR.
- [#1199](https://github.com/google-deepmind/formal-conjectures/pull/9781) — Owings sumset conjecture proof PR.
- [#1201](https://github.com/google-deepmind/formal-conjectures/pull/9328) — Main proof PR.
- [#802](https://github.com/google-deepmind/formal-conjectures/pull/7630) — Main independence bound proof PR.
- [#640](https://github.com/google-deepmind/formal-conjectures/pull/9259) — Main disproof PR.
- [#597](https://github.com/google-deepmind/formal-conjectures/pull/9144) — Main disproof PR.
- [#883](https://github.com/google-deepmind/formal-conjectures/pull/9158) — Main Parts i and ii complete proof PR.
- [#64](https://www.erdosproblems.com/forum/thread/64/proof-claims) — Full minimal-counterexample proof claim and collaborator research.

Other useful exclusions/reservations include #7, #167, #583, #719, #734, #743 and #1159, identified in named collaborator research even where only partial results are recorded. #773 and #983 already have claims answering the highlighted yes/no subquestion; #545 has known literal small counterexamples. These scoped reservations are tracked separately in the JSON.

## Detailed strike catalog

### 1. [#25](https://www.erdosproblems.com/25) — Logarithmic density of one-residue delayed sieves

**Class B · open · NO — infinite counterconstruction · OPEN_CONFIRMED = true**  
Solver `gpt-6.3-astra ultra` · Prize no · number theory

**Exact live statement**

Let $1\leq n_1<n_2<\cdots$ be an arbitrary sequence of integers, each with an associated residue class $a_i\pmod{n_i}$. Let $A$ be the set of integers $n$ such that for every $i$ either $n<n_i$ or $n\not\equiv a_i\pmod{n_i}$. Must the logarithmic density of $A$ exist?

**Live forum and claim audit**

Tao linked Tenenbaum’s interest, and Chojecki’s March 2026 note supplies special cases and identifies the quotient-sieve obstacle (posts 3374 and 4889). No live claim. Wang’s July manuscript for #486 gives a negative example using multiple residue classes per modulus. Its concluding remarks explicitly leave #25 open. The formal statement of #25 still has a placeholder.
Site counts: 7 comments, 0 claims, 0 expositions. Captured 8 post bodies including any deleted placeholder.
Merged PR #1411 supplies the statement. The live all-open PR body hit around #25 in #10119 is an unrelated Paley graph reference. The general #486 disproof allows multi-residue sets and explicitly leaves singleton #25 unresolved.

**Full-closure attack**

Start from Wang’s finite dyadic construction at scale Q=2^j. His skeleton has at most 2^k moduli with k=O(sqrt(j)); a one-use matching on that skeleton deletes at most 2^k=o(Q) endpoints. Therefore it needs a new arithmetic skeleton with Θ(Q) distinct moduli, or a new mechanism where earlier activated moduli delete many endpoints. Formulate the expanded endpoint/modulus incidence as a capacity-one bipartite matching; use exact CRT/ILP to test whether splitting moduli into many variants can both maintain sufficient capacity and keep the union of periodic cylinders summably small. Replicating the old union bound across all variants would destroy its entropy saving, so a successful proof needs shared-event control or a different choice of moduli. With such a block lemma, alternate long deletion epochs and recovery cutoffs as in #486. The neighboring result supplies the infinite composition, leaving a precise finite-block theorem to discover.

**Falsification traps**

Every modulus appears once, with one residue, and acts only at n ≥ modulus. All blocks must belong to one permanently fixed increasing sequence. A multi-residue counterexample, a family varying with the evaluation cutoff, or loss of ordinary density alone leaves the problem open. A finite block is diagnostic until it supports both distinct logarithmic subsequential limits.

**Completion certificate**

Exhibit one infinite system with rigorously separated harmonic-density liminf and limsup. A proof of convergence for every such system would also close the problem.

Sources — [problem](https://www.erdosproblems.com/25), [forum](https://www.erdosproblems.com/forum/thread/25), [discussion](https://www.erdosproblems.com/forum/discuss/25), [proof claims](https://www.erdosproblems.com/forum/thread/25/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/25.lean), [Wang, #486 proposed proof, especially conclusion](https://github.com/ShouqiaoW/erdos/blob/main/486/paper.pdf), [Chojecki, truncated congruence sieves](https://www.ulam.ai/research/erdos25.pdf), [TheoremDB open record](https://theoremdb.org/records/R1222/)

### 2. [#1082](https://www.erdosproblems.com/1082) — Global distinct distances with no collinear triple

**Class A · falsifiable · NO — finite planar configuration · OPEN_CONFIRMED = true**  
Solver `devin fusion` · Prize no · geometry, distances

**Exact live statement**

Let $A\subset \mathbb{R}^2$ be a set of $n$ points with no three on a line. Does $A$ determine at least $\lfloor n/2\rfloor$ distinct distances? In fact, must there exist a single point from which there are at least $\lfloor n/2\rfloor$ distinct distances?

**Live forum and claim audit**

Post 8654 reports the global question for n ≤ 15 via known few-distance maxima through six distances. The 8-point Harborth example and the 42-point example discussed in the other posts both concern the already-resolved pinned question. The Harborth example has four global distances. Altman proved the global inequality for convex polygons. The open declaration is parts.i. Part ii is already negative, and its known proof is credited.
Site counts: 22 comments, 0 claims, 0 expositions. Captured 22 post bodies including any deleted placeholder.
Merged Formal Conjectures PR #2397 records the pinned disproof; #2400 and #5065 are statement/API fixes. The first part remains research open in main. The collaborator one-third bound targets #654 and a weaker pinned inequality, leaving the global half-bound here unresolved.

**Full-closure attack**

Search for 16 nonconvex planar points with at most seven global distances, then the next pairs n=2k+2. Use Eisenstein/square lattice and algebraic-coordinate seed shells to generate candidate configurations. Colour pair edges by squared-distance classes, impose a rank-2 positive semidefinite Gram matrix and nonzero orientation determinants for every triple. A SAT search inside a finite lattice can enforce one point per candidate, forbid collinear triples and cap distinct norm shells. Use exact algebraic reconstruction for off-lattice candidates. The small-order boundary and known exact configurations give good regression controls, even though escaping lattice symmetry is a serious obstacle.

**Falsification traps**

Count all pairwise distances, including those seen at different pins. The eight-point and 42-point pinned examples do not settle the global question. Require real distinct points, no collinear triple, and exact squared-distance comparison. Floating-point near-equalities and convex-only searches cannot justify a counterexample or theorem.

**Completion certificate**

A single exact configuration of n points with fewer than floor(n/2) distances closes the remaining first question; the second is already settled in the negative. Verify every triple determinant and pair norm independently.

Sources — [problem](https://www.erdosproblems.com/1082), [forum](https://www.erdosproblems.com/forum/thread/1082), [discussion](https://www.erdosproblems.com/forum/discuss/1082), [proof claims](https://www.erdosproblems.com/forum/thread/1082/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1082.lean), [Sallerk, small-order analysis and lattice search](https://github.com/sallerk/erdos-notes/tree/main/p1082), [Fishburn 2002, pinned example](https://www.sciencedirect.com/science/article/pii/S0012365X01001340), [Working audit](https://www.erdosproblemaday.com/report/1082)

### 3. [#276](https://www.erdosproblems.com/276) — All-composite Fibonacci recurrence without a finite prime cover

**Class C · open · YES — structural recurrence construction · OPEN_CONFIRMED = true**  
Solver `claude-opus-5-5 high` · Prize no · number theory, covering systems

**Exact live statement**

Is there an infinite Lucas sequence $a_0,a_1,\ldots$ where $a_{n+2}=a_{n+1}+a_n$ for $n\geq 0$ such that all $a_k$ are composite, and yet no integer has a common factor with every term of the sequence?

**Live forum and claim audit**

Post 1817 describes Ismailescu–Son’s construction. A finite cover certifies the even-indexed terms, while an exact factorization in Fibonacci and Lucas numbers certifies the odd-indexed terms. The authors leave open whether some finite prime set hits all odd terms. Post 1820 expresses optimism without a proof. The December 2026 Nistal manuscript proves quantitative avoidance for seeds varying with K and explicitly leaves the fixed-seed problem open.
Site counts: 3 comments, 0 claims, 0 expositions. Captured 3 post bodies including any deleted placeholder.
Merged PR #10587 proves only the equivalence between the obstruction and finite prime covers. It explicitly preserves the open main statement.

**Full-closure attack**

Reconstruct the published seed a0=p²+q², a1=2pq+q² with p=1 and the 129-digit q. Verify the even cover and odd factorization a_(2j+1)=(pF_j+qF_(j+1))(pL_j+qL_(j+1)). For each prime not dividing both seeds, the invertible recurrence mod p has periodic zero classes governed by the rank of apparition. Seek a structural lemma showing no finite union of those classes can cover the odd progression, using CRT, restrictions on ranks and the fixed seed. An especially useful target is an inductive construction of arbitrarily large pairwise-coprime subfamilies of odd terms. Nistal’s varying-seed argument is a concrete starting point for a uniform fixed-seed upgrade.

**Falsification traps**

A finite prime cover of all terms invalidates the construction. gcd(a0,a1)=1 alone proves far too little. The same seed must avoid every finite prime set. K-dependent seeds, very long finite modular scans, and primes appearing in one factor but not the other do not settle the existential statement.

**Completion certificate**

One fixed positive seed pair with proofs that every term is composite and that for every finite set of primes some term is divisible by none of them.

Sources — [problem](https://www.erdosproblems.com/276), [forum](https://www.erdosproblems.com/forum/thread/276), [discussion](https://www.erdosproblems.com/forum/discuss/276), [proof claims](https://www.erdosproblems.com/forum/thread/276/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/276.lean), [Ismailescu–Son discussion and source](https://www.erdosproblems.com/forum/thread/276#post-1817), [Nistal, varying-seed result (Dec 2026)](https://aixiv.online/pdf/2612.06067), [Fixed-seed partial computational work](https://www.erdosproblemaday.com/report/276)

### 4. [#628](https://www.erdosproblems.com/628) — Erdős–Lovász Tihany chromatic splitting

**Class A · falsifiable · NO — finite graph · OPEN_CONFIRMED = true**  
Solver `devin fusion` · Prize no · graph theory, chromatic number

**Exact live statement**

Let $G$ be a graph with chromatic number $k$ containing no $K_k$. If $a,b\geq 2$ and $a+b=k+1$ then must there exist two disjoint subgraphs of $G$ with chromatic numbers $\geq a$ and $\geq b$ respectively?

**Live forum and claim audit**

Song’s survey and 2026 even-hole-free theorem supply substantial positive families (posts 1456 and 7988). BitterLemma’s post 8498 reports a complete order-13 census for the double-critical a=2 branch, including more than 12 billion candidates in the k=6 cell. It explicitly leaves higher orders and other splits open. Kyle Kaba’s public ISR reduction is partial.
Site counts: 3 comments, 0 claims, 0 expositions. Captured 3 post bodies including any deleted placeholder.
Merged PR #8651 links only fixed k=5,a=b=3 and independence-number-two variants. Main remains open.

**Full-closure attack**

For fixed (a,b), k=a+b−1, search for a k-colourable graph with no (k−1)-colouring, no K_k and no vertex subset S with χ(G[S])≥a and χ(G[V\S])≥b. Use a critical-graph pool, SAT modulo symmetries, DSATUR and lazy cuts from successful chromatic splits. For a=2 the reduced search is a noncomplete connected double-critical graph starting at order 14. Explore nontrivial splits too, where the order-13 census does not cover everything. Prioritize clique-rich critical graphs with small separators and test the independent-transversal obstruction described in Kaba’s code. Exact colouring certificates give an unambiguous endpoint.

**Falsification traps**

Require χ(G)=k exactly and ω(G)<k. The subgraphs must be vertex-disjoint, and induced complementary partitions suffice: enlarging a subgraph cannot decrease chromatic number. A disconnected K_k plus isolated vertices, a graph with a forbidden clique, or an unchecked heuristic χ value is invalid. The a=2 branch is only one part of the positive conjecture.

**Completion certificate**

Supply an explicit graph, a k-colouring, a proof of non-(k−1)-colourability, clique exclusion, and a certified verification that every bipartition fails the simultaneous chromatic thresholds for at least one permitted (a,b).

Sources — [problem](https://www.erdosproblems.com/628), [forum](https://www.erdosproblems.com/forum/thread/628), [discussion](https://www.erdosproblems.com/forum/discuss/628), [proof claims](https://www.erdosproblems.com/forum/thread/628/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/628.lean), [BitterLemma exact census](https://github.com/bitterlemma/erdos-628), [Kaba partial reduction](https://github.com/kylekaba/erdos-problem-628), [Kawarabayashi–Pedersen–Toft double-critical graphs](https://arxiv.org/abs/0810.3133), [Open survey of prior routes](https://www.erdosproblemaday.com/report/628)

### 5. [#311](https://www.erdosproblems.com/311) — Reciprocal subset-sum gap exponent

**Class B · open · NO — structural asymptotic obstruction · OPEN_CONFIRMED = true**  
Solver `gpt-6.3-astra ultra` · Prize no · number theory, unit fractions

**Exact live statement**

Let $\delta(N)$ be the minimal non-zero value of $\lvert 1-\sum_{n\in A}\frac{1}{n}\rvert$ as $A$ ranges over all subsets of $\{1,\ldots,N\}$. Is it true that\[\delta(N)=e^{-(c+o(1))N}\]for some constant $c\in (0,1)$?

**Live forum and claim audit**

Tang’s posts 3055 and 3165 give subexponential upper bounds using smooth denominators. Sawin’s July posts 7302, 7308 and 7311 discuss record gaps, the subexponential number of distinct subset sums, and upper constraints on a hypothetical positive exponent. A December fifteen-factor manuscript improves a record-spacing bound but explicitly leaves the existence of the exponent for target 1 open.
Site counts: 8 comments, 0 claims, 0 expositions. Captured 8 post bodies including any deleted placeholder.
Open PR #8411 proves the elementary lower bound 1/lcm; merged #6855 and #6016 add bounds and statement. None asserts the main positive-exponent asymptotic.

**Full-closure attack**

Set L_N=lcm(1,…,N), represent each candidate error by a nonzero signed integer numerator divided by L_N. For each large prime p>N/(j+1), only the multiples jp in a bounded cofactor block can affect the numerator mod p. Reuse exact subset-sum DP to enumerate those local residue patterns and derive denominator cancellation for polynomial combinations of near-record errors. Test record tuples using rational ILP/CRT and identify a scalable high-moment or spacing inequality forcing liminf(−log δ(N)/N)=0. A second route is to prove two incompatible subsequential normalized exponents. The recent record-product bounds give precise finite templates to improve, with an unclosed constant-to-zero step.

**Falsification traps**

Counting distinct sums alone does not lower-bound their distance from the special target 1. The exponent must be positive, less than one, and the same along all N. Exact equalities to 1 are excluded. A finite N record, an interval lower bound with fixed positive exponent, or signed reciprocal comparisons belonging to #317 are insufficient.

**Completion certificate**

Show no c in (0,1) can be the limit, for example by proving a zero liminf of the normalized exponent. Alternatively prove convergence to a positive interior c with both sides of the asymptotic.

Sources — [problem](https://www.erdosproblems.com/311), [forum](https://www.erdosproblems.com/forum/thread/311), [discussion](https://www.erdosproblems.com/forum/discuss/311), [proof claims](https://www.erdosproblems.com/forum/thread/311/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/311.lean), [December fifteen-factor bound](https://isitsolved.com/journal/2612.01445/a-fifteen-factor-bound-for-reciprocal-subset-sums-in-erdos), [Liu–Sawhney input](https://arxiv.org/abs/2404.07113), [Sawin record argument](https://www.erdosproblems.com/forum/thread/311#post-7308)

### 6. [#647](https://www.erdosproblems.com/647) — Second divisor-function barrier after 24

**Class A · verifiable · YES — explicit integer · OPEN_CONFIRMED = true**  
Solver `devin fusion` · Prize £25 · number theory

**Exact live statement**

Let $\tau(n)$ count the number of divisors of $n$. Is there some $n>24$ such that\[\max_{m<n}(m+\tau(m))\leq n+2?\]

**Live forum and claim audit**

The live forum has eighteen posts. The latest finite claims include a kernel-checked exclusion to 10^13 (post 9284) and a GPU exclusion to 10^22 (post 9012, uncertified as a kernel theorem). Posts 3350–3469 develop congruence and simultaneous-prime restrictions. An alleged complete classification in post 3884 is directly challenged in post 3886 for its unjustified large-n argument. Thus no surviving full proof was found. Four people display a current-work marker, and the primary remaining existential statement is still open.
Site counts: 18 comments, 0 claims, 0 expositions. Captured 18 post bodies including any deleted placeholder.
Open PRs #10059 and #4407 give structural necessary conditions and partial formal links; merged teorth #488, #107, #104 are OEIS metadata. The original witness question remains open.

Active markers Ritvik_Nayak, pommeret, ScottHughes and will0708. No surviving full claim; this is a lower-confidence, heavily searched witness hunt.

**Full-closure attack**

Rewrite the condition as τ(n−j)≤j+2 for every 1≤j<n. Reuse the divisibility and prime-tuple restrictions (notably 2520 and stronger wheels) to enumerate candidate n through admissible prime-linear forms beyond existing search regions. Use staged modular valuation sieves and branch-and-bound on small shifts. For a surviving n, compute an unconditional exact upper bound T on τ(m) for m<n by enumerating nonincreasing prime-exponent vectors with minimal products ≤ n. Then only j<T needs complete factorization and divisor-count verification. This converts a huge candidate into a compact certificate. A genuine run needs a new generation strategy, as the current GPU wheel already searched deep.

**Falsification traps**

The n=24 witness is excluded. Small shifts alone cannot certify the claim without a universal divisor-count bound on the remaining shifts. Do not assume coprimality when separating τ(n−j) into factors. A new verified exclusion range, a conditional prime-tuple construction, or the rejected forum argument is partial progress only.

**Completion certificate**

Return one n>24 with a sound global divisor-count cutoff and certified factorizations for all required preceding m. A proof of nonexistence over all n would also close the main problem.

Sources — [problem](https://www.erdosproblems.com/647), [forum](https://www.erdosproblems.com/forum/thread/647), [discussion](https://www.erdosproblems.com/forum/discuss/647), [proof claims](https://www.erdosproblems.com/forum/thread/647/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/647.lean), [GPU finite frontier](https://github.com/veljjanoski/erdos647), [Kernel-checked exclusions](https://arxiv.org/abs/2608.17880), [October sparse certificate](https://github.com/fjordmindlabs/math/tree/main/erdos647-sparse), [Candidate reductions](https://github.com/scottdhughes/erdos647-proof-chain)

### 7. [#155](https://www.erdosproblems.com/155) — Bounded-window growth of the optimal Sidon size

**Class B · open · YES — structural eventual gap proof · OPEN_CONFIRMED = true**  
Solver `claude-opus-5-5 high` · Prize no · additive combinatorics, sidon sets

**Exact live statement**

Let $F(N)$ be the size of the largest Sidon subset of $\{1,\ldots,N\}$. Is it true that for every $k\geq 1$ we have\[F(N+k)\leq F(N)+1\]for all sufficiently large $N$?

**Live forum and claim audit**

The only forum comment (post 236) introduces g(k), the largest common size of two Sidon sets in a length-k interval whose nonzero difference sets are disjoint. It gives F(N+k)≤F(N)+g(k) for N+1≥k by deleting the less populated end. The formal declaration is still an open statement; no result found for all fixed k.
Site counts: 1 comments, 0 claims, 0 expositions. Captured 1 post bodies including any deleted placeholder.
Targeted merged PR search returned unrelated #6663 (graph-theoretic F notation). The main file stays research open.

**Full-closure attack**

Define L_s as the least interval length supporting an s-element Sidon set. The conjecture is equivalent to L_(s+1)−L_s tending to infinity. Attack the endpoint windows: in an extremizer threatening a gain of two, both end windows must contain multiple points with disjoint short differences. Enumerate possible endpoint patterns for fixed k, derive mandatory difference holes and search for local compression or deletion/reinsertion moves showing that an (s−1)-set fits in the shorter interval. An exact SAT/ILP model can validate candidate surgery lemmas before proving the uniform structural statement. The known global asymptotic F(N)~sqrt(N) cannot alone bound adjacent record spacings.

**Falsification traps**

Use the Sidon convention allowing repeated summands a+a, and preserve all distinct positive differences. The threshold may depend on each fixed k. A single violation at small or even very large N cannot refute an eventual bound; infinitely many violations with a single fixed k are required.

**Completion certificate**

Prove that successive minimal Sidon spans have gaps diverging to infinity, or construct infinitely many successive-size gap violations for a fixed k.

Sources — [problem](https://www.erdosproblems.com/155), [forum](https://www.erdosproblems.com/forum/thread/155), [discussion](https://www.erdosproblems.com/forum/discuss/155), [proof claims](https://www.erdosproblems.com/forum/thread/155/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/155.lean), [Forum endpoint bound](https://www.erdosproblems.com/forum/thread/155#post-236), [Open formal target](https://lefttosolve.com/p/Erdos155.erdos_155), [Current status and quantifiers](https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0155/)

### 8. [#850](https://www.erdosproblems.com/850) — Three consecutive equal prime-support pairs

**Class A · verifiable · YES — explicit positive integer pair · OPEN_CONFIRMED = true**  
Solver `gpt-6.3-astra ultra` · Prize no · number theory, primes

**Exact live statement**

Can there exist two distinct integers $x$ and $y$ such that $x,y$ have the same prime factors, $x+1,y+1$ have the same prime factors, and $x+2,y+2$ also have the same prime factors?

**Live forum and claim audit**

Four forum comments clarify the intended positive-integer domain (posts 3437–3463). The two-coordinate examples are known, but no three-coordinate one is known. Chowdhury’s 2026 repository reports a full y-prefix exclusion through 5,876,736,000,002 and a bounded-height x-prefix exclusion through 1,455,010,000,000 for y≤10^38, plus separate islands. The same repository explicitly disclaims a full solution. Shorey–Tijdeman prove nonexistence conditional on Baker’s explicit abc conjecture.
Site counts: 4 comments, 0 claims, 0 expositions. Captured 4 post bodies including any deleted placeholder.
Open PR #10747 adds the solved two-coordinate example and the open general Erdős–Woods variant. Merged teorth #436/#508 record scoped contributions and the verifiable label. No triple solution claim.

**Full-closure attack**

Use the fact that a witness is both a Benelux pair and a gap-two pair. Search S-unit equations with fixed supports for each coordinate, using rad(x+i)=rad(y+i) to constrain exponents; all support primes divide the common difference y−x. The three supports are disjoint except possible overlap of 2 between i=0 and i=2. Parameterize the gap D, assign its primes to three offsets, solve the resulting neighbouring smooth-number equations, and use modular valuation cuts and meet-in-the-middle rather than enumerate all x and y. Seed with known two-coordinate sporadic families and the exact relaxation catalogs. The simple classical family y+1=(x+1)^2 is already ruled out by a theorem in the recent repo.

**Falsification traps**

x,y must be distinct positive integers. All six factorizations must be certified and support equality must hold in all three coordinates. A solution for only two shifts, a negative-number trick, a probabilistic primality check, an island search promoted to a prefix, or an abc-conditional theorem cannot count as unconditional closure.

**Completion certificate**

Return x<y and fully certified prime factorizations for x,x+1,x+2,y,y+1,y+2. All three equal radical checks are exact and small.

Sources — [problem](https://www.erdosproblems.com/850), [forum](https://www.erdosproblems.com/forum/thread/850), [discussion](https://www.erdosproblems.com/forum/discuss/850), [proof claims](https://www.erdosproblems.com/forum/thread/850/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/850.lean), [Chowdhury, search and structural work](https://github.com/saajidchowdhury/erdos-850), [Shorey–Tijdeman, conditional obstruction](https://arxiv.org/abs/1612.05438), [Prior conditional and exact finite audit](https://www.erdosproblemaday.com/report/850)

### 9. [#1210](https://www.erdosproblems.com/1210) — Uniform reciprocal weight bound for pairwise-coprime sets

**Class B · open · YES — weighted packing dual bound · OPEN_CONFIRMED = true**  
Solver `claude-opus-5-5 high` · Prize no · number theory

**Exact live statement**

Let $A\subseteq [1,n)$ be a set of integers such that $(a,b)=1$ for all distinct $a,b\in A$. Is it true that\[\sum_{a\in A}\frac{1}{n-a}\leq \sum_{p<n}\frac{1}{p}+O(1)?\]

**Live forum and claim audit**

Three comments. Post 6766 cites partial results. In posts 5295 and 5296 Bloom and Sothanaphan explain that a proposed pointwise short-interval estimate would entail a strong prime-count inequality. Eric Li’s arXiv:2606.17955 and its Lean package are explicitly partial. The July working report gives exact support compression and rational optima through n=1000.
Site counts: 3 comments, 0 claims, 0 expositions. Captured 3 post bodies including any deleted placeholder.
Merged PR #3809 formalizes the statement; no solution PR found.

**Full-closure attack**

For each n, associate a candidate integer a<n with its prime support and weight 1/(n−a). Compress integers with equal radical to the largest representative, then use singleton prime-power options as a baseline. Each multi-prime replacement charges its prime vertices, so the residual problem is weighted set packing. Derive a feasible dual charging scheme uniform in n, combined with dyadic summation of local counting errors. Exact small-instance solvers can identify which support types produce positive defect and test whether a single amortized charge suffices. The unresolved prime-only contribution means the proof must control the weighted integral of short-interval defects, rather than relying on the challenged pointwise estimate.

**Falsification traps**

The O(1) constant must be absolute, independent of n and A. Pairwise gcd=1 is essential and a=1 is allowed. A single large defect cannot disprove big-O, and finite exact optimality through n=1000 is insufficient. Avoid assuming a conjectural short-interval prime asymptotic. No known abc, Ridout or RH assumption is needed in the exact formulation.

**Completion certificate**

Prove a uniform absolute upper bound for the packing defect over all n, including the prime-power baseline, or exhibit an unbounded sequence of defects.

Sources — [problem](https://www.erdosproblems.com/1210), [forum](https://www.erdosproblems.com/forum/thread/1210), [discussion](https://www.erdosproblems.com/forum/discuss/1210), [proof claims](https://www.erdosproblems.com/forum/thread/1210/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1210.lean), [Li partial preprint](https://arxiv.org/abs/2606.17955), [Partial Lean package](https://github.com/ericlisg/erdos1210partial-lean), [Exact finite compression report](https://www.erdosproblemaday.com/report/1210)

### 10. [#1142](https://www.erdosproblems.com/1142) — Integers remaining prime after subtracting every smaller power of two

**Class C · open · NO — complete exclusion beyond 105 · OPEN_CONFIRMED = true**  
Solver `gpt-6.3-astra ultra` · Prize no · number theory, primes

**Exact live statement**

Are there infinitely many $n$ (or any $n>105$) such that $n-2^k$ is prime for all $1<2^k<n$?

**Live forum and claim audit**

Five comments. Mientka–Weitzenkamp’s published bound is 2^44. Post 6361 reports exclusion of 2^120<n<2^128 using divisibility constraints, with earlier OEIS coverage reported below that. A July working report certifies a further interval above 2^128. Post 4424 notes that infinitely many examples imply infinitely many twin primes; the expected direction is negative. No full claim appears.
Site counts: 5 comments, 0 claims, 0 expositions. Captured 5 post bodies including any deleted placeholder.
Merged PR #2369 gives the statement and known finite variant. The infinitude theorem is open.

**Full-closure attack**

For odd prime q, if n mod q lies in the subgroup generated by 2, some exponent k in 1..ord_q(2) satisfies q | n−2^k. When n>q+2^ord_q(2), that gives a proper composite difference. If 2 is primitive mod q, such an n must be divisible by q. Build a dynamic CRT sieve indexed by floor(log2 n), using primes and their exact orders to force divisibility and rule out candidate intervals. Seek an induction or order-sensitive product inequality that applies to all sufficiently large scales, including nonprimitive primes rather than assuming Artin’s conjecture. The finite residual scale can be verified by the published/certified wheel. A uniform modular sieve theorem would eliminate every n>105.

**Falsification traps**

Require every k≥1 with 2^k<n, and strict primality of the positive difference. A difference equal to its prime divisor is not composite. Finite prime wheels always admit multiples of their modulus and cannot by themselves exclude arbitrarily large n. A single new n>105 answers the secondary question only, while proof of infinitude answers both positively. The intended negative closure proves there are none beyond 105.

**Completion certificate**

Prove all qualifying positive n>2 belong to {4,7,15,21,45,75,105}, thereby answering both questions negatively; a proven infinite family would close both positively.

Sources — [problem](https://www.erdosproblems.com/1142), [forum](https://www.erdosproblems.com/forum/thread/1142), [discussion](https://www.erdosproblems.com/forum/discuss/1142), [proof claims](https://www.erdosproblems.com/forum/thread/1142/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1142.lean), [Prime Puzzles historical reductions](https://www.primepuzzles.net/problems/prob_003.htm), [OEIS A039669](https://oeis.org/A039669), [Finite interval and critical primes](https://www.erdosproblemaday.com/report/1142)

### 11. [#1073](https://www.erdosproblems.com/1073) — Growth of composite divisors of factorial plus one

**Class C · open · YES — subpower counting proof · OPEN_CONFIRMED = true**  
Solver `claude-opus-5-5 high` · Prize no · number theory

**Exact live statement**

Let $A(x)$ count the number of composite $u<x$ such that $n!+1\equiv 0\pmod{u}$ for some $n$. Is it true that $A(x)\leq x^{o(1)}$?

**Live forum and claim audit**

The live forum has zero comments and zero claims. The problem page cites Hardy–Subbarao (2002) and OEIS A256519. A July 2026 working report records a finite census and elementary reductions, without a subpower bound. Searches returned no full-resolution paper or public proof.
Site counts: 0 comments, 0 claims, 0 expositions. Captured 0 post bodies including any deleted placeholder.
No exact main solution PR found. The live main declaration still has a placeholder.

**Full-closure attack**

For each composite u|n!+1, every prime divisor exceeds n, so n<sqrt(u). Factor u into prime powers and represent the admissible n as intersections of factorial residue sets mod the prime powers, using Wilson’s theorem to express near-prime indices as short complementary products. Enumerate exact congruence patterns and determine when a product of two admissible primes can have a common index. Seek a uniform counting bound by clustering composite moduli according to their smallest prime and the distance from n to that prime, possibly with multiplicative-order or divisor-product bounds. A different structural route is to show that each extension of the factorial run creates only a subpower number of new compatible composite divisors. The congruence representation makes small-scale checks exact, while a uniform counting argument remains essential.

**Falsification traps**

Count distinct composite u<x over all n, not prime u or all prime factors with multiplicity. n has no fixed cutoff independent of x; the exact reduction is n<sqrt(u). A factorial residue heuristic, a finite census, or a bound x^c for fixed c>0 is insufficient.

**Completion certificate**

For every ε>0 prove A(x)≤x^ε for sufficiently large x, or construct a fixed ε>0 and arbitrarily large x with more than x^ε distinct qualifying composite moduli.

Sources — [problem](https://www.erdosproblems.com/1073), [forum](https://www.erdosproblems.com/forum/thread/1073), [discussion](https://www.erdosproblems.com/forum/discuss/1073), [proof claims](https://www.erdosproblems.com/forum/thread/1073/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1073.lean), [Hardy–Subbarao source](https://doi.org/10.1080/00029890.2002.11919885), [OEIS A256519](https://oeis.org/A256519), [Finite exact working report](https://www.erdosproblemaday.com/report/1073)

### 12. [#1160](https://www.erdosproblems.com/1160) — Maximal count of finite groups at powers of two

**Class A · falsifiable · NO — finite order comparison · OPEN_CONFIRMED = true**  
Solver `devin fusion` · Prize no · group theory

**Exact live statement**

Let $g(n)$ denote the number of groups of order $n$. If $n\leq 2^m$ then $g(n)\leq g(2^m)$.

**Live forum and claim audit**

Four forum comments. Post 8713 compares published tables, proving the tested inequality through m=11 (including a sufficient lower bound at order 2048). The table gives g(1024)=49,487,367,289 and g(1536)=408,641,062. The listed Pantelidakis result covers odd n for m≥3619. The stronger sum variant has small failures, which do not refute the main statement.
Site counts: 4 comments, 0 claims, 0 expositions. Captured 4 post bodies including any deleted placeholder.
Merged PR #7688 adds the formal statement. teorth #508 merely assigns the falsifiable label; no proof claim.

**Full-closure attack**

Use GAP/SmallGroups counts and p-group generation to compare the most competitive orders below the next power of two. Focus on almost-powers such as 3·2^(m−2) and factorization types with large central elementary-abelian sections. Seek a lower bound on g(n) from presentations distinguishing orbits, paired with an independently valid upper bound for g(2^m). Exact orbit enumeration under automorphism groups can verify small presentation families; sharply bounding families of 2-groups may yield a structural YES instead. The forum’s finite check stops at 2048 and count-based certificates are precise, but the observed huge advantage of powers of two makes direct disproof a low-probability reserve rather than an immediate brute-force target.

**Falsification traps**

g counts isomorphism classes, not presentations or labeled multiplication tables. One needs an upper bound for the power-of-two order and a strictly larger lower bound for the competing order. Failures of the stronger sum inequality, or equality at a small m, are irrelevant to the main statement. Use n>0 and n≤2^m.

**Completion certificate**

Exhibit (n,m) with independently certified lower count for g(n) greater than an upper count for g(2^m). A universal comparison theorem would also close the main problem.

Sources — [problem](https://www.erdosproblems.com/1160), [forum](https://www.erdosproblems.com/forum/thread/1160), [discussion](https://www.erdosproblems.com/forum/discuss/1160), [proof claims](https://www.erdosproblems.com/forum/thread/1160/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1160.lean), [OEIS group-count tables](https://oeis.org/A000001), [Forum finite count comparison](https://www.erdosproblems.com/forum/thread/1160#post-8713), [Open formal declaration](https://thsis.org/problems/erdos-1160)

