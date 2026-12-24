# LPI-129 — Erdős full-closure research targets

**Verified 2026-12-18 (UTC).** 15 ranked problems, with 5 each in Classes A, B, and C. All 15 have a precise full-resolution endpoint and the current main research formalization remains open. Each selected problem passed the specified collaborator and upstream solution-PR screens. These are difficult research problems with independently checkable target conditions, and the ordering is a qualitative judgement of leverage rather than a numerical success forecast.

## Live evidence and selection rules

- Refreshed [live upstream YAML](https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml) into `problems_live.yaml`. SHA-256 `a972636f0dbc549cdebb728489691e47da8ae1adc9918170684e99c2164bd213`. Total records 1221. Exact allowed statuses open=502, falsifiable=27, verifiable=9, total **538**. The 68 `open (Lean)` and 2 `falsifiable (Lean)` rows are deliberately excluded according to the requested exact-state rule.
- Queried the required [open PR list](https://github.com/teorth/erdosproblems/pulls?q=is%3Apr+is%3Aopen) (21 returned) and [merged PR list](https://github.com/teorth/erdosproblems/pulls?q=is%3Apr+is%3Amerged) (60 returned). Read the bodies/files for 15 bulk or formal-status PRs as well as the titles, because a multi-problem PR title can hide individual numbers. Evidence `full_solve_prs_open.json`, `full_solve_prs_merged.json`, `full_solve_prs_bulk_details.json`. The 100 latest open and 100 merged PRs in Formal Conjectures were also searched, and the main statement files for the selected 15 were fetched. No main solution PR for a selected problem was identified. PR 10564 for #1056 is only k=4,5,6.
- Checked the [1337isnot1337 live recursive main tree](https://github.com/1337isnot1337/solved-conjectures) (12,311 entries, untruncated), its live CONTENTS and search aliases, 11 open PRs, the 191 public 0thernes repositories, and the supplied collaborator census (including nonnumeric result names). Excluded #66, #176, #611, #819, #1035 in particular as already-answered claims, alongside all referenced collaborator target numbers and conservatively reserved our own previously worked tracker targets. Some broad prefilter exclusions are partial or related work, and are not asserted to be solved.
- After strict status, conservative collaborator/PR/own-work masking (124 rows), and monetary-prize masking (23 rows, overlap 7), scanned the statement text of **398** remaining records via site range pages. The initial standalone batch was 46. Further replacements were necessary because live comments, formalization links, and December preprints disqualified candidates. In total **100** numbers received separate problem, standard discussion thread, linked discussion and proof-claim page fetches (400 successful page requests). All proof-claim comment subthreads with nonzero counts were also fetched. The extracted evidence has 525 discussion posts, 36 claims and 2 expositions across the 100 numbers, with both the raw HTML and full extracted text/links in `full_solve_live_evidence/`. One exploratory record (#465) is outside the strict status set and was immediately discarded. The isolated #699 and #25 page count differs by one from the combined thread/discussion captures. Both returned versions are retained.
- Current external literature searches were used to catch unpublished-to-catalogue full claims (e.g. #345, #640, #944). The report excludes claims of full resolution even before peer review. This assessment does not certify the correctness of any referenced partial result. The primary problem and forum URLs are captured per record, with source links for important external claims.
- `OPEN_CONFIRMED` means no surviving published full-resolution claim was found within this search scope. Several selected problems have existing restricted proofs, rejected attempts, ongoing partial research, or a public “currently working on” marker. Those markers are recorded per problem because public interest is not an exclusive solution claim. The survey cannot guarantee absence of unpublished work. For genuinely unworked problems the search pool would be smaller and the finite-disproof requirement harder to meet. All CLI names are the user-provided routing labels, chosen by expected work style, not benchmarked.

## Ranked queue

| Rank | Problem | Class | Closure direction | Solver CLI | Lean 4 |
|---:|---|:---:|---|---|---|
| 1 | [#273](https://www.erdosproblems.com/273) — Distinct covering by moduli one below primes | B | EXPLICIT_CONSTRUCTION | `gpt-6.3-astra ultra` | HIGH |
| 2 | [#151](https://www.erdosproblems.com/151) — Maximal-clique transversal versus triangle-free Ramsey threshold | A | DISPROOF_COUNTEREXAMPLE | `devin fusion` | HIGH |
| 3 | [#461](https://www.erdosproblems.com/461) — Distinct smooth components in every short interval | B | OPEN_EITHER_WAY | `gpt-6.3-astra ultra` | HIGH |
| 4 | [#686](https://www.erdosproblems.com/686) — Nonrepresentable integer ratio of disjoint equal-length products | B | DISPROOF_COUNTEREXAMPLE | `claude-opus-5-5 high` | MEDIUM |
| 5 | [#352](https://www.erdosproblems.com/352) — Unit-area triangle in measurable planar sets | C | EXACT_PROOF | `gpt-6.3-astra ultra` | MEDIUM |
| 6 | [#699](https://www.erdosproblems.com/699) — Common large prime in two binomial coefficients | A | DISPROOF_COUNTEREXAMPLE | `gpt-6.3-astra ultra` | HIGH |
| 7 | [#1056](https://www.erdosproblems.com/1056) — Arbitrarily many consecutive product-one intervals modulo a prime | B | EXPLICIT_CONSTRUCTION | `claude-opus-5-5 high` | HIGH |
| 8 | [#677](https://www.erdosproblems.com/677) — Equal LCM of disjoint blocks of equal length | A | DISPROOF_COUNTEREXAMPLE | `gpt-6.3-astra ultra` | HIGH |
| 9 | [#243](https://www.erdosproblems.com/243) — Rational reciprocal tails and eventual Sylvester recurrence | B | EXACT_PROOF | `claude-opus-5-5 high` | MEDIUM |
| 10 | [#835](https://www.erdosproblems.com/835) — Large set of middle-level Steiner designs | C | EXPLICIT_CONSTRUCTION | `devin fusion` | MEDIUM |
| 11 | [#44](https://www.erdosproblems.com/44) — Near-optimal Sidon extension of any prescribed finite Sidon set | C | EXPLICIT_CONSTRUCTION | `gpt-6.3-astra ultra` | MEDIUM |
| 12 | [#642](https://www.erdosproblems.com/642) — Linear edge bound for graphs with fewer chords than cycle vertices | C | EXACT_PROOF | `claude-opus-5-5 high` | MEDIUM |
| 13 | [#982](https://www.erdosproblems.com/982) — Pinned distinct distances in convex polygons | A | DISPROOF_COUNTEREXAMPLE | `qwen4-max` | LOW |
| 14 | [#657](https://www.erdosproblems.com/657) — Superlinear distances without isosceles triangles in the plane | C | EXACT_PROOF | `gpt-6.3-astra ultra` | LOW |
| 15 | [#128](https://www.erdosproblems.com/128) — Triangle-free graph with no sparse half | A | DISPROOF_COUNTEREXAMPLE | `devin fusion` | HIGH |

The first six are the immediate targets. The lowest-ranked finite graphs/geometry problems are retained because a genuine explicit disproof would close the entire conjecture. Their formidable known barriers are part of the rationale for the ranking.

## 1. [#273](https://www.erdosproblems.com/273) — Distinct covering by moduli one below primes

**Class B · open · EXPLICIT_CONSTRUCTION · Lean HIGH**  
Prize `no` · Formalized `yes` · Tags number theory, covering systems · Solver `gpt-6.3-astra ultra`

**Exact live statement**

Is there a covering system all of whose moduli are of the form $p-1$ for some primes $p\geq 5$?

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** Selfridge covered using divisors of 360 when p=3 is permitted. Post 9177 supplies the parity split and a finite negative search. Posts 9218 and 9222 extend the reported exclusion to L<8,000,000. Post 7483 gives a distortion-sieve restriction requiring p>877 and a reciprocal-budget bound. Claim 147 is a partial L≥393120 certificate. No full existence or nonexistence proof was found. The linked StrictCoveringSystem formalization and the public explanatory record confirm the intended finite, distinct-modulus reading.  
Captured 4 discussion posts, 1 claims, 0 expositions. Currently working on: zohdy. Original bibliography #273: [ErGr80,p.24].

**Closure mechanism and remaining difficulty**

Split the even moduli 2q by parity of their residues. Seek two covers of Z with disjoint allowed q pools, 2q+1 prime. Enumerate divisor-rich candidate periods L beyond the excluded range using reciprocal sums and parity-capacity cuts, then use a CRT-coordinate exact-cover SAT model with one residue per q. Use adaptive uncovered-cell separation to avoid materializing enormous periods. A pair of disjoint finite covers yields a YES certificate by CRT, with a direct integer checker. Current greedy searches leave material uncovered, so a new structural arrangement is needed.

**Falsification trap check**

Each modulus must be greater than 1, distinct across both covers, and of the form p−1 for a prime p≥5. Cover every residue of the actual common period. Infinite coverings, repeated moduli, p=3, and a high coverage percentage are invalid.

Sources — [live statement](https://www.erdosproblems.com/273), [discussion](https://www.erdosproblems.com/forum/thread/273), [linked discussion](https://www.erdosproblems.com/forum/discuss/273), [proof claims](https://www.erdosproblems.com/forum/thread/273/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/273.lean), [external reference 1](https://erdosproblems.ai/wiki/problems/covering_systems/E0273), [external reference 2](https://github.com/veljjanoski/erdos273), [external reference 3](https://doi.org/10.5281/zenodo.21613011)

## 2. [#151](https://www.erdosproblems.com/151) — Maximal-clique transversal versus triangle-free Ramsey threshold

**Class A · falsifiable · DISPROOF_COUNTEREXAMPLE · Lean HIGH**  
Prize `no` · Formalized `yes` · Tags graph theory · Solver `devin fusion`

**Exact live statement**

For a graph $G$ let $\tau(G)$ denote the minimal number of vertices that include at least one from each maximal clique of $G$ on at least two vertices (sometimes called the clique transversal number).

Let $H(n)$ be maximal such that every triangle-free graph on $n$ vertices contains an independent set on $H(n)$ vertices.

If $G$ is a graph on $n$ vertices then is\[\tau(G)\leq n-H(n)?\]

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** Erdős and Gallai posed this in Er88 and EGT92 Problem 1. Boris Alexeev identifies the 1992 reference. Veljjanoski reports SAT through n=22 and a separate claimed theorem through n=39 (posts 9162/9214, partial claim 369), via a minimum-counterexample and Euler-circuit incidence argument. The main formal statement remains research open. Current public work includes small-order verification and restricted cases only.  
Captured 3 discussion posts, 1 claims, 0 expositions. Currently working on: none displayed. Original bibliography #151: [Er88,p.82][EGT92,p.280].

**Closure mechanism and remaining difficulty**

Let β(G)=n−τ(G) be the maximum size of a set containing no maximal clique of size ≥2. Use a certified upper bound R(3,h)≤n to obtain H(n)≥h. Encode a graph in which every h-set contains a maximal clique using edge Boolean variables, witnesses for maximality, and lazy separation over clique-free h-sets. Search structured K4-free or clique-augmented Ramsey graph families just outside the n≤39 frontier, using maximal-clique hypergraphs and exact hitting-set duals. A finite graph plus a certified lower bound on H(n) and an upper certificate β<h would disprove the whole conjecture. The existing finite reductions make naive enumeration a poor use of compute.

**Falsification trap check**

H(n) is the minimum independence number across all n-vertex triangle-free graphs. A lower bound on H(n) is required for a disproof. Exclude singleton maximal cliques, include all larger maximal cliques, and verify maximality in the whole graph. A graph with merely small independence number is insufficient.

**Tiny exact sanity probe**  
n=1..5. `{"labeled_graphs": 1099, "n_H_max_tau": [[1, 1, 0], [2, 1, 1], [3, 2, 1], [4, 2, 2], [5, 2, 3]], "counterexamples": 0}`. Elapsed 0.0426 s. These are diagnostic controls, far below the established frontiers.

Sources — [live statement](https://www.erdosproblems.com/151), [discussion](https://www.erdosproblems.com/forum/thread/151), [linked discussion](https://www.erdosproblems.com/forum/discuss/151), [proof claims](https://www.erdosproblems.com/forum/thread/151/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/151.lean), [external reference 1](https://github.com/veljjanoski/erdos151), [external reference 2](https://www.sciencedirect.com/science/article/pii/0012365X92906815), [external reference 3](https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0151/)

## 3. [#461](https://www.erdosproblems.com/461) — Distinct smooth components in every short interval

**Class B · open · OPEN_EITHER_WAY · Lean HIGH**  
Prize `no` · Formalized `yes` · Tags number theory, primes · Solver `gpt-6.3-astra ultra`

**Exact live statement**

Let $s_t(n)$ be the $t$-smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$. Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$. Is it true that\[f(n,t)\gg t\](uniformly, for all $t$ and $n$)?

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** ErGr80 records a t/log t lower bound. The eight discussion posts analyze a failed Hall matching at (n,t)=(1407302,38), stronger upper constructions (including reported 1−log 2), a polynomial-height restricted estimate, and a genuine entropy obstruction. They explicitly leave the unrestricted linear claim open. No proof claim or exposition appears. The current formal-conjectures target is open.  
Captured 8 discussion posts, 0 claims, 0 expositions. Currently working on: Saasom. Original bibliography #461: [ErGr80,p.92].

**Closure mechanism and remaining difficulty**

For each prime p<t choose Kp minimal with p^Kp>t. The finite vector of residues n modulo p^Kp determines all shallow labels. Any position with p^Kp dividing n+i has smooth component >t and is a singleton label, distinct from every other label. Every vector of such prime-power residues is realizable by CRT. Thus the uniform question becomes an exact family of finite partition-support minimizations, independent of huge n. Use the existing divisor-Hall and Farkas toolbox with support-sensitive weights rather than Shannon entropy, or construct a scalable CRT family with o(t) labels. A proof of a positive uniform fraction or a family whose fraction tends to zero closes the exact question.

**Falsification trap check**

The smooth part includes multiplicities and only primes strictly less than t. Deep labels cannot be merged with each other or with an ordinary label. A failure of one matching or any fixed proposed constant still leaves the existence of some positive uniform constant unresolved.

Sources — [live statement](https://www.erdosproblems.com/461), [discussion](https://www.erdosproblems.com/forum/thread/461), [linked discussion](https://www.erdosproblems.com/forum/discuss/461), [proof claims](https://www.erdosproblems.com/forum/thread/461/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/461.lean), [external reference 1](https://qedmarket.com/problems/493/source/FormalConjectures/ErdosProblems/Erdos461.lean)

## 4. [#686](https://www.erdosproblems.com/686) — Nonrepresentable integer ratio of disjoint equal-length products

**Class B · open · DISPROOF_COUNTEREXAMPLE · Lean MEDIUM**  
Prize `no` · Formalized `yes` · Tags number theory · Solver `claude-opus-5-5 high`

**Exact live statement**

Can every integer $N\geq 2$ be written as\[N=\frac{\prod_{1\leq i\leq k}(m+i)}{\prod_{1\leq i\leq k}(n+i)}\]for some $k\geq 2$ and $m\geq n+k$?

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** The 37 discussion posts include the nonsquare construction by Pell theory, complete k=2 classification, k=3 elliptic-curve and finite square work, k=4 reduction to k=2, various even-k exclusions, and the correction that several squares formerly thought absent are representable. The persistent test values include N=4,25,49,64,81. A November paper claims the k=3 classification through square 625 only. The negative-index shortcut is explicitly excluded by the intended positive factors. No full claim was located.  
Captured 37 discussion posts, 0 claims, 0 expositions. Currently working on: none displayed. Original bibliography #686: [Er79d].

**Closure mechanism and remaining difficulty**

Focus on N=4, with Pk(x)=∏(x+i). For m≥n+k, Pk(m)/Pk(n)≥(1+k/(n+k))^k, forcing n≥k/(4^(1/k)−1)−k, on the scale k². Work with centered block polynomials, square-root expansions with certified error, p-adic matching of valuations in the two blocks and modular obstructions to the few remaining offsets. Known Pell and elliptic computations are useful controls. Proving that one fixed integer N has no admissible representation for any k≥2 is a complete NO answer. Establishing this uniformly over the length is the main hard step, beyond proving individual cases.

**Falsification trap check**

Take n≥0 and all factors positive, m≥n+k, and k≥2. Do not count negative-factor identities or overlapping blocks. Verify both n,m and unrestricted k when claiming a missing N. A record for k=3 or an absent ratio in a bounded scan is not a disproof.

**Tiny exact sanity probe**  
k=2..15, n,m=0..500, N in {4,25,36,49,64,81}. `{"queries": 42084, "hits": [[36, 2, 0, 7]]}`. Elapsed 0.0062 s. These are diagnostic controls, far below the established frontiers.

Sources — [live statement](https://www.erdosproblems.com/686), [discussion](https://www.erdosproblems.com/forum/thread/686), [linked discussion](https://www.erdosproblems.com/forum/discuss/686), [proof claims](https://www.erdosproblems.com/forum/thread/686/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/686.lean), [external reference 1](https://isitsolved.com/journal/2611.00572/three-term-products-in-erdos-686-realize-only-two-square), [external reference 2](https://github.com/google-deepmind/formal-conjectures/pull/2398)

## 5. [#352](https://www.erdosproblems.com/352) — Unit-area triangle in measurable planar sets

**Class C · open · EXACT_PROOF · Lean MEDIUM**  
Prize `no` · Formalized `yes` · Tags geometry · Solver `gpt-6.3-astra ultra`

**Exact live statement**

Is there some $c>0$ such that every measurable $A\subseteq \mathbb{R}^2$ of measure $\geq c$ contains the vertices of a triangle of area 1?

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** Er78d/Er83d, Mauldin and Freiling supply reductions and restricted positive results, with the disk constant suggested but not required by the statement. All 17 posts were captured, including Koizumi’s equivalent N-avoiding lattice model, Alexeev’s witnesses, Kitamura’s exact witness table through 40, low-side convex-hull/Pick bounds, diameter-pair compatibility graphs and the Bulj coauthor’s harmonic-analysis density bound. The working report gives exact values through 26, explicitly leaving the uniform linear bound open. No complete result is asserted in the discussion or the proof-claims tab.  
Captured 17 discussion posts, 0 claims, 0 expositions. Currently working on: none displayed. Original bibliography #352: [Er78d,p.122][Er81b,p.30][Er83d,p.323][Va99,2.47].

**Closure mechanism and remaining difficulty**

Use the forum’s equivalent lattice predicate |area(abc)−N|>diam(abc). Writing A2=|det(b−a,c−a)| and D2=max squared pair-distance, the predicate is exactly (A2−2N)^2>4D2. Normalize by a diameter pair, partition low/high area triples, and use exact lattice strip width, incompatibility graph covers, and rational dual certificates. The all-low case already has a linear bound. Seek a uniform decomposition charging mixed high-side configurations to O(N) sites, or an explicit N-avoiding family of size ω(N). Either establishes the original binary result through the proved discretization, without optimizing the disk constant.

**Falsification trap check**

Quantify over arbitrary measurable sets, including bounded disconnected sets. The exact-area problem is not solved by forcing a triangle of area >1 unless interpolation is justified, nor by an estimate with a bounding-square size factor. Preserve strict determinant margins and repeated-site tests in the discrete reduction.

Sources — [live statement](https://www.erdosproblems.com/352), [discussion](https://www.erdosproblems.com/forum/thread/352), [linked discussion](https://www.erdosproblems.com/forum/discuss/352), [proof claims](https://www.erdosproblems.com/forum/thread/352/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/352.lean), [external reference 1](https://www.erdosproblemaday.com/report/352), [external reference 2](https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0352/), [external reference 3](https://www.erdosproblems.com/forum/thread/352#post-2395)

## 6. [#699](https://www.erdosproblems.com/699) — Common large prime in two binomial coefficients

**Class A · falsifiable · DISPROOF_COUNTEREXAMPLE · Lean HIGH**  
Prize `no` · Formalized `yes` · Tags number theory, binomial coefficients · Solver `gpt-6.3-astra ultra`

**Exact live statement**

Is it true that for every $1\leq i<j\leq n/2$ there exists some prime $p\geq i$ such that\[p\mid \textrm{gcd}\left(\binom{n}{i}, \binom{n}{j}\right)?\]

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** Claim 86 is accepted only for j≤3i/2 or n=2j and Bloom gives its exposition. Claim 141 and its comments describe Van Doorn–Rocca’s reduction to i=3 and finitely many other triples. The later public Plasma research ledger reports exclusion of i=1,2,7 and i≥9, with remaining i in {3,4,5,6,8}. It reports for i=3 n>10^19 and v2(n)≥49, with conditional finiteness under rational abc. The other four fixed-index sets are finite but lack effective complete bounds. These are reported partial results, not audited as a full proof. The principal Lean declaration is still open; the variant n>j² is solved.  
Captured 10 discussion posts, 2 claims, 1 expositions. Currently working on: conglu, Woett, ster. Original bibliography #699: [ErSz78].

**Closure mechanism and remaining difficulty**

For an admissible triple let Vi(n) be the part of C(n,i) supported on primes ≥i. A bad triple forces Vi(n) | C(j,i) via the binomial product identity, while each prime valuation is a Kummer carry count. Use exact p-adic interval pruning, high-power residue classes, and cofactor/discriminant bounds on the five reported surviving indices. Target i=4,5,6,8 first for an explicit finite witness or rigorous effective exhaustion, and treat i=3 separately with its forced 2-adic constraints. A single bad triple is a full counterexample. A positive proof needs all five ranges closed, including the hard cubic branch, without a conditional hypothesis.

**Falsification trap check**

Use p≥i, not p>i. The example C(28,5), C(28,14) has p=5 and does not disprove this version. Maintain 1≤i<j≤n/2. Test every prime divisor of the exact gcd or certify that it is supported below i. Avoid claiming an abc-conditional bound gives unconditional closure.

**Tiny exact sanity probe**  
4<=n<=200, all admissible i,j. `{"triples": 328350, "counterexamples": 0}`. Elapsed 0.2546 s. These are diagnostic controls, far below the established frontiers.

Sources — [live statement](https://www.erdosproblems.com/699), [discussion](https://www.erdosproblems.com/forum/thread/699), [linked discussion](https://www.erdosproblems.com/forum/discuss/699), [proof claims](https://www.erdosproblems.com/forum/thread/699/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/699.lean), [external reference 1](https://erdosproblems.ai/wiki/research/erdos_699), [external reference 2](https://erdosproblems.ai/wiki/problems/factorials_binomials/E0699/claims/2026_07_25_van_doorn_rocca), [external reference 3](https://www.overleaf.com/read/fptssppkmgpr#9a47f0)

## 7. [#1056](https://www.erdosproblems.com/1056) — Arbitrarily many consecutive product-one intervals modulo a prime

**Class B · open · EXPLICIT_CONSTRUCTION · Lean HIGH**  
Prize `no` · Formalized `yes` · Tags number theory · Solver `claude-opus-5-5 high`

**Exact live statement**

Let $k\geq 2$. Does there exist a prime $p$ and consecutive intervals $I_1,\ldots,I_k$ such that\[\prod_{n\in I_i}n \equiv 1\pmod{p}\]for all $1\leq i\leq k$?

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** Guy A15 records k=2 and Makowski k=3. Nine posts identify Noll–Simmons equal factorial residue formulation, OEIS A060427, Hardy–Subbarao and a CRT/Wilson-reflection tetrad yielding infinitely many primes for three intervals. Kitamura reproduces Andersen’s finite witness through k=14. A December factorial preprint treats three intervals, and recently merged Formal Conjectures PR 10564 verifies k=4,5,6 only. Main arbitrary-k target remains open.  
Captured 9 discussion posts, 0 claims, 0 expositions. Currently working on: jeffhino. Original bibliography #1056: [Gu04].

**Closure mechanism and remaining difficulty**

Equivalent to unbounded fiber size of n! mod p for 0≤n<p, using nonzero equal residues. Start from the exact Wilson reflection a!(p−1−a)!≡(−1)^(a+1) mod p. Seek parametric families of compatible factorial-ratio identities with a common forced prime divisor, combining CRT to exclude exceptional small prime factors and reflection to double a controlled family. Separate an arbitrary-k construction from the record search for k=15. An all-k construction and primality certificate or a proof that multiplicities are bounded resolves the problem.

**Falsification trap check**

Intervals must be nonempty, adjacent and have no multiples of p. Equal factorials modulo p must be nonzero, with increasing indices. A construction for every fixed k in a finite tested range, or infinitely many primes for k=3, is not full closure.

Sources — [live statement](https://www.erdosproblems.com/1056), [discussion](https://www.erdosproblems.com/forum/thread/1056), [linked discussion](https://www.erdosproblems.com/forum/discuss/1056), [proof claims](https://www.erdosproblems.com/forum/thread/1056/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1056.lean), [external reference 1](https://erdosproblems.ai/wiki/problems/diophantine_problems/E1056), [external reference 2](https://github.com/octavioalberto/tetrads), [external reference 3](https://hexagonmath.org/pdf/2612.01395v1), [external reference 4](https://github.com/google-deepmind/formal-conjectures/pull/10564)

## 8. [#677](https://www.erdosproblems.com/677) — Equal LCM of disjoint blocks of equal length

**Class A · falsifiable · DISPROOF_COUNTEREXAMPLE · Lean HIGH**  
Prize `no` · Formalized `yes` · Tags number theory · Solver `gpt-6.3-astra ultra`

**Exact live statement**

Let $M(n,k)=[n+1,\ldots,n+k]$ be the least common multiple of $\{n+1,\ldots,n+k\}$.

Is it true that for all $m\geq n+k$\[M(n,k) \neq M(m,k)?\]

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** The live notes cite Thue–Siegel fixed-length finiteness and only different-length coincidences. The eight posts include more unequal-length examples, a fixed-shift divisibility observation and a discussion of why that weak reduction is insufficient. The December 14 Julsgaard preprint claims all k≤6 excluded, including new k=5,6. Cheung’s December 15 partial release reports k=7 exclusion through n≤2^176000000 without a separate m bound, plus other restricted regions. Neither asserts the universal result. Respect the new k=7 barrier in any search.  
Captured 8 discussion posts, 0 claims, 0 expositions. Currently working on: none displayed. Original bibliography #677: [Er79][Er79d][ErGr80].

**Closure mechanism and remaining difficulty**

For each block Pk(n)=∏(n+i) and ck(n)=Pk(n)/M(n,k), ck divides (k−1)! by prime-power counting. In fact ck is determined by n modulo lcm(1,…,k−1), since larger prime powers appear at most once per block. Equality reduces to Pk(m)/Pk(n)=ck(m)/ck(n) with a finite set of residue-dependent rational ratios for each k. Enumerate structured residue pairs by CRT and exact monotone root isolation, beginning at k≥8 or genuinely uncovered k=7 regions. An equality certificate uses only exact LCM. A proof of no equality for all k would require uniform Diophantine control beyond fixed-k work.

**Falsification trap check**

Both lengths must be the same positive k and m≥n+k, n≥0. Different-length examples and overlapping blocks are irrelevant. Verify actual LCM equality, not equality of prime supports or of a relaxed rational ratio without the residue conditions.

**Tiny exact sanity probe**  
k=1..30, both starts 0..500. `{"block_signatures": 15030, "counterexamples": 0}`. Elapsed 0.0276 s. These are diagnostic controls, far below the established frontiers.

Sources — [live statement](https://www.erdosproblems.com/677), [discussion](https://www.erdosproblems.com/forum/thread/677), [linked discussion](https://www.erdosproblems.com/forum/discuss/677), [proof claims](https://www.erdosproblems.com/forum/thread/677/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/677.lean), [external reference 1](https://aixiv.online/abs/2612.03214), [external reference 2](https://isitsolved.com/journal/fb2b8a9473fb), [external reference 3](https://erdosproblemaday.com/submission/p6s2tb)

## 9. [#243](https://www.erdosproblems.com/243) — Rational reciprocal tails and eventual Sylvester recurrence

**Class B · open · EXACT_PROOF · Lean MEDIUM**  
Prize `no` · Formalized `yes` · Tags number theory, irrationality · Solver `claude-opus-5-5 high`

**Exact live statement**

Let $1\leq a_1<a_2<\cdots$ be a sequence of integers such that\[\lim_{n\to \infty}\frac{a_n}{a_{n-1}^2}=1\]and $\sum\frac{1}{a_n}\in \mathbb{Q}$. Then, for all sufficiently large $n\geq 1$,\[ a_n = a_{n-1}^2-a_{n-1}+1.\]

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** ErSt64 and Duverney 2001 give restricted results. Eight posts include Tao’s exact integer-state recurrence idea, Koizumi’s pseudo-greedy equivalence and numerical evidence, and Cook’s bounded upward numerator-increment criterion. Cook’s September manuscript includes several more sufficient conditions, and the working report constructs arbitrarily long flat nonzero transients to prevent falsely inferring termination from a short pattern. No general proof is claimed. Main Lean declaration is open.  
Captured 8 discussion posts, 0 claims, 0 expositions. Currently working on: none displayed. Original bibliography #243: [ErGr80,p.64][Er88c,p.105].

**Closure mechanism and remaining difficulty**

Use rational-tail states (c,d) with centered residue e≡d mod c and update a=(d−e)/c+1, c′=c−e, d′=da. Under the pseudo-greedy reading, closure is eventual vanishing of e when e/c→0. Use p-adic growth of persistent prime supports, integer potential descent at record crossings, and exact CRT analysis of the nonzero defect orbit to prove a global or scale-dependent bound on cumulative adverse increments. Existing criteria reduce the desired proof to such a bound. Conversely an explicit positive rational orbit with e/c→0 and infinitely many nonzero e, with a proof of all conditions, disproves it. Long transient behavior by itself has no force.

**Falsification trap check**

Ratios tending to 1 do not imply a summable error sequence. Rational sum must be exact, all a_n strictly increase, and failure must occur infinitely often. Handle the centered-residue tie convention and finite prefixes. A fixed-length non-Sylvester run is not a counterexample.

Sources — [live statement](https://www.erdosproblems.com/243), [discussion](https://www.erdosproblems.com/forum/thread/243), [linked discussion](https://www.erdosproblems.com/forum/discuss/243), [proof claims](https://www.erdosproblems.com/forum/thread/243/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/243.lean), [external reference 1](https://arxiv.org/abs/2504.05933), [external reference 2](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf), [external reference 3](https://www.erdosproblemaday.com/report/243)

## 10. [#835](https://www.erdosproblems.com/835) — Large set of middle-level Steiner designs

**Class C · verifiable · EXPLICIT_CONSTRUCTION · Lean MEDIUM**  
Prize `no` · Formalized `yes` · Tags graph theory, hypergraphs · Solver `devin fusion`

**Exact live statement**

Does there exist a $k>2$ such that the $k$-sized subsets of $\{1,\ldots,2k\}$ can be coloured with $k+1$ colours such that for every $A\subset \{1,\ldots,2k\}$ with $\lvert A\rvert=k+1$ all $k+1$ colours appear among the $k$-sized subsets of $A$?

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** Er74d asks the finite existence question. Nine comments identify the Johnson graph equivalence, Ma–Tang composite k+1 obstruction, corrected Johnson bound limits, derived design nonexistence for k=10 and 12, complement closure by Hoffman equality, and the first remaining k=16. Veljjanoski reports negative AGL(5,2) and PGL(2,31) single-system searches and undecided other group cases. Prime-order permutations of order 19,23,29,31 cannot preserve a coloring, eliminating those transitive symmetry approaches. No complete claim found.  
Captured 9 discussion posts, 0 claims, 0 expositions. Currently working on: RajveerKapoor. Original bibliography #835: [Er74d,p.283].

**Closure mechanism and remaining difficulty**

A YES certificate is a partition of all k-subsets of [2k] into k+1 classes, each S(k−1,k,2k). It suffices to find one k>2, with k=16 the first unresolved candidate. For a new attempt exploit complement closure, non-2-transitive subgroup orbits and the Johnson eigenspace using exact Delsarte/association-scheme feasibility and Kramer–Mesner cover matrices. Require every (k−1)-set to occur once in each color and all k-sets assigned once. This is a precise finite design-search route, but J(32,16) has 601080390 vertices and known symmetry barriers make it high risk. A single design or UNSAT for one k does not finish the problem.

**Falsification trap check**

Each color class must satisfy the full incidence constraint and the classes must be disjoint and cover all k-subsets. Exclude k=2. Composite k+1 and k=10,12 are already ruled out. A no-instances proof for any finite list of k is not a global NO answer.

Sources — [live statement](https://www.erdosproblems.com/835), [discussion](https://www.erdosproblems.com/forum/thread/835), [linked discussion](https://www.erdosproblems.com/forum/discuss/835), [proof claims](https://www.erdosproblems.com/forum/thread/835/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/835.lean), [external reference 1](https://github.com/QuanyuTang/erdos-problem-835/blob/main/On_Problem_835.pdf), [external reference 2](https://github.com/veljjanoski/erdos835), [external reference 3](https://erdosproblems.ai/wiki/problems/set_systems/E0835)

## 11. [#44](https://www.erdosproblems.com/44) — Near-optimal Sidon extension of any prescribed finite Sidon set

**Class C · open · EXPLICIT_CONSTRUCTION · Lean MEDIUM**  
Prize `no` · Formalized `yes` · Tags number theory, sidon sets, additive combinatorics · Solver `gpt-6.3-astra ultra`

**Exact live statement**

Let $N\geq 1$ and $A\subset \{1,\ldots,N\}$ be a Sidon set. Is it true that, for any $\epsilon>0$, there exist $M$ and $B\subset \{N+1,\ldots,M\}$ (which may depend on $N,A,\epsilon$) such that $A\cup B\subset \{1,\ldots,M\}$ is a Sidon set of size at least $(1-\epsilon)M^{1/2}$?

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** Six comments include a proposed Singer-based proof in post 7466, explicitly refuted by Bloom in post 7503 for missing one-old/three-new equations. The other four clarify quantifier dependence of M on A,N,ε. Classical dense Sidon sets for an empty start are known, and the formal main statement requires a true extension. No surviving full claim appears.  
Captured 6 discussion posts, 0 claims, 0 expositions. Currently working on: umpolungfish. Original bibliography #44: [Er84b,p.16][Er91][Er95][Er97c].

**Closure mechanism and remaining difficulty**

Given an optimal-scale finite-field Sidon seed B of size about √M, formulate all one-old/three-new collisions a+b1=b2+b3 as a 3-uniform conflict hypergraph on B. Old/old and two-old/two-new collisions cost only O_A(1) or bounded-in-A deletions. The necessary new step is choose a seed, embedding or translate with an o(√M)-size transversal of mixed triples, or give a direct finite-field difference-set construction honoring the fixed A. Look for special lifts of Bose–Chowla/Singer seeds with exact collision Gramian degeneracy; the straightforward removal in the thread cannot work without this extra lemma. A uniform construction for arbitrary A and ε closes the whole existence problem.

**Falsification trap check**

Keep every element of A and use the Sidon convention including repeated summands. Rule out one-old/three-new sums as well as two-old/two-new. M depends on A,N,ε and must exceed N. A dense Sidon set that starts from the empty set or a fixed finite successful extension is insufficient.

Sources — [live statement](https://www.erdosproblems.com/44), [discussion](https://www.erdosproblems.com/forum/thread/44), [linked discussion](https://www.erdosproblems.com/forum/discuss/44), [proof claims](https://www.erdosproblems.com/forum/thread/44/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/44.lean), [external reference 1](https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0044/), [external reference 2](https://www.erdosproblems.com/forum/thread/44#post-7503)

## 12. [#642](https://www.erdosproblems.com/642) — Linear edge bound for graphs with fewer chords than cycle vertices

**Class C · open · EXACT_PROOF · Lean MEDIUM**  
Prize `no` · Formalized `yes` · Tags graph theory, cycles · Solver `claude-opus-5-5 high`

**Exact live statement**

Let $f(n)$ be the maximal number of edges in a graph on $n$ vertices such that all cycles have more vertices than chords. Is it true that $f(n)\ll n$?

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** CES96 gives O(n^1.5), DMMS24 O(n log^8 n). Four posts clarify chord definition, give small-n extremal values and a gluing/superadditivity rule, and discuss a proposed log^7 improvement. Separate late-2026 research treats almost linearly many chords. None gives a universal linear upper bound or a superlinear family. The latest formal main statement remains open.  
Captured 4 discussion posts, 0 claims, 0 expositions. Currently working on: none displayed. Original bibliography #642: [CES96][Er97d,p.84].

**Closure mechanism and remaining difficulty**

The property is hereditary. Prove a constant minimum-degree threshold forcing a simple cycle whose induced edges number ≥2|C|, or construct arbitrarily high average-degree graphs satisfying the property. Use longest-path rotation, a dense chord-core/ear decomposition and exact graph obstruction certificates, informed by the small extremal K_{1,2,n−3} forms and known logarithmic-loss expander proof. A bounded-degeneracy lemma would yield O(n) at once. The existence of superadditivity makes finite lower-bound data useful as falsification controls, but a counterexample to linearity requires an unbounded edge/vertex ratio.

**Falsification trap check**

Chord means an actual non-cycle edge joining two vertices on that cycle. Cycle is simple and need not be induced. Equality at |C| chords already violates the property. One finite graph with a large constant edge/vertex ratio, or another log-exponent saving, cannot resolve the stated dichotomy.

Sources — [live statement](https://www.erdosproblems.com/642), [discussion](https://www.erdosproblems.com/forum/thread/642), [linked discussion](https://www.erdosproblems.com/forum/discuss/642), [proof claims](https://www.erdosproblems.com/forum/thread/642/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/642.lean), [external reference 1](https://www.erdosproblemaday.com/report/642), [external reference 2](https://erdosproblems.ai/wiki/library/extremal_graph_theory/draganic_girao_2026_cycles_almost_linearly_many_chords/theorem_1_1)

## 13. [#982](https://www.erdosproblems.com/982) — Pinned distinct distances in convex polygons

**Class A · falsifiable · DISPROOF_COUNTEREXAMPLE · Lean LOW**  
Prize `no` · Formalized `yes` · Tags geometry, convex, distances · Solver `qwen4-max`

**Exact live statement**

If $n$ distinct points in $\mathbb{R}^2$ form a convex polygon then some vertex has at least $\lfloor \frac{n}{2}\rfloor$ different distances to other vertices.

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** Er46b, Moser, Erdős–Fishburn, Dumitrescu and Nivasch–Pach–Pinchasi–Zerbib are the relevant sources. One comment gives the known lower-bound improvement and claim 140 claims another strictly partial lower bound. A December 3 paper by Wu and Peng claims the rational-coordinate case and a stronger average bound, eliminating a rational lattice search if correct. A December 15 claim improves the coefficient to 0.41508 only. A separate Lean finite verification is reported for n≤13. No general real-coordinate full claim was located.  
Captured 1 discussion posts, 1 claims, 0 expositions. Currently working on: Sam_Petkov, skominers. Original bibliography #982: [Er46b][Er75f,p.100][Er87b,p.175][ErFi94].

**Closure mechanism and remaining difficulty**

Use a symmetric algebraic field such as Q(√3) or Q(√5) rather than rational coordinates. Enumerate equality patterns for pinned distances beginning above n=13, requiring each pin to have at most floor(n/2)−1 classes. A hollow squared-distance matrix D must have centered Gram −JDJ/2 positive semidefinite of rank ≤2, and a cyclic orientation certificate must certify strict convexity. Use the existing lattice/Schur-minor and geometric realization methods to constrain equality patterns, then exact algebraic arithmetic or real-algebraic witnesses. A single strictly convex polygon violating every pin closes NO. The rational-coordinate result is a serious restriction, and many algebraic patterns will be infeasible.

**Falsification trap check**

All n points must be vertices of one convex polygon, distinct and strictly in convex position. No-three-collinear alone is insufficient (the pinned #1082 counterexample has different hypotheses). Do not count the zero distance to the pin. Floating-point near-equalities are not equal lengths. A proof must treat real coordinates rather than merely rational ones.

**Tiny exact sanity probe**  
n=3..30, regular polygons (exact cyclic indices) and integer parabolas. `{"configurations": 56, "counterexamples": 0}`. Elapsed 0.0015 s. These are diagnostic controls, far below the established frontiers.

Sources — [live statement](https://www.erdosproblems.com/982), [discussion](https://www.erdosproblems.com/forum/thread/982), [linked discussion](https://www.erdosproblems.com/forum/discuss/982), [proof claims](https://www.erdosproblems.com/forum/thread/982/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/982.lean), [external reference 1](https://hexagonmath.org/pdf/2612.00264v1), [external reference 2](https://mathfell.com/claims/erdos-982-convex-pinned-distances-041508-2026-12-15), [external reference 3](https://github.com/arhancanli/quantavane-erdos-results)

## 14. [#657](https://www.erdosproblems.com/657) — Superlinear distances without isosceles triangles in the plane

**Class C · open · EXACT_PROOF · Lean LOW**  
Prize `no` · Formalized `yes` · Tags geometry, distances · Solver `gpt-6.3-astra ultra`

**Exact live statement**

Is it true that if $A\subset \mathbb{R}^2$ is a set of $n$ points such that every subset of $3$ points determines $3$ distinct distances (i.e. $A$ has no isosceles triangles) then $A$ must determine at least $f(n)n$ distinct distances, for some $f(n)\to \infty$?

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** Seven comments record the exact matching-color count lower bound, the one-dimensional progression-free reduction with Ruzsa/Kelley–Meka/Raghavan refinements, and an explicit correction that projection to a line does not preserve the planar hypothesis. Straus’s high-dimensional hypercube construction is irrelevant to fixed two-dimensional space. A late-2026 reference reports a (1+c)n bound in the plane only. No claim settles superlinearity.  
Captured 7 discussion posts, 0 claims, 0 expositions. Currently working on: none displayed. Original bibliography #657: [Er73][Er75f,p.101][ErPa90][Er97e].

**Closure mechanism and remaining difficulty**

Distance equality classes form matchings of K_n. For any fixed C, encode a hypothetical admissible planar set using at most Cn distance labels via a rank-two centered Gram matrix, with each class a matching. Combine exact polynomial rank, rigidity constraints on disjoint equal-length chords, and incidence decomposition to seek a bound n≤N(C) independent of the chosen configuration. Alternatively find an explicit planar family with O(n) lengths and no equal-distance incident edges. This target is a qualitative dichotomy, but simply improving the linear coefficient falls well short and the rank-to-global-structure bridge is unknown.

**Falsification trap check**

Every three distinct points must be scalene, so equal-length edges may occur only in matchings. Keep the dimension fixed at 2. A finite rectangle, a growing-dimensional codebook, or a claim for collinear sets does not disprove the required superlinearity.

Sources — [live statement](https://www.erdosproblems.com/657), [discussion](https://www.erdosproblems.com/forum/thread/657), [linked discussion](https://www.erdosproblems.com/forum/discuss/657), [proof claims](https://www.erdosproblems.com/forum/thread/657/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/657.lean), [external reference 1](https://mathworld.wolfram.com/ErdosDistinctDistancesProblem.html), [external reference 2](https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0657/)

## 15. [#128](https://www.erdosproblems.com/128) — Triangle-free graph with no sparse half

**Class A · falsifiable · DISPROOF_COUNTEREXAMPLE · Lean HIGH**  
Prize `$250` · Formalized `yes` · Tags graph theory · Solver `devin fusion`

**Exact live statement**

Let $G$ be a graph with $n$ vertices such that every induced subgraph on $\geq \lfloor n/2\rfloor$ vertices has more than $n^2/50$ edges. Must $G$ contain a triangle?

**Forum, 2026-12-18 — OPEN_CONFIRMED = true.** Er-Rousseau’s $250 sparse-half question has C5 and Petersen balanced blow-up equality examples. Six comments clarify induced floor-half, list density/girth restrictions and report a triangle-free strongly regular/weighted blow-up census without a witness. Claim 197 concerns a partial 0.0262 upper bound. The December 3 Eriksson preprint reports a partial 0.0251 bound and another December preprint concerns Clebsch-homomorphic graphs. None reaches the strict 1/50 threshold. Main Lean statement is open.  
Captured 6 discussion posts, 1 claims, 0 expositions. Currently working on: Sam_Petkov, Aurelien_Col. Original bibliography #128: [Er93,p.344][ErRo93][Er97b].

**Closure mechanism and remaining difficulty**

Seek a triangle-free finite pattern H with rational vertex weights w for which min over s_i∈[0,w_i], Σs_i=1/2 of Σ_{ij∈E(H)} s_i s_j exceeds 1/50. Use exact weighted blow-up bisection, branch-and-bound separation and spectral/rational dual lower certificates, targeting novel nonregular triangle-free patterns after the standard strongly regular/census families fail. A rational margin and verified large integral blow-up or a direct finite graph with 50 e(S)>n² for all floor-half subsets proves NO. This is a serious classical problem with a large partial-proof literature; the specified witness is finite, but prospects are speculative. Rank last for that reason.

**Falsification trap check**

Use induced subgraphs on at least floor(n/2) vertices, with the inequality strict. A C5 or Petersen equality example cannot disprove the assertion. Verify triangle-freeness and every half subset using integer arithmetic. A floating-point optimum or a relaxed minimum alone is insufficient to certify an integral counterexample.

**Tiny exact sanity probe**  
n=1..6, all labeled triangle-free graphs. `{"graphs": 6228, "n_count_max_min_half_edges": [[1, 1, 0], [2, 2, 0], [3, 7, 0], [4, 41, 0], [5, 388, 0], [6, 5789, 0]], "counterexamples": 0}`. Elapsed 0.0248 s. These are diagnostic controls, far below the established frontiers.

Sources — [live statement](https://www.erdosproblems.com/128), [discussion](https://www.erdosproblems.com/forum/thread/128), [linked discussion](https://www.erdosproblems.com/forum/discuss/128), [proof claims](https://www.erdosproblems.com/forum/thread/128/proof-claims), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/128.lean), [external reference 1](https://github.com/cormundus/erdos-128-census), [external reference 2](https://airr.science/papers/ARR-2026-23V2TB4BYA9GZBG2/ARR-2026-23V2TB4BYA9GZBG2-v1.pdf), [external reference 3](https://hexagonmath.org/pdf/2612.03191v1)

## Rejections from the standalone live-page pass

**85 nonselected records.** 69 were removed for a status, prior claim, duplicate, interpretation, severe known barrier or scope issue. 16 are unresolved reserves whose closure mechanism ranked below the chosen 15. The receipt counts only the former as already solved or blocked, and separately records total nonselected. A full claim is grounds for exclusion even while its validity remains unreviewed.

| Problem | Disposition | Specific reason |
|---|---|---|
| [#7](https://www.erdosproblems.com/7) | BLOCKED | Iconic Erdős–Selfridge odd-cover problem with a reported $2000 Selfridge prize, active candidate proofs and a false-axiom discussion (posts 6183–6316). The latest rank-nine obstruction illustrates the scale. |
| [#25](https://www.erdosproblems.com/25) | RESERVE | Logarithmic density of arbitrary residue omissions, special case of #486. Forum quotient-sieve approach remains conditional on a missing sieve estimate. No finite closure route identified. |
| [#51](https://www.erdosproblems.com/51) | RESERVE | Inverse-totient minimality claim explicitly refuted (posts 2967–2974); residual prime-factor swapping described as difficult analytic number theory in post 45. No targeted full mechanism. |
| [#68](https://www.erdosproblems.com/68) | RESERVE | Irrationality of factorial-denominator series. Post 8969 bounds the unreduced lcm only, with no control of reduced rational tails. Weaker direct route than #243. |
| [#99](https://www.erdosproblems.com/99) | BLOCKED | Requires proving global diameter optimality for arbitrarily large n, and small-square counterexample is excluded by eventual quantifier. Active researcher and no tractable complete certificate. |
| [#100](https://www.erdosproblems.com/100) | CLAIM | Live notes explicitly link a formalization claiming the affirmative linear diameter bound; reject until that claim is adjudicated. |
| [#102](https://www.erdosproblems.com/102) | CLAIM | Live notes link a formalization claiming h_c(n)→∞. The crisp part is already claimed. |
| [#114](https://www.erdosproblems.com/114) | BLOCKED | Classical Erdős–Herzog–Piranian lemniscate conjecture. Tao proved all sufficiently large degrees, while finite remaining degrees require certified analytic optimization with no effective cutoff here. Partial claim 280 and active cubic work. |
| [#137](https://www.erdosproblems.com/137) | CLAIM | Live note links a formal proof claim of the stronger statement and hence the NO answer. ABC-related partial work in thread. |
| [#167](https://www.erdosproblems.com/167) | BLOCKED | Tuza’s famous triangle packing/covering conjecture, with decades of work and no concrete counterexample mechanism beyond generic search. |
| [#188](https://www.erdosproblems.com/188) | BLOCKED | Exact smallest k optimization, with bounds far apart and historical intended unit-spacing ambiguity. No single YES/NO closure for the displayed minimum. |
| [#247](https://www.erdosproblems.com/247) | BLOCKED | Sparse binary expansions and algebraic irrationality. Erdős describes the stronger transcendence frontier as hopeless, and no explicit algebraic counterexample construction is apparent. |
| [#257](https://www.erdosproblems.com/257) | RESERVE | General Lambert-series irrationality. Post 8974 treats summable reciprocal supports and other known cases, but arbitrary infinite supports remain without a controllable global invariant. |
| [#264](https://www.erdosproblems.com/264) | BLOCKED | The 2^n case is already disproved by Kovač–Tao and Lean; only n! remains. The whole displayed pair is partially solved. |
| [#276](https://www.erdosproblems.com/276) | BLOCKED | Graham covered composite Lucas sequences and the page clarifies the actual no-underlying-cover interpretation, which is not the literal gcd wording. Ismailescu–Son provide a conjectural example; forum post 1820 suggests solved. Statement fidelity risk. |
| [#282](https://www.erdosproblems.com/282) | BLOCKED | Forum posts 7387/7389 clarify the missing no-repeated-denominator condition. The general classification of all x,A is much broader than Stein’s odd-denominator termination question. |
| [#313](https://www.erdosproblems.com/313) | BLOCKED | Infinitude of primary pseudoperfect numbers. Han Wang’s May preprint adds two examples only and Tao notes the naive Sylvester recursion fails at 1807. One more example cannot close infinitude. |
| [#324](https://www.erdosproblems.com/324) | BLOCKED | Integer-polynomial Sidon question, with Tao pointing to Bombieri–Lang and Euler/Lander–Parkin–Selfridge-type equal sums of powers. No complete elementary construction at hand. |
| [#345](https://www.erdosproblems.com/345) | CLAIM | November 8 preprint Infinitely Many Decreases in Distinct-Power Thresholds states Theorem 1.1 proving the exact affirmative answer. https://hexagonmath.org/pdf/2611.00764v1 |
| [#348](https://www.erdosproblems.com/348) | CLAIM | Claim 294 explicitly asserts full classification (only m=0,1), even with the intended weaker completeness notion. |
| [#364](https://www.erdosproblems.com/364) | CLAIM | Live notes link a claimed NO proof for three consecutive powerful integers. Existing search extends beyond 7.38×10^28 and ABC gives conditional finiteness. |
| [#366](https://www.erdosproblems.com/366) | BLOCKED | Explicit Baker-abc conditional bound in claim 107 is astronomically large, and the intended orientation excludes known reversed examples. No credible finite witness or complete unconditional proof route. |
| [#373](https://www.erdosproblems.com/373) | CLAIM | Live notes say the factorial-product finiteness consequence is now available and link a formalization claiming Hickerson’s stronger classification. |
| [#375](https://www.erdosproblems.com/375) | BLOCKED | Grimm’s conjecture implies a prime-gap bound stronger than Legendre’s conjecture. The live note explicitly identifies the barrier. |
| [#376](https://www.erdosproblems.com/376) | BLOCKED | Graham’s $1000 prize is confirmed in site notes/comments; simultaneous three-base Cantor digits remain substantially harder than two-base case. |
| [#385](https://www.erdosproblems.com/385) | RESERVE | Prime-freeness of short intervals controls least-prime-factor barrier. First part has enormous finite searches and second is unbounded; no uniform closure mechanism. |
| [#389](https://www.erdosproblems.com/389) | CLAIM | Live page links a formalization claiming the full affirmative theorem, despite only finite witnesses in regular thread. Related to collaborator target #396. |
| [#413](https://www.erdosproblems.com/413) | RESERVE | Lau proves the smaller-epsilon question and a relaxed barrier result. Remaining exact ω-barriers require a stronger sieve argument, and active computation through 10^8 already exists. |
| [#422](https://www.erdosproblems.com/422) | BLOCKED | Hofstadter-like self-referential recursion, includes an open-ended behavior question and no termination or periodicity certificate. |
| [#458](https://www.erdosproblems.com/458) | BLOCKED | Live thread reports verification below 10^20 and the square-in-prime-gap obstacle, tied to Legendre-type gap estimates. Finite counterexample search is implausible at reachable scale. |
| [#463](https://www.erdosproblems.com/463) | RESERVE | Low attention, but equivalent to finding uniformly distant composite witnesses before their least-prime-factor gap. No finite cutoff; related to already difficult #385/430. |
| [#465](https://www.erdosproblems.com/465) | STATUS | Fresh YAML state proved, accidentally included as an exploratory lookup. Ineligible outright. |
| [#470](https://www.erdosproblems.com/470) | BLOCKED | Odd weird numbers and infinitude of primitive weird numbers are separate famous divisibility questions. One odd weird number would leave the second open. |
| [#479](https://www.erdosproblems.com/479) | RESERVE | Graham’s congruence asks infinitude for every k≠1. Even k=3 has a reported first solution above 4.7×10^9; known powers-of-two family does not extend automatically. |
| [#488](https://www.erdosproblems.com/488) | CLAIM | Main page explicitly says false and links an exposition; claim 266 gives a Lean-checked counterexample even for the intended multiples version. |
| [#517](https://www.erdosproblems.com/517) | CLAIM | Live note links a formalization claiming an affirmative proof of the Fejér–Pólya statement. |
| [#536](https://www.erdosproblems.com/536) | CLAIM | Claim 10 explicitly asserts f(N)=o(N), the binary part. Remaining precise extremal estimate is not the requested closure archetype. |
| [#545](https://www.erdosproblems.com/545) | CLAIM | The exact displayed universal Ramsey comparison has counterexamples for m=2–5,7–9, documented by LouisD and others. The intended eventual conjecture is a different, difficult Ramsey question. |
| [#567](https://www.erdosproblems.com/567) | RESERVE | Ramsey size-linearity for three specified graphs is a broader multipronged result. Existing subdivision and bipartite results leave unstructured H, with no decisive finite witness. |
| [#568](https://www.erdosproblems.com/568) | RESERVE | Unrestricted Ramsey size-linearity implication from trees and cliques. No forum posts or full claim, but no concrete reduction to a manageable finite obstruction. |
| [#579](https://www.erdosproblems.com/579) | CLAIM | Main notes link a formalization claiming a counterexample to the K222-free linear independence question. |
| [#583](https://www.erdosproblems.com/583) | BLOCKED | Gallai path-decomposition conjecture, active exhaustive frontier through n=11 with order-12 computation. A famous longstanding wall, no new structural witness class. |
| [#617](https://www.erdosproblems.com/617) | BLOCKED | Seven live proof claims cover many fixed r values and seven working flags. Prior verified range r=3 through 9 and affine-plane rigidity make further raw SAT expensive. Prefer unclaimed narrower research targets. |
| [#628](https://www.erdosproblems.com/628) | BLOCKED | Erdős–Lovász Tihany conjecture. Forum reports tens of billions of order-13 double-critical graph checks and order-14 resource barrier in just one special branch. |
| [#640](https://www.erdosproblems.com/640) | CLAIM | December 4 full disproof claim plus Lean artifact and open Formal Conjectures PR 9259, with requested changes. Exclude as claimed even without adjudication. https://qed.bot/erdos-since-the-wiki |
| [#647](https://www.erdosproblems.com/647) | BLOCKED | Strong prime-tuple/Sophie Germain barrier in forum and reported computation to 10^22. Earlier full claim was rejected by Tao, and no finite certificate found at realistic sizes. |
| [#665](https://www.erdosproblems.com/665) | BLOCKED | Notes connect bounded block-size deficit directly to prime-power projective-plane conjecture and prime-gap bounds. |
| [#672](https://www.erdosproblems.com/672) | BLOCKED | Classical perfect-power AP conjecture with deep modular methods and extensive length/exponent exclusions. No promising finite witness beyond formidable known barriers. |
| [#675](https://www.erdosproblems.com/675) | BLOCKED | Second translation question has full affirmative claim 155 and squarefree lower growth part is proved in posts. Multiple heterogeneous subquestions remain, including unspecified growth. |
| [#683](https://www.erdosproblems.com/683) | BLOCKED | The displayed k=n makes P(1) undefined; commenters already flag the needed restriction. Intended power gain is tied to maximum runs of smooth numbers (#961), not a finite disproof of some c>0. |
| [#708](https://www.erdosproblems.com/708) | CLAIM | Live notes link a paper claiming g(n)≤2n, even though claim 262 is partial. Also the exact \|B\|=g(n) quantifier is flagged in the discussion. |
| [#719](https://www.erdosproblems.com/719) | OVERLAP | 1337 named Erdős–Sauer result and research log (issue #72) include partial exact decomposition bounds. Its unrestricted question is open but this is a known collaborator research target. |
| [#734](https://www.erdosproblems.com/734) | OVERLAP | 1337 named block-size multiplicity / Erdős–Purdy result is closely related, and the forum records a conditional finite-field support program plus 13 failed approaches. Avoid duplicate design work. |
| [#738](https://www.erdosproblems.com/738) | BLOCKED | Forum identifies the famous Gyárfás–Sumner χ-boundedness problem. Not a finite witness in the displayed infinite form. |
| [#743](https://www.erdosproblems.com/743) | BLOCKED | Famous tree packing conjecture, with broad positive bounded-degree theorems and new exhaustive verification to n=12. Active public researcher. |
| [#778](https://www.erdosproblems.com/778) | BLOCKED | Three different games. Claim 193 and its comments already give the asymptotic biased-game result. A single fixed-order witness generally resolves only one subquestion. |
| [#779](https://www.erdosproblems.com/779) | BLOCKED | Primorial shift of two primes is closely related to Schinzel H/twin-prime-type questions, explicitly discussed in forum. Tested to very high n, heuristically vanishing counterexample probability. |
| [#786](https://www.erdosproblems.com/786) | CLAIM | Repetition-allowed reading solved by ERS73. Claim 370 asserts both distinct-factor versions as well, with ambiguity discussed by Bloom/Tao. |
| [#828](https://www.erdosproblems.com/828) | RESERVE | Pomerance and later literature on n≡−a mod φ(n) shows a=1 exceptional scarcity and a finite ω bound. A universal prime-factor extension is much harder than the even-shift reduction. https://erdosproblemaday.com/report/828 |
| [#849](https://www.erdosproblems.com/849) | BLOCKED | Named Singmaster binomial multiplicity conjecture with deep recent Matomäki et al. bounds. No finite witness refutes the all-t claim without a complete multiplicity obstruction. |
| [#850](https://www.erdosproblems.com/850) | OVERLAP | 1337 docs/erdos-woods-research.md explicitly identifies #850 and proves related fixed-curve finiteness. Strong abc conditional results and known positivity trap. Exclude duplicate target. |
| [#883](https://www.erdosproblems.com/883) | CLAIM | Claim 392 asserts all-n odd-cycle result. The second question is already solved by Sárközy (1999). |
| [#885](https://www.erdosproblems.com/885) | RESERVE | Equivalent to unbounded rational sumsets of squares. Published k=4 and September 5×4 partial construction still miss 6×5 for k=5. No scalable construction found. |
| [#889](https://www.erdosproblems.com/889) | RESERVE | Capital-V variant and lowercase v1 finite-exception variant have claims, while full v0→∞ remains open. Exact interval covering can test finite layers, with no all-r covering theorem. https://erdosproblemaday.com/report/889 |
| [#891](https://www.erdosproblems.com/891) | BLOCKED | Prime-factor interval question is unknown even at six terms, and notes discuss Dickson’s conjecture at adjacent threshold. No elementary asymptotic cutoff. |
| [#911](https://www.erdosproblems.com/911) | RESERVE | Size Ramsey superlinear-in-density family. No substantive progress in three comments beyond correcting source location; difficult universal Ramsey comparison lacks finite closure. |
| [#930](https://www.erdosproblems.com/930) | BLOCKED | Multi-interval perfect powers, first open r=2 with arithmetic-geometry barrier. Fixed finite examples do not negate arbitrarily long threshold property. |
| [#944](https://www.erdosproblems.com/944) | CLAIM | Public full all-k, all-r theorem by Kruer–Kohlmeyer and matched reviewed Lean claim, beyond earlier forum r=1 work. https://hexagonmath.org/pdf/2611.00772v1 and https://conjectures.io/results/e7afff2c-bb07-4fa8-92b6-67a530aaad70 |
| [#949](https://www.erdosproblems.com/949) | CLAIM | Live notes link a conditional disproof under generalized continuum hypothesis, and Sidon variant is proved. Ambiguous set-theoretic independence frontier is outside finite/explicit classical target scope. |
| [#985](https://www.erdosproblems.com/985) | BLOCKED | Literal p=2 is already flagged as trivial invalid case. Intended p>2 asks prime primitive roots, with strong GRH/Artin-related barriers and no realistic finite disproof route. |
| [#993](https://www.erdosproblems.com/993) | CLAIM | Claim 368 asserts full forest unimodality (revised manuscript and Lean source). Claim 336 proves only eventual version. Do not duplicate before verification. |
| [#1020](https://www.erdosproblems.com/1020) | BLOCKED | Famous Erdős matching conjecture. Full preprint claim discussed and refuted in comments; new r=4 full partial claim 304 remains. Major general-r extremal wall. |
| [#1052](https://www.erdosproblems.com/1052) | RESERVE | Unitary perfect numbers have five known examples and no forum posts. Finiteness requires an unrestricted unitary divisor factorization theorem; no specific effective cutoff or infinite family. |
| [#1059](https://www.erdosproblems.com/1059) | CLAIM | Claim 264 asserts a full affirmative prime-shift theorem; claim 191 is auxiliary. Full proof still under review but excluded. |
| [#1070](https://www.erdosproblems.com/1070) | CLAIM | Dúcz–Varga’s finite unit-distance independence ratio <1/4 is an explicit negative resolution of the binary clause, with a public formalization. Remaining exact estimate is optimization. |
| [#1082](https://www.erdosproblems.com/1082) | CLAIM | Pinned-distance second part has a known Harborth counterexample and Lean verification. First total-distance clause remains open; avoid already-resolved finite witness part. |
| [#1094](https://www.erdosproblems.com/1094) | RESERVE | ELS asks all but finitely many exceptions, and 14 are already known. One new exception does not disprove finiteness. Active related #1095 work and no uniform cutoff. |
| [#1101](https://www.erdosproblems.com/1101) | CLAIM | Live notes link a formal proof claim of first NO and posts 5956/5985 claim second YES via a subexponential good prime sequence. |
| [#1108](https://www.erdosproblems.com/1108) | BLOCKED | Finiteness of factorial-sum powers includes the longstanding factorial-square problem #398. Two questions and a new finite example cannot establish either finiteness. |
| [#1122](https://www.erdosproblems.com/1122) | CLAIM | Claim 282 explicitly asserts the full additive almost-monotone classification. Exclude as claimed. |
| [#1142](https://www.erdosproblems.com/1142) | BLOCKED | Infinitely many examples would imply twin primes (forum post 4424), and a reported modular search extends to 2^128 for the weaker existence part. No realistic explicit witness route. |
| [#1159](https://www.erdosproblems.com/1159) | OVERLAP | 1337 named bounded blocking-set result on translation planes and issue #803 cover related scope. Avoid overlapping collaborator research. |
| [#1160](https://www.erdosproblems.com/1160) | BLOCKED | Group-enumeration dominance likewise highly constrained. Forum confirms n≤2048 and odd case for m≥3619; enumeration at larger orders is implausible and folklore 2-group dominance remains hard. |
| [#1184](https://www.erdosproblems.com/1184) | BLOCKED | Precise Dickman short-interval distribution asks uniform asymptotic formula. No finite witness can close it, and it is the kind of asymptotic estimation ruled out. |
| [#1199](https://www.erdosproblems.com/1199) | CLAIM | Post 8252 links arXiv:2607.17333 claiming the full affirmative Owings two-color conjecture. |

## Prefiltered numbers and provenance

The exact-status mask was applied before the mathematical ranking. This prevented resolved, decidable, independent and formally-resolved open-looking records from being promoted. The following lists overlap. The conservative prior-work mask includes citations or related variants, so membership is a duplication precaution rather than a claim of closure.

- Prior-work/PR mask within the strict 538: #20, #23, #28, #30, #36, #61, #66, #75, #77, #84, #85, #86, #101, #104, #107, #120, #124, #142, #149, #153, #158, #160, #176, #177, #187, #197, #203, #217, #242, #261, #263, #274, #287, #288, #291, #295, #301, #307, #312, #317, #319, #349, #354, #357, #361, #396, #398, #400, #404, #409, #423, #425, #436, #467, #509, #538, #544, #554, #584, #588, #602, #609, #611, #616, #627, #634, #644, #654, #668, #671, #676, #700, #706, #709, #711, #723, #727, #757, #761, #789, #791, #805, #810, #811, #813, #819, #837, #839, #840, #854, #866, #872, #892, #901, #917, #919, #934, #935, #951, #963, #1011, #1032, #1035, #1045, #1072, #1075, #1084, #1086, #1088, #1095, #1100, #1109, #1111, #1144, #1146, #1158, #1172, #1186, #1189, #1192, #1194, #1200, #1204, #1206.
- Prize ≥$500 or equivalent numeric amount in YAML within the strict 538: #20, #28, #30, #39, #40, #41, #64, #66, #89, #107, #142, #161, #500, #564, #592, #593, #687, #710, #711, #712, #713, #1135, #1191.
- Named collaborator items missed by number-only matching are separately represented in the rejection ledger (#719, #734, #850, #1159). No selected record matched current 1337 numbered result paths, aliases, CONTENTS entries or 0thernes repository titles/descriptions.

## Evidence files

- `problems_live.yaml` (fresh snapshot).
- `full_solve_prs_open.json`, `full_solve_prs_merged.json`, `full_solve_prs_bulk_details.json`, `full_solve_fc_prs_open.json`, `full_solve_fc_prs_merged.json`.
- `full_solve_1337_tree.json`, `full_solve_1337_contents.md`, `full_solve_1337_aliases.json`, `full_solve_1337_prs.json`, `full_solve_0thernes_repos.json`, `full_solve_qed_ledger.html`.
- `full_solve_prefilter.json`, `full_solve_pool_statements.json` (398 screened statements).
- `full_solve_live_evidence/fetch_manifest.json`, `extracted.json`, individual HTML pages/claim subthreads, current formal-conjectures files and `sanity_probes.json`. The extracted evidence preserves every visible comment, author/time metadata, referenced link, site note, proof claim, claim comment, and exposition for the reviewed set.
- `COLLAB_SWEEP_1337_0THERNES.md` and `ERDOS_7PILLAR_CONVERGENCE_MATRIX.md` supply the collaborator and toolkit context.

## Law 4 boundary

This is a full-closure target survey, not a claimed solution. Class A has five actual `falsifiable` records with finite-witness disproof conditions. Class B contains exact divisibility, covering, and rational-tail mechanisms. Class C contains constructive existence or qualitative structural dichotomies. No intermediate constant improvement, isolated finite case, conditional result, or malformed-statement refutation will be counted as closure. The candidates without currently-working markers are #151, #686, #352, #677, #243, #642, #657. The other eight have visible current-interest markers, disclosed individually. Public partial work is credited so a later solver can avoid duplicating it.
