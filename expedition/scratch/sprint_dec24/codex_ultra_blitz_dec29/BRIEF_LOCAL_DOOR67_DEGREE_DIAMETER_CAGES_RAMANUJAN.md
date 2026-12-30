# Door 67 — Degree-Diameter Low-Latency Interconnect Topologies `N(d, D)`, Record Cage Graphs `n(k, g)`, Exact-Rational Ramanujan Expanders (Sturm-Certified), and Pure-`Init` Lean 4 `MooreBounds.lean`

**Environment & Rules:**
- **CPU-ONLY!** ZERO GPU usage (`CUDA_VISIBLE_DEVICES=""`). Do NOT run `lake build` or `leanchecker` here (write `MooreBounds.lean` cleanly as pure-`Init` Lean `v4.37.1` `uncompiled_source` for our dedicated `--pool lean` compiler worker).
- **Zero-Float-Trust Exact Graph & Spectral Arithmetic (Law 3):** Every graph degree, diameter, girth, automorphism/Cayley structure, and Ramanujan spectral bound MUST be certified with exact integer / exact rational arithmetic:
  - Exact BFS all-pairs shortest paths (proving exact diameter $D$, exact girth $g$, exact max degree $\Delta$, and zero self-loops/multi-edges!).
  - Exact Ramanujan / spectral gap certification via **exact integer characteristic polynomials $\chi_A(x) \in \mathbb{Z}[x]$ (or exact Frobenius/quotient factor polynomials) + exact Sturm-sequence root counting on $[-\infty, -2\sqrt{d-1}]$ and $[2\sqrt{d-1}, d)$ using rational squares $4(d-1)$** — ZERO floating-point eigenvalue trust!
- **Live Literature Freshness & Honest Novelty Accounting (Law 4):** Fetch live reference tables if accessible (e.g., `combinatoricswiki.org` Degree-Diameter tables for general graphs, bipartite graphs, directed graphs, and Cayley/vertex-transitive graphs; Exoo–Jajcay Cage Graph dynamic survey / `girth` tables; Slim Fly / PolarFly / BundleFly low-diameter datacenter network topologies). Label every result strictly: `N1` ONLY for a strict improvement over the live/published best-known order (`N(d, D)` larger, `n(k, g)` smaller, or first Sturm-certified exact Ramanujan bound on a non-trivial voltage lift / record interconnect), `N0` for exact verification of known records, `OBSTRUCTION` for proved exact non-existence / Moore-defect impossibility.
- **R4 Parity & Negative Mutation Suite:** Every Python verifier must pass `-I -B`, `-I -O -B`, and `-I -B -W error` with `0` bare `assert`s and a negative mutation suite proving tampered graphs/polynomials fail.

---

## Mission: Three High-Impact Intersecting Pillars (Extremal Graph Theory × AI-Cluster Interconnects × High-Girth LDPC)

### Pillar A — Degree-Diameter Problem (`N(d, D)`, Bipartite `N_b(d, D)`, Vertex-Transitive `VT(d, D)`, Directed `Digraph(d, D)`) for Low-Latency AI/HPC Fabrics
- **Why this matters to civilization:** Diameter-$2$, $3$, and $4$ high-radix graphs are the literal backbone of **next-generation low-latency AI cluster and supercomputer interconnects** (Slim Fly $D=2$, PolarFly $D=2$, BundleFly, SpectralFly $D=3$, Dragonfly+!). Every strict increase in $N(d, D)$ means more GPUs/nodes reachable within $D$ hops at fixed switch radix $d$!
- **Concrete `N1` Record Targets (check live `combinatoricswiki.org` / recent 2020–2026 papers first!):**
  1. **General undirected graphs $N(d, D)$:** Target diameter $D = 2$ ($d \in [10, 20]$), diameter $D = 3$ ($d \in [6, 16]$), diameter $D = 4$ ($d \in [4, 10]$), diameter $D = 5, 6$ ($d \in [3, 6]$) — using **voltage graphs / Abelian & non-Abelian group lifts of base graphs**, **incidence-graph/polar-space quotients**, **Cayley graphs of semidirect products & finite groups (e.g. $PSL_2(q), AGL_1(q), S_n$, extraspecial $p$-groups)**, and **fast compiled C (`gcc -O3 -march=native`) voltage-assignment tabu/simulated-annealing search**!
  2. **Vertex-transitive / Cayley graphs $VT(d, D)$ & Bipartite graphs $N_b(d, D)$:** Often much wider open gaps than general $N(d, D)$ — AND vertex-transitive/Cayley topologies are strictly preferred in real datacenter hardware because routing tables are identical at every switch!
  3. **Directed Degree-Diameter Problem $N_{\text{dir}}(d^+, D)$:** Massive open gaps for $d^+ \ge 3, D \ge 3$ (e.g., $d^+ = 3, D = 4, 5, 6$; $d^+ = 4, D = 3, 4$; $d^+ = 5, D = 3$)!
  - Verify EVERY candidate with an independent exact C + Python BFS oracle (exact degree, exact diameter, exact bisection / routing-hop statistics for interconnect benchmarking!).

### Pillar B — Cage Graphs (`n(k, g)` — Smallest $k$-Regular Graphs of Girth $g$) & Bipartite Bi-Regular LDPC Tanner Cages
- **Why this matters:** Smallest high-girth regular/biregular graphs eliminate short trapping cycles in classical & quantum LDPC codes AND represent some of the oldest open benchmarks in combinatorics (Exoo–Jajcay survey)!
- **Concrete `N1` Record Targets (verify live Exoo–Jajcay records first!):**
  - Target open **$(k, g)$ cages** where voltage-lift / excision-from-generalized-polygons / Cayley-coset / C-accelerated local-rewiring searches have historically broken records:
    - Girth $g = 5$: $k \in \{8, 9, 10, 11, 12, 13, 14, 15, 16\}$ (recall $(7,5)$ is 50; $(8,5) \le 80$, $(9,5) \le 96$, $(10,5) \le 124$, $(11,5) \le 154$, $(12,5) \le 203$, $(13,5) \le 230$ — check live exact records!)
    - Girth $g = 6$: $k$ where $k-1$ is NOT a prime power (e.g. $k = 7, 11, 13, 15, 16$ — remember $(7,6)$ is 90; what about $k = 11$ ($10$ non-prime-power!), $k = 13$ ($12$), $k = 15$ ($14$), $k = 16$ ($15$)?!)
    - Girth $g = 7$: $k \in \{4, 5, 6, 7, 8, 9\}$ (e.g., $(4,7) = 67$, $(5,7) \le 152$, $(6,7) \le 294$, $(7,7) \le 432$ — check live!)
    - Girth $g = 8, 9, 10, 11, 12, 13$: $(3,13) \le 202$, $(4,9) \le 275$, $(4,10) \le 384$, $(4,11) \le 720$, $(5,9) \le 1104$ — check if excision or non-Abelian lifts strictly improve any open entry!
  - Also test **bipartite $(d_v, d_c)$-regular girth-$8$ and girth-$10$ QC-LDPC base graphs** (exact shortest-cycle girth certification + minimum stopping/trapping-set weight!).

### Pillar C — Exact-Rational Ramanujan & Expander Certification (Sturm Sequences in $\mathbb{Q}[x]$, ZERO Float Trust!)
- For our strongest constructed Cayley / voltage-lift interconnect graphs AND classic benchmark expanders (LPS graphs, Morgenstern, $2$-lifts of Ramanujan graphs via Marcus–Spielman–Srivastava interlacing polynomials!), compute:
  1. Exact integer adjacency characteristic polynomial $\chi_A(x) \in \mathbb{Z}[x]$ (or exact quotient/irrep factor polynomials via group representation theory so high-order Cayley/lift graphs factor into small integer polynomials!).
  2. **Exact Sturm-sequence certificate in $\mathbb{Q}[x]$** proving ZERO nontrivial eigenvalues outside $[-2\sqrt{d-1}, +2\sqrt{d-1}]$ (evaluated via exact rational intervals or exact polynomial transformation $y = x^2 - 4(d-1)$ checking zero positive roots of $p(y)$!) — **100% zero-float Ramanujan certification!**
  3. Exact non-backtracking Hashimoto / Ihara-Bass zeta certification & exact Cheeger edge-expansion comparison for interconnect bisection bandwidth!

### Pillar D — Pure-`Init` Lean 4 Kernel (`MooreBounds.lean`, `uncompiled_source`)
Write a clean, self-contained pure-`Init` Lean 4 (`v4.37.1`, `import Init` only, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`) module `MooreBounds.lean` formalizing:
1. Exact **Moore upper bound** for graphs of max degree $d$ and diameter $D$ ($|V| \le 1 + d \sum_{i=0}^{D-1} (d-1)^i$, proved cleanly via exact induction on BFS distance shells!).
2. Exact **Directed Moore upper bound** ($|V| \le \sum_{i=0}^{D} d^i$) and exact **Bipartite Moore bound**!
3. Exact **Cage Moore lower bound** for $k$-regular graphs of girth $g$ (odd girth $g = 2r+1$ and even girth $g = 2r$, proving minimum vertex counts for $(k, 5)$ and $(k, 6)$ cages!).
4. Exact algebraic **Hoffman–Singleton feasibility obstruction** ($D = 2$ Moore graphs exist only when $d \in \{2, 3, 7, 57\}$, derived from exact integer divisibility of eigenvalue multiplicities!).
*(Do NOT invoke `lake` here — leave syntactically pristine as `uncompiled_source` for `--pool lean` compilation!)*

---

## Deliverables (write ALL inside current working directory)
1. `DOOR67_DEGREE_DIAMETER_CAGES_RAMANUJAN_REPORT.md` — concise, rigorous report with exact live-baseline comparison tables, `N1`/`N0`/`OBSTRUCTION` tags, interconnect bisection/hop metrics, Sturm Ramanujan certificates, and `file:line` pointers.
2. Exact zero-float verifiers + negative mutation suite:
   - `verify_door67_exact.py` (verifies exact degree, exact BFS diameter/girth, exact adjacency symmetry/simplicity, exact integer polynomial factorizations & Sturm-sequence Ramanujan root counts + negative mutation suite!)
   - `run_r4.py` -> `R4.txt` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s)
3. Exact graph witnesses & certificates (`results/degree_diameter/*.json`, `results/cages/*.json`, `results/ramanujan_sturm/*.json`, `results/summary.csv`).
4. `MooreBounds.lean` (`uncompiled_source`, pure-`Init` Lean `v4.37.1`, `0 sorry`, `0 axiom`).
5. `SHA256SUMS` (100% verified via `sha256sum -c SHA256SUMS`).
