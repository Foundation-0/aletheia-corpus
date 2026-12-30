# Door 61 — Extremal Graph Theory & Ramsey Theory Breakthrough: Exact-Rational Flag Algebra SOS Certificates & Constructive Ramsey / Turan Records

## Mission & Civilizational Payoff (`SOP-28` Tangential Aperture — Pure Combinatorics & Graph Theory)
Ramsey theory and extremal graph/hypergraph theory sit at the heart of discrete mathematics, theoretical computer science, and communication complexity (Radziszowski's Dynamic Survey of Small Ramsey Numbers; Razborov's Flag Algebras for Turán densities and Ramsey multiplicities).

Attack **TWO complementary high-impact frontiers** with 100% zero-float-trust exact verification:

### Pillar A: Exact-Rational Flag-Algebra Semidefinite (SOS) Upper-Bound Certificates (Zero Float Trust!)
- Razborov's Flag Algebras convert extremal density problems on graphs and 3-uniform hypergraphs into SDP problems:
  $$d(F) \le c \iff c - d(F) = \sum_{\sigma} \llbracket v_\sigma^T Q_\sigma v_\sigma \rrbracket_\sigma + \sum_{H} \alpha_H \, d(H)$$
  where every $Q_\sigma \succeq 0$ is an exact rational PSD matrix (certified via exact rational $LDL^T$ factorization $Q_\sigma = L_\sigma D_\sigma L_\sigma^T$ with ALL diagonal entries $D_\sigma \in \mathbb{Q}_{>0}$!) and every slack $\alpha_H \in \mathbb{Q}_{\ge 0}$!
- **Target High-Value Extremal Problems (Exact Rational $LDL^T$ Certificates in Pure $\mathbb{Q}$!):**
  1. **Hypergraph Turán Densities (Famous Open Problems!):**
     - **Turán's Tetrahedron Problem $\pi(K_4^{(3)})$** (conjectured $5/9 = 0.55555\dots$; best known floating-point flag-algebra bound $\approx 0.561666$ by Razborov 2010 — build an **exact rational** $n = 5, 6$ flag-algebra certificate proving a tight zero-float-trust rational upper bound $\pi(K_4^{(3)}) \le p/q$ AND push to $n = 6$ / $n = 7$ if feasible within CPU budget!).
     - **$\pi(K_4^{(3)-})$ (3 edges on 4 vertices)** (conjectured $2/7 \approx 0.285714$; Baber-Talbot / Razborov $\approx 0.286889$ — certify an exact rational bound and test tightening!).
     - **$\pi(F_5)$ (generalized triangle, exact $= 2/9$)** and **$\pi(C_5^{(3)})$** — certify exact rational tight proofs!
  2. **Graph Ramsey Multiplicity & Induced/Forbidden Subgraph Extremal Constants:**
     - **Goodman / Thomason / Cummings-Kral-Pfender-Sperfeld-Treglown-Young Ramsey Multiplicity $M(K_4)$ & $M(K_5)$** (minimum density of monochromatic $K_4$ or $K_5$ in 2-edge-colorings of $K_N$: $M(K_4) \le 1/33$ disproved Erdős, exact lower bound still open around `0.0296..0.0303` — build exact rational $LDL^T$ flag-algebra lower-bound certificates AND hunt for tighter exact rational lower bounds or sharper blow-up/2-coloring upper-bound constructions!).
     - **Pentagon-in-Triangle-Free / Erdős Pentagonal Conjecture ($c_5(G) \le 1/5^5$)** and **Caccetta-Häggkvist / Inducibility $I(P_4)$, $I(C_5)$, $I(K_{1,3})$** exact rational flag-algebra certificates!

### Pillar B: Constructive Exact Ramsey Number & Turán Number Lower Bounds (C11 Exact Symmetry + Tabu/SA Engine)
- Pin live comparators from Radziszowski's Dynamic Survey (`R(r, s)` and multicolor `R(r_1, ..., r_k)`) and open Turán numbers `ex(n, C_4)`, `ex(n, K_{2,3})`, `ex(n, K_{3,3})`, `ex(n, C_6)`!
- Build a blazing-fast **C11 bit-parallel exact clique/cycle counter & Cayley/Circulant/Block-Circulant/Tabu search engine** targeting:
  1. **Classical 2-Color & Multicolor Ramsey Lower Bounds** where open windows remain tight:
     - $R(4, 6)$ (open `36..40`), $R(4, 7)$ (open `49..58`), $R(5, 5)$ (open `43..46`), $R(3, 10)$ (open `40..41`!), $R(3, 11)$ (open `47..50`), $R(3, 12)$ (open `53..59`), $R(4, 8)$ (open `59..84`), $R(5, 6)$ (open `59..85`), $R(3, 3, 4)$ (open `30..31`!), $R(3, 3, 3, 3)$ (open `51..62`)!
  2. **Zarankiewicz / Bipartite Turán Numbers $\mathrm{ex}(n, C_4)$, $\mathrm{ex}(n, K_{2,3})$, $\mathrm{ex}(n, K_{3,3})$, $\mathrm{ex}(n, C_6)$** for $n \in [25, 65]$ where exact optimal edge counts remain open in published tables (Garnick-Kwong-Lazebnik / Abajo-Diánez / Damásdi et al.)!
  3. **100% EXHAUSTIVE EXACT VERIFICATION:** Every single graph/coloring witness MUST be exhaustively checked for ZERO forbidden cliques/cycles (exact clique enumeration / exact $C_4$ / $K_{2,3}$ / $K_{3,3}$ count $= 0$!) by an independent zero-shared-code verifier!

## Mandatory Verification & Engineering Discipline (`Laws 1-5`, `K-06`)
1. **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`):** Zero GPU usage, zero `lake`/`leanchecker` execution. Keep CPU thread count polite (`<= 6` threads).
2. **Independent Zero-Shared-Code Exact Verifier (`verify_door61_exact.py`):**
   - Independently verifies EVERY Flag-Algebra certificate using ONLY pure Python `int` and `fractions.Fraction`:
     - Recomputes exact unlabelled-graph & rooted-flag multiplication tables from scratch (by exhaustive isomorphism enumeration of all small graphs/3-graphs!),
     - Verifies exact rational $Q_\sigma = L_\sigma D_\sigma L_\sigma^T$ with strictly positive diagonal $D_\sigma > 0$,
     - Verifies exact coefficient-by-coefficient equality $c - d(F) = \sum_\sigma \llbracket v_\sigma^T Q_\sigma v_\sigma \rrbracket_\sigma + \sum_H \alpha_H d(H)$ with $\alpha_H \ge 0$ for EVERY unlabelled container graph $H$!
   - Independently verifies EVERY Ramsey coloring & Turán graph witness by exhaustive forbidden-subgraph search (`0` forbidden monochromatic cliques / `0` copies of $C_4, K_{2,3}, K_{3,3}$)!
   - **Adversarial Mutation Suite (`>= 15` planted faults):** Flipping 1 edge in a Ramsey/Turán witness to create a forbidden subgraph, negating 1 diagonal entry of $D_\sigma$, tightening $c$ by $10^{-12}$, breaking a flag-product coefficient -> ALL MUST BE REJECTED!
   - **R4 3-Mode Parity:** `-I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s) -> byte-identical stdout saved to `R4.txt`!
3. **Honest Law-4 Accounting (`N0`/`N1`):** Pin every comparator from Radziszowski's survey / Razborov / Baber-Talbot / Garnick-Kwong-Lazebnik (`prior_art/`). Report `N1` strictly for verified numerical improvements or brand-new zero-float-trust exact rational $LDL^T$ certificates, and honestly log all `N0` ties/near-misses!

## Required Deliverables in Working Directory
1. `certificates/` (exact rational Flag-Algebra $LDL^T$ JSON certificates) + `witnesses/` (exact Ramsey colorings & Turán adjacency matrices).
2. `search/` (C11 search + Python exact rational SDP-to-$LDL^T$ projector) + `prior_art/`.
3. `verify_door61_exact.py` + `R4.txt` (`3/3` byte-identical, `>= 15` adversarial mutations rejected).
4. `SHA256SUMS` (`sha256sum -c SHA256SUMS` `100% OK`) + `STAGING.md`.
5. `DOOR61_RAMSEY_TURAN_FLAG_REPORT.md` — concise, rigorous scientific report with exact equations, tables, comparator citations, and honest Law-4 tags.
