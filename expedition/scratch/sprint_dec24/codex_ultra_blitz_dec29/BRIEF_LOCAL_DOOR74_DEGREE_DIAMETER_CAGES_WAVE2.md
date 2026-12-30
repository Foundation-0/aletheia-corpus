# Wave 2 Breakthrough Brief: Mass Sweep of Vertex-Transitive / Cayley / Coset-Schreier Degree-Diameter Interconnects & Cage Graphs (Combinatorics Wiki & House of Graphs)

## Context & Prior Breakthrough to Unlock
A prior exact-certificate run (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door67_degree_diameter_cages_ramanujan/`, READ-ONLY — NEVER modify!) just beat three entries of the live Combinatorics Wiki `Vertex-Symmetric Digraphs` table using right Cayley digraphs:
- `(d=3, D=4)`: `60 → 72` (`+12`, exact min crossing arcs `52`)
- `(d=3, D=6)`: `336 → 360` (`+24`)
- `(d=4, D=3)`: `60 → 72` (`+12`, exact min crossing arcs `68`)

Inspect `door67_degree_diameter_cages_ramanujan/DEGREE.md` and `CAGES.md` (read-only!) first to see the exact groups and methods that succeeded — then push **dramatically further** across the ENTIRE Combinatorics Wiki directed, undirected, Cayley, vertex-transitive, and general tables PLUS House of Graphs cages!

Write all new code, witnesses, certificates, proofs, and reports strictly inside your current working directory (`door74_degree_diameter_cages_wave2/`).

## Three High-Impact Pillars

### Pillar A — Mass Sweep of Vertex-Transitive & Cayley Directed Degree-Diameter Tables (Hunting 10–25+ New `N1` Records!)
1. **Fetch Live Combinatorics Wiki Tables:** Pull live tables (recording exact URLs and UTC retrieval timestamp) from:
   - `http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Vertex_Symmetric_Digraphs` (also check `https://combinatoricswiki.org/...`)
   - `http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Cayley_Graphs`
   - `http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Vertex_Symmetric_Graphs`
   - `http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_General_Graphs`
   - `http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_General_Digraphs`
2. **Blazing-Fast C++17 Bit-Parallel Cayley & Coset-Schreier Search Engine (`g++ -O3 -march=native`):**
   - Do NOT re-report `(3,4)=72`, `(3,6)=360`, `(4,3)=72` unless you strictly beat them (e.g., `(3,4) > 72`, `(3,6) > 360`, `(4,3) > 72`)!
   - Systematically sweep EVERY open cell in the **Vertex-Symmetric Digraphs** table across `d = 2..10, D = 2..10` (especially high-value cells like `(2, D)`, `(3, 5)`, `(3, 7)`, `(3, 8)`, `(4, 4)`, `(4, 5)`, `(4, 6)`, `(5, 3)`, `(5, 4)`, `(5, 5)`, `(6, 3)`, `(6, 4)`, `(7, 3)`, `(8, 3)`, `(9, 3)`, `(10, 3)`) using:
     1. **Rich Finite Group Library (orders up to `~10,000`):** Semidirect products $C_a \rtimes C_b$, $(C_a \times C_b) \rtimes C_c$, $C_a \wr C_b$, $AGL_1(\mathbb{F}_q)$, $ASL_2(\mathbb{F}_q)$, $AGL_2(\mathbb{F}_q)$, $SL_2(\mathbb{F}_q)$, $PSL_2(\mathbb{F}_q)$, $PGL_2(\mathbb{F}_q)$, $PSL_3(\mathbb{F}_q)$, $A_5, S_5, A_6, S_6, A_7, S_7$, $M_{11}$, Heisenberg/extraspecial $p$-groups, and direct products with cyclic/dihedral groups!
     2. **True Vertex-Transitive Non-Cayley Coset Digraphs (`Schreier(G, H; S)`):** Notice that a right coset digraph on $G/H$ with out-neighbors $\{Hg_1, \dots, Hg_d\}$ is vertex-transitive whenever $H S H$ splits into $d$ distinct right cosets (i.e., $S$ is a union of double cosets $H s_i H$ with $\sum |H s_i H|/|H| = d$)! This unlocks **non-Cayley vertex-transitive orders** (e.g., $|G/H|$ where no group of that order has good Cayley generators, like `SL_2(q)/H`, `PSL_2(q)/H`, `S_n/H`, `A_n/H`, `M_{11}/H`!) that pure Cayley searches CANNOT see!
     3. **Automorphism-Orbit Pruning + Simulated Annealing / Tabu / Branch-and-Bound over Generating Sets:** Exploiting `Aut(G)` orbits on the first generator $g_1$ to cut search space by $10\times$–$1000\times$!
   - Target **at least 10–20+ brand-new strict `N1` records** over the live Combinatorics Wiki Vertex-Symmetric Digraphs table!

### Pillar B — Undirected Vertex-Transitive / Cayley / General Graphs & Smaller Cage Graphs (`House of Graphs`)
1. **Undirected Cayley & Vertex-Transitive Degree-Diameter Sweep (`d = 3..14, D = 2..10`):**
   - Search symmetric generating sets $S = S^{-1}$ (involution + inverse-pair mixes) on the same rich finite group + coset-Schreier library AND **Abelian/non-Abelian voltage-graph lifts of small dense base graphs** (like $K_m$, Petersen, Hoffman–Singleton, McGee, Tutte–Coxeter, PolarFly polarity graphs), hunting strict `N1` improvements on the Combinatorics Wiki **Cayley**, **Vertex-Symmetric**, or **General Undirected** tables!
2. **Cage Graph Upper-Bound Hunt (`House of Graphs`, https://houseofgraphs.org/meta-directory/cages):**
   - Fetch current live best known cage orders `n(k, g)` for `g = 5, 6, 7, 8, 9, 10, 11, 12`.
   - Use fast C++17 **girth-preserving voltage lifts (Abelian & non-Abelian lifts of small cages/generalized polygons)** + **vertex/edge excision & rewiring** + **bi-Cayley / Schreier graphs** to hunt strict `N1` reductions in cage order `n(k, g)` (e.g., open cases like `(k, 5)` for `k >= 8`, `(k, 6)` non-prime-power `k = 7, 11, 13, 15, 16`, `(k, 7)` for `k = 4..9`, `(4, 9)`, `(5, 9)`, `(4, 11)`!). Honestly record both wins AND exact exhaustive-search `OBSTRUCTION`s where a family fails to beat the record!
3. **Exact Interconnect Quality Metrics for Every New `N1` Winner:**
   - For EVERY new `N1` record graph/digraph, certify:
     - Exact vertex count $n$, exact uniform out-degree/in-degree $d$, exact diameter $D$, exact girth $g$, exact average shortest-path hop count (exact rational `Fraction`!),
     - Explicit **vertex-transitivity witness** (group multiplication table or explicit generating permutations of a transitive automorphism group acting on $\{0, \dots, n-1\}$ and preserving every arc/edge!),
     - Exact shortest-path routing table load balance across generators,
     - Exact rational bisection / edge-expansion lower bound (or exact minimum bisection where feasible) and exact Sturm spectral check for undirected records!

### Pillar C — Pure-`Init` Lean `4.37.1` Formalization `CayleySchreierInterconnects.lean`
- Write a completely self-contained pure-`Init` Lean `4.37.1` module `CayleySchreierInterconnects.lean` (`0 sorry`, `0 axiom`, `0 native_decide`, `0 Mathlib`; clearly marked `uncompiled_source` unless compiled cleanly).
- Formalize:
  1. **Exact Cayley Digraph Vertex-Transitivity Theorem:** Left multiplication $L_a(x) = a \cdot x$ is an automorphism of any right Cayley digraph $\mathrm{Cay}(G, S)$ (`x -> x * s`), proving exact vertex-transitivity for arbitrary finite groups $G$!
  2. **Exact Coset-Schreier Double-Coset Well-Definedness & Vertex-Transitivity Theorem:** Left multiplication on right cosets $G/H$ preserves the directed relation $Hx \to Hy \iff y x^{-1} \in H S H$, proving vertex-transitivity and uniform out-degree $|H S H| / |H|$!
  3. **Exact Directed Moore Bound:** Proving $n \le 1 + d + d^2 + \dots + d^D$ for any directed graph of maximum out-degree $d$ and diameter $D$ (and exact equality obstruction for $d \ge 2, D \ge 2$!).

## Verification, Honesty & Hygiene Standards
- **Zero-Shared-Code Independent Verifier:** Write `verify_wave2_interconnects_exact.py` and `run_r4_all.py` using Python standard library only (`int`, `fractions.Fraction`, `json`, `hashlib`), checking EVERY single `N1` witness from scratch:
  1. Exact degree regularity (every vertex has exact out-degree & in-degree $d$, zero self-loops, zero parallel arcs).
  2. Exact all-pairs BFS diameter $D$ (and exact rational average hop count, exact directed/undirected girth $g$).
  3. Exact **vertex-transitivity check**: independently verify every supplied automorphism permutation is a bijection preserving the exact adjacency relation AND that the subgroup they generate acts transitively on all $n$ vertices (orbit size $= n$)!
  4. Exact bisection/expansion/Sturm checks where claimed.
- **Strict 3x R4 Parity:** Run `run_r4_all.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, confirming byte-identical receipts and **ZERO bare `assert` statements** anywhere!
- **Adversarial Mutation Suite:** Reject 100% of dropped arcs, added self-loops, broken vertex-transitivity permutations (non-automorphisms or non-transitive subgroups), inflated diameter claims, and invalid girth claims across all 3 R4 modes.
- **No `.zip` archives or compiled binaries in results:** Store witnesses cleanly as compact JSON/CSV under `results/` with a verified `SHA256SUMS` manifest.
- **Honest Novelty & Clean Prose:** Tag `N1` ONLY for strict improvements over the live retrieved Combinatorics Wiki / House of Graphs tables (citing exact URL, retrieved baseline value, and UTC date — never claiming worldwide priority or optimality). Zero internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), zero `/home/<user>` paths, zero model/vendor/CLI names, zero em dashes (`—`).

## Deliverables (in current working directory)
1. `DOOR74_DEGREE_DIAMETER_CAGES_WAVE2_REPORT.md` — concise, publication-grade summary with complete live comparator table, every new `N1` record + group/coset construction + exact metrics, cage & obstruction audit, mutation audit, and Lean index.
2. `run_r4_all.py`, `verify_wave2_interconnects_exact.py`, `R4.txt`, `SHA256SUMS`.
3. `results/` containing every verified graph/digraph witness, automorphism generators, and routing/cut receipts.
4. `CayleySchreierInterconnects.lean` (pure-`Init` Lean `4.37.1`).
