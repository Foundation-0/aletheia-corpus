# Build & Self-Publish `Foundation-0/graph-planarity-kuratowski-certs` (Exact Combinatorial Rotation Systems, Euler Genus, Kuratowski $K_5$/$K_{3,3}$ & Petersen Minors, Fritsch Kempe-Chain Obstruction & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/graph-planarity-kuratowski-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/graph-planarity-kuratowski-certs`.

## Mathematical Core (Zero-Shared-Code Exact Combinatorial/Integer Topological Graph Certificates + Obstructions)
Establish exact integer and combinatorial algebraic certificates and formal obstructions for **graph planarity, combinatorial embeddings, graph minors, and Kempe-chain coloring**:
1. **Exact Combinatorial Rotation-System & Euler–Poincaré Genus Certificates:**
   - Represent cellular embeddings of finite graphs via exact half-edge permutation triples $(\sigma, \alpha, \varphi)$ where $\alpha$ is the fixed-point-free edge involution ($\alpha^2 = \mathrm{id}$), $\sigma$ is the cyclic vertex rotation permutation, and $\varphi = \sigma \circ \alpha$ is the exact face-boundary permutation!
   - Certify exact cycle-counts $V = c(\sigma), E = c(\alpha), F = c(\varphi)$ and exact **orientable Euler genus** $2 - 2g = V - E + F$ across all 5 Platonic solids (tetrahedron $K_4$, cube $Q_3$, octahedron, dodecahedron, icosahedron — all $g = 0$!), maximal planar triangulations ($E = 3V - 6$, $2E = 3F$), bipartite planar graphs ($E \le 2V - 4$), AND **exact genus-$1$ toroidal embeddings** of $K_5$, $K_{3,3}$, and $K_7$ (Heawood 7-vertex triangulation of the torus: $V=7, E=21, F=14 \implies V - E + F = 0 \implies g = 1$!).
   - Certify exact **planar geometric dual involution** $(G^*)^* \cong G$ via swapping $(\sigma, \varphi) \mapsto (\varphi^{-1}, \sigma^{-1})$ (exact half-edge permutation identity!) and exact **bipartite-dual $\iff$ Eulerian-primal** certificate!
2. **Exact Kuratowski $K_5$ / $K_{3,3}$ & Wagner Minor Non-Planarity Obstructions:**
   - Certify the exact **planar edge-density obstructions**:
     - $K_5$: $V=5, E=10 > 3(5) - 6 = 9$ (proving non-planarity without any search!),
     - $K_{3,3}$: bipartite (zero odd cycles certified by explicit 2-coloring!), $V=6, E=9 > 2(6) - 4 = 8$ (proving non-planarity!),
   - Certify explicit **Kuratowski subdivision embeddings** (vertex-disjoint branch vertices + internally vertex-disjoint paths!) and explicit **Wagner edge-contraction minor certificates** for:
     - The **Petersen graph** ($V=10, E=15$): certify BOTH an explicit **$K_5$ minor** (5 disjoint connected vertex-pairs contracting to $K_5$) AND an explicit **$K_{3,3}$ subdivision** (proving Petersen has $K_{3,3}$ as a topological minor AND $K_5$ as a Wagner minor, while proving exhaustively that Petersen contains NO $K_5$ subdivision because max degree is $3 < 4$!!),
     - **Hypercube $Q_4$** ($V=16, E=32 > 2(16)-4 = 28$, explicit $K_{3,3}$ subdivision witness!) and **Möbius ladder $M_8$** (explicit $K_{3,3}$ subdivision!).
3. **Exact 5-Coloring & Fritsch 9-Vertex Kempe-Chain Obstruction Certificates:**
   - Certify exact proper 4-colorings on all planar test graphs AND exact **planar 5-coloring Kempe-swap** steps (every planar graph has a vertex of degree $\le 5$ by $2E \le 6V - 12 < 6V$!).
   - Construct the famous **9-vertex Fritsch planar graph** (explicit rotation system certified $g = 0$!) together with an explicit **partial 4-coloring around a degree-5 uncolored vertex** where simultaneous naive Kempe swaps on two non-adjacent neighbor pairs tangle and destroy the Kempe chain separation (exact counterexample to Kempe's 1879 proof, verified constructively!) AND certify a valid sequential 4-coloring restoring feasibility!
   - Include an exact **crossing-number lower-bound certificate** ($cr(G) \ge E - 3V + 6$ and Ajtai–Chvátal–Newborn–Szemerédi crossing lemma witnesses for $K_6, K_7, K_{4,4}$!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact bit-packed 64-vertex adjacency-matrix triangle/square-free check, bipartite 2-colorability, degree-sum / Euler bound check, and batched Kempe 2-color component reachability (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact permutation-composition (`phi[i] = sigma[alpha[i]]`) & cycle-count Euler genus verification across batched rotation systems (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/graph-planarity-kuratowski-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/graph-planarity-kuratowski-certs` (`gh repo create Foundation-0/graph-planarity-kuratowski-certs --public --description "Exact rotation-system, Euler genus, Kuratowski K5/K3,3, Fritsch Kempe-chain obstruction, and AVX-512F graph certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8M_GRAPH_PLANARITY_KURATOWSKI_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
