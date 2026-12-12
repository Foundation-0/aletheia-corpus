# Build & Self-Publish `Foundation-0/homotopy-persistent-homology-certs` (Exact Simplicial Homology, Persistent Barcodes, $\mathbb{F}_2$-vs-$\mathbb{Q}$ Torsion Obstructions & AVX-512F XOR Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/homotopy-persistent-homology-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/homotopy-persistent-homology-certs`.

## Mathematical Core (Zero-Shared-Code Exact $\mathbb{F}_2$ / $\mathbb{F}_3$ / $\mathbb{Q}$ Algebraic Topology Certificates + Obstructions)
Establish exact, denominator-free / rational algebraic certificates and topological obstructions for **simplicial homology and persistent homology**:
1. **Exact Chain-Complex & Boundary-Squared-Zero Certificates ($\partial_{k-1}\partial_k = 0$):**
   - For concrete triangulated complexes — circle $S^1$, hollow tetrahedron $S^2$, torus $T^2$ (minimal 7-vertex Möbius triangulation!), **real projective plane $\mathbb{R}P^2$ (minimal 6-vertex hemi-icosahedron triangulation!)**, **Klein bottle**, Möbius strip, dunce hat, and multi-scale simplicial filtrations — construct explicit oriented boundary matrices $\partial_1, \partial_2$ over $\mathbb{Z}$ and certify exact identity $\partial_1 \partial_2 = 0$ over $\mathbb{Z}$, $\mathbb{F}_2$, $\mathbb{F}_3$, and $\mathbb{Q}$!
   - Certify exact **Betti numbers** $\beta_k(K; \mathbb{F}) = \dim \ker \partial_k - \dim \operatorname{im} \partial_{k+1}$ via exact Gaussian/Smith reduction (ZERO floating-point SVD!) AND exact **Euler–Poincaré identity**:
     $$\chi(K) = \sum_{k} (-1)^k |K_k| = \sum_{k} (-1)^k \beta_k(K; \mathbb{F})$$
     verified across every coefficient field!
2. **Exact $\mathbb{F}_2$-vs-$\mathbb{F}_3$/$\mathbb{Q}$ Torsion Discrepancy Obstruction (Universal Coefficient Theorem Witness):**
   - Prove constructively on the 6-vertex triangulation of $\mathbb{R}P^2$ and the Klein bottle that:
     - Over $\mathbb{F}_2$: $\beta(\mathbb{R}P^2; \mathbb{F}_2) = (1, 1, 1)$ (total Betti sum 3, $\chi = 1 - 1 + 1 = 1$),
     - Over $\mathbb{F}_3$ and $\mathbb{Q}$: $\beta(\mathbb{R}P^2; \mathbb{Q}) = (1, 0, 0)$ (exact $\mathbb{Z}/2\mathbb{Z}$ torsion in $H_1$ invisible to $\mathbb{Q}$ yet surfacing as extra $\beta_1$ and $\beta_2$ over $\mathbb{F}_2$, still preserving $\chi = 1$!).
   - Certify the exact **Smith Normal Form invariant factor `2`** in $\partial_2(\mathbb{R}P^2)$ over $\mathbb{Z}$ and $\partial_2(\text{Klein})$ over $\mathbb{Z}$, proving why $\mathbb{F}_2$-only persistent homology conflates torsion cycles with free homology generators!
3. **Exact Persistent Homology Reduction, Elder Rule & Stability Certificates:**
   - Implement exact standard column reduction (`R = D V`, `low(R)` distinct nonzero pivot invariant) over $\mathbb{F}_2$ and $\mathbb{F}_3$ for Vietoris–Rips and lower-star filtrations!
   - Certify exact birth–death barcode pairing, exact **Euler characteristic curve identity** $\chi(K_t) = \sum_{[b,d) \ni t} (-1)^{\dim}$ at every filtration threshold $t$, exact **interleaving / bottleneck stability** on perturbed exact rational distance matrices, and exact **binary32 filtration-tie / ordering-flip obstruction** where IEEE-754 rounding swaps two nearly equal squared edge lengths $d_{ij}^2$ and flips which 0-cycle dies (violating the Elder Rule unless exact rational squared distances are compared!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact bit-packed $\mathbb{F}_2$ (`uint64_t` word-striped) boundary-matrix column XOR reduction (`col_j ^= col_i`) and pivot (`low(col)`) extraction for persistent homology reductions (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` integer boundary-squared-zero ($\partial_1 \partial_2 = 0$) verification across batched simplicial complexes (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/homotopy-persistent-homology-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/homotopy-persistent-homology-certs` (`gh repo create Foundation-0/homotopy-persistent-homology-certs --public --description "Exact F2/F3/Q simplicial homology, persistent barcode, torsion obstruction, and AVX-512F XOR reduction certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8G_HOMOTOPY_PERSISTENT_HOMOLOGY_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
