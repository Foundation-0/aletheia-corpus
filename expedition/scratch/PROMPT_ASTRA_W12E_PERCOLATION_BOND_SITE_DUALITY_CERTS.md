# Build & Self-Publish `Foundation-0/percolation-bond-site-duality-certs` (Exact Square/Triangular/Hexagonal Bond-Site Critical Thresholds, Planar Self-Duality p_c=1/2, Star-Triangle Transformation, Russo-FKG Inequalities & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/percolation-bond-site-duality-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/percolation-bond-site-duality-certs`.

## Mathematical & Statistical-Physics Core (Zero-Shared-Code Exact Rational/Integer Certificates + Obstructions)
Establish exact `int` / `fractions.Fraction` algebraic-combinatorial certificates and obstructions for **Lattice Percolation Theory, Planar Bond Self-Duality ($p_c(\mathbb{Z}^2) = 1/2$), Star–Triangle ($Y$–$\Delta$) Exact Thresholds, FKG/BK Correlation Inequalities, and Russo's Pivotal Formula**:
1. **Exact Planar Bond Self-Duality ($p_c(\mathbb{Z}^2_{\text{bond}}) = 1/2$), Finite-Box Crossing Symmetry $P_{1/2}(R_{n,n+1}) = 1/2$ & Exact Percolation Polynomials:**
   - For finite $n \times (n+1)$ dual self-dual Reynolds/sponge rectangles ($n = 1, 2, 3, 4$, up to $24$ bonds!) on $\mathbb{Z}^2$:
     - Compute the **exact crossing probability polynomial** $f_n(p) = \sum_{k=0}^{|E|} c_k p^k (1 - p)^{|E| - k} \in \mathbb{Z}[p]$ by **exhaustive enumeration of ALL $2^{|E|}$ bond configurations** (verified independently via union-find AND BFS traversal!):
     - Certify **exact planar self-duality complementarity** for EVERY $p \in \mathbb{Q}$:
       $$f_n(p) + f_n(1 - p) \equiv 1 \quad \Longrightarrow \quad f_n\!\left(\tfrac{1}{2}\right) = \frac{1}{2} \quad \text{EXACTLY for ALL } n!$$
       (`0` polynomial coefficient residual!) — proving constructively that EVERY configuration has EITHER a primal left-to-right open crossing OR a dual top-to-bottom closed crossing, **never both and never neither**!
     - Certify **exact Russo's formula** on ALL exact crossing polynomials:
       $$\frac{d}{dp} f_n(p) = \sum_{e \in E} P_p(e \text{ is pivotal for crossing})$$
       verified symbolically in $\mathbb{Q}[p]$ against direct exhaustive pivotal-edge enumeration (`0` coefficient residual!), proving strict monotonicity $f_n'(p) > 0$ on $(0, 1)$ and exact sharp-threshold amplification ($f_n'(1/2) > 1$ growing strictly with $n$!).
2. **Exact Star–Triangle ($Y$–$\Delta$) Triangular & Hexagonal Bond Thresholds ($p_c^{\triangle} = 2\sin(\pi/18)$, $p_c^{\mathrm{hex}} = 1 - 2\sin(\pi/18)$) & Exact 1D/Bethe-Tree Thresholds:**
   - Certify the **exact Sykes–Essam Star–Triangle algebraic criticality cubic** in $\mathbb{Z}[p]$:
     - On a triangular star $Y$ vs triangle $\Delta$, equate all three terminal-connectivity probabilities (`all 3 connected`, `exactly 2 connected`, `none connected`) between $\Delta(p)$ and $Y(q)$ under exact duality $q = 1 - p$: prove the exact polynomial identity reduces to:
       $$p^3 - 3 p + 1 = 0 \quad (\text{triangular bond } p_c^{\triangle} \approx 0.3472963553\dots)$$
       and dual hexagonal bond $q = 1 - p$ satisfies $q^3 - 3 q^2 + 1 = 0$ ($p_c^{\mathrm{hex}} = 1 - p_c^{\triangle} \approx 0.6527036447\dots$)!
     - Certify **exact rational Sturm/sign-change isolation brackets** of width $< 10^{-15}$ for $p_c^{\triangle} \in (0, 1)$ and exact sum $p_c^{\triangle} + p_c^{\mathrm{hex}} = 1$ (`0` residual!) + verify exact algebraic identity $8 \sin^3(\pi/18) - 6\sin(\pi/18) + 1 = 0$ from triple-angle formula $\sin(3\theta) = 3\sin\theta - 4\sin^3\theta = \sin(\pi/6) = 1/2$!
   - Certify exact **Bethe-lattice ($z$-regular tree) critical threshold** $p_c(T_z) = \frac{1}{z - 1}$ (`1, 1/2, 1/3, 1/4, 1/5` for $z = 2, 3, 4, 5, 6$) via exact Galton–Watson extinction fixed-point polynomial $q = (1 - p + p q)^{z - 1}$ (exact rational root $q < 1 \iff p > \frac{1}{z-1}$, exact 1D obstruction $z = 2 \implies p_c = 1$!).
   - Certify exact **Harris–FKG Positive Association Inequality** $P_p(A \cap B) \ge P_p(A) P_p(B)$ for ALL pairs of increasing graph events (left-right crossing, top-bottom crossing, corner-to-corner connectivity) AND exact **van den Berg–Kesten (BK) Disjoint-Occurrence Inequality** $P_p(A \circ B) \le P_p(A) P_p(B)$ verified exhaustively over finite lattices (`0` violations across all rational $p \in (0, 1)$!).
3. **Exact 1D Non-Percolation Obstruction ($p_c(\mathbb{Z}) = 1$), Site-vs-Bond Strict Inequality $p_c^{\mathrm{bond}} \le p_c^{\mathrm{site}}$ & Non-Increasing-Event FKG Counterexample:**
   - **1D Percolation Impossibility Obstruction:** Prove constructively that on $\mathbb{Z}$ for EVERY rational $p \in (0, 1)$ and any $\varepsilon > 0$, the probability of crossing length $L$ is $p^L \to 0$ (explicit exact $L$ where $p^L < \varepsilon$), so NO infinite cluster exists for any $p < 1$!
   - **Site-to-Bond Strict Domination ($p_c^{\mathrm{bond}} \le p_c^{\mathrm{site}}$):** Certify on finite graphs (`K_4`, `2×3` grid, `3×3` grid) that exact site crossing polynomial $f^{\mathrm{site}}(p)$ is strictly dominated by bond crossing polynomial $f^{\mathrm{bond}}(p)$ (`f^{\mathrm{bond}}(p) > f^{\mathrm{site}}(p)` for all $p \in (0, 1)$!) — matching Hammersley's universal theorem $p_c^{\mathrm{bond}}(G) \le p_c^{\mathrm{site}}(G)$!
   - **Non-Monotone FKG Failure & Binary32 High-$L$ Underflow Witness:** Exhibit an explicit non-increasing event pair (exact edge-count parity / non-monotone event) where $P_p(A \cap B) < P_p(A) P_p(B)$ (proving FKG monotonicity hypotheses are indispensable!), plus a `binary32` witness where $(1 - 10^{-8})^{100}$ loses precision while exact rational Bernstein evaluation remains exact!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `uint64_t` bit-parallel batched planar primal-vs-dual crossing exclusivity verification (`primal_cross XOR dual_cross == 1` across ALL $2^{|E|}$ configurations of $2 \times 3$ and $3 \times 4$ self-dual grids!) (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Bernstein/polynomial crossing duality $f_n(p) + f_n(1 - p) == 1$ and FKG/BK cross-multiplied inequality verification (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/percolation-bond-site-duality-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/percolation-bond-site-duality-certs` (`gh repo create Foundation-0/percolation-bond-site-duality-certs --public --description "Exact rational bond-site percolation polynomials, planar self-duality p_c=1/2, Russo pivotal formula, Star-Triangle cubic thresholds, FKG/BK inequalities, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W12E_PERCOLATION_BOND_SITE_DUALITY_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
