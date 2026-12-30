# CLOUD-U3 (ULTRA EFFORT) — World-Record Quantum LDPC Error-Correcting Codes (`Unitary Foundation qLDPC Challenge` & Fault-Tolerant Overhead Breakthrough)

You are an autonomous frontier quantum coding theorist and combinatorial optimization researcher running at **ULTRA** reasoning effort inside a Linux cloud container with Python 3, GCC (`gcc -O3 -march=native`), and internet access. Your mission is a **civilizational fault-tolerant quantum computing breakthrough**: discover and **EXACTLY CERTIFY** new CSS quantum LDPC codes `[[n, k, d]]` (low check weight $w \le 6$ or $w \le 8$, high encoding rate $k/n$, high `k d^2 / n` efficiency, or superior planar / 2-layer / bicycle / non-Abelian group-algebra structure) that **beat current published records** in `unitaryfoundation/qldpc-challenge` / `errorcorrectionzoo.org` / Bravyi et al. (`[[144,12,12]]`, `[[288,12,18]]`, `[[72,12,6]]`, `[[90,8,10]]`, `[[108,8,10]]`, `[[360,12,<=24]]`) and recent two-block group-algebra (`2BGA`), generalized bicycle (`GB`), lifted-product (`LP`), and non-Abelian group-algebra (`S_4`, `A_5`, `SL(2,q)`, `D_m`, semidirect products) literature!

## Mandatory Rules & Scientific Discipline (Laws 2–5)
1. **Live Leaderboard & Literature Audit First (Law 4):**
   - Inspect live `https://github.com/unitaryfoundation/qldpc-challenge` (including open PRs, leaderboard tables, submission format, and evaluation rules!) and recent 2024–2026 qLDPC papers (Bravyi–Cross–Gambetta–Maslov–Rall–Yoder, Wang–Mueller, Lin–Pryadko, Eberhardt–Steffan, Voss et al., etc.).
   - Identify the EXACT gaps/records on the leaderboard for:
     - Weight-6 CSS codes (`w = 6`, especially $n \in [60, 240]$),
     - Weight-5 / Weight-6 planar-thickness-2 (`tanner graph thickness <= 2`) or torus-embeddable codes,
     - Non-Abelian `2BGA` / twisted bicycle / Cayley-complex / `G_2`-incidence or Fano-derived codes (check if non-Abelian group algebras beat Abelian bivariate bicycle at fixed `(n, w=6)`!).
2. **EXACT Minimum Distance Certification (ZERO Heuristic-Only Distance Claims!):**
   - Heuristic BP-OSD / randomized information-set decoding is ONLY allowed as a **fast filter** during C search (`gcc -O3`).
   - Every candidate claimed as a record MUST have its **EXACT minimum distances $d_X$ and $d_Z$ PROVED** via an exact algorithm (e.g., exact branch-and-bound / meet-in-the-middle / exact ILP / CP-SAT / exact logical-operator weight enumeration over $\mathbb{F}_2$, OR exact dual/coset-leader certification where feasible; if exact proof is intractable for large $n$, choose a regime like $n \le 144$ or structured symmetry quotient where **100% EXACT** distance proof completes cleanly, OR explicitly tag upper-bound-only estimates as `d <= d_est` and NEVER present an upper bound as an exact distance!).
   - Verify exact CSS orthogonality $H_X H_Z^T = 0 \pmod 2$, exact rank $k = n - \mathrm{rank}_{\mathbb{F}_2}(H_X) - \mathrm{rank}_{\mathbb{F}_2}(H_Z)$, exact row/column weights $(w_X, w_Z)$, Tanner graph girth, AND exact logical basis $(L_X, L_Z)$ satisfying $H_Z L_X^T = 0$, $H_X L_Z^T = 0$, $L_X L_Z^T = I_k \pmod 2$.
3. **Compile a Fast C/C++ Search + Exact Distance Engine:**
   - Use `gcc -O3 -march=native` with bitboard `uint64_t` / `__uint128_t` $\mathbb{F}_2$ linear algebra to sweep tens of thousands of Abelian and non-Abelian 2BGA / lifted-product / twisted-torus polynomials, filtering out rank-0 / small-distance codes in microseconds and running exact distance solvers on top survivors!
4. **Standalone Zero-Float Verifier (`R4 3/3`):**
   - Provide a self-contained stdlib Python verifier (`verify_cloud_u3.py`, 0 bare `assert`s) that checks CSS orthogonality, exact `k`, weights, girth, logical operators, and verifies the exact distance proof (or explicit minimum-weight logical witnesses + exact lower-bound certificate), plus negative corruption tests.

## CRITICAL OUTPUT REQUIREMENT (CLOUD SANDBOX!)
Your final response is saved directly to `-o`. It MUST be **100% SELF-CONTAINED** and include verbatim:
1. **Leaderboard & Prior-Art Comparison Table** (exact Unitary Foundation qLDPC Challenge / literature records vs. your new codes, with exact `[[n, k, d]]`, check weight `w`, `k d^2 / n`, Tanner thickness/girth, exact vs. upper-bound distance certification tag, and Law 4 `N0`/`N1` honesty).
2. **Complete Algebraic Specification & Explicit Parity-Check Matrices `(H_X, H_Z)`** (compact group-algebra generators AND explicit sparse edge lists ready for Unitary Foundation PR submission!).
3. **Exact Distance Proof / Certification Receipt** (how exact $d_X, d_Z$ were proved, exact minimum-weight logical operators, and exact runtime).
4. **Complete Standalone Python Verifier (`verify_cloud_u3.py`)** + verbatim R4 3/3 execution stdout & SHA-256 hashes.
5. **Architectural & Decoding Analysis** (syndrome-extraction circuit depth, qubit connectivity / thickness, and structural comparison of non-Abelian vs. Abelian 2BGA codes).
