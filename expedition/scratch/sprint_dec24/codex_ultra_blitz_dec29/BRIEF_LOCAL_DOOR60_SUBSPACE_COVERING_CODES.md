# Door 60 — Exact Subspace (Grassmannian Network) Codes A_q(n, d; k) & Binary/Ternary Covering Codes K_q(n, R) Record Blitz

## Mission & Civilizational Payoff
Following our breakthroughs across linear codes (`15,655` reductions, `253` exact optimal codes) and constant-weight/permutation codes (`18` `N1` records including `A(33,10,7) <= 134` and `M(19,17) >= 494`), attack the **two remaining flagship discrete coding frontiers**:

### Pillar A: Constant-Dimension Subspace Codes $A_q(n, d; k)$ on $\mathcal{G}_q(n, k)$ (Random Linear Network Coding)
- Subspace codes are the mathematical foundation of error-resilient random linear network coding (Kötter-Kschischang) for satellite, mesh, and distributed storage networks.
- Authoritative benchmark table: Heinlein-Kiermaier-Kurz-Wassermann (`subspacecodes.uni-bayreuth.de` — fetch live tables/bounds for $q \in \{2, 3, 4, 5\}$, $n \in [6, 13]$, $k \in \{3, 4\}$, $d \in \{4, 6\}$ so every comparator is pinned and verified!).
- **Exact Upper Bounds (Zero-Float-Trust Exact-Rational Duals):**
  - Exact $q$-Johnson association-scheme Delsarte LP duals (Eberlein / $q$-Krawtchouk polynomials in exact $\mathbb{Q}$!) + exact Johnson/anticode/divisible-code/LMRD tightening (Kiermaier-Kurz divisibility constraints on holes of subspace packings!).
  - Hunt for strict `N1` upper-bound reductions over `subspacecodes.uni-bayreuth.de`!
- **Exact Lower Bounds (C11 Constructive Algebra):**
  - Build fast C11 exact `GF(q)` subspace search using **lifted Gabidulin / MRD codes + Echelon-Ferrers / Linkage / Parallelism / Singer-cycle cyclic-orbit** constructions (exploiting $\mathbb{F}_{q^n}^*$ Singer group orbits and normalizers so `n <= 13, k = 3, 4` searches explode in speed!), verifying exact subspace distance $d_S(U, V) = \dim(U) + \dim(V) - 2\dim(U \cap V) = 2(k - \dim(U \cap V)) \ge d$ for EVERY pair!
  - Hunt for strict `N1` lower-bound records on open entries (e.g., $A_2(8, 4; 4)$ [open `257..289`!], $A_2(9, 4; 3)$, $A_2(9, 4; 4)$, $A_2(10, 4; 3)$, $A_2(10, 6; 4)$, $A_2(11, 6; 4)$, $A_2(12, 4; 4)$, $A_3(7, 4; 3)$, $A_3(8, 4; 3)$, $A_3(8, 4; 4)$, $A_4(7, 4; 3)$!).

### Pillar B: Binary & Ternary Covering Codes $K_2(n, R)$ & Football-Pool $K_3(n, 1)$ (Lossy Compression, Write-Once Memory, Syndrome Decoding)
- Covering codes are the exact geometric dual of error-correcting packing codes: $K_q(n, R)$ is the minimum size of a subset $C \subseteq \mathbb{F}_q^n$ whose Hamming balls of radius $R$ cover all of $\mathbb{F}_q^n$.
- Fetch/pin Kéri's authoritative covering-code tables (`sztaki.hu/~keri/codes/` or published Lobstein/Kéri/Östergård bounds for $K_2(n, R)$ with $n \le 33, R \in \{1, 2, 3, 4\}$ and $K_3(n, 1)$ for $n \le 14$, $K_3(n, 2)$ for $n \le 13$!).
- **Exact Lower Bounds (Zero-Float-Trust Exact-Rational Duals):**
  - Exact rational **van Wee / Zhang / Honkala / Krawtchouk covering LP duals** with exact rational excess/counting inequalities proving $K_q(n, R) \ge L$ with zero float trust!
  - Hunt for strict `N1` lower-bound improvements on open entries!
- **Exact Upper Bounds (C11 Exact Covering Constructors):**
  - Fast bit-parallel C11 constructive search (simulated annealing / tabu / piecewise-constant / quasi-cyclic / coset-covering / amalgamated direct sum) with **100% EXHAUSTIVE verification** that EVERY vector $x \in \mathbb{F}_q^n$ lies within Hamming distance $\le R$ of at least one codeword in $C$!
  - Hunt for strict `N1` upper-bound reductions on open entries (e.g., $K_2(13, 1)$, $K_2(14, 1)$, $K_2(17, 1)$, $K_2(18, 2)$, $K_2(19, 2)$, $K_2(20, 3)$, $K_3(6, 1)$ [famous open football pool `71..73`!], $K_3(7, 1)$ [`156..186`], $K_3(8, 1)$ [`402..486`], $K_3(9, 1)$ [`1060..1341`], $K_3(7, 2)$, $K_3(8, 2)$!).

## Mandatory Verification & Engineering Discipline (`Laws 1-5`, `K-06`)
1. **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`):** Zero GPU usage, zero `lake`/`leanchecker` execution. Keep CPU thread count polite (`<= 6` threads).
2. **Independent Zero-Shared-Code Exact Verifier (`verify_door60_exact.py`):**
   - Independently verifies EVERY subspace code witness (exact `GF(q)` reduced row echelon form, exact rank $k$, exact pairwise intersection dimensions -> exact $d_S \ge d$), EVERY covering code witness (100% exhaustive cover check over all $q^n$ vectors or exact coset-leader cover proof!), and EVERY exact-rational LP/counting lower/upper dual certificate in pure Python `int`/`Fraction`!
   - **Adversarial Mutation Suite (`>= 15` planted faults):** Dropping 1 covering codeword, perturbing a subspace generator row, weakening a dual coefficient -> ALL MUST BE REJECTED!
   - **R4 3-Mode Parity:** `-I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s) -> byte-identical stdout saved to `R4.txt`!
3. **Honest Law-4 Prior-Art Audit (`N0` vs `N1`):** Pin every comparator from live fetched tables/literature (`prior_art/`), verify zero prior-art misses, and classify strictly honestly (`N1` ONLY for verified strict improvements over all located comparators; record `N0` matches/near-misses honestly!).

## Required Deliverables in Working Directory
1. `witnesses/` + `certificates/` (all exact subspace codes, covering codes, and exact-rational dual certificates).
2. `search/` (clean C11 search sources) + `prior_art/` (pinned reference tables).
3. `verify_door60_exact.py` + `R4.txt` (`3/3` byte-identical, `>= 15` adversarial mutations rejected).
4. `SHA256SUMS` (`sha256sum -c SHA256SUMS` `100% OK`) + `STAGING.md`.
5. `DOOR60_SUBSPACE_COVERING_REPORT.md` — concise, rigorous report with exact tables, human-readable proofs for any counting/divisibility bounds, and honest Law-4 tags.
