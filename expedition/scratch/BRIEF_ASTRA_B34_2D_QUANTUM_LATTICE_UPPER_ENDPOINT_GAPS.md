VALUE_GATE_CATEGORY: FRONTIER_OPEN_PROBLEM
TANGIBLE_DELIVERABLE: One clean, CI-green PR on Foundation-0/point-charges (branch feat/2d-lattice-upper-endpoint-gaps, independent of PR #36) delivering (1) exact-Q SOS / LDL rational certificates and minimal dual obstructions extending the upper-spectral-endpoint quadratic operator (M_loc I - H_loc) H_loc >= 0 to 2D frustration-free quantum lattices (2D square LxL patches, 2D honeycomb/hexagonal clusters relevant to 2D spin-3/2 AKLT, 2D triangular patches, and open-boundary 1D chains), rigorously benchmarking against 2D Knabe, Gosset-Mozgunov, and Lemm-Mozgunov finite-size gap thresholds, and (2) an exact bare-form transfer of the upper-endpoint local-to-global spectral gap inequality to classical weighted/signed graph Laplacians and local-patch Cayley expanders, verified with zero-float fractions.Fraction oracles and a strict C11/GMP engine.
WHY_FRONTIER_ULTRA: Extending finite-size local-to-global spectral gap criteria from 1D rings to 2D square, honeycomb, and triangular lattices (including the exact geometry of the 2D AKLT spectral-gap problem) while proving exact rational sum-of-squares certificates AND matching dual obstructions showing sharpness within each patch-square class requires frontier mathematical-physics synthesis and exact algebraic duality over Q.
ANTI_ROTE_CONFIRMATION: Zero rote formalization or textbook restatement; every 2D lattice threshold (square, honeycomb, triangular, open-1D) and graph-Laplacian transfer is newly derived, independently verified in zero-float exact rational arithmetic with explicit rational Gram/LDL factors and matching minimal dual obstructions, plus cycle-counted C11/GMP computation.

# Astra Ultra Build 34 (Frontier Mathematical Physics — `SOP-22` Depth-2 Unlock of `B31`): 2D Quantum Lattice Spectral Gaps & Graph-Laplacian Transfer via Upper-Spectral-Endpoint Quadratic Inequalities

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/point-charges-2d-quantum-gaps`
**Git Branch:** `feat/2d-lattice-upper-endpoint-gaps` (clean worktree off `origin/main` of `Foundation-0/point-charges`, completely independent of `studies/split_gauge/` in PR #36 — place all new work under `studies/lattice_spectral_gaps/` so there are zero merge conflicts!)
**Receipt Path (REQUIRED):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B34_2D_QUANTUM_LATTICE_UPPER_ENDPOINT_GAPS_DEC12.md`

## Scientific Context & Objective
In a recent 1D periodic projector-ring breakthrough, retaining the **upper local spectral endpoint** (`0 <= H_loc <= M_loc I`, yielding the exact quadratic operator correction `(M_loc I - H_loc) H_loc >= 0` alongside the standard lower-gap bound `(H_loc - gamma_loc I) H_loc >= 0`) strictly improved the classic Gosset–Mozgunov (2016) finite-size gap threshold $\frac{6}{n(n+1)}$ to the closed-form rational bound:
$$\gamma_n^{\mathrm{crit}} = \frac{k - 1/k}{A - 1} \qquad \bigl(k = n-1,\; A = n(n^2-1)/6\bigr)$$
strictly tighter for every $n > 3$ (`8/27`, `15/76`, `12/85`, `7/66`), with exact dual obstructions certifying sharpness inside the local-square class!

This build pulls that discovery to **2D quantum lattices, open boundaries, and classical spectral graph theory**:

### Part 1 — 2D Frustration-Free Quantum Lattice Gap Criteria (`Square`, `Honeycomb/Hexagonal`, `Triangular`) + Open 1D Chains
Consider frustration-free local projector Hamiltonians $H = \sum_{e \in E} P_e$ ($P_e^2 = P_e = P_e^\dagger$) on infinite / periodic 2D lattices where two edge projectors commute unless they share a vertex ($[P_e, P_{e'}] = 0$ if $e \cap e' = \emptyset$, and $0 \le P_e + P_{e'} \le 2I$, and on any finite patch $\Lambda$ with $m = |E(\Lambda)|$ edges, $0 \le H_\Lambda \le M_\Lambda I$ where $M_\Lambda \le m$, and even tighter chromatic/bipartite upper bounds $M_\Lambda$ may hold if edge-coloring/matching bounds apply!).
1. **Open-Boundary 1D Chains (Breaking Translational Invariance):**
   - On an open 1D chain $H_N = \sum_{i=1}^{N-1} P_{i,i+1}$, boundary projectors have degree 1 instead of 2. Test whether applying the upper-endpoint quadratic term $(k I - H_{n,\ell}) H_{n,\ell}$ together with boundary-adapted weights strictly improves the open-chain Knabe / Lemm–Mozgunov finite-size threshold for $n = 4, 5, 6, 7$, certifying exact rational SOS/LDL witnesses AND matching minimal dual obstructions!
2. **2D Square Lattice (`Z^2`, vertex degree 4):**
   - Formulate the exact local-to-global quadratic projector algebra for $L \times L$ squares / cross-patches / rectangular strips (e.g., $2 \times 2$, $2 \times 3$, $3 \times 3$ patches, and Knabe's 2D square-lattice subsystem families).
   - Compare **three nested classes** in exact $\mathbb{Q}$:
     - (a) Uniform Knabe 2D threshold,
     - (b) Weighted linear/quadratic Gosset–Mozgunov / Lemm–Mozgunov 2D threshold (without upper endpoint), and
     - (c) **Upper-endpoint-corrected quadratic threshold** using $H_\Lambda(M_\Lambda I - H_\Lambda) \ge 0$ (both with trivial $M_\Lambda = |E(\Lambda)|$ AND with tighter exact local spectral upper bounds when computable!).
   - Certify exact rational improved thresholds (if strictly tighter!) AND construct exact finite-dimensional dual moment-matrix obstructions proving sharpness in each patch-square class!
3. **2D Honeycomb / Hexagonal Lattice (Vertex Degree 3 — Exact Geometry of 2D Spin-3/2 AKLT!):**
   - On the honeycomb lattice, every vertex has degree 3 (strictly lower local anticommutator valence than the square lattice!), and natural finite patches are **single hexagons (6 edges)**, **double hexagons / dimers (11 edges)**, **3-hexagon / star clusters (15–18 edges)**, and **Y-star + ring covers**.
   - Compute exact-$\mathbb{Q}$ finite-size gap thresholds on honeycomb patches with and without the upper-endpoint correction $(M_\Lambda I - H_\Lambda) H_\Lambda \ge 0$! Benchmark against standard Knabe / Anshu / Lemm–Mozgunov honeycomb thresholds, and report exact rational gap gains + dual sharpness obstructions!
4. **2D Triangular Lattice (Vertex Degree 6) OR Concrete Hexagonal/Star Spin-Model Verification:**
   - Compute exact-$\mathbb{Q}$ thresholds for small triangular patches (triangles / diamonds / 6-triangle hexagons) AND verify one concrete small-cluster exact-$\mathbb{Q}$ projector model (e.g., explicit frustration-free spin/projector realization on a honeycomb star/hexagon or open AKLT chain!) confirming the certified bound matches exact diagonalization / rational spectrum!

### Part 2 — Bare-Form Cross-Domain Transfer (`Law 5`): Classical Weighted / Signed Graph Laplacians & Local-Patch Expanders
Strip all quantum vocabulary to its bare linear-algebraic operator:
Let $L = \sum_{e \in E} L_e$ be a graph Laplacian (or signed frustration Laplacian $L^\sigma$) decomposed into positive semidefinite edge rank-1 blocks $L_e = w_e b_e b_e^\top$ ($0 \le L_e \le 2 w_e I$), covered by overlapping local patches $\Lambda$ with local algebraic connectivity $\lambda_2(L_\Lambda)$ and local spectral radius $\lambda_{\max}(L_\Lambda) \le M_\Lambda$.
1. Derive the exact classical analogue of the upper-endpoint quadratic local-to-global inequality bounding global $\lambda_2(L)$ (or frustration gap $\lambda_{\min}(L^\sigma)$) purely from local patch spectra $(\lambda_2(L_\Lambda), \lambda_{\max}(L_\Lambda))$!
2. Benchmark on concrete families (cycles, 2D toroidal grids, honeycomb tori, and 3-regular / Cayley expander patches up to $N = 1,000$ vertices) against standard local-to-global additive / Oppenheim / Knabe-style bounds — certifying exact rational inequalities in `fractions.Fraction` AND honestly reporting any regime where the classical rank-1 commuting/non-commuting structure yields a tighter or looser obstruction than quantum projectors!

## Hard Engineering, Resource & Hygiene Constraints
- **Directory & Isolation:** Put all new code, proofs, tests, and data under **`studies/lattice_spectral_gaps/`** (do NOT edit `studies/split_gauge/` or existing core repo files unnecessarily so PR merges cleanly alongside PR #36!).
- **Time & Resource Budget:** Target completion in **15–20 minutes**. CPU-only (`CUDA_VISIBLE_DEVICES=""`), **strictly `< 800 MiB` peak RSS**, `WEIGHTS=0`. Do NOT trigger Mathlib/Lean downloads; focus on bulletproof exact-$\mathbb{Q}$ Python (`fractions.Fraction` + independent rational LDL/Cholesky reconstruction with `0` shared search/verify code!) + strict C11/GMP (`-O3 -Wall -Wextra -Werror`, ASan/UBSan clean).
- **Verification Discipline (R1–R5):** Test Python under `-I -B`, `-I -O -B`, and `-I -B -W error` (zero bare `assert`s in verification logic); run existing repo tests (`tests/test_ia.py`, `verify_arb.py`, etc.) so CI stays 100% green!
- **PR & Writing Discipline:**
  - Commit cleanly on `feat/2d-lattice-upper-endpoint-gaps`, push to `origin`, and open **1 clean PR** on `Foundation-0/point-charges`.
  - Write PR description and docs in clean, direct technical prose (British spelling where natural, dense causal reasoning, zero hype intros, **ZERO internal IDs** like `B31`/`B34`/`LPI-*`/`SOP-*`/`Track S*`/`AUDIT-*`, **ZERO `[REDACTED_SECRET:unix_home_path]` host paths**, **ZERO secrets**).
- **Required Compact Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B34_2D_QUANTUM_LATTICE_UPPER_ENDPOINT_GAPS_DEC12.md` (`<= 35` lines): exact PR URL, commit SHA, exact rational threshold comparison tables for Open 1D, 2D Square, 2D Honeycomb, and 2D Triangular patches (Knabe vs Gosset–Mozgunov/Lemm–Mozgunov vs Upper-Endpoint Corrected + dual obstructions), Part 2 graph-Laplacian transfer results (wins & honest obstructions), C11/GMP throughput/RSS, CI status, and bare-form takeaway.
