# Grand Quantum Hardware Breakthrough Brief: Circuit-First Co-Design to Beat IBM's Gross Code [[144,12,12]] (d_circ=10, depth=7, thickness=2) on Exact Circuit-Level Fault Distance, Bilayer Routing & Logical Error Rate

## Context & Prior Breakthrough
Our prior fault-tolerant circuit study (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door71_fault_tolerant_qldpc_circuits/`, READ-ONLY — NEVER modify!) just established:
1. Our `[[132, 2, 14]]` ($w=5$) code achieves **CNOT depth `5`**, **exact $d_X^{\text{circ}} = d_Z^{\text{circ}} = 12$**, **bilayer planar thickness `2`**, and **`106×` lower block error rate (`17.7×` lower per-logical-qubit error rate)** than IBM's *Nature* 2024 Gross code `[[144, 12, 12]]` (`depth=7, d_circ=10, thickness=2`) at $p = 0.005$ (`1` vs `106` failures in `131,072` shots)!
2. Our `[[144, 18, 10]]` ($w=6$) code encodes **50% more logical qubits** than Gross on `2` planar layers in `6` CNOT layers (`d_circ = 8`), AND proved an exact boundary-hook obstruction showing no `6`-layer schedule on `[[144, 18, 10]]` can exceed $d_{\text{circ}} = 9$ (and no `5`-layer schedule on `[[132, 2, 14]]` can reach `14`).

**NOW FOR THE GRAND SLAM CIVILIZATIONAL TARGET:**
Write all new code, codes, schedules, embeddings, benchmarks, proofs, and reports strictly inside your current working directory (`door76_beat_gross_circuit_codesign/`).

## Three High-Impact Pillars

### Pillar A — Depth+1 Relaxation of Our Existing Headline Codes (`[[144, 18, 10]]` at Depth 7; `[[132, 2, 14]]` at Depth 6; `[[160, 32, 10]]` at Depth 8; `[[150, 30, 11]]` at Depth 9)
1. **Does Adding ONE Idle Tick Unlock Full Distance Preservation?**
   - Our `door71` impossibility theorems strictly applied to *minimum* depth (`6` for `[[144,18,10]]`, `5` for `[[132,2,14]]`). IBM's Gross code itself uses **depth `7` (`w + 1`)** specifically to dodge depth-6 hooks!
   - Test **depth `7` schedules** on `[[144, 18, 10]]` ($w=6$) and **depth `6` schedules** on `[[132, 2, 14]]` ($w=5$), plus **depth `8`** on `[[160, 32, 10]]` and **depth `7`** on `[[140, 20, 9]]`, computing **EXACT $d_X^{\text{circ}}, d_Z^{\text{circ}}$**!
   - **Check:** Can `[[144, 18, 10]]` hit **$d_{\text{circ}} = 10$ at depth `7`** (matching IBM Gross's exact depth `7`, thickness `2`, and $d_{\text{circ}} = 10$, while encoding **50% more logical qubits: `18` vs `12`**, with fewer ancillas and fewer CNOTs!!)? Can `[[132, 2, 14]]` hit **$d_{\text{circ}} = 14$ (or `13`) at depth `6`** (still shallower than Gross's depth `7`!)? If an obstruction still holds at depth `w+1`, prove it rigorously!

### Pillar B — Circuit-First Bilayer Co-Design: Hunting a Brand-New `n <= 180, w = 6, thickness = 2, depth <= 7` CSS qLDPC Code That Strictly Beats IBM Gross `[[144, 12, 12]]` ($d_{\text{circ}} = 10$) on BOTH High Rate ($k \ge 12$) AND Circuit Distance ($d_{\text{circ}} \ge 11$ or $12$) AND Per-Qubit Logical Error Rate!
1. **Algebraic Family Sweep Built for Thickness `2` + Depth `<= 7` + Hook Immunity:**
   - Why do bivariate bicycle (BB) codes (`A = x^a + y^b + y^c`, `B = y^d + x^e + x^f` on $\mathbb{Z}_\ell \times \mathbb{Z}_m$), generalized bicycle (GB) codes, and 2-block / dihedral / metacyclic lifted-product codes naturally achieve **exact planar thickness `2`**? Because splitting $A + B$ into $(A_{\text{2-term}}, B_{\text{1-term}})$ and $(A_{\text{1-term}}, B_{\text{2-term}})$ produces degree-3 torus-embedded subgraphs!
   - Build a blazing-fast C++17 **Circuit-First Bilayer Co-Design Engine** sweeping:
     1. **Bivariate Bicycle & Twisted-Torus / Quasi-Abelian / Dihedral 2-Block Group Algebra Codes** with $n = 2\ell m \in [96, 180]$, $w = 6$ (AND $w = 5$ high-distance / $w = 6$ high-rate): e.g., `n = 108, 120, 126, 128, 132, 140, 144, 150, 156, 160, 162, 168, 176, 180`, including **non-standard polynomials** (mixed `x^a y^b` monomials, generalized toric twists `x^\ell = y^t` — Liang–Yoder–Kovalev twisted BB codes — and non-Abelian dihedral/semidirect 2-block group algebras!).
     2. **Filter directly on EXACT `(n, k, d)` AND EXACT `d_circ` at `depth <= 7` AND EXACT planar thickness `2`!**
   - **Target Pareto-Dominating Hardware Champions:**
     - **Target 1 (`n <= 144, w = 6, depth <= 7, thickness = 2`):** Beat IBM Gross (`[[144, 12, 12]]`, $d_{\text{circ}} = 10$) by achieving EITHER (a) **`k >= 12` and `d_circ >= 11` or `12`** at $n \le 144$, OR (b) **`n < 144`, `k >= 12`, `d_circ >= 10`**, OR (c) **`k >= 14..18`, `d_circ >= 10`** at $n \le 144, \text{depth} \le 7, \theta = 2$!
     - **Target 2 (`n <= 180, w = 6, depth <= 7, thickness = 2`):** Beat Gross's `d_circ = 10` at high logical qubit count (`k >= 12..24`, **`d_circ >= 12..14`** at `depth <= 7`, `thickness = 2`!) — compare also against IBM's `[[288, 12, 18]]` Two-Gross code!
     - **Target 3 (Ultra-Low-Weight `w = 5, depth <= 6, thickness = 2`):** Push beyond `[[132, 2, 14]]` ($d_{\text{circ}} = 12$) to find `w = 5, thickness = 2, depth <= 6` codes with higher $k \ge 4..8$ and $d_{\text{circ}} \ge 10..12$!
   - Also check every newly discovered code against the live `unitaryfoundation/qldpc-challenge` frontier (`main` + open PRs if reachable, recording exact SHA/date) so any brand-new code-distance Pareto winner is flagged cleanly for immediate upstream submission too!
2. **Preregistered Multi-Cycle (AND Single-Cycle) Circuit-Level Depolarizing BP+OSD Benchmark Head-to-Head vs. IBM Gross `[[144, 12, 12]]`:**
   - Run matched deterministic C++17 circuit-level depolarizing simulations (`p \in \{10^{-3}, 2\times 10^{-3}, 3\times 10^{-3}, 5\times 10^{-3}\}`, `>= 131,072` shots per cell, **BOTH single-cycle AND `d`-cycle / multi-round memory with measurement errors** if feasible within CPU budget!) with Wilson 95% CIs, comparing our top co-designed champions head-to-head against IBM Gross `[[144, 12, 12]]` on **raw block error rate, per-logical-qubit error rate, gate count, ancilla count, CNOT depth, and bilayer planar thickness**!

### Pillar C — Pure-`Init` Lean `4.37.1` Formalization `BilayerCircuitCoDesign.lean`
- Self-contained pure-`Init` Lean `4.37.1` module (`0 sorry`, `0 axiom`, `0 native_decide`, `0 Mathlib`; compile cleanly if feasible or mark `uncompiled_source` honestly).
- Formalize:
  1. Exact **2-Block Group-Algebra CSS Commutation Theorem** ($H_X = [A \mid B]$, $H_Z = [B^T \mid A^T]$ satisfies $H_X H_Z^T = 0$ over $\mathbb{F}_2$ whenever $A B = B A$, including twisted toric quotients $\mathbb{F}_2[x,y]/(x^\ell - y^t, y^m - 1)$!).
  2. Exact **Torus-Splitting Bilayer Thickness-2 Decomposition** theorem (proving every weight-6 2-block code whose $A, B$ split into two cycle/matching subgraphs of degree $\le 3$ admits an edge-disjoint 2-layer decomposition with exact Euler characteristic bound).
  3. Exact **Multi-Cycle Detector Independence & Distance Preservation Bound** when an extra idle tick breaks every weight-2 boundary hook!

## Verification, Honesty & Hygiene Standards
- **Zero-Shared-Code Independent Verifier:** Write `verify_codesign_exact.py` and `run_r4_all.py` (Python standard library only, zero floats in exact verification) independently certifying from scratch:
  1. Exact CSS orthogonality, $[n, k, d_X, d_Z]$, and row/column weights.
  2. Exact schedule validity, depth, commutation, DEM, and exact circuit distances $d_X^{\text{circ}}, d_Z^{\text{circ}}$ (both upper-bound witness AND certified lower bound / optimality proof!).
  3. Exact combinatorial planar rotation systems verifying $V - E + F = 2c$ for EVERY thickness-2 layer!
  4. Exact replay/checksum verification of all preregistered benchmark results.
- **Strict 3x R4 Parity:** `-I -B`, `-I -O -B`, `-I -B -W error` byte-identical, `0` bare `assert`s, adversarial mutation suite rejecting 100% of broken schedules/witnesses/rotation systems across all 3 modes.
- **No `.zip` archives or compiled binaries in results:** Clean JSON/CSV/SVG/markdown + `SHA256SUMS`.
- **Honest Novelty & Clean Prose:** Explicitly compare against IBM Gross (`Bravyi et al., Nature 2024`) and Liang–Yoder–Kovalev twisted BB codes (`arXiv:2502...` / literature if located); clearly separate `N1` wins from `N0` baselines and `OBSTRUCTION`s. Zero internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), zero `/home/<user>` paths, zero model/vendor/CLI names, zero em dashes (`—`).

## Deliverables (in current working directory)
1. `DOOR76_BEAT_GROSS_CODESIGN_REPORT.md` — publication-grade report with complete head-to-head table vs. IBM Gross `[[144, 12, 12]]`, depth+1 results on our existing codes, every new co-designed bilayer champion, exact $d_{\text{circ}}$ certificates, planar embeddings, BP+OSD benchmark curves, mutation audit, and Lean theorem index.
2. `run_r4_all.py`, `verify_codesign_exact.py`, `R4.txt`, `SHA256SUMS`.
3. `results/` containing codes, schedules, exact $d_{\text{circ}}$ witnesses, planar rotation systems, and benchmark CSV/SVG.
4. `BilayerCircuitCoDesign.lean` (pure-`Init` Lean `4.37.1`).
