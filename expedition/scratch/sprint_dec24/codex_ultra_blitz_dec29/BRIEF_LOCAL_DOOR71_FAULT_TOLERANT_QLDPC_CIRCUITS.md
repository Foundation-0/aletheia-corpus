# Frontier Breakthrough Brief: Exact Circuit-Level Fault-Tolerant Syndrome-Extraction Schedules, Exact Circuit Distance d_circ, Planar Bilayer Thickness & Decoding Benchmarks for Record High-Distance CSS qLDPC Codes

## Context & High-Value Target
Our Wave 3 qLDPC discovery run (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door57_qldpc_wave3_high_d/`, READ-ONLY — NEVER modify files there!) just constructed and verified **15 Pareto-advancing high-distance CSS qLDPC codes**, including:
- `[[144, 18, 10]]` (check weight `w = 6` — identical blocklength $n = 144$ and check weight $w = 6$ to IBM's celebrated *Nature* 2024 Gross code `[[144, 12, 12]]`, with **50% more logical qubits**!)
- `[[150, 30, 11]]` ($kd^2/n = 24.20$)
- `[[160, 32, 10]]` ($kd^2/n = 20.00$)
- `[[132, 2, 14]]` (ultra-low check weight `w = 5`, high distance `d = 14`!)
- Plus 11 additional Pareto-frontier codes in `door57_qldpc_wave3_high_d/candidates/`.

In real fault-tolerant quantum hardware (superconducting qubits, neutral atoms, trapped ions), raw code distance $d$ is only half the story: naive CNOT syndrome-extraction schedules create **hook errors** that slash effective **circuit-level fault distance $d_{\text{circ}}$** well below $d$, while non-planar Tanner graphs require excessive routing layers. Your mission is to upgrade our Wave 3 record codes from algebraic parity-check matrices to **exact, hardware-ready, circuit-level fault-tolerant quantum memories** — head-to-head against IBM's `[[144, 12, 12]]` Gross code!

Write all new code, certificates, proofs, and reports strictly inside your current working directory (`door71_fault_tolerant_qldpc_circuits/`).

## Three High-Impact Pillars

### Pillar A — Minimum-Depth Hook-Free Syndrome-Extraction CNOT Schedules & Exact Circuit-Level Distance $d_{\text{circ}}$ Certification
1. **Load Exact Parity-Check Matrices:** Read `door57_qldpc_wave3_high_d/DOOR57_QLDPC_WAVE3_REPORT.md` and `door57_qldpc_wave3_high_d/candidates/` (read-only). Include IBM's exact `[[144, 12, 12]]` Gross code (Bravyi et al., *Nature* 2024: $\ell=12, m=6$, $A = x^3 + y + y^2$, $B = y^3 + x + x^2$, with its published depth-7/8-tick schedule) as a verified `N0` baseline control!
2. **Minimum-Depth Commutation-Safe CNOT Schedules:**
   - For our headline codes — at minimum `[[144, 18, 10]]` ($w=6$), `[[132, 2, 14]]` ($w=5$), `[[150, 30, 11]]`, `[[160, 32, 10]]`, plus as many of the remaining 11 Wave 3 codes as feasible — synthesize **exact minimum-depth CNOT syndrome-extraction schedules** (every qubit participates in at most 1 gate per tick; exact CNOT depth $D_{\text{CNOT}} = \Delta$ or $\Delta+1$; **ZERO X/Z commutation violations** across interleaved X- and Z-ancilla cycles, verified by exact symplectic Clifford propagation of all $2n$ Pauli generators!).
   - Optimize the CNOT ordering within each check (algebraic shift-order / local-search / SAT-guided / exact hook-weight minimization) specifically to **maximize exact circuit-level fault distance $d_{\text{circ}}$**!
3. **Exact Circuit-Level Fault Distance $d_{\text{circ}}$ Certification (ZERO Heuristic-Only Claims!):**
   - Under the standard uniform circuit-level depolarizing noise model (1-qubit prep/meas/idle faults + 2-qubit CNOT Pauli faults $\{I,X,Y,Z\}^{\otimes 2} \setminus \{II\}$ at every tick, propagated exactly via symplectic Clifford algebra through the entire scheduled cycle to a Detector Error Model `DEM`), compute the **EXACT minimum-weight undetectable circuit-level logical fault $d_{\text{circ}}$** (both $d_{\text{circ}}^X$ and $d_{\text{circ}}^Z$!) AND exhibit an explicit minimum-weight fault witness!
   - Certify $d_{\text{circ}}$ cleanly via exact integer linear programming / SAT / meet-in-the-middle / exact branch-and-bound in C/C++17 (with zero-shared-code exact Python verification of the DEM, commutation, and witness; if exact optimality is proved only up to a certified lower bound $d_{\text{circ}} \ge d_{\text{lb}}$ on a very large DEM, state the exact certified interval $[d_{\text{lb}}, d_{\text{ub}}]$ honestly — NEVER blur upper bounds into exact distances!).
   - **Key Scientific Question:** Does `[[144, 18, 10]]` ($w=6$) achieve **full distance preservation $d_{\text{circ}} = 10$** (matching IBM Gross's $d_{\text{circ}} = 10$ at $n=144, w=6$ while encoding **50% more logical qubits: $k=18$ vs $k=12$**!!)? And does `[[132, 2, 14]]` ($w=5$) achieve $d_{\text{circ}} = 14$ (or `12..14`) at depth `<= 6`?!

### Pillar B — Exact Planar Layer Thickness $\theta(G)$ Decomposition & Preregistered Circuit-Level Decoding Benchmarks
1. **Planar Layer Thickness & Routing Embedding:**
   - IBM's Gross code `[[144, 12, 12]]` is celebrated for having **Tanner graph thickness $\theta = 2$** (decomposable into 2 planar layers for flip-chip/bilayer superconducting hardware).
   - For `[[144, 18, 10]]`, `[[132, 2, 14]]`, `[[150, 30, 11]]`, `[[160, 32, 10]]`, and IBM Gross `[[144, 12, 12]]` (as control), search for an **exact minimum-thickness decomposition** of the Tanner graph $G = G_1 \cup G_2$ (or $G_1 \cup G_2 \cup G_3$) into edge-disjoint **strictly planar** subgraphs!
   - Certify planarity of every layer with a **zero-float exact combinatorial planar embedding** (explicit cyclic vertex rotation system satisfying Euler's formula $V - E + F = 2c$ with zero crossings — verified independently in pure Python!). If thickness `2` is obstructed (e.g., via $E > 2(2V - 4)$ bipartite Euler bound or explicit edge-count bound), prove that obstruction explicitly and certify exact thickness `3`!
2. **Preregistered Circuit-Level Depolarizing Monte Carlo + BP+OSD Benchmarks:**
   - Build a clean, deterministic, self-contained C/C++17 circuit-level depolarizing simulator + min-sum BP + OSD-0/OSD-CS decoder (explicit fixed seed, zero external GPU needed, CPU-only with `CUDA_VISIBLE_DEVICES=""`).
   - Run matched head-to-head circuit-level memory experiments (at least $p \in \{10^{-3}, 2\times 10^{-3}, 3\times 10^{-3}, 5\times 10^{-3}\}$, with exact Wilson 95% confidence intervals, shot counts, logical block error rate $p_L$, and normalized per-logical-qubit error rate $1 - (1 - p_L)^{1/k}$) comparing our top scheduled Wave 3 codes against IBM's `[[144, 12, 12]]` Gross code under the **exact same** depolarizing noise model and decoder!
   - Report BOTH wins AND honest trade-offs/losses (e.g., if higher check weight or higher $k$ raises raw block error rate at high $p$ while winning on error-per-logical-qubit or low-$p$ slope!).

### Pillar C — Pure-`Init` Lean `4.37.1` Formalization `FaultTolerantCircuit.lean`
- Write a completely self-contained pure-`Init` Lean `4.37.1` module `FaultTolerantCircuit.lean` (`0 sorry`, `0 axiom`, `0 native_decide`, `0 Mathlib` imports; clearly marked `uncompiled_source` unless compiled cleanly).
- Formalize:
  1. Exact binary symplectic Pauli algebra (`GF(2)` vectors, symplectic inner product, CNOT conjugation $X_c \mapsto X_c X_t$, $Z_t \mapsto Z_c Z_t$, involutivity $\mathrm{CNOT}^2 = I$, symplectic form preservation).
  2. Exact CSS tick-commutation theorem: proving that interleaving X-check and Z-check CNOT rounds preserves syndrome extraction without X/Z cross-check kickback iff every pair $(c_X, c_Z)$ of overlapping checks has an even number of shared data qubits ordered with X-before-Z (the exact parity commutation invariant!).
  3. Exact hook-error weight bound and exact fault-distance lower-bound monotonicity under fault equivalence classes.

## Verification, Honesty & Hygiene Standards
- **Zero-Shared-Code Independent Verifier:** Write `verify_ft_qldpc_exact.py` and `run_r4_all.py` using Python standard library only (`int`, `fractions.Fraction`, `json`, `hashlib`), independently checking from scratch:
  1. Every code's CSS orthogonality $H_X H_Z^T = 0 \pmod 2$, exact $[n, k, d]$, and row/column weights.
  2. Every CNOT schedule's single-qubit-per-tick validity, exact depth, exact symplectic syndrome extraction, and zero X/Z commutation violations.
  3. Every DEM construction, every minimum-weight logical fault witness (confirming zero syndrome & non-trivial logical action!), and every certified lower bound / thickness planar rotation-system Euler check ($V - E + F = 2c$).
- **Strict 3x R4 Parity:** Run `run_r4_all.py` across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, verifying byte-identical outputs and **ZERO bare `assert` statements** anywhere!
- **Adversarial Mutation Suite:** Reject 100% of injected CNOT tick collisions, X/Z commutation-violating swaps, non-logical or nonzero-syndrome fake fault witnesses, non-planar fake rotation systems, and corrupted parity-check entries across all 3 R4 modes.
- **No `.zip` archives:** Store schedules, DEM summaries, planar rotation systems, and benchmark receipts as clean JSON/CSV/markdown files with a verified `SHA256SUMS` manifest.
- **Honest Novelty & Clean Prose:** Tag `N1` (strictly new certified schedule / $d_{\text{circ}}$ / thickness / benchmark result), `N0` (IBM Gross control replay), `OBSTRUCTION` (proved Euler/commutation/distance obstruction). Zero internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), zero `/home/<user>` paths, zero model/vendor/CLI names, zero em dashes (`—`).

## Deliverables (in current working directory)
1. `DOOR71_FAULT_TOLERANT_QLDPC_REPORT.md` — concise, publication-grade engineering & math report with full head-to-head table vs. IBM Gross `[[144, 12, 12]]`, exact $d_{\text{circ}}$ intervals/certificates, planar thickness witnesses, BP+OSD curves with 95% CIs, mutation audit, and Lean index.
2. `run_r4_all.py`, `verify_ft_qldpc_exact.py`, `R4.txt`, `SHA256SUMS`.
3. `results/` containing schedules, exact witnesses, planar rotation systems, and benchmark JSONs.
4. `FaultTolerantCircuit.lean` (pure-`Init` Lean `4.37.1`).
