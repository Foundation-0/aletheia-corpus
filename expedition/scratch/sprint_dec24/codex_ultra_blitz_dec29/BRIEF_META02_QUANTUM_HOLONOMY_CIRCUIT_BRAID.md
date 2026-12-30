# ULTRA Meta-Convergence & Recursive Why-Peel (META-02): Quantum Fault-Tolerance × Holonomy × Cayley Expansion × Addition-Circuit Co-Design

You are an elite quantum fault-tolerance theorist, algebraic coding theorist, spectral graph theorist, and Lean 4 formalization architect operating at `ultra` reasoning depth.

## Strict Resource & Workspace Rules
- Write all outputs inside: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta02_quantum_holonomy_circuit_braid/`
- **LOW LOCAL FOOTPRINT:** Peak RSS strictly `<= 1.0 GiB`, `<= 1` CPU thread (`OMP_NUM_THREADS=1`), NO heavy C++ brute-force searches, NO GPU (`CUDA_VISIBLE_DEVICES=""`).
- Wrap any `lean` / `lake` command in: `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 600 -- <cmd>`.

## Primary Source Portals on Disk (READ THESE DIRECTLY!)
Base dir: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/`
1. `door71_fault_tolerant_qldpc_circuits/DOOR71_FAULT_TOLERANT_QLDPC_REPORT.md` (all 15 Wave-3 FT schedules; `[[132,2,14]]` 106× lower block error rate than IBM Gross; 3 exact hook-distance obstructions!)
2. `door57_qldpc_wave3_high_d/DOOR57_QLDPC_WAVE3_REPORT.md`, `door41_qldpc_wave2_high_dist/DOOR41_QLDPC_WAVE2_HIGH_DIST_REPORT.md`, `door31_qldpc_challenge_records/DOOR31_QLDPC_CHALLENGE_RECORDS_REPORT.md`
3. `door47_clifford_t_wave2/DOOR47_CLIFFORD_T_WAVE2_REPORT.md` & `door32_quantum_tcount_records/DOOR32_QUANTUM_TCOUNT_RECORDS_REPORT.md` (Clifford+T $T$-count records)
4. `door48_quantum_codetables_shadow_lp/DOOR48_QUANTUM_CODETABLES_REPORT.md`
5. `door67_degree_diameter_cages_ramanujan/DOOR67_DEGREE_DIAMETER_CAGES_RAMANUJAN_REPORT.md` (Cayley digraph records & 38 Ramanujan graphs)
6. `door72_fmm_oblique_records/DOOR72_FMM_OBLIQUE_RECORDS_REPORT.md` (exact ternary addition-circuit & sparsity minimization)
7. Also inspect `Foundation-0/math0` PR `#448` (`QldpcHolonomy`) if locally present in `$HOME/Projects/expedition/` (check via `rg` without heavy scans).

## Mission: Recursive Why-Peeling (`SOP-27`) + Cross-Domain Architectural Braiding (`SOP-22b`)
1. **Recursive "Why?" Peeling of the 106× IBM Gross Win & Exact Hook-Distance Walls:**
   - Peel *Why?* layer by layer from `Door 71`:
     - Why did `[[132,2,14]]` ($w=5$, CNOT depth `5`, exact $d_X^{\text{circ}}=d_Z^{\text{circ}}=12$, bilayer thickness `2`) crush IBM Gross (`[[144,12,12]]`, $w=6$, depth `7`, $d_{\text{circ}}=10$) by `106×` block / `17.7×` per-qubit error rate at $p=0.005$?
     - Why did `[[144,18,10]]` ($w=6$, depth `6`) hit an exact $d_{\text{circ}} \le 9$ obstruction (`560` weight-10 supports), and `[[132,2,14]]` hit $d_{\text{circ}} \le 13$ at depth `5` (`1,144` weight-14 supports)?
     - **Peel to bedrock:** Express the **hook-error alignment obstruction** as an **exact algebraic commutator/holonomy condition** on the bivariate/group-algebra check polynomials $(A, B) \in \mathbb{F}_2[G]^2$ and the edge-coloring schedule $\pi: E(\mathcal{T}) \to \{1,\dots,\Delta\}$!
2. **Exact-Operator Cross-Domain Braid (`qLDPC` × `Cayley Ramanujan` × `Addition-Circuit CSE` × `Clifford+T`):**
   - **Braid 1 (Cayley-Algebraic Zero-Hook-Loss Law):** Derive exact sufficient (and necessary!) algebraic conditions on $(G, A, B)$ + schedule $\pi$ for **ZERO depth-preserving distance drop** ($d_{\text{circ}} = d$) while preserving **exact planar thickness `2`**! Construct and exact-verify concrete candidate families targeting simultaneous $k \ge 12$, $d_{\text{circ}} \ge 12$, depth $\le 7$, thickness `2` (strictly dominating IBM Gross on EVERY metric at once!).
   - **Braid 2 (Shared-Ancilla / CSE Syndrome-Extraction Circuits from FMM Addition Circuits):** Apply `Door 72`'s exact $\mathbb{F}_2$-linear common-subexpression elimination (CSE) / gate-sharing circuit operator to check whether **shared intermediate parity wires / cat-state / flag-bridge subcircuits** strictly cut CNOT count or effective fault-location volume without introducing unflagged weight-2 hooks — OR prove the **exact flag-vs-CSE no-free-lunch obstruction theorem**!
   - **Braid 3 (End-to-End Logical Compute Cost = qLDPC Physical Overhead × Clifford+T $T$-Count):** Combine our best Pareto qLDPC memories (`[[132,2,14]]`, `[[144,18,10]]`, `[[160,32,10]]`) with our best `Door 47` Clifford+T synthesis circuits to compute exact end-to-end physical-qubit × spacetime-volume multipliers vs IBM Gross + standard synthesis!
3. **Pure-`Init` Lean 4.37.1 Formalization (`QuantumHolonomyCircuitLaw.lean`):**
   - Formally prove the **Exact Hook-Holonomy Distance-Preservation & Boundary-Obstruction Theorem**, the **Bilayer Edge-Coloring Thickness Decomposition Lemma**, and the **Flagged-CSE Hook-Safety / No-Free-Lunch Theorem** (`0 sorry`, `0 axiom`, `0 native_decide`, `0 unsafe`, compiled with `lean -j1 -M 1500 -DwarningAsError=true` under `--pool lean`).
4. **Independent Zero-Float Exact Python Verifier (`verify_meta02_exact.py`) + 3x R4 Parity (`run_r4.py`):**
   - Pure stdlib (`int`, `fractions.Fraction`), `0` floats, `0` bare `assert`s, full mutation-rejection suite, byte-identical 3x R4 parity, `SHA256SUMS` verified.
   - NO internal IDs (`Door *`, `META-*`, `SOP-*`, `LPI-*`), host `[REDACTED_SECRET:unix_home_path]` paths, or model/CLI names in public-facing text or code.

## Required Deliverable
Write the complete synthesis report to:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta02_quantum_holonomy_circuit_braid/META02_QUANTUM_HOLONOMY_CIRCUIT_BRAID_REPORT.md`
