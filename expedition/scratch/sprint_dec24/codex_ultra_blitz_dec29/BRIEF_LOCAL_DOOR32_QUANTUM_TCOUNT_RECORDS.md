# Local ULTRA Door 32 — Quantum Circuit T-Count World Records (qcla_adder_10 <= 90-T on 36 Wires + Exact Algebraic Lower Bounds)

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door32_quantum_tcount_records`
**Target report:** `DOOR32_QUANTUM_TCOUNT_RECORDS_REPORT.md`
**Strict constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`). ZERO bare asserts in verification scripts (R4 3/3 compliant). ZERO Claude mentions/calls. Honest `N0`/`N1`/`N2` prior-art accounting against ALL public T-count benchmarks (Amy–Maslov–Mosca, Heyfron–Campbell, Kissinger–van de Wetering PyZX, Ruiz et al. AlphaTensor-Quantum, TODD, FastTODD, TMerge, Qubit-Reuse / `t-count` GitHub benchmark tables).

## Context & Objective
Reducing T-gate count in Clifford+T circuits is one of the highest-impact multipliers in fault-tolerant quantum computing (T-state magic distillation dominates 80–95% of physical qubit spacetime volume).
We want **ironclad, exhaustively verified, reproducible new world records** in Clifford+T circuit synthesis (with ZERO extra ancillas — strictly on the original benchmark wire count!) AND exact algebraic T-count lower bounds:
1. **Primary Target 1 (`qcla_adder_10`, 36 wires):**
   - Fetch the canonical benchmark `.qc` / `.qasm` file (e.g., from `meamy/feynman`, `Quantomatic/pyzx`, `LukeHeyfron/TOpt`, or `vtsy/FastTODD` — record exact repo URL, commit SHA, and SHA-256 of the reference circuit!).
   - Verify the exact current published best T-count on the original 36 wires (check PyZX, FastTODD, AlphaTensor-Quantum, and 2024–2026 papers/repos; e.g., `131-T` or lower if newer records exist!).
   - Synthesize a **new world-record circuit** (targeting `<= 90-T` — or even lower! — on the **exact original 36 wires**, zero extra ancillas) using algebraic phase-polynomial / symmetric-tensor / Waring-rank / TODD / matroid / carry-lookahead structural optimization (compile `-O3` C/C++ search tools if helpful!).
   - **EXHAUSTIVE EQUIVALENCE VERIFICATION:** Prove **exact unitary equivalence** (not just sampling!) between the canonical reference `qcla_adder_10` and our new circuit! Since `qcla_adder_10` is a CNOT+T / Toffoli / phase-polynomial / reversible-arithmetic circuit, verify BOTH:
     (a) Exact symbolic/reversible truth-table + phase-polynomial equivalence across **ALL input states** (or exact Clifford+T path-sum / symplectic-affine / exact matrix-product decomposition on every functional block + full-circuit exact reversible simulation over `2^20` / `2^21` logical input pairs if carry-lookahead is classical reversible, plus exact Clifford-frame check on every ancilla wire!), AND
     (b) Independent verification with `feynver` / `pyzx` / zero-shared-code exact simulator!
2. **Primary Target 2 (Additional Standard Clifford+T Benchmarks on Original Wires):**
   - Attack other flagship benchmarks in the same canonical suite: `qcla_com_7` (comparator — target `<= 67-T`), `qcla_mod_7`, `csla_mux_3`, `adder_8`, `gf2^8_mult`, `gf2^16_mult`, `mod_mult_55`, `rc_adder_6`, `hwb6`, `ham15-*`.
   - For EVERY claimed record, check live prior art (including 2024–2026 papers and repos!) and prove exact equivalence with zero ancilla cheating!
3. **Primary Target 3 (Exact Algebraic T-Count / Symmetric-Tensor Rank Lower Bounds & Minimal CCZ Cycles):**
   - Prove new exact lower bounds on the T-count (minimum symmetric rank of cubic Boolean phase polynomials over `F_2` / `Z_8`, e.g. 8-variable cubic forms beating prior lower bounds like `21` vs `17` via exact Reed–Muller / Koszul / Jacobian-rank / `F_2` syzygy certificates) AND construct minimal nontrivial CCZ / T-gate identities (`19`-term / `23`-term or better) with zero-shared-code exact `F_2` polynomial certificates!
4. **Independent Verification (`verify_door32_tcount.py`):**
   - R4 3/3 compliant (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare asserts).
   - Emits canonical `.qc` AND `.qasm` files for every record circuit, computes exact T-count, CNOT-count, wire count, exact unitary/functional equivalence verdict, and passes `>= 8` adversarial corruption tests (drop 1 T gate, flip 1 T to Tdg, swap 1 CNOT target, add 1 ancilla leak, corrupt 1 cubic term) that MUST ALL fail.
5. **Write `DOOR32_QUANTUM_TCOUNT_RECORDS_REPORT.md`** with complete prior-art table (commit SHAs, citations, exact deltas), exact gate listings/file hashes, exhaustive verification proof, and R4 3/3 receipts.
