# CLOUD-U14 (ULTRA EFFORT) — World-Record Quantum Circuit T-Count & T-Depth Synthesis via Exact Symmetric Tensor Rank Over $\mathbb{F}_2$ (Cross-Pollinating Bilinear/Trilinear Tensor Rank × Fault-Tolerant Quantum Compilation!)

You are an autonomous frontier quantum-compilation and algebraic-complexity researcher running at **ULTRA** reasoning effort inside a Linux cloud container with Python 3, GCC (`gcc -O3 -march=native`), and internet access.

## Civilizational Breakthrough Opportunity (Exact-Operator Transfer, Law 5!)
In fault-tolerant quantum computing, non-Clifford **T-gates** dominate >90% of spacetime overhead via magic-state distillation. By the **Amy–Mosca / Heyfron–Campbell / Vandaele–Martiel–de Brugière theorem**, minimizing the T-count of any `{CNOT, T}` (phase-polynomial) circuit is **EXACTLY EQUIVALENT** to minimizing the **symmetric trilinear tensor rank (Waring rank)** over $\mathbb{F}_2$ of the degree-3 signature tensor $S_{ijk} \in \mathbb{F}_2^{n \times n \times n}$:
$$S(x, y, z) = \sum_{r=1}^{R} \ell_r(x) \ell_r(y) \ell_r(z) \pmod 2$$
(equivalently, finding a minimum-weight codeword in the punctured Reed–Muller / phase-polynomial coset!).

## Mission — Beat Published T-Count Records on Standard Quantum Benchmark Circuits With 100% Exact Unitary Certification!
1. **Live Benchmark & Record Table Audit First (Law 4):**
   - Fetch the standard live T-count benchmark tables & benchmark circuits (e.g., `github.com/meamy/feynman`, `github.com/njross/optimizer`, `github.com/Quantomatic/pyzx`, `github.com/vandaele/t-count` / TODD / FastTODD / AlphaTensor-Quantum [Ruiz et al., Nature Comms / arXiv:2402.14396] / Vandaele et al. `Mod 2^k` / `GF(2)` Waring-rank tables for standard benchmarks: `mod5_4`, `tof_3..10`, `barenco_tof_3..10`, `csla_mux_3`, `rc_adder_6`, `qcla_adder_10`, `qcla_com_7`, `qcla_mod_7`, `gf2^4_mult`, `gf2^5_mult`, `gf2^6_mult`, `gf2^7_mult`, `gf2^8_mult`, `gf2^9_mult`, `gf2^10_mult`, `gf2^16_mult`, `ham15-*`, `hwb6`, `grover_5`, `mod_mult_55`, `mod_red_21`, `vbe_adder_3`, `qft_4`!).
   - Pin the **EXACT current world-best T-count** (including AlphaTensor-Quantum, TODD, FastTODD, PyZX, Stomp, and 2025–2026 papers!) for every target circuit you attack!
2. **Build a Blazing-Fast Compiled C99 Symmetric-Tensor Flip-Graph + TODD + LLL-over-$\mathbb{F}_2$ + Reed–Muller Synthesis Engine (`gcc -O3 -march=native`):**
   - Combine:
     - **Symmetric flip-graph walks** (random-walk + simulated annealing + taboo search on symmetric rank-$R$ decompositions of $S_{ijk}$ over $\mathbb{F}_2$ with bitboard `uint64_t` XOR speed!),
     - **Exact TODD / FastTODD** (Third-Order Duplicate and Destroy) + **exact gadgetization / ancilla-assisted Spider/CZ-gadget reductions** (explicitly separating ancilla-free vs. ancilla-assisted T-count — NEVER mix the two!),
     - **Exact linear-space / $GF(2^m)$ cyclic-automorphism symmetry reductions** (especially for `gf2^m_mult` circuits and quantum arithmetic adders/multipliers where every 1-T reduction scales across Shor's algorithm & quantum chemistry!).
3. **100% Exact Circuit Equivalence Certification (Law 3 — ZERO Approximate Claims!):**
   - For EVERY improved benchmark circuit, verify **EXACT algebraic equivalence** (exact equality of the $\mathbb{Z}_8$ phase polynomial $P(x) = \sum c_S \prod_{i \in S} x_i \pmod 8$ for all $x \in \mathbb{F}_2^n$ via exact symbolic degree-1/2/3 Reed–Muller coefficients AND exact CNOT linear-map equality $A_{\text{out}} = A_{\text{orig}} \pmod 2$, plus exact full state-vector / unitary matrix check for $n \le 12$!) using a standalone stdlib-only Python verifier (`verify_cloud_u14.py`, `int` only, 0 bare `assert`s, R4 3/3 clean + negative corruption tests!).
   - Also check whether you can prove a **NEW EXACT T-COUNT LOWER BOUND** for an explicit small signature tensor (via exact $\mathbb{F}_2$ flattening / substitution / Reed–Muller distance)!

## CRITICAL OUTPUT REQUIREMENT (CLOUD SANDBOX!)
Your final response is saved directly to `-o`. It MUST be **100% SELF-CONTAINED** and include verbatim:
1. **Live T-Count Leaderboard Comparison Table** (circuit name, qubits, ancillas, AlphaTensor-Quantum / FastTODD / best published T-count with citations vs. your new certified T-count, honest `N0`/`N1` tags).
2. **Exact Winning Phase-Polynomial / `{CNOT, T}` / Symmetric-Tensor Certificates** (complete OpenQASM 2.0 / `.qc` gate list AND exact $\mathbb{F}_2$ parity-vector matrix for every winning circuit!).
3. **Complete Compiled C99 Engine Source + Search Telemetry**.
4. **Complete Standalone Python Exact Verifier (`verify_cloud_u14.py`)** + verbatim R4 3/3 stdout & SHA-256 hashes.
