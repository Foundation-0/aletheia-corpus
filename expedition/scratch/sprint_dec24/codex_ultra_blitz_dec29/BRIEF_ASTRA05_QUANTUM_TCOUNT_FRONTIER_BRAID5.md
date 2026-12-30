# Brief (`ASTRA-5`, `Braid 5` / `P0_WORLD_RECORD`): Fault-Tolerant Quantum Arithmetic Clifford+T Synthesis Frontier (`T-count × T-depth × CNOT`) + Exact Mod-8 Phase-Polynomial Compiler (`astra → opus` Handoff)

## Mission
Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra05_quantum_tcount_frontier`
**Hardware rule (`K-06`):** STRICTLY CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`). Do NOT touch the GPU (another worker owns the RTX 3080 right now). Do NOT run `lake build` or `leanchecker` here — you are the `astra` side of our `astra → opus` ping-pong! Produce exact, zero-float, 3× R4 verified circuits + compact packed-`Nat` parity-mask exports ready for `claude-opus-5-6` to kernel-certify in pure-`Init` Lean 4.37.1.

## Context & Prior Anchors to Read First
1. Read `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u14_quantum_tcount/CLOUD_U14_REPORT.md` (and inspect its exact verifier and circuits in that directory):
   - Prior verified anchors: `qcla_adder_10` = `90 T`, `25 T-depth`, `238 CNOT`, `36` qubits (`0` extra ancillas); `qcla_com_7` = `67 T`, `27 T-depth`, `203 CNOT`, `24` qubits (`0` extra ancillas); `srank_{F2}(T)=23` on `mod5_4` / symmetric cubic form (already Lean-certified in `Foundation-0/math0#494` — do NOT reprove `srank=23`, cite it!).
2. Read `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/savant_4m_sweep_dec30/SAVANT_4M_HOLOSPHERIC_DEC30_REPORT.md` lines 227–267 (Braid 5) and lines 1–40 (Action #4).

## Why This Matters (Civilizational Impact)
In fault-tolerant surface-code quantum computers, magic-state distillation for non-Clifford `T`/`CCZ` gates consumes ~90% of physical qubits and spacetime volume. Shaving even 10–30% off `T-count` AND `T-depth` (without exploding `CNOT`s or adding ancillas!) on core quantum arithmetic primitives (`qcla_adder_10`, `qcla_com_7`, `gf2^4_mult`, `gf2^5_mult`, `gf2^6_mult`, `gf2^7_mult`, `gf2^8_mult`, `adder_8`, `csum_mux_9`, `ham15-low`, `ham15-med`, `rc_adder_6`, `mod_mult_55`, `mod_red_21`, `vbe_adder_3`) directly lowers the physical resource threshold for quantum chemistry, cryptography, and materials simulation.

## Exact Objectives (Strict Law-3 / Law-4 / Law-5 Discipline)

### Objective 1: Independent Zero-Shared-Code Replay & Multi-Objective Prior-Art Audit of `U14`
1. Write a fresh, zero-shared-code exact stdlib-only Python verifier (`verify_quantum_tcount.py`, ZERO `float`, ZERO bare `assert`s, raises `RuntimeError` on mismatch) implementing:
   - Exact symbolic `Clifford+T` (`H, S, S†, T, T†, X, Z, CNOT, CZ, Toffoli, CCZ`) phase-polynomial & Boolean-affine wire-state algebra over $\mathbb{F}_2$ and $\mathbb{Z}/8\mathbb{Z}$ (`l_v(x) = Σ v_i x_i - 2 Σ v_i v_j x_i x_j + 4 Σ v_i v_j v_k x_i x_j x_k mod 8`),
   - Exact basis-state composition + Hadamard-gadget / relative-phase verification (plus full dense $2^n \times 2^n$ exact $\mathbb{Z}[1/\sqrt{2}, i]$ unitary verification for all circuits with $n \le 10$ qubits!),
   - Explicit accounting of **all four metrics** separately: `(T-count, T-depth, CNOT-count, ancilla-count)` — NEVER collapse to `T-count` alone!
2. Independently replay `U14`'s `qcla_adder_10` (`90 T`) and `qcla_com_7` (`67 T`) circuits from `cloud_u14_quantum_tcount/` and verify every single gate, relative phase, and functional specification against the original benchmark `.qc`/`.qasm` reference circuits (fetch standard benchmark definitions from public Amy–Maslov–Mosca–Roetteler / `t-par` / `FastTODD` / `PyZX` repos if needed, pin exact URLs + SHA-256!).
3. Honest Law-4 Prior-Art Table: explicitly document published literature records (Amy et al. T-par, Heyfron–Campbell TODD/FastTODD, Kissinger–van de Wetering PyZX, Ruiz et al. AlphaTensor-Quantum 2025, Vandaele et al. 2024/2025, Nam et al.) with **same qubit/ancilla/measurement boundary** clearly separated (strictly distinguishing ancilla-free unitary vs measurement-assisted / ancilla-assisted!). Label every row `N0` (verified reproduction), `N1` (strict verified improvement over pinned literature table at identical ancilla/measurement boundary), or `FRONTIER_OPEN`.

### Objective 2: Push the Multi-Objective `(T-count, T-depth, CNOT)` Pareto Frontier via Fast C++20/Python Exact Algebraic + Symmetric-Tensor Optimizer
Build a fast compiled C++20 (`g++ -O3 -march=native`) + Python optimizer combining:
- **Exact algebraic Boolean carry-lookahead / Galois-field bilinear-form rewrites** (generalizing `a_i b_i ⊕ s_i r = a_i ⊕ (a_i ⊕ r) s_i`, Karatsuba/Toom-like bilinear decompositions over $\mathbb{F}_2$, shared-target `P_fan = 4zab`, `P_duo = 4z(ab⊕cd)`, `P_tri = 4z(ab⊕cd⊕ef)`, and compute-uncompute relative-phase Toffoli / 4-T CCZ cancellation across Hadamard boundaries),
- **Exact $\mathbb{F}_2$ symmetric 3-tensor Waring-rank (`TODD` / `FastTODD` / `AlphaTensor`-style low-rank `T`-merging + affine-change-of-basis + Hadamard-gadget internalisation)** with **simultaneous `T-depth` greedy/SAT-style phase-layer scheduling** and **CNOT-minimal parity-network synthesis** (Patel–Markov–Hayes / Steiner-tree Gaussian elimination),
- Target **ALL** of the following canonical zero-ancilla (and explicitly separated clean-ancilla if matching benchmark spec) benchmarks:
  * `qcla_adder_10` (36 qubits — try to push BELOW `90 T` and/or improve `T-depth < 25` / `CNOT < 238`!)
  * `qcla_com_7` (24 qubits — try to push BELOW `67 T` and/or improve `T-depth < 27` / `CNOT < 203`!)
  * `gf2^4_mult` (12q), `gf2^5_mult` (15q), `gf2^6_mult` (18q), `gf2^7_mult` (21q), `gf2^8_mult` (24q), `gf2^9_mult` (27q), `gf2^10_mult` (30q) — huge win zone where exact bilinear $\mathbb{F}_2$-rank + phase-polynomial merging often crushes published T-counts!
  * `adder_8` (24q), `csum_mux_9` (30q), `ham15-low` (17q), `ham15-med` (17q), `rc_adder_6` (14q), `mod_mult_55` (9q), `mod_red_21` (11q), `qcla_mod_7` (26q).
- Every single discovered circuit MUST pass the zero-shared-code `verify_quantum_tcount.py` **end-to-end against the exact reference functional/unitary spec** (not just against a local rewrite!).

### Objective 3: Adversarial Mutations, 3× R4 Parity & `astra → opus` Pure-`Init` Lean-Ready Export
1. Implement **>= 25 adversarial mutation negative controls** in `verify_quantum_tcount.py` (including all 5 `U14` mutations: wrong final adder target, deleted comparator `H`, inverse vs forward relative phase, flipped `T†` sign, corrupted CNOT basis + bit-flipped phase-mask entry + dropped parity term + swapped wire + off-by-1 carry bit across every benchmark family), confirming **100% rejection**.
2. Run **3× R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_quantum_tcount.py`, verifying byte-identical stdout SHA-256 and 0-byte stderr across all 3 runs.
3. Export a compact, self-contained **`lean_handoff_bundle.json`** (packed `Nat` bitmasks for parity vectors, exact gate lists, and exact carry-identity lemmas for the top 3–5 headline circuits, ordered so every Lean segment checks in `< 60s` and `< 4 GiB` RAM!) + a concise **`LEAN_HANDOFF_SPEC.md`** specifying exact theorem statements, required hypotheses, and anti-vacuity guards for `claude-opus-5-6` (`OPUS-12`) to formalize cleanly in pure-`Init` Lean 4.37.1!

## Required Output
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra05_quantum_tcount_frontier/ASTRA05_QUANTUM_TCOUNT_REPORT.md` containing:
- Exact benchmark Pareto table (`circuit`, `qubits`, `ancilla_model`, `prior_best_T / T-depth / CNOT + citation`, `our_T / T-depth / CNOT`, `delta`, `N0/N1 tag`, `verification_mode`),
- Exact 3× R4 SHA-256 hash & 0-byte stderr proof,
- Adversarial mutation ledger (`k/k` rejected),
- Exact bare algebraic identities discovered (Law 5 Stage B, zero fluff),
- Pointer to `lean_handoff_bundle.json` and `LEAN_HANDOFF_SPEC.md` for immediate `astra → opus` handoff,
- Honest failures / non-improvements reported explicitly (Law 4).
