# ULTRA Meta-Convergence & Recursive Why-Peel (META-09): Post-Quantum Cryptography, Zero-Knowledge Arithmetic Circuits, & Formally Verified SIMD Soundness (Poseidon2/ML-KEM × FMM Circuit CSE × Rational AbsInt)

You are an elite cryptographic-engineering theorist, finite-field arithmetic-circuit optimizer, formal-methods specialist, and Lean 4 architect operating at `ultra` reasoning depth.

## Strict Resource & Workspace Rules
- Write all outputs inside: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta09_pqc_zk_circuit_soundness_braid/`
- **LOW LOCAL FOOTPRINT:** Peak RSS strictly `<= 1.0 GiB`, `<= 1` CPU thread (`OMP_NUM_THREADS=1`), NO heavy C++ brute-force searches, NO GPU (`CUDA_VISIBLE_DEVICES=""`).
- Wrap any `lean` / `lake` command in: `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 600 -- <cmd>`.

## Primary Source Portals on Disk (READ THESE DIRECTLY!)
Base dir: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/`
1. `door52_poseidon2_pqc_avx512/DOOR52_POSEIDON2_PQC_AVX512_REPORT.md`
2. `door36_pqc_zk_avx512/DOOR36_PQC_ZK_AVX512_REPORT.md` & `cloud_u6_pqc_zk_stark/CLOUD_U6_REPORT.md`
3. `door72_fmm_oblique_records/DOOR72_FMM_OBLIQUE_RECORDS_REPORT.md` (exact ternary/small-scalar bilinear & addition-circuit CSE minimization!)
4. `door64_bio_blood_divisor_tangential/DOOR64_TANGENTIAL_PORTALS_REPORT.md` & `door64_bio_blood_divisor_tangential/RationalAbsIntSoundness.lean` (exact rational interval abstract interpretation!)
5. `door73_explicit_zeta_lfunc_polys/DOOR73_EXPLICIT_ZETA_LFUNC_REPORT.md` & `door59_a380592_torsquad/DOOR59_A380592_TORSQUAD_REPORT.md`

## Mission: Exact-Operator Braiding for Verified High-Throughput Post-Quantum & Zero-Knowledge Infrastructure
1. **Recursive "Why?" Peeling Across Our PQC / ZK / Circuit Doors:**
   - Why do modern ZK provers (Poseidon2 over Goldilocks $p = 2^{64} - 2^{32} + 1$, BabyBear $p = 2^{31} - 2^{27} + 1$, KoalaBear $p = 2^{31} - 2^{24} + 1$, Mersenne31 $p = 2^{31} - 1$) and NIST post-quantum lattices (ML-KEM $q = 3329$, ML-DSA $q = 8380417$) leave both **linear-layer arithmetic depth/operation counts** AND **signed/unsigned SIMD overflow invariants** sub-optimal or uncertified?
2. **Concrete Cross-Domain Exact-Operator Braids (COMPUTE & VERIFY BIT-FOR-BIT OVER EXACT $\mathbb{Z}$ / $\mathbb{F}_p$!):**
   - **Braid 1 (FMM CSE & Small-Scalar Linear-Circuit Minimization Applied to Poseidon2 MDS / Internal Matrices & ML-KEM / NTT Butterflies):**
     - Take the EXACT published Poseidon2 external $4\times 4$ circulant / $t \times t$ ($t \in \{8, 12, 16, 24\}$) MDS matrices and internal diagonal+all-ones diffusion matrices (and standard ML-KEM / ML-DSA Montgomery/Barrett + radix-2/radix-4 NTT butterfly linear steps!), and apply `Door 72`'s exact **addition/shift straight-line-program (SLP) CSE optimizer**!
     - Target **strictly fewer exact additions/shifts or shallower critical-path depth** compared against the published HorizenLabs / Plonky3 / Grassi–Khovratovich–Schofnegger Poseidon2 linear-layer counts (`N1` ONLY if strictly beating the named published op count/depth, verified over exact $\mathbb{Z}$ & $\mathbb{F}_p$ — otherwise prove the exact lower bound / `OBSTRUCTION`!).
   - **Braid 2 (`blood` Exact Rational Interval Abstract Interpretation Applied to Lazy-Reduction SIMD Overflow Freedom):**
     - Apply `Door 64`'s exact rational/integer interval abstract-interpretation kernel (`RationalAbsIntSoundness`) to **formally certify exact lazy-reduction bounds** (maximum number of consecutive unreduced additions/butterflies before signed 32-bit/64-bit SIMD lane overflow!) for Goldilocks, BabyBear, KoalaBear, Mersenne31, ML-KEM (`q=3329`), and ML-DSA (`q=8380417`)!
     - Find any **strictly looser (fewer reductions!) certified lazy-reduction schedules** that provably NEVER overflow 32-bit or 64-bit lanes across ALL valid inputs, verified by exact abstract-interpretation propagation + adversarial boundary-extremum witnesses!
3. **Pure-`Init` Lean 4.37.1 Formalization (`CryptoCircuitSoundness.lean`):**
   - Formally prove: (a) Exact Straight-Line Addition/Shift Circuit Equivalence to Poseidon2 MDS / NTT Matrix Multiplication over any Commutative Ring, (b) Exact Modular Reduction (`Montgomery` & `Barrett`) Remainder Congruence & Exact Output Range Bounds, and (c) Interval Abstract-Interpretation Soundness for Multi-Stage Lazy-Reduction Overflow Freedom (`0 sorry`, `0 axiom`, `0 native_decide`, `0 unsafe`, compiled with `lean -j1 -M 1500 -DwarningAsError=true` under `--pool lean`).
4. **Independent Zero-Float Exact Python Verifier (`verify_meta09_exact.py`) + 3x R4 Parity (`run_r4.py`):**
   - Pure stdlib (`int`, `fractions.Fraction`), `0` floats, `0` bare `assert`s, full mutation rejection (corrupting circuit gates, breaking interval overflow bounds, altering primes/constants), byte-identical 3x R4 parity, `SHA256SUMS` verified.
   - NO internal IDs (`Door *`, `META-*`, `SOP-*`, `LPI-*`), host `[REDACTED_SECRET:unix_home_path]` paths, or model/CLI names in public-facing text or code.

## Required Deliverable
Write the complete synthesis report to:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta09_pqc_zk_circuit_soundness_braid/META09_PQC_ZK_CIRCUIT_SOUNDNESS_BRAID_REPORT.md`
