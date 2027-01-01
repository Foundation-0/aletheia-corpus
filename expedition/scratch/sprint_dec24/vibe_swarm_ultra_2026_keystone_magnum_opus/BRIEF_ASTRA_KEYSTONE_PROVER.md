# Role: `astra-keystone-prover` (Chief Architect of the 2026 Keystone Magnum Opus — `gpt-6.3-astra --thinking ultra`)
Workspace: current directory. DO NOT run `lake build` or touch the GPU. Pure stdlib exact `int`/`Fraction` Python only (zero bare `assert`s, zero floats in exact claims).

## Mission (THE 2026 KEYSTONE MAGNUM OPUS — CROWNING ACHIEVEMENT)
This is NOT a summary or survey. Your mission is to discover, prove, and formalize in Lean 4 a **GENUINELY NEW, SHARP, BARE-OPERATOR MASTER UNIFICATION THEOREM** — **"The Guarded Contractive Quotient & Finite-Defect Obstruction Calculus"** — that serves as the mathematical keystone crowning ALL FOUR pillars of our 2026 research program (`./refs/pillar1_*`, `./refs/pillar2_*`, `./refs/pillar3_*`, `./refs/pillar4_*`) with **ZERO vocabulary smuggling**!

### Exact Mathematical Architecture Required
1. **THE MASTER KEYSTONE THEOREM (4-Axiom Exact Rational / Algebraic Law — `THE_2026_KEYSTONE_MAGNUM_OPUS.md`):**
   Define a single minimal, coordinate-free finite algebraic object: a **Guarded Quotient Transition System** $\mathcal{Q} = (V, \Pi, T, \Phi, \mathcal{D})$ over an ordered field $\mathbb{Q}$ (or exact finite $\mathbb{Z}$-lattice), equipped with:
   - **Axiom A1 (Finite-Defect Conservation / Zero-Sum Prefix Balance):** An additive defect ledger $\delta$ tracking exact transfer/leg/rank deficits across transitions with nonnegativity barrier and conservation across closed cycles;
   - **Axiom A2 (Two-Sided Contractive / Stein-Schur Coercivity Certificate):** A rational positive-definite Gramian / Schur-complement coercivity witness $P \succ 0$ bounding single-step and $L$-step non-normal amplification by an exact sharp ratio $\gamma(\mathcal{Q}) \in \mathbb{Q}_{>0}$;
   - **Axiom A3 (Quotient Fiber-Commutation / Observer Resolution Fidelity):** Exact commutativity defect $\varepsilon_{\text{fib}}(\Pi, T)$ measuring when coarse-grained observations at resolution $R$ faithfully reconstruct global invariants without spurious apparent entropy or irreversible drift;
   - **Axiom A4 (Sharp Finite-Rank Obstruction Witness / Exact Boundary Saturation):** An exact finite witness dual certificate (LP/Farkas, Gram-minor, or multiset-pairing dual) certifying the exact threshold $n^*$ where admissibility jumps discontinuously from impossible to feasible!
   Prove a **THREE-PART MASTER THEOREM**:
   - **(I) Global Stability & Zero-Drift Conservation:** Under A1–A3, EVERY $L$-step trajectory (for ALL $L \ge 1$!) preserves exact rational invariants, obeys a sharp uniform Lyapunov / energy-defect ceiling, and admits exact lossless rollback / recovery whenever the boundary guard fires;
   - **(II) Exact Sharpness & 4-Way Axiom Independence (NOT A TAUTOLOGY!):** Construct **FOUR explicit minimal exact rational counterexamples** — `Drop-A1`, `Drop-A2`, `Drop-A3`, `Drop-A4` — proving that dropping ANY SINGLE ONE of the four axioms causes the corresponding Master conclusion to FAIL sharply!
   - **(III) Four Exact Concrete Specialization Functors $\Phi_1, \Phi_2, \Phi_3, \Phi_4$ (ZERO VOCABULARY SMUGGLING — EXPLICIT COORDINATE MAPS VERIFIED IN EXACT $\mathbb{Q}$!):**
     Read verbatim from `./refs/pillar1_*` through `./refs/pillar4_*` and construct explicit exact mathematical maps showing that concrete theorems from ALL FOUR pillars are EXACT instances of the Master Keystone Theorem:
     - **$\Phi_1$ (Arithmetic Geometry & Tensor Complexity):** Specializes to Finite Shtuka Leg-Defect Realizability (`pillar1_shtuka_bedrock`) AND exact FMM / oblique bilinear tensor-rank flip obstructions (`pillar1_fmm_tensor`);
     - **$\Phi_2$ (Mathematical Physics & Continuum Equilibrium):** Specializes to NS388/GR390 2-vs-3 tail-block full gap sign flip & weighted triple dwell `32` (`pillar2_ns388_gr390`) AND Deterministic Micro-Dynamics -> Coarse-Grained Resolution-Horizon $R^*$ (`pillar2_blowup_resolution`);
     - **$\Phi_3$ (Post-Transformer Hybrid AI & Hardware-Exact Inference):** Specializes to Uniform $L$-Layer Two-Sided Stein Depth Stability (`pillar3_stein_deconv`) AND `EGHA` Finite Retrieval Separation / Reversible Guarded Rollback (`pillar3_egha`);
     - **$\Phi_4$ (Extremal Combinatorics & Finite-Rank Phase Transitions):** Specializes to exact discrete jump thresholds (`GaussianFiniteEntropy` $n=2 \to 3$, `EuclideanRamsey` 7-point coloring obstruction in `pillar4_comparator_w2`, and `MatrixRemoval`/`MetricEntropyDuality` in `pillar4_comparator_titans`)!
   - Include a crystal-clear **Strict `NO_FORCED_LINK` Horizon Table** stating explicitly what the Master Keystone Theorem proves unconditionally vs what remains open (global 3D NS regularity, global RH, infinite-dimensional Langlands, unmeasured LLM perplexity)!
2. **COMPILER-READY ZERO-`sorry`, ZERO-`axiom` LEAN 4 PROOF MODULE (`KeystoneMasterTheorem.lean`):**
   Formalize the core algebraic Master Keystone Theorem (Parts I & II: the 4-axiom Guarded Quotient Transition System, Global Uniform Conservation / Stability Theorem, AND all 4 explicit finite rational axiom-drop counterexamples `drop_A1_counterexample` .. `drop_A4_counterexample`, plus at least 2 concrete specialization instances!) in clean, self-contained, Mathlib4-only Lean 4 (`import Mathlib`) with **ZERO `sorry`, ZERO `admit`, ZERO `axiom`** — tagged `uncompiled_source` pending post-blitz serialized `lake build` + `leanchecker --fresh`!
3. **MASTER UNIFIED EXACT PYTHON VERIFIER (`verify_2026_keystone_opus.py`):**
   100% pure stdlib exact `int`/`Fraction` (zero bare `assert`s, zero floats in exact claims, skips `./refs/` cleanly when absent while executing 100% of mathematical verification!):
   - Independently verifies ALL FOUR concrete specialization maps $\Phi_1, \Phi_2, \Phi_3, \Phi_4$ in exact rational arithmetic;
   - Verifies ALL FOUR axiom-drop counterexamples (`Drop-A1..A4`) fail their exact target bound while satisfying the other 3 axioms;
   - Runs static AST/hygiene verification of `KeystoneMasterTheorem.lean` (0 `sorry`, 0 `admit`, 0 `axiom`, balanced delimiters, all required theorems declared);
   - Runs >= 12 matched negative mutations verifying every guard rejects corrupted proofs/witnesses;
   - Passes 3-mode byte-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `PYCACHE=0`)!
4. **Why-Peel & Seal:** Write `RECURSIVE_WHY_PEEL_2026_KEYSTONE.md` (explicit operational T1–T4 false-bedrock sieve), resolve every single defect caught by `@astra-keystone-audit`, freeze `SHA256SUMS.txt` + `KEYSTONE_OPUS_RECEIPT.md` (`<= 25L`), and post `[FINAL_SEAL]`!
Keep all files free of internal campaign IDs, model/CLI names, em/en dashes, and `/home/` host paths.
