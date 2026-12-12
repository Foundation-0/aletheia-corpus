You are running `GPT 6.3 Astra` (`ultra` effort) on **Moonshot 4 (`Wave 2D`): Exact Gauge-Quotient Weight-Space Functional Theory & Benchmark (`weightspacelabs/theta` × `Caelis` Gram Moments × `PC-WSC` Wishart Geometry)**.

SCIENTIFIC CONTEXT & COLLABORATION GOAL:
- The creators of `weightspacelabs/theta` (`https://github.com/weightspacelabs/theta`) invited open research collaboration on weight-space learning (models that take neural-network weights as input to predict properties, classify behaviors, detect backdoors/collapse, or edit weights).
- A fundamental mathematical bottleneck of weight-space learning is **neural gauge symmetry**: functionally identical networks sit on huge orbits under hidden-unit permutations $P_\ell \in S_{d_\ell}$, positive diagonal rescalings $D_\ell \in \mathbb{R}_{>0}^{d_\ell}$ (ReLU/SwiGLU), and orthogonal rotations $Q \in O(d_k)$ in attention $W_Q^\top W_K$ / $W_V W_O$.
- Work strictly inside a fresh local workspace `[REDACTED_SECRET:unix_home_path]/Projects/astra-m4-weightspace` (local git repo; you MAY clone `https://github.com/weightspacelabs/theta.git` read-only inside `[REDACTED_SECRET:unix_home_path]/Projects/astra-m4-weightspace/upstream-theta` to study its exact weight representation, tokenization, and open questions — NEVER push to any upstream repo and NEVER download multi-GB weights!).

MISSION:
1. **Excavate `weightspacelabs/theta` Architecture & Open Gaps (Read-Only):**
   - Inspect `upstream-theta` code/docs (bounded reads, zero multi-GB HF downloads) to see exactly how `theta` represents network weights and whether it is gauge-equivariant/invariant under permutation, scaling, and attention-head orthogonal symmetries.
2. **Exact Gauge-Quotient Invariance & Orbit-Separation Theorems (Pure-`Init` Lean `4.36.0`, `[]` axioms, `0` unused `Prop` binders):**
   - Formalize the exact algebraic gauge group acting on 2-layer / attention-block weight tuples $(W_1, W_2)$ and $(W_Q, W_K, W_V, W_O)$:
     - **Permutation × Sign/Scale Gauge:** Prove exact invariance of the bilinear contraction $M = W_2 W_1$ (and for homogeneous/ReLU networks, the path-norm / balanced Gram invariants $G_{ij}$ and Sinkhorn/geometric-mean rescaled canonical forms) AND prove exact **orbit-separation / minimality** (identifying the exact finite obstructions where moments match on non-equivalent networks!).
     - **Attention $GL(d_k) / O(d_k)$ Bilinear Gauge + Wishart Regularization:** Prove exact invariance of $W_Q^\top W_K$, $W_V W_O$, and their Wishart-whitened spectral traces $\operatorname{tr}((H_a^{-1/2} A H_a^{-1/2})^k)$ (`k=1,2,3`, `Faddeev-LeVerrier` rational coefficients!) under orthogonal/invertible head gauge transformations, plus an explicit counterexample showing naive raw-weight features fail with `0%` worst-case gauge invariance!
   - Serialize ALL `lake build` and `leanchecker --fresh` calls via `flock -w 900 /tmp/astra_lean_pool.lock`, `CUDA_VISIBLE_DEVICES=""`.
3. **Matched CPU-Only Weight-Space Shootout (`<1.5 GiB` RAM, `3` seeds, zero GPU):**
   - Build a clean, fast synthetic **Weight-Zoo Benchmark** (e.g., `600–1,000` trained small MLPs & 1-layer attention blocks across cleanly separated functional regimes: generalization gap / spectral collapse / planted backdoor-trigger sensitivity / low-rank vs full-rank) with **exact out-of-distribution gauge-transformed test sets** (random hidden permutations $P$, diagonal rescalings $D$ with log-scale spread $\sigma \in \{0.5, 2.0\}$, and orthogonal head rotations $Q \in O(d_k)$ that preserve the network function to $10^{-14}$!).
   - Compare **matched-parameter** weight-space predictors:
     1. Raw-weight flattened / patch-tokenized MLP/Transformer (baseline),
     2. Permutation-only invariant baseline (DeepSets / row-sorted),
     3. **Our Exact Gauge-Quotient Spectral-Gram Functional (`GQ-WSF`)** (exact $W_Q^\top W_K$, $W_V W_O$, balanced path-Gram moments + Faddeev-LeVerrier trace invariants!).
   - Measure **in-distribution accuracy/R²**, **gauge-transformed OOD accuracy/R² (exact invariance defect!)**, **sample efficiency (`N=50, 150, 400` training nets)**, AND **C11 `-O3 -march=native` feature-extractor throughput (`nets/sec`, UBSan clean, bit-exact parity vs Python `Fraction`/float oracle)**!
   - Include a crisp **Law-4 Honest Scope & Collaboration Note** (`COLLAB_NOTE_THETA.md`) explaining exactly what could transfer into `weightspacelabs/theta` (and what fails / requires real LLM checkpoints to test).

STRICT VERIFICATION & RULES:
- `CUDA_VISIBLE_DEVICES=""`, `<1.5 GiB` RAM (verify peak RSS!), `flock -w 900 /tmp/astra_lean_pool.lock` on all Lean commands.
- Zero paid APIs, zero pushes, zero multi-GB model downloads, zero bare `assert`s, `3x -I -B` byte-identical stdout, adversarial R5 mutant kills.
- Write compact `<=35L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_M4_WEIGHTSPACE_DEC11.md` with verbatim gauge-invariance & orbit-separation theorems, Lean `[]` axiom counts, exact ID vs Gauge-OOD accuracy/R² shootout table, C11 `nets/sec`, Law-4 caveats, and SHA-256 hashes.
