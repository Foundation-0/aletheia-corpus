You are executing Strike W4-A (LPI-207): Master SOP-25 x SOP-27 Recursive Why-Peeling, Controlled Null Disentanglement, & Unified Theory of Neural Internal Arrangement.

CRITICAL CONSTRAINTS:
- STRICTLY CPU-ONLY & OFFLINE (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`). Never touch GPU0 (known host driver fault).
- Wrap any PyTorch model execution in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- ...` (do NOT pass `--require-gpu-idle`).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch/numpy/scipy.
- ZERO bare `assert` statements in any Python code (use explicit `if not ...: raise RuntimeError(...)`).
- Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on any new probe script you write.
- Keep Law 4 absolute honesty: clearly separate verified algebraic/empirical theorems from open conjectures or unverified mechanisms.

INPUT REPORTS TO SYNTHESIZE (all under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`):
- `REPORT_T1_INKLING2_SPECIALIZER.md` & `REPORT_W2B_INKLING2_24LAYER_ANATOMY.md`
- `REPORT_T2_MATH_TO_ML_OPTIMIZERS.md`
- `REPORT_T3_INTERP_BREAKTHROUGHS.md`
- `REPORT_W2C_UNIVERSAL_CATHEDRAL_INTERP.md`
- `REPORT_W3A_CARTAN_CIRCUITS.md`
- `REPORT_W3B_CAUSAL_CATHEDRAL_SURGERY.md`

PART 1 — MANDATORY SOP-25 x SOP-27 RECURSIVE WHY-PEELING + 4-TEST FALSE-BEDROCK SIEVE (T1..T4):
Systematically peel EVERY unexpected finding across the campaign to certified bedrock (or explicit `FALSE_BEDROCK_SUSPECT` open boundary):
1. **W2-C Surprise (Hyperbolic Clouds on Spherical Trajectories):** Token clouds have tiny Gromov hyperbolicity `delta_E = 0.014-0.020` and `0/103` positive spherical excess while updates are `79-96%` angular on `S^{d-1}`. Apply T1 (capacity/metric), T2 (chordal vs geodesic vs cosine metric, prefix-tree structure of token prompts), T3 (inverse: random isotropic spherical walk null vs real token clouds!), T4 (explicit theorem/certificate).
2. **W3-A Surprise (58-59% Symmetric `W_O W_V` + Attn-MLP Anti-Alignment `cos = -0.14..-0.24`, `radial corr = -0.17..-0.45`):**
   - YOU MUST RUN A NEW CONTROLLED NULL PROBE (`scripts/probe_w4a_homeostasis_nulls.py`, CPU-only, 3x R4 verified!) on at least `Qwen2.5-0.5B`, `SmolLM2-360M`, and `Hone-0-v2-600Cell-Muon-125M` (using the exact cached snapshots already used by `probe_w3a_cartan_circuits.py` and `probe_w3b_causal_cathedral_surgery.py`) to separate TRUE LEARNED ARRANGEMENT from Pre-RMSNorm/residual algebraic artifacts:
     (a) **Weight-Shuffled / Random-Init Same-Architecture Null:** Compare trained `W_O W_V` skew fraction and trained `cos(Δh_attn, Δh_mlp)` + `radial corr(Attn, MLP)` against (i) freshly randomly initialized same-shape blocks (keeping Pre-RMSNorm intact!) and (ii) row/column-permuted `W_O, W_V, MLP` weights on the EXACT SAME input activations `h_l`!
     (b) **Why is `W_O W_V` ~58-59% symmetric?** Measure the spectral signature of `W_O W_V`: trace `tr(W_O W_V)`, top real vs imaginary eigenvalue ratio, and `cos(v, W_O W_V v)` (copying/self-reinforcement vs suppression vs rotation). Specifically check whether `W_O W_V` symmetry comes from **negative/positive diagonal copying (induction/suppression heads)** or low-rank rank-1 symmetric outer products!
     (c) **Why is `sphere-lock` 45x-270x worse than `radial-zero` at Entry E in AdamW (`0.89-1.27 nats`) yet 200x smaller in `Hone-Muon` (`0.0055 nats`)?** Measure the exact layer-by-layer residual norm profile `||h_l||`, Pythagorean inflation ratio `||h_l + Δh_perp|| / ||h_l||`, and `||Δh_l|| / ||h_l||` at every block across `qwen05`, `smollm2`, and `hone`! Prove algebraically AND verify numerically why `sphere-lock` vs `radial-zero` diverges at `||Δh_perp|| / ||h_l|| >> 1` (the "Entry Norm Ignition" mechanism) and why Muon/600-cell (`Hone`) avoids norm ignition!
     (d) **Why does Mid-Stack Causal Rank collapse to `r = 1` in `smol`/`hone` while exploding to `>64` at Exit `L23/L31`?** Check whether the rank-1 direction at mid-stack is the **batch-mean / common-mode drift vector** (mean shift across tokens) vs token-varying signal! Measure causal KL when keeping ONLY the 1D batch-mean update vs centered rank-`r` updates (`Δh - mean(Δh)`). This is a CRITICAL T2/T3 false-bedrock test!
3. **T1/W2-B Surprise (Three-Regime Post-Training Law in `Inkling-2-Mini`):** Peel why routed experts diffuse full-rank pairwise-orthogonally on `S^{d-1}` (`r_eff ~ 1300`) with 3x exit-ward Gini growth while looped K-controllers steer at `r_eff ~ 60`. Connect directly to the Bow-Tie Causal Rank / Exit-Tangent law!

PART 2 — UNIFIED MATHEMATICAL THEORY & ARCHITECTURAL PAYOFF:
- Synthesize all T4-certified results into ONE unified, coordinate-free mathematical picture of how Transformers (and Muon/600-cell variants) are internally arranged. Distinguish sharply what is **universal across optimizers** vs **AdamW-specific artifact (e.g., Entry Norm Ignition)** vs **learned functional geometry**.
- Propose 2-3 concrete, falsifiable **Cathedral-Homeostasis architectural primitives** (with exact operator equations, parameter/compute/quantization payoff, and exact kill gates) ready for our next micro-training / flagship experiments.

OUTPUTS (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`):
1. `scripts/probe_w4a_homeostasis_nulls.py` (3x R4 verified, 0 bare asserts) + `w4a_results.json`
2. `SOP27_WHY_PEEL_NEURAL_ARRANGEMENT_MASTER.md` (complete T1-T4 peel for every surprise + probe results + unified theory + architectural primitives)
3. `RECEIPT_W4A.md` (STRICTLY <= 25 lines: key numbers, exact verdicts on each false-bedrock test, T4 status, R4 PASS status, SHA-256 hashes of script/json/report).
