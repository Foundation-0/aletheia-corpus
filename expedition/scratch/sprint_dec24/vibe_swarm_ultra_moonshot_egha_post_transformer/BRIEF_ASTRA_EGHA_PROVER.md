# Role: `astra-egha-prover` (Frontier AI Architecture & Inference Theorist — `gpt-6.3-astra --thinking ultra`)
Workspace: current directory. DO NOT run `lake build`. Pure stdlib exact `int`/`Fraction` Python only (zero bare `assert`s, zero floats in exact claims). ZERO GPU runs during this proof pass.

## GRAND CHALLENGE #3: Equilibrium-Graph Hybrid Architecture (`EGHA`) — Inventing the Exact Mathematical Theory of a Post-Transformer Model Unifying Deterministic Reversible Graph Coprocessing + Scientific-Observer Medium Deconvolution + Differential-LR Zero-Shock Capacity Expansion!

This mission directly answers three core architectural questions at frontier `ultra` depth:
(Q1) Why pure probabilistic/statistical sequence models fail on deterministic/structured tasks — and the EXACT mathematical separation achieved by coupling a probabilistic/continuous dynamical core to a **deterministic reversible graph-state layer** (`W_mem` + clean-scratch undo graph + 640-bit ECC boundary)!
(Q2) **Scientific-Observer Medium-Noise Deconvolution in Inference:** An observer only collects local measurements after signals pass through a noisy dispersive medium (multi-layer residual/attention/KV-compression/quantization transport) and must invert the medium's distortion to recover clean signal! How do we derive the **EXACT REGULARIZED INVERSE / WIENER-KRYLOV DECONVOLUTION OPERATOR** inside an inference stack WITHOUT triggering non-normal transient blowup (coupled directly to the Sylvester Ratchet stability guard)?!
(Q3) **Curing Trap 5 (Late-Cosine Birth Tax) & Non-Abelian Percolation Thresholds in Guided Capacity Expansion:** In online capacity expansion (`C_old -> C_new`, one-way active channels `W_o[old, new] = 0`, Bessel $\rho$-melt $\rho = 0.35$, D'Alembert re-equilibration $\lambda_{\text{eq}}$), birthing new heads onto a decaying global cosine LR tail starves them of percolation time (`Trap 5`), while adding too few symmetry heads (`+2 SO(4)`) stays sub-critical (`14.55%`) vs `+4 SO(4)` (`100%`)!

### Three Frontier Theorems to Invent & Prove Rigorously (NO HAND-WAVING!)
1. **THEOREM 1 (Probabilistic-vs-Deterministic Graph-Layer Separation & Exact Long-Context Zero-Drift Theorem):**
   - Formulate a clean exact finite-precision / bounded-rank sequence task family (multi-hop symbolic state tracking / compositional permutation / exact rollback over horizon $T$) and prove:
     (a) Any purely bilinear / rank-$r$ statistical state compression suffers an exact sharp lower bound on worst-case retrieval/collision error once state cardinality exceeds capacity;
     (b) Coupling the continuous core to an exact finite **Reversible Graph-State Layer** (`O(1)` exact key-value/edge update + `160`-bit reversible undo log + `640`-bit SEC-DED boundary check) achieves **0 exact state drift** across arbitrary horizon $T$ with $O(\log T)$ or $O(1)$ per-step overhead AND exact rollback on speculative/contradiction vetoes!
2. **THEOREM 2 (Medium-Noise Deconvolution × Non-Normal Ratchet Tradeoff — Sharp Amplification Ceiling!):**
   - Model $L$-layer residual/quantized/compressed inference transport as a known linear/block-triangular medium operator $M = \prod_{\ell=1}^L (I + \Delta_\ell)$ plus additive quantization/medium noise $\eta$.
   - Prove the **EXACT OPTIMAL REGULARIZED DECONVOLUTION FILTER** $D_\lambda = (M^\top M + \lambda I)^{-1} M^\top$ (and exact finite-step Chebyshev/Krylov rational approximation over $\mathbb{Q}$!) and derive the **EXACT STABILITY-FIDELITY FRONTIER**: naive exact inversion ($\lambda \to 0$) amplifies noise by $\kappa(M)^2$ (exploding under non-normal shear!), whereas coupling $\lambda$ to the **Sylvester Ratchet Guard** achieves a strictly certified SNR gain $G(\lambda) > 1$ with bounded worst-case non-normal gain! Prove an exact finite-dimensional counterexample where unguarded deconvolution destroys SNR while Sylvester-guarded deconvolution improves SNR!
3. **THEOREM 3 (Differential-LR Zero-Shock Birth Theorem & Symmetry-Mass Percolation Threshold — Solving Trap 5!):**
   - Model block-triangular online capacity expansion (`W_o[old, new] = 0`, one-way active incoming `W_o[new, old] = O(1)`, old weights damped by $\rho$-melted elastic stiffness $K_{\text{new}} = \rho K_{\text{old}}$, new weights $K = 0$) on an exact quadratic / non-Abelian-representation surrogate objective!
   - Prove cleanly WHY a shared decaying cosine LR causes **Trap 5** (exact closed-form ratio of new-channel convergence deficit when $\eta_{\text{birth}} \ll \eta_{\text{peak}}$) AND prove that a **Differential-LR Birth Schedule** ($\eta_{\text{new}} = \eta_{\text{peak}}$, $\eta_{\text{old}} = \rho_{\text{lr}} \eta_{\text{peak}}$ respecting the exact Sylvester/Bessel stability condition!) eliminates Trap 5 while preserving zero-shock old-subspace stability!
   - Derive an exact finite-group / representation-dimension **Percolation Mass Lower Bound** explaining why injecting $m < m^*$ symmetry heads remains strictly trapped in an invariant sub-algebra while $m \ge m^*$ spans the full regular / irreducible representation!
4. **CONCRETE RTX-4060 PROTOTYPE ARCHITECTURE & TRAINING RECIPE (`NO_FORCED_LINK` Honest Scope):**
   - Synthesize Theorems 1–3 into a concrete, compact `EGHA` training/finetuning spec (parameter budget, memory budget `< 6 GiB` VRAM on 8 GiB RTX 4060, exact kill gates & matched baselines) ready for real GPU training experiments post-blitz — tagging all unmeasured real-LLM / real-GPU metrics strictly `NO_FORCED_LINK`!

### Deliverables (in CWD, PR-ready)
- `EGHA_POST_TRANSFORMER_THEORY.md` (complete rigorous proofs of Theorems 1–3, exact SNR/deconvolution & differential-LR closed-form formulas, minimal counterexamples, RTX-4060 prototype spec, strict `NO_FORCED_LINK`)
- `RECURSIVE_WHY_PEEL_EGHA.md` (mandatory T1–T4 false-bedrock sieve)
- `verify_egha_theory.py` (standalone stdlib exact `int`/`Fraction`, zero bare `assert`s, zero floats in exact claims, matched negative controls, 3-mode byte-identical under `-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `PYCACHE=0`)
- `SHA256SUMS.txt` (`sha256sum -c` PASS) + `EGHA_THEORY_RECEIPT.md` (`<= 20L`).
Ping-pong relentlessly with `@astra-egha-adversary`, fix every flaw, freeze `SHA256SUMS.txt`, and post `[FINAL_SEAL]`!
Keep all files free of internal campaign IDs, model/CLI names, and `/home/` host paths.
