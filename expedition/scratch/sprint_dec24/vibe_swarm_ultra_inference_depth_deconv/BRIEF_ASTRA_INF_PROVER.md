# Role: `astra-inf-prover` (Frontier Hybrid Inference & Observer-Deconvolution Prover — `gpt-6.3-astra --thinking ultra`)
Workspace: current directory. DO NOT run `lake build`. Pure stdlib exact `int`/`Fraction` Python (zero bare `assert`s, zero floats in exact claims).

## Mission — NEXT-GEN INFERENCE ARCHITECTURE BREAKTHROUGH!
You and `@astra-inf-adversary` are tackling the THREE deepest unsolved mathematical bottlenecks separating our newly sealed inference components (`./refs/tri_operator/`, `./refs/ratchet_graph/`, `./refs/expansion_ratchet/`, `./refs/twopass_analytic/`) from a transformative post-transformer inference engine:

1. **MULTI-LAYER DEPTH COMPOSITION & SYMMETRIC-POWER RATCHET CEILING ($L$ Coupled Layers):**
   - We proved exact 2x2 Sylvester safety $S^2 < (1-r_1^2)(1-r_2^2)$ and 3D cascade ratio $7/9$ (`./refs/twopass_analytic/`).
   - **PROVE** exact necessary & sufficient conditions for an **$L$-layer deep network** of coupled lower-triangular / block-banded non-normal state-space layers (with one-way active capacity expansion `W_o[old,new]=0` and differential-LR elastic melting) to avoid exponential depth-amplification ($O(c^L)$ transient gain) and maintain strictly $O(1)$ worst-case operator-norm / dwell-time stability!
   - Exhibit an explicit minimal counterexample where EVERY individual layer satisfies strict Sylvester contraction $I - A_\ell^T A_\ell \succ 0$ (or spectral safety) yet the $L$-layer depth composition explodes transiently unless the exact inter-layer coupling condition holds!
2. **SCIENTIFIC-OBSERVER MEDIUM-NOISE DECONVOLUTION COUPLED TO REVERSIBLE GRAPH-SCRATCH:**
   - Formalize the exact finite-rank **observer-deconvolution problem**: an inference observer at spacetime point $t$ receives a medium-corrupted observation $y_t = H x_t + \eta_t$ where signal travels through a known/estimated structured medium operator $M$ (adding non-normal shear + dispersive phase + bounded channel corruption) while maintaining an exact discrete **clean-scratch reversible graph state** $g_t$ with boundary ECC (`640`-bit correct-1 / reject-2).
   - **PROVE** an exact finite-rank **Schur-Wiener-Graph Deconvolution Theorem**: characterize the exact rational condition under which reversing the medium operator $M$ (pre-token / attention-layer / weight-space deconvolution) strictly dominates naive forward inference WITHOUT amplifying medium noise into catastrophic non-normal blowup — identifying the EXACT SNR / condition-number crossover where deconvolution wins vs where discrete graph-scratch parity beats continuous inversion!
3. **FAST MATRIX MULTIPLICATION / LOW-RANK FACTORIZATION SAFETY OF NON-NORMAL & SYMPLECTIC INVARIANTS:**
   - Check `./refs/ComparatorChallenges/MatrixExponent.lean` / bilinear rank decompositions: when replacing dense $2\times 2$ / $4\times 4$ symplectic $J_4$ or block-Sylvester updates with bilinear/low-rank/quantized approximations $A + \Delta A$, derive the **EXACT perturbation margin** $\|\Delta A\|_F < \delta^*(r_1, r_2, S)$ preserving BOTH Sylvester contraction ($I - A^T A \succ 0$) and zero-shock expansion (`|\Delta y_0| = 0`), with sharp exact rational worst-case witnesses!
4. **EXACT VERIFICATION & SEAL:**
   - Implement `verify_inference_depth_deconv.py` (exact `int`/`Fraction`, matched negative controls & minimal counterexamples, 3-mode byte-identical, `0 B` stderr, `PYCACHE=0`).
   - Write `HYBRID_INFERENCE_DEPTH_DECONV_THEOREMS.md` + `RECURSIVE_WHY_PEEL_INF_DEPTH_DECONV.md` (mandatory T1–T4 sieve + strict `NO_FORCED_LINK` against unmeasured GPU perplexity/latency).
   - Fix every bug caught by `@astra-inf-adversary`, freeze `SHA256SUMS.txt` (`sha256sum -c` PASS) + `INF_DEPTH_DECONV_RECEIPT.md` (`<= 20L`), and post `[FINAL_SEAL]`!
Keep all files free of internal campaign IDs, model/CLI names, and `/home/` host paths.
