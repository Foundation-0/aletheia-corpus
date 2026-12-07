# Stage-1 Exact-Operator Research & Proof-of-Concept: Cortical Gyrification Operators for Sub-2-Bit Quantization

**Strict Rules:**
- Work strictly as ONE agent. Do NOT invoke subagents or Claude.
- CPU-only (`CUDA_VISIBLE_DEVICES=""`), lightweight (`<=1.5 GiB` RAM, no multi-GB LLM checkpoint downloads in Stage 1!).
- Use `PYTHONDONTWRITEBYTECODE=1` and run tests with `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (and `-I -O -B`, `-I -B -W error`), **0 bare `assert`s**, fail-closed `raise ValueError/AssertionError` checks, deterministic seeds, out-of-sample evaluation, and matched nulls.
- Honest novelty accounting (`N0` by default until full prior-art check!). Zero biological handwaving, zero numerology, zero smuggling!

## Scientific Goal
Translate the physical/geometric principles of mammalian/human cortical folding (gyrification) into **exact, falsifiable mathematical operators for neural weight & codebook quantization**, rigorously separating genuine structural gains from known prior art (`N0`) and provable failure modes (obstructions).

Create a self-contained track folder:
`$HOME/Projects/expedition/track-s251-cortical-folding-quant/`

## Deliverables Inside `$HOME/Projects/expedition/track-s251-cortical-folding-quant/`

1. **`EXACT_OPERATORS_AND_PRIOR_ART.md`** — Rigorous Stage-A (domain-stripped) + Stage-B (exact-operator) formulation and honest `N0/N1/N2` prior-art audit:
   - Strip biological metaphors to exact mechanics/geometry:
     - **Mota & Herculano-Houzel (2015 *Science*) universal scaling law** $A_t \sqrt{t} = k A_e^{5/4}$ & **Tallinen–Mahadevan (2014/2016 *Nature Physics*) Biot elastic buckling wavelength** $\lambda^* \propto t (\mu_g/\mu_w)^{1/3}$ $\to$ exact **Capacity vs. Self-Avoidance Folding Theorem** and the **Polymicrogyria Obstruction** (when fold wavelength $\lambda < \lambda_{\mathrm{crit}} = 2\sigma_q$, fold-to-fold aliasing destroys decoding Lipschitz stability!).
     - **Van Essen (1997 *Nature*) axonal-tension morphogenesis** $\to$ **Zero-Overhead Cross-Layer Co-Activation Tension Folding** for Transformer MLP (`P W_up, P W_gate, W_down P^T`) & Attention/Residual streams (`0.000 bpw` metadata overhead and `0.000 ns` runtime cost!), minimizing tile-level wiring energy $\mathcal{E}_{\text{wire}}(\pi) = \sum_{i,j} W_{ij} d_{\text{tile}}(\pi(i),\pi(j)) + \gamma \sum_b \mathrm{Var}_{i\in b}(\log \sigma_i)$ so strongly coupled & scale-similar channels land inside the **same quantization group (`G=32, 64`) & Block-Hadamard tile**!
     - **Bok (1929) equivolumetric layer law** $\to$ **Curvature-Coupled Equivolumetric Companding** (Zador–Gersho optimal density $\rho(w) \propto p(w)^{d/(d+2)} \det(H(w))^{1/(d+2)}$), allocating codebook density non-uniformly by local Hessian/Fisher curvature while preserving total bit-volume.
     - **Pang et al. (2023 *Nature*) cortical Laplace-Beltrami geometric eigenmodes** $\to$ exact operator link to **boundary-to-bulk Schur/Steklov operators** ($\Lambda_g$) and **low-frequency folded-manifold basis compression** vs isotropic smooth-sphere (`SphereMap`/Hadamard) packing.
   - **Honest `N0` Prior-Art Separation:** Explicitly compare against:
     - `GPTQ --act-order` (single-matrix diagonal Hessian column sorting — requires storing permutation indices or breaks contiguous fusion if applied only to columns of one matrix!) vs **Zero-Overhead Paired Cross-Layer Van Essen Tension Folding** (2-sided fused $W_2 P^\top \cdot P W_1$ using **off-diagonal co-activation covariance + variance homogeneity** jointly optimizing Block-Hadamard + group-scale quantization!).
     - `AWQ` / `SmoothQuant` (diagonal per-channel scaling) vs orthogonal/permutation tile clustering.
     - `QuaRot` / `SpinQuant` / `QuIP#` (global or block Hadamard rotations — "lissencephalic isotropic smooth sphere"!).
     - Space-Filling Curve VQ (Peano/Hilbert VQ, Kohonen SOM) & Zador high-rate companding (`N0` classical baseline — state clearly what is classical vs what is genuinely new in the **joint Biot self-avoidance + cross-layer Van Essen tile-folding + Block-Hadamard interaction**!).

2. **`exact_folding_oracle.py`** — Zero-shared-code pure-stdlib **exact-$\mathbb{Q}$ (`fractions.Fraction` / `int` / `math.isqrt`) verifier** (ZERO `float`, `math.sin`, `numpy`!):
   - Verifies:
     - (a) **Exact Discrete Biot Self-Avoidance & Polymicrogyria Obstruction Theorem**: constructs an exact piecewise-linear folded 1D-to-2D/3D ribbon codebook over $\mathbb{Q}$ with spacing $\lambda$ and noise radius $\sigma_q$; proves analytically & constructively that for $\lambda \ge 2\sigma_q$ worst-case inverse-index distortion is strictly bounded, while for $\lambda < 2\sigma_q$ there exists an explicit minimal counterexample where an $O(\sigma_q)$ perturbation jumps across adjacent folds to an $O(L)$-distant code index (exact mathematical *polymicrogyria* aliasing collapse!).
     - (b) **Exact Cross-Layer Permutation Invariance Theorem**: verifies over exact $\mathbb{Q}$ that for any permutation matrix $P$ and any elementwise nonlinearity $\phi$ (e.g. exact rational SiLU/ReLU/SwiGLU surrogate), $(W_2 P^\top)\,\phi(P W_1 x) = W_2\,\phi(W_1 x)$ identically (zero output drift, `0` runtime bits!).
     - (c) **Exact Group-Scale Variance Inequality (Jensen/Cauchy-Schwarz)**: proves over exact $\mathbb{Q}$ that partitioning $N$ channels with scales $s_i > 0$ into groups $B_1,\dots,B_K$ minimizing within-group max-to-RMS ratio strictly reduces worst-case group-quantization MSE $\sum_b \sum_{i\in B_b} (\max_{j\in B_b} s_j)^2 / (12 \cdot 2^{2b})$ compared to ungrouped/mixed-scale partitions, with tight equality iff scales are uniform.
     - (d) **R5 Adversarial Falsification Controls** (domain-valid negative controls that MUST be rejected by the real verifier, 0 trivial self-throws!).

3. **`bench_cortical_folding_stage1.py`** — Reproducible CPU-only Stage-1 empirical benchmark (`numpy` / `scipy` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, deterministic seeds `0..4`, held-out test inputs `X_test` separate from calibration `X_cal`!):
   - **Testbed A — Zero-Overhead Cross-Layer Van Essen Tension Folding on Realistic Transformer MLP Pairs (`W_up, W_gate, W_down`, `d_model=512`, `d_ff=1024`, block-correlated heavy-tailed outliers + coupled functional sub-networks, `G=64` group size, `1.58 / 2.0 / 3.0 bpw`):**
     - Compare at **strictly matched effective `bpw` (0.000 bpw permutation overhead because $P$ fuses into $W_{\text{up}}, W_{\text{gate}}, W_{\text{down}}$!)**:
       1. Unpermuted RTN (`G=64`)
       2. Unpermuted Block-Hadamard (`G=64`) ("smooth lissencephalic sphere")
       3. Random-permutation Block-Hadamard (`G=64`) (matched null!)
       4. Magnitude/Diagonal-only `act-order`-style sorting (fused across the pair)
       5. **Van Essen Tension Folding** (Fiedler/spectral + greedy 2-opt co-activation + log-scale tile clustering, fused across the pair!) + Block-Hadamard (`G=64`)
     - Measure out-of-sample MLP output MSE & relative Frobenius/SQNR (`dB`) across 5 independent seeds (`cal` vs `test` split strictly disjoint!).
   - **Testbed B — Biot-Bounded Space-Filling Codebook Folding & Polymicrogyria U-Curve (`2D/4D` anisotropic heavy-tailed manifold vs isotropic smooth-sphere baseline at matched `2.0 bpw`):**
     - Sweep Gyrification Index `GI` (= fold density / wavelength ratio $\lambda / (2\sigma_q)$) from `0.5` (under-folded smooth sheet) through `1.0` (Biot optimal $\lambda^*$) to `4.0` (over-folded *polymicrogyria* regime!), evaluating BOTH:
       - Reconstruction SQNR (`dB`) under clean inputs AND under realistic activation/weight perturbation noise $\epsilon \sim \mathcal{N}(0, \sigma_q^2 I)$,
       - Index-space Lipschitz stability (fold-jump aliasing rate!).
     - Explicitly verify whether the **Polymicrogyria U-curve** emerges cleanly (and report honestly if any arm FAILS or matches `N0`!).
   - **Testbed C — Bok Equivolumetric Curvature-Coupled Companding vs Uniform/Isotropic Codebook at Matched `2.0 bpw`:**
     - Compare uniform grid, isotropic Lloyd-Max, and Hessian-weighted Bok/Zador equivolumetric companding ($\rho(w) \propto p(w)^{d/(d+2)} H(w)^{1/(d+2)}$) on anisotropic Hessian-weighted distortion $\mathbb{E}[(w-\hat w)^\top H (w-\hat w)]$.
   - Save machine-readable results to `STAGE1_RESULTS.json` and human summary to `STAGE1_REPORT.md` (with explicit `KILL_GATE_VERDICTS`: `PASS` / `PARTIAL` / `FALSIFIED` per hypothesis!).

4. **Verification:**
   - Run `exact_folding_oracle.py` under all three `3x -I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`) — must exit `0` with `0` warnings and `0` bare `assert`s.
   - Run `bench_cortical_folding_stage1.py` under `-I -B` and `-I -B -W error`.
   - Write concise receipt (<=14 lines) to `$HOME/Projects/expedition/scratch/EXT_S251_CORTICAL_FOLDING_RECEIPT.md` with exact numbers, kill-gate verdicts, SHA-256s, and honest `N0/N1` tag.
