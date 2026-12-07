# Worker Brief: `sinkhorn-jvp-exact` (`EXP-SINKHORN-JVP-EXACT`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Work strictly inside `$HOME/Projects/expedition/studies/sinkhorn_jvp_exact/` (DO NOT run `git` write operations inside `$HOME/Projects/wc-opti` or `$HOME/Projects/wc-spec` — other workers are actively running Round 05 there; READ-ONLY inspection of `$HOME/Projects/wc-opti/round_04/` & `$HOME/Projects/expedition/studies/sigma_quarter_commensurability/` is encouraged!). Zero local GPU / PyTorch multi-GB model loads (`0` CUDA usage; pure CPU exact-Q + Lean 4.36.0 + NumPy/Python `3x -I`).

## Scientific Mandate (Laws 2, 3, 4, 5 — Exact-Operator Convergence)
Synthesize four live portals into an exact, falsifiable mathematical & empirical study explaining and solving `@43therean`'s `L2_gate_proj` dipole (`Foundation-0/wc-opti#4`, `-10.21 dB` SQNR / `+0.018186` MSE under right-only `U_64` rotation):
- **`EXP-SIGMA-QUARTER-OPTIMALITY`** (1-sided optimum $D^*_j \propto \Sigma_{jj}^{1/4} |W_j|^{-1/2}$)
- **`P400` Beckmann / Sinkhorn Matrix Equilibration** (`2608.01692v4` / discrete OT scaling)
- **`P399` `TangentOnly` 1-Pass Forward-Mode JVP** (`2611.28286v1`, MIT — `0` backward activation memory)
- **SwiGLU / Attention Bilinear Gauge Geometry** (`gate_proj`, `up_proj`, `down_proj`, `v_proj`, `o_proj`)

## Exact Claims & Falsification Gates (Preregister & Verify Every Gate Honestly — Report FALSIFIED If Any Fails!)
1. **Arm A — Pure-`Init` Lean 4.36.0 Exact Formalization (`lean/SinkhornJvpExact.lean` + `lean/VerifyAxioms.lean`):**
   - Zero Mathlib, zero `Classical.choice`, zero `sorry`, `leanchecker --fresh RC=0`, `#print axioms ⊆ {propext, Quot.sound}` (use `constructor <;> omega` on conjunctive goals, ZERO `grind`!).
   - Prove `>=75` exact Pure-`Init` theorems covering:
     1. **Two-Sided Kronecker Quantization Equilibrium:** Under left-right diagonal scaling $W \mapsto L W R$ with row output sensitivity $h_i > 0$ and column input variance $\sigma_j > 0$, exact AM-GM / Cauchy-Schwarz lower bound for separable distortion $\sum_{i,j} h_i \sigma_j (L_i R_j)^{-2} c_{ij}^2$ and exact reduction to 1-sided $D^* \propto \Sigma^{1/4}|W|^{-1/2}$ when $h_i \equiv 1$.
     2. **Exact SwiGLU vs Bilinear Gauge Theorem + SiLU Non-Homogeneity Obstruction:**
        - Prove exact algebraic gauge invariance for bilinear pairs (`down_proj ∘ up_proj` and `o_proj ∘ v_proj`): $(W_{\text{down}} L^{-1})(a \odot (L W_{\text{up}} x)) = W_{\text{down}}(a \odot W_{\text{up}} x)$ for EVERY invertible diagonal $L$ (zero runtime dequant cost!).
        - Prove exact **SiLU / Nonlinear Homogeneity Obstruction**: for non-homogeneous gate $\phi(z) = z \cdot \sigma(z)$ (or exact rational Padé/piecewise proxy $\phi(z) = z^2 / (1 + |z|)$ in exact $\mathbb{Q}$), $\exists L > 0, z \ne 0$ with $\phi(L z) \ne L \phi(z)$, proving why `gate_proj` left-scaling MUST be inverted by an explicit FP16/FP32 pre-SiLU dequant scale $L^{-1}$ (never silently folded into `down_proj`!).
     3. **Dipole Smearing Obstruction Theorem (Explaining `L2_gate_proj`):** Under right-only Hadamard/orthogonal rotation $W U$ when a single high-sensitivity row $i_0$ ($h_{i_0} \gg h_{\text{other}}$) carries a localized spike in one `g16` block, prove exact $\mathbb{Q}$ witness inequalities where right-only rotation *strictly increases* weighted distortion while two-sided scaling $(L, R)$ *strictly beats both* `Id` and right-only `D^*`!
     4. **Discrete Sinkhorn / Alternating Power-Scaling Contraction & Fixed-Point Characterization** (exact rational 2×2 / 3×3 contraction & geometric-mean conservation invariants).
     5. **Forward-Mode `TangentOnly` JVP Exactness & Memory-Zero-Cache Identities:** Prove exact directional derivative linearity, chain rule for bilinear/gated blocks, and unbiased Hutchinson/Rademacher trace identity $\mathbb{E}_{v \in \{\pm 1\}^m}[(J^\top v)_i^2] = \|J_{i,\cdot}\|_2^2$ (exact finite sum over $\{\pm 1\}^m$ in Lean!).
2. **Arm B — Zero-Shared-Code Exact $\mathbb{Q}$ Oracle (`src/exact_q_sinkhorn_jvp.py`) & Drop-In Library (`src/sinkhorn_jvp_scale.py`):**
   - Exact `fractions.Fraction` oracle (zero `float`, zero `math.sqrt` — pure integer/`Fraction` arithmetic) verifying every Lean witness, Sinkhorn alternating scaling convergence to exact fixed point, and `TangentOnly` JVP exactness vs symbolic Jacobian!
   - Clean, self-contained drop-in module `src/sinkhorn_jvp_scale.py` implementing:
     - `compute_two_sided_sinkhorn_scales(W, sigma_in, h_out, *, mode, iters)` (supports `gauge_free_bilinear` for `up`/`down` & `v`/`o`, and `epilogue_dequant` for `gate_proj`)
     - `tangent_only_row_sensitivity(forward_fn, params, x, rademacher_probes)` (exact forward-mode JVP estimator — zero backward graph!)
     - Empirically test on synthetic heavy-tailed SwiGLU blocks matching `wc-opti` Round 04 `L2_gate_proj` outlier statistics (read exact stats from `$HOME/Projects/wc-opti/round_04/` READ-ONLY!) across `NVFP4_g16`, `NVFP4_g64`, `INT4_g64` — comparing `Id`, `U_64`, `D^*` (1-sided), `D^* + U_64`, and **Two-Sided Sinkhorn-JVP (`L^* W R^*`) + `Id`/`U_64`**!
     - Include domain-valid R5 adversarial controls (permuted $h_i$, inverted $L^{-1}$, wrong-side scaling, sign-flipped SiLU gauge bug).
3. **Arm C — Verification & Packaging:**
   - Full test suite `tests/test_sinkhorn_jvp_exact.py` running `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s), `aletheia mutate` (`100%` kill rate!), `aletheia audit-check <dir> --safety-scan --lean-audit` (`0` findings, `0` host paths, `0` secrets).
   - Write concise `STUDY_REPORT.md` + `STAGE1_VERDICT.json` (with exact SHAs, real metrics, honest Law-4 `N0`/`N1` tags, and exact `wc-opti` Round 06 H200/B300 integration hook!).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: study path, Lean theorem count + `leanchecker --fresh RC=0`, exact `3x -I` + `mutate` kill %, headline quantitative wins/obstructions, `audit-check` findings count, and report SHA-256. End your final turn with `post_message` + `swarm_wait`.
