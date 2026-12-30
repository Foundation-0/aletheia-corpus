# Mission: ASTRA-8 — Exact-Operator Audit, Falsification & Transfer of `evaccorp/spinor_loop_transformer` (incl. Issue #1 / `theory-feedback.md`) and `evaccorp/HexODE`

Work strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `< 3 GiB` RAM, zero GPU usage, zero Lean builds — another worker currently owns the RTX 3080 GPU).

## T^0 Portal Inputs (Already Harvested Locally)
All raw artifacts live under `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/portal_dec30_evaccorp_jugendtraum/raw/`:
1. `spinor_loop_transformer.txt` (362 KB, full text of the 101-page PDF)
2. `spinor_issue_1_body.md` (17 KB) and `theory-feedback.md` (16 KB — full gist from Issue #1 by `graovascoq`)
3. `HexODE/` (full repo clone @ `e62e94ab0b183ff630d902e62c436748659ec076`, including `paper/prng_peeling_algorithm.tex`, `paper/hex_chiral_pde_complete_monograph.tex`, `src/`, `weights/`)

Also inspect our relevant internal baselines (read targeted slices only):
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/` (check any SpinorFlow / U7 contractive quaternion observer / Weft-Loom / HoloSphere references)

## Strict Research & Falsification Objectives (Laws 2, 3, 4, 5)

Do NOT accept ANY third-party claim at face value — remember `spinor_loop_transformer` self-declares as an LLM-generated working paper with no code, and Issue #1 (`theory-feedback.md`) makes bold theoretical claims that must be mathematically proved OR falsified with explicit counterexamples!

### Part A — Mathematical Proof vs Counterexample Audit of the 5 Core Operators in `spinor_loop_transformer` + `theory-feedback.md`
Read `theory-feedback.md` completely and the relevant mathematical sections of `spinor_loop_transformer.txt`, then rigorously prove or falsify EACH operator analytically AND via exact rational (`fractions.Fraction` / `SymPy`) + FP64 CPU experiments:

1. **Hopf Stability Wall:**
   $$\left(\frac{|\gamma|}{\alpha}\right)_{\mathrm{Hopf}} = \frac{\lambda_1 + \lambda_2}{2\|\mathcal{K}_A\|}$$
   - Derive the exact linearized Jacobian $M(\alpha, \gamma) = -(\alpha I + \gamma J)\mathcal{K}$ (or whatever exact sign/block structure `theory-feedback.md` defines) on $T_{\mathbf{s}} S^2$ / $(S^2)^C$.
   - **Check carefully:** Is this formula an EXACT equality for a 2D / single-spin coupled system, a SUFFICIENT lower bound for general $n$-spin systems with skew-symmetric antisymmetric part $\mathcal{K}_A$, or FALSE in general? Construct explicit minimal counterexamples if it fails for $n > 2$ or non-normal $\mathcal{K}$, AND prove the exact sharp theorem (and test on $S^2/S^3$ LLG integrators to `< 1e-12`)!

2. **Equilibrium Cancellation Theorem:**
   $$\int_0^\infty (\alpha I + \gamma J)\, e^{-\tau (\mathcal{K}^*)^\top (\alpha I + \gamma J)}\, d\tau = \big((\mathcal{K}^*)^\top\big)^{-1}$$
   - Prove this exactly by elementary matrix calculus (integration of $\frac{d}{d\tau} e^{-\tau A}$!), pin down the EXACT necessary and sufficient stability condition (all eigenvalues of $(\mathcal{K}^*)^\top (\alpha I + \gamma J)$ have strictly positive real part), AND check what happens when $\mathcal{K}^*$ is non-symmetric or singular or at the Hopf wall!
   - **High-+EV ML Implication:** If exact, this means the implicit differentiation adjoint at equilibrium is **completely independent of the precession-to-damping ratio $\gamma/\alpha$** inside the stability region, while precession $\gamma$ can accelerate settling! Verify quantitatively whether nonzero $\gamma$ actually accelerates convergence of the implicit adjoint / forward fixed point on realistic non-normal coupling matrices, OR find where it hurts!

3. **Antipode-Safe Equilibrium Residual:**
   $$\mathcal{R}_+(\mathbf{s}, \mathbf{H}) = \|\mathbf{s}\times\mathbf{H}\|^2 + \big[\max(0, -\mathbf{s}\cdot\mathbf{H})\big]^2$$
   - Compare against naive $\mathcal{R}_0(\mathbf{s}, \mathbf{H}) = \|\mathbf{s}\times\mathbf{H}\|^2$ (which is ALSO used in Peer's Guided Capacity Expansion SpinorFlow $\mathcal{L}_{\mathrm{eq}} = \lambda_{\mathrm{eq}}(\|\mathbf{s}_K \times \mathbf{h}_{\mathrm{eff}}\|^2 + \mu^{-1}\|\mathbf{v}_K\|^2)$!).
   - Prove exact regularity ($C^1$ with Lipschitz gradient across $\mathbf{s}\cdot\mathbf{H} = 0$, unique global minimum at $\mathbf{s} = +\hat{\mathbf{H}}$, strictly positive gradient everywhere on the antipodal hemisphere $\mathbf{s}\cdot\mathbf{H} < 0$, eliminating the antipodal false zero at $\mathbf{s} = -\hat{\mathbf{H}}$!).
   - Check the exact second-order curvature / Hessian near $\mathbf{s} = +\hat{\mathbf{H}}$ and across the equator $\mathbf{s}\cdot\mathbf{H} = 0$, and test on synthetic $S^2/S^3$ fixed-point settling (with random initializations including near-antipodal states) whether $\mathcal{R}_+$ strictly eliminates antipode trapping and cuts depth extrapolation drift!

4. **Conformal $\mathrm{Spin}^+(D,1)$ Möbius Integrator (Zero-Square-Root $O(D)$ Retraction, $\tilde{v}_{\max}=0.40$) & 12-FLOP Dyadic Step-Halving & WY-Delta Non-Abelian Quaternion Recurrence:**
   - Extract exact equations from `spinor_loop_transformer.txt` and `theory-feedback.md`.
   - Verify exact $S^{D-1}$ norm preservation ($\|s'\|^2 = 1$ algebraically in exact $\mathbb{Q}$!), verify the claimed $D=3$ collapse to LLG on $S^2$, benchmark FP64 drift & step accuracy vs standard Cayley retraction and BAOAB splitting on CPU, and check the WY-Delta chunkwise quaternion parallel scan algebra (associativity, error bounds, FLOP count).

5. **Causal Block-Triangular Spectral Theorem** (from `theory-feedback.md`):
   - Prove or falsify: does strictly causal coupling genuinely forbid Hopf bifurcations across tokens, or can intra-token channel couplings still induce Hopf instability?

### Part B — Audit & Adversarial Falsification of `evaccorp/HexODE` (`prng_peeling_algorithm.tex` & `ExactXAXB`)
1. Read `HexODE/paper/prng_peeling_algorithm.tex` and key equations from `HexODE/paper/hex_chiral_pde_complete_monograph.tex` + verify key kernel formulas in `HexODE/src/` (CPU read-only audit, do not invoke `nvcc` or GPU!).
2. **Test the Peel-to-PRNG Hypothesis on Controlled CPU Synthetic Targets:**
   - Construct clean planted-structure matrices (e.g., chiral $S^2$-LLG + low-rank / sparse structured component + isotropic Gaussian bulk, AND adversarial structured-null / heavy-tailed / orthogonal-reservoir counterexamples).
   - Run the Peel-to-PRNG replacement test + causal row-permutation falsification test + Marchenko–Pastur bulk test.
   - Determine precisely WHEN Peel-to-PRNG cleanly recovers the exact analytical operator vs WHEN PRNG replacement and row-permutation falsification disagree (minimal counterexample!).
3. **Strip `ExactXAXB` & Chiral $30^\circ/120^\circ$ Dzyaloshinskii–Moriya $S^2$-LLG to Bare Operators:**
   - Identify exact contractive conditions (`16/16 < 0.82` spectral contraction, Huber quartic Landau–Ginzburg stabilizer, 4-scalar $\sigma$-paired Yukawa Green's kernel) and map concrete, falsifiable transfers into our `U7` contractive quaternion observer, `SpinorFlow`, `Weft-Loom`, and `HoloSphere`.

### Part C — Exact-Arithmetic (`3x R4`) Verification Suite & Stage-2 GPU Experiment Design
Write a self-contained verification script `verify_evaccorp_operators.py` (using exact `int`/`fractions.Fraction` for algebraic identities + deterministic FP64 checks for dynamical trajectories, ZERO bare `assert`s, explicit negative controls that fail when formulas/signs are perturbed) and verify `3x R4` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, byte-identical output, 0-byte stderr).

Write a crisp, high-signal final report `./ASTRA08_EVACCORP_SPINOR_HEXODE_REPORT.md` containing:
- Exact verdict per operator (`PROVED_EXACT`, `PROVED_WITH_STRONGER_HYPOTHESIS`, `SHARPENED`, `FALSIFIED_COUNTEREXAMPLE`, `PARTIAL`)
- Verbatim formulas + exact proofs or minimal counterexamples
- Concrete Stage-2 RTX 3080 GPU experiment design (highest-+EV transfer into `Moissanite-Labs/{weft-loom,holosphere,kernels}` and `SpinorFlow`, ready to run once `ASTRA-6` finishes)
- `3x R4` verification output and SHA-256 hashes.
