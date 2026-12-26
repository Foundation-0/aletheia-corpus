# Task: Exact-Operator Quantized Training Dynamics: RTN-vs-SR Crossover, Muon Newton-Schulz Escape Caustics & Low-Bit AdamW Cliffs (`Foundation-0/f0`)

You are executing an autonomous, CPU-only (`< 150 MiB` RAM, zero GPU, zero Lean `lake build`) exact-operator mathematical & empirical science strike for **`Foundation-0/f0`**.

## Mandatory Constraints
1. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY prose (`README.md`, report, PR body). Author git commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By` trailers in any committed file or PR body.
2. **Resource Caps:** CPU-only Python (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Clone `https://github.com/Foundation-0/f0.git` into `$HOME/.cache/aletheia-work/f0-quant-training-ns`, branch `feat/quant-training-newton-schulz`, match the exact canonical directory layout of PRs `#96..#103` (and avoid conflict with any open PR — check `gh pr list --repo Foundation-0/f0` first!), push & open PR on `Foundation-0/f0`, verify CI, then `rm -rf` the clone (`CLEANUP_OK=YES`).
3. **Verification Gate:** Zero bare `assert` statements in all Python scripts/tests (use explicit `if not ...: raise RuntimeError(...)`). Verify EVERY Python script under all 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. Run `$HOME/.local/bin/aletheia audit-check <pr_subdir> --safety-scan` and verify `PASS` (`0` findings).

## Local Context to Inspect First (Read-Only)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml02_wilkinson_caustic_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml09_looped_quant_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml11_neurips26_audits_receipt.txt`

## Scientific Objectives (Exact-Q Theorems, Honest Counterexamples & Out-of-Sample Multi-Seed CPU Ablations)
Strip low-precision training (`RTN` vs stochastic rounding `SR`, Muon Newton–Schulz matrix orthogonalization, and quantized AdamW optimizer state) to bare exact algebraic and stochastic operators:

1. **Exact-$\mathbb{Q}$ Round-to-Nearest (RTN) Stalling vs Stochastic Rounding (SR) Variance-Floor Crossover:**
   - Consider 1D/diagonal quantized quadratic descent $w_{t+1} = \mathcal{Q}((1 - \eta\lambda) w_t + \eta b)$ on uniform grid spacing $\Delta > 0$:
     - Prove exact-$\mathbb{Q}$ RTN dead-zone stalling interval $|(1-\eta\lambda)w - w + \eta b| < \Delta/2 \iff |\lambda w - b| < \frac{\Delta}{2\eta}$ (exact worst-case stationary bias $\frac{\Delta}{2\eta\lambda}$!).
     - Prove exact-$\mathbb{Q}$ Stochastic Rounding (SR) unbiased first-moment decay AND exact second-moment Bernoulli rounding variance $\operatorname{Var}(\operatorname{SR}(x)) = r(\Delta - r) \le \Delta^2/4$ (where $r = x - \Delta\lfloor x/\Delta\rfloor$), yielding exact stationary variance ceiling $\mathbb{E}[(w_\infty - w^*)^2] \le \frac{\Delta^2}{4 \eta\lambda(2 - \eta\lambda)}$!
     - **Exact Crossover & Honest Counterexample Theorem:** Derive the exact-$\mathbb{Q}$ crossover between RTN dead-zone squared bias $(\frac{\Delta}{2\eta\lambda})^2$ and SR stationary variance $\frac{\Delta^2}{4\eta\lambda(2-\eta\lambda)}$ — proving explicitly that SR wins strictly at small learning rates ($\eta\lambda < \frac{1}{2}$ or exact rational threshold!) **AND constructing explicit exact-$\mathbb{Q}$ witnesses where RTN strictly beats SR** when $\eta\lambda$ is large enough that SR's unbiased rounding noise injects more stationary MSE than RTN's small dead-zone!

2. **Exact Newton–Schulz Orthogonalization (`Muon`) Low-Bit Escape Caustics & Safe Pre-Normalization:**
   - Analyze both the exact classical cubic iteration $f_3(\sigma) = \frac{3}{2}\sigma - \frac{1}{2}\sigma^3$ and exact rational quintic Muon-style polynomials $f_5(\sigma) = a\sigma + b\sigma^3 + c\sigma^5$ (e.g., exact rationalizations of standard Muon `(3.4445, -4.7750, 2.0315)` = `(6889/2000, -191/40, 4063/2000)` and exact odd-polynomial minimax/Hermite variants):
     - Prove exact-$\mathbb{Q}$ contraction basins ($0 < \sigma < \sqrt{3}$ for cubic; exact rational upper escape root $\sigma_{\mathrm{esc}}$ for quintic!) and exact **quantized escape caustic**: if matrix-product rounding error $\varepsilon$ pushes a singular value above $\sigma_{\mathrm{esc}}$, Newton–Schulz diverges super-exponentially (`3^k` / `5^k` blow-up!).
     - Prove exact sensitivity of $X_{k+1}$ to low-bit (`BF16`/`FP16`/`FP8 E4M3`/`FP4 E2M1`) quantization of $G_k = X_k X_k^\top$ (where ill-conditioned matrices suffer catastrophic small-singular-value obliteration or orthogonality loss $\|X_k^\top X_k - I\|_F$).
     - Prove exact safe pre-normalization damping factor $\alpha_{\mathrm{safe}}$ guaranteeing `0` escapes under bounded norm/matmul rounding error $\varepsilon$.

3. **Exact-$\mathbb{Q}$ Low-Bit AdamW Second-Moment $v_t$ Underflow & Step-Amplification Cliff:**
   - Analyze quantized second-moment storage $\hat v_t = \mathcal{Q}(v_t)$ in AdamW update $\Delta w_t = -\eta \frac{\hat m_t}{\sqrt{\hat v_t} + \epsilon}$:
     - Prove exact worst-case step amplification factor when linear/blockwise quantization rounds a small positive $v_t > 0$ to `0` (amplification $\frac{\sqrt{v_t}+\epsilon}{\epsilon}$) vs logarithmic / dynamic-exponent storage (`FP8`/`log-quant`) where relative error in $\sqrt{\hat v_t}$ stays uniformly bounded $(1 \pm \delta)^{-1/2}$ across orders of magnitude!
     - Construct exact-$\mathbb{Q}$ witnesses comparing linear blockwise `INT4`/`INT8` vs log-scale/exponent `FP8` second-moment quantization (`0` denominator cliffs vs catastrophic amplification spikes).

4. **Multi-Seed Out-of-Sample CPU Ablations + Matched Nulls (`>= 24` Seeds, `< 150 MiB` RAM):**
   - Benchmark (a) RTN vs SR across step sizes $\eta\lambda$ (verifying both crossover sides!), (b) cubic vs quintic Newton–Schulz orthogonalization across condition numbers $\kappa \in \{1, 10, 100, 1000\}$ under `FP32`/`BF16`/`FP16`/`FP8`/`FP4` with and without safe pre-normalization (plus matched orthogonal/isotropic nulls), and (c) linear vs log-scale quantized AdamW on ill-conditioned quadratic spectra.

5. **Mandatory Recursive "Why?" Peeling to Bedrock & Unlock Horizon:**
   - Include a dedicated section in `ANALYSIS.md` peeling *"Why?"* down to mathematical/physical bedrock (bias-variance trade-off of deterministic vs randomized quantization, unstable fixed-point repeller $\sigma_{\mathrm{esc}}$ of superlinear polynomial roots, and scale-invariance of logarithmic vs linear quantization under division), explicitly including `BEDROCK_MARKER: YES`.

## Repository Packaging & Shipping (`Foundation-0/f0`)
1. Inspect `Foundation-0/f0` structure and create a clean disjoint subdirectory (matching PRs `#96..#103`) on branch `feat/quant-training-newton-schulz`.
2. Include `README.md` (`apros` voice, honest `N0`/`N1` tags), `ANALYSIS.md` (`BEDROCK_MARKER: YES`), exact-$\mathbb{Q}$ + multi-seed ablation verifier script(s), and compact deterministic JSON summary (`WEIGHTS=0`).
3. Verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) and `$HOME/.local/bin/aletheia audit-check <dir> --safety-scan` (`PASS`, `0` findings).
4. Commit (`Ahraz Arifuddin <shahid@askaconsult.com>`), push, open PR on `Foundation-0/f0` via `gh pr create --body-file - <<'EOF'` (`apros` voice), check CI status, and `rm -rf $HOME/.cache/aletheia-work/f0-quant-training-ns` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml15_quant_training_ns_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`
- Exact RTN-vs-SR crossover & counterexample numbers, cubic/quintic Newton–Schulz escape roots & `FP8`/`BF16`/`FP4` escape counts, AdamW denominator cliff numbers, and 24-seed ablation summary
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `BEDROCK_MARKER=YES`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
