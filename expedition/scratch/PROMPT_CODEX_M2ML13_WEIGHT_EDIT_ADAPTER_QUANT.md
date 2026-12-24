# Task: Exact-Operator Multi-Adapter Weight-Edit Composition, Quantization Commutators & Looped-LM Frechet Interference (`Foundation-0/f0`)

You are executing an autonomous, CPU-only (`< 150 MiB` RAM, zero GPU, zero Lean `lake build`) exact-operator mathematical & empirical science strike for **`Foundation-0/f0`**.

## Mandatory Constraints
1. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY prose (`README.md`, report, PR body). Author git commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `SGQ4`, `P537`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By` trailers in any committed file or PR body.
2. **Resource Caps:** CPU-only Python (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Clone `https://github.com/Foundation-0/f0.git` into `$HOME/.cache/aletheia-work/f0-weight-edit-commutator`, branch `feat/weight-edit-quant-commutator`, match the exact canonical directory layout used by recent PRs `#96..#102` (inspect repo structure first — zero conflict with any existing PR!), push & open PR on `Foundation-0/f0`, verify CI, then `rm -rf` the clone (`CLEANUP_OK=YES`).
3. **Verification Gate:** Zero bare `assert` statements in all Python scripts/tests (use explicit `if not ...: raise RuntimeError(...)`). Verify EVERY Python script under all 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. Run `$HOME/.local/bin/aletheia audit-check <pr_subdir> --safety-scan` and verify `PASS` (`0` findings).

## Local Context to Inspect First (Read-Only)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml01_05_consolidation_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml04_isp_asafe_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml09_looped_quant_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml12_asym_kv_quant_receipt.txt`

## Scientific Objectives (Exact-Q Theorems, Minimal Counterexamples & Out-of-Sample Multi-Seed CPU Ablations)
Strip multi-adapter weight-edit composition (LoRA merging, weight-edit files, TIES/DARE sign-voting, metric-orthogonal projection, quantized adapter merging, and weight-tied looped-block editing) to bare exact operators:

1. **Exact Metric-Weighted Adapter Interference Gram Operator & Schur-Optimal Projection:**
   - Given base weight $W_0$ and $k$ low-rank weight edits $\Delta W_1, \dots, \Delta W_k$ evaluated under task-input covariance / calibration Gram matrix $G_b \succeq 0$ and output metric $L_{ws} \succeq 0$, the exact interference energy of a linear combination $\Delta W(\alpha) = \sum_{j=1}^k \alpha_j \Delta W_j$ is governed by the exact $k\times k$ cross-edit Gram matrix:
     $$\mathcal{M}_{ij} = \operatorname{tr}\!\left(L_{ws}\,\Delta W_i\,G_b\,\Delta W_j^\top\right).$$
   - Prove exact-$\mathbb{Q}$ (`fractions.Fraction` / `int`, zero shared code between symbolic oracle and verifier):
     - Exact condition-number & orthogonal-additivity bound: when $|\cos_{L,G}(\Delta W_i, \Delta W_j)| \le \varepsilon$ across $k$ unit-energy edits, $\kappa(\mathcal{M}) \le \frac{1 + (k-1)\varepsilon}{1 - (k-1)\varepsilon}$ (specializing at $k=2$ to exact $\frac{1+|\cos|}{1-|\cos|}$ and orthogonal $\kappa=1$, with $\sqrt{2}$ crossover at $|\cos| = (\sqrt{2}-1)/(\sqrt{2}+1) = 3 - 2\sqrt{2}$).
     - Exact right-projected ($G_b$-Schur complement) nullspace edit vs naive Euclidean projection vs two-sided projection: prove exact zero collateral drift on anchor subspace $U$ ($\Delta W_{\mathrm{proj}} U = 0$) AND quantify exact forgone target gain via the Schur complement norm $\|A^{-1} B y\|_A^2$ (matching `M2ML-04` and `Braid 3` without vocabulary smuggling!).
     - **Honest Counterexamples Refuting Heuristic Merging (TIES Sign-Voting & DARE Random Drop):** Construct explicit minimal exact-$\mathbb{Q}$ adapter pairs where (a) TIES majority sign-voting flips a critical low-magnitude high-leverage coordinate and increases calibration loss strictly above BOTH raw averaging and $G_b$-orthogonal projection, and (b) DARE random dropping with unbiased $1/(1-p)$ rescaling strictly increases expected task quadratic risk $\mathbb{E}[\operatorname{tr}(L_{ws}\Delta W_{\mathrm{DARE}} G_b \Delta W_{\mathrm{DARE}}^\top)]$ by exact factor $\frac{p}{1-p} \sum \text{diag-energy}$ (exact link to our Bernoulli second-moment variance operator!).

2. **Exact Quantize-Then-Merge vs Merge-Then-Quantize Commutator $\mathcal{C}(\Delta W_1, \dots, \Delta W_k) = \mathcal{Q}(\sum_i \Delta W_i) - \sum_i \mathcal{Q}(\Delta W_i)$:**
   - Analyze low-bit weight-edit storage (`INT2`/`INT3`/`INT4`/`FP4 E2M1`):
     - Prove exact sharp worst-case error growth of independent adapter quantization $\sum_i \mathcal{Q}(\Delta W_i)$ vs fused quantization $\mathcal{Q}(\sum_i \Delta W_i)$ as a function of adapter count $k$ and cancellation ratio (when $\sum_i \Delta W_i$ has destructive cancellation vs constructive alignment!).
     - Prove exact-$\mathbb{Q}$ conditions under which **independent per-adapter quantization beats fused quantization** (when one adapter has huge dynamic range $\max|\Delta W_1| \gg \max|\Delta W_2|$ that crushes $\Delta W_2$ into zero under shared fused scale!) AND when **fused quantization strictly beats independent quantization** (when equal-scale adapters suffer $k\times$ coherent rounding accumulation or dead-zone cancellation!). Give minimal exact-$\mathbb{Q}$ witnesses for BOTH directions!
     - Derive exact guard-bit / aligned-carry integer bit width required for lossless fixed-point composition of $k$ quantized low-rank factors $A_i B_i^\top$ (exact `b + f + g` carry bound for matrix products!).

3. **Weight-Tied Looped-Block Edit Amplification (Discrete Frechet Derivative / Sylvester Commutator):**
   - For a weight-tied looped block $h_{t+1} = W h_t$ perturbed by weight edit $W \mapsto W + \Delta W$:
     - Exact first-order unroll sensitivity is the discrete Frechet derivative $D_T(W)[\Delta W] = \sum_{j=0}^{T-1} W^j \Delta W W^{T-1-j}$ (and exact full expansion $(W+\Delta W)^T - W^T$).
     - Prove exact-$\mathbb{Q}$ formulas comparing commuting vs non-commuting edits ($[W, \Delta W] = 0$ vs $[W, \Delta W] \ne 0$) and Jordan-block base weights $W = \lambda I + N$: show exact polynomial amplification $\binom{T}{2}, \binom{T}{3}$ in the non-normal Jordan corner (proving why a tiny adapter edit that looks harmless at depth $T=1$ blows up quadratically/cubically under weight-tied looping!) AND exact contractive edit-norm safety radius $\|\Delta W\|_2 < 1 - \|W\|_2$ (normal) vs exact Jordan-scaled radius (non-normal).

4. **Deterministic Multi-Seed Out-of-Sample CPU Ablations + Matched Nulls (`>= 20` Seeds, `< 150 MiB` RAM):**
   - Benchmark raw averaging, TIES sign-voting, DARE rescaled drop, Euclidean projection, and exact $G_b$-Schur projection across `>= 20` deterministic seeds under both full precision and `INT4`/`FP4` fused vs per-adapter quantization, with matched randomized-subspace nulls. Report exact wins, ties, AND honest failure modes (e.g., ill-conditioned $G_b$ needing ridge regularization $G_b + a I$).

5. **Mandatory Recursive "Why?" Peeling to Bedrock & Unlock Horizon:**
   - Include a dedicated section in `ANALYSIS.md` peeling *"Why?"* layer by layer to algebraic/physical bedrock (non-linearity of rounding / failure of homomorphism $\mathcal{Q}(x+y) \ne \mathcal{Q}(x)+\mathcal{Q}(y)$, non-commutativity of matrix multiplication & expectation/variance Jensen gap, and rank-metric trade-off), explicitly including `BEDROCK_MARKER: YES`.

## Repository Packaging & Shipping (`Foundation-0/f0`)
1. Inspect `Foundation-0/f0` structure and create a clean disjoint subdirectory (e.g., `experiments/weight_edit_quant_commutator/` or matching existing PR `#96..#102` layout) on branch `feat/weight-edit-quant-commutator`.
2. Include `README.md` (`apros` voice, honest `N0`/`N1` tags), `ANALYSIS.md` (`BEDROCK_MARKER: YES`), exact-$\mathbb{Q}$ + multi-seed ablation verifier script(s), and compact deterministic JSON summary (`WEIGHTS=0`).
3. Verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) and `$HOME/.local/bin/aletheia audit-check <dir> --safety-scan` (`PASS`, `0` findings).
4. Commit (`Ahraz Arifuddin <shahid@askaconsult.com>`), push, open PR on `Foundation-0/f0` via `gh pr create --body-file - <<'EOF'` (`apros` voice), check CI status, and `rm -rf $HOME/.cache/aletheia-work/f0-weight-edit-commutator` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml13_weight_edit_commutator_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`
- Exact theorems, dual fused-vs-independent quantization witnesses, TIES/DARE exact-$\mathbb{Q}$ counterexamples, looped Frechet amplification bounds, and `>= 20`-seed ablation numbers
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `BEDROCK_MARKER=YES`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
