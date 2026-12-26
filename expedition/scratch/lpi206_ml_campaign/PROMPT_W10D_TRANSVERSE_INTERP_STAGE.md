# W10-D · Stage Certified W6-B..W10-A Mechanistic Tomography Suite for `Moissanite-Labs/transverse-interp` (`codex/gpt-6.1-terra`)

## Goal (`SOP-14` Build-in-Public Org Capture — Local Branch Staging Only)
Package our certified mechanistic interpretability discoveries (`W6-B` through `W10-A`) into a clean, self-contained, CI-ready PR branch in our own public org repo **`Moissanite-Labs/transverse-interp`** so zero groundbreaking code/operators remain stranded in local scratch.

**DO NOT run `git push` or `gh pr create` yet** — stage and verify the clean local branch so we can either fold in `W11-A` (currently running) or push & open the PR immediately after!

## Step 1 · Locate Repo & Create Clean Branch (Zero Interference with Existing Branches)
- Find the local checkout of `Moissanite-Labs/transverse-interp` (check `$HOME/Projects/transverse-interp` or `$HOME/Projects/expedition/publish/` or git remotes; if a worktree is dirty or checked out on another PR branch like `#34`, create a clean separate worktree under `scratch/lpi206_ml_campaign/transverse_interp_pr_wt` from `origin/main` or `main`!).
- Inspect existing directory structure, coding conventions, `pyproject.toml`, tests, and GitHub CI workflows so the new package integrates seamlessly with zero regressions to existing tests.
- Create branch **`feat/swiglu-damper-and-fingerprint-tomography`** off `origin/main` (or `main` if current).
- Set `GIT_AUTHOR_NAME="Ahraz Arifuddin"`, `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`, `GIT_COMMITTER_NAME="Ahraz Arifuddin"`, `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.

## Step 2 · Clean Library-Grade Modules & Reproducible Receipts
Read the key source scripts and reports in `scratch/lpi206_ml_campaign/`:
- `SOP27_WHY_PEEL_W7A_SURPRISE_AND_SWIGLU_CIRCUIT.md`, `RECEIPT_W7A.md`, `RECEIPT_W7B.md`
- `SOP27_WHY_PEEL_W8A_MINIMAL_FINGERPRINTS.md`, `RECEIPT_W8A.md`
- `SOP27_WHY_PEEL_W9A_CAUSAL_SPLIT_AND_NUMBERLINE.md`, `RECEIPT_W9A.md`
- `SOP27_WHY_PEEL_W10A_SPECTRAL_LAPLACIAN.md`, `RECEIPT_W10A.md`
- Corresponding probe scripts under `scratch/lpi206_ml_campaign/scripts/` (inspect math formulas & edge-case guards).

Implement clean, modular, dependency-light (`numpy` / pure Python / optional `torch` only when explicitly invoked) modules fitting the repo's layout (e.g., under the repo's package directory):
1. **SwiGLU Value-vs-Gate Jacobian & Reactive Response Operator (`swiglu_damper.py`):**
   - Exact reactive response decomposition: `y = x + a`, `b = f(x)`, `m = f(y)`, `r = m - b`, directional feedback gain `g = <r, a> / ||a||^2`, negative parallel projection `q = min(0, g) a`, and exact counterfactual states `cancel_off = h - q`, norm-matched orthogonal control `matched_orth`, and `no_response = y + b` (verifying `<m - b - q, a> = max(g, 0) ||a||^2`!).
   - Exact analytic SwiGLU Jacobian split along direction `a` into **Value branch** `W_down (silu(W_gate u) * (W_up a))` vs. **Gate branch** `W_down ((silu'(W_gate u) * (W_gate a)) * (W_up u))` with finite-difference verification helper.
2. **Cross-Lineage Minimal-Input & Spectral-Laplacian Tomography (`fingerprint_tomography.py`):**
   - Top-`k` outlier-pillar SVD projection & semantic-tail stripping.
   - Linear CKA, mutual `k`-NN (`mKNN@k`), Orthogonal Procrustes `R² = 1 - min ||A - BQ||_F^2 = 2 ||A^T B||_* - 1` (plus exact rank-1 upper bound `2 sqrt(s_1) - 1`).
   - Exact parameter-free spectral graph templates: Path Laplacian `P3` (`cos(j pi (k+1/2)/N)`, `j=1,2,3`, eigenvalues `2 - 2 cos(j pi / N)`) and Cycle Laplacian `C2`/`C3` (`cos/sin(2 pi k / N)`, eigenvalues `2 - 2 cos(2 pi / N)`), exact Laplacian eigen-residual check (`< 1e-13`), wrap ratio `d(0, N-1)/d(0, floor(N/2))`, and exact `(1 + count) / (B + 1)` permutation `p`-values.
3. **Structured Findings & Verified Empirical Table (`docs/` or `results/` per repo convention):**
   - Concise, clean technical doc summarizing the verified empirical benchmarks from `W6-B` through `W10-A` across `Qwen2.5-{0.5B,1.5B,1.5B-Instruct}`, `SmolLM2-360M`, and `Hone-0-v2-600Cell-Muon-125M` — INCLUDING BOTH the certified discoveries AND the four honest `W10-A` falsifications (`W_embed` static lookup suffices on `Input: d`, `0..9 <-> a..j` fails at `<=0.637`, strict open/cyclic split fails, MLP/`q` fails universal sharpening on passive lookup) + the Muon-vs-Hadamard quantization law!
   - **Zero host paths (`[REDACTED_SECRET:unix_home_path]`)**, **zero internal IDs** (`SOP-*`, `LPI-*`, `W*-*` wave codes — use clean descriptive names!), **zero weights (`WEIGHTS=0`)**, **zero secrets**.

## Step 3 · Rigorous Offline Verification (`3× R4`, `0` Bare Asserts)
- Write comprehensive deterministic offline tests covering every algebraic identity (SwiGLU Value+Gate finite-difference exactness `< 1e-6`, `<m-b-q, a> = max(g,0)||a||^2`, Path/Cycle Laplacian eigenvalue residuals `< 1e-13`, Procrustes rank-1 upper bound `2 sqrt(s_1) - 1`, permutation `p`-value monotonicity, `mKNN@k` / CKA invariants, zero-denominator/degenerate guards).
- **ZERO bare `assert` statements** in all new/modified `.py` files (use `unittest.TestCase` methods like `self.assertAlmostEqual` / `self.assertTrue` in tests and explicit `if ...: raise ValueError(...)` in library code; verify `ast.Assert == 0` via AST check!).
- Run the repo's existing tests + new tests under **all 3 R4 modes** (`-I -B`, `-I -O -B`, `-I -B -W error` using `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`).
- Run `$HOME/.local/bin/aletheia audit-check` on the new/changed files (or worktree diff) to verify `0` leaks, `0` `/home/` paths, `0` secrets.
- Commit cleanly on `feat/swiglu-damper-and-fingerprint-tomography`.

## Step 4 · Receipt
Write `scratch/lpi206_ml_campaign/RECEIPT_W10D_TRANSVERSE_INTERP_STAGE.md` (`<=20` lines): worktree path, branch name, base SHA, commit SHA, files added, AST bare asserts = 0, existing + new test counts across all 3 R4 modes, leak check = 0.
