# LPI-120 Strike M2ML-01 + M2ML-05 — Anisotropic PC-WSC Haynsworth-Schur Consolidation & Woodbury-Tikhonov Spectral Optimality (Exact-Q + CPU Stage-1 Benchmark, SOP-27 Peel, Org PR & sleep_paper Weave Spec)

You are an autonomous frontier mathematical-ML engineer executing the #1 and #5 top-ranked exact-operator **Math -> ML** unlock strikes (`M2ML-01` + `M2ML-05`) from our `LPI-120` 4M-context bridge radar (`scratch/math_to_ml_bridge_4m/`).

## Primary Inputs (Read Before Starting)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math_to_ml_bridge_4m/` — read `STAGE_AB_OPERATOR_LEDGER.md`, `MATH_TO_ML_UNLOCK_RANKING.md`, `MATH_TO_ML_UNLOCKS.json`, `verify_math_to_ml_bridge.py`, and `MATH_TO_ML_BRIDGE_CERT.json` (especially Bridges `B1` and `B3` + `SLEEP_PAPER_WEAVE_CANDIDATES`).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/fs04_reduced_quotient_receipt.txt` & `frontier_fs04_reduced_quotient/` (`math0#149`: Gauss-Markov fiber split, Haynsworth/Sylvester inertia $\mathrm{Hess}\,\tilde F = \frac{1}{J}(2I - \frac{1}{d}S^{-1})$, exact PSD gap $\frac{1}{dJ}S^{-1}(2dS-I)^2 \ge 0$).
3. Inspect our actual ML repos (read-only lookup of exact org/repo slugs & existing PC-WSC / sleep-phase consolidation code via `gh repo list siliconcordat` / `gh repo list Moissanite-Labs` / `gh repo list Foundation-0` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/crystals/coordinator_crystal.md` Slot 1 equations for `PC-WSC` $H_a = H + aI$, `hA16BG128`, `SGQ4`, `P537`, and `sleep_paper` drafts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/`!).
4. Load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for ALL public GitHub prose.

## Hard Safety, Host & Hygiene Constraints
- **STRICT `H4` COMPLIANCE:** This is an ML/quantization/interpretability/consolidation strike running on `codex` (`gpt-6.3-astra`). Do NOT invoke Claude anywhere.
- **CPU-ONLY + LOW RAM (`K-06`):** Host `MemAvailable < 1 GiB` and `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`. Use `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, keep peak child RAM `< 500 MiB`, use pure exact-$\mathbb{Q}$ (`fractions.Fraction`) for all algebraic proofs/theorems and `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (CPU-only NumPy/PyTorch small-matrix benchmarks, $d \le 128$, deterministic seeds!) for realistic synthetic/controlled Stage-1 quantization & LoRA/consolidation benchmarks!
- **`THIRD_PARTY_PRS=0`:** Push ONLY to our own public org repo (either `siliconcordat/siliquant` or `Moissanite-Labs/transverse-interp` — inspect which repo owns PC-WSC / sleep-phase spectral consolidation and matches best; verify exact repo slug via `gh repo view`!).
- **Exact Verification (`Laws 3, 4, 5`):** ZERO bare `assert`s; enforce `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`); `$HOME/.local/bin/aletheia audit-check --safety-scan PASS` (`0` findings); **ZERO vocabulary smuggling** — every ML claim must follow from an exact equation AND survive adversarial matched-null benchmarks!
- **Public Repo Hygiene:** Author+committer `Ahraz Arifuddin <shahid@askaconsult.com>`, `0` `Co-Authored-By` trailers, `0` internal IDs (`LPI-*`, `M2ML-*`, `SOP-*`, `K-*`, `EXP-*`, `Track *`, `SGQ4`, `P537`, `FS-0*`), `0` AI vendor/model names, `0` `/home/<user>` paths, HTTPS clone in `$HOME/.cache/aletheia-work/m2ml01-ship` + `rm -rf` post-push (`CLEANUP_OK`).

## Scientific & Engineering Objectives (Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml01_05_haynsworth_pcwsc/`)

### 1. Exact Mathematical Unification (`N1` Theorems — Proved Over $\mathbb{Q}$ / Real SPD Matrices)
Derive and prove completely from first principles:
1. **Anisotropic Haynsworth–PC-WSC Equivalence & Exact Fiber-Split Error Theorem:**
   - Given a block/coupled curvature matrix $H = \begin{pmatrix} H_{AA} & H_{AB} \\ H_{BA} & H_{BB} \end{pmatrix} \succ 0$ (or positive-semidefinite with near-singular fiber directions as in low-bit GPTQ/AWQ/PC-WSC weight quantization and multi-task LoRA/weight-edit subspaces):
   - Prove the exact **Gauss–Markov fiber split** decomposing total quantization / weight-edit quadratic distortion $\Delta w^\top H_a \Delta w$ into an **exact Schur-complement quotient term** on the retained/active subspace plus an **exact orthogonal fiber residual**, matching `math0#149`'s exact inertia law $\mathrm{In}(H_a) = \mathrm{In}(H_{AA}) + \mathrm{In}(S_a)$!
   - Prove the **exact condition-number & Wilkinson-tube ejection theorem** comparing **isotropic PC-WSC** ($H_a = H + a\bar h I$, our prior `siliquant#143/#144` baseline) against **anisotropic / Schur-matched spectral damping** ($H_D = H + D$ derived from the exact PSD gap $\frac{1}{dJ}S^{-1}(2dS - I)^2 \ge 0$ and per-eigenspace damping!). Specifically prove **WHEN anisotropic damping strictly dominates isotropic PC-WSC** (and **EXACTLY WHEN isotropic wins or ties** — honest Law-4 boundary!).
2. **Woodbury–Tikhonov AM-GM Spectral Consolidation Optimality & Exact $4^{-b}$ Bit-Width Law (`M2ML-05`):**
   - For sleep-phase spectral consolidation / ridge shrinkage $W_{\text{cons}} = (H + aI)^{-1} H W_{\text{wake}} = F_{\text{WT}}(H, a) W_{\text{wake}}$:
   - Prove the exact **Woodbury–Tikhonov AM-GM inequality** $\lambda(1 - F_{\text{WT}}(\lambda, a))^2 \le \frac{(1 - \gamma)^2 a}{4}$ (pinning exact notation, hypotheses on $\gamma$, exact equality locus $\{\lambda = a\}$, and exact excess distortion $\mathrm{tr}(\Delta (H + aI)\Delta^\top) \ge 0$).
   - Prove the exact **$4^{-b}$ bit-width scaling law** coupling quantization step $\Delta_b \propto 2^{-b}$ (variance $\propto 4^{-b}$) to the optimal consolidation damping $a^*(b)$: specifically prove the closed-form optimal $a^*(b)$ minimizing total `(quantization-noise amplification + consolidation bias)` across bit widths $b \in \{2, 3, 4, 8\}$!
   - Test & prove the exact obstruction where naive unconstrained fiber rounding amplifies cross-subspace interference unless projected onto the Haynsworth Schur complement (connecting directly to `SGQ4`'s near-orthogonal subspace separation!).

### 2. Falsifiable CPU Stage-1 Benchmarks (Controlled Synthetic + Realistic Ill-Conditioned LLM-Scale-Spectrum Matrices, Matched Nulls & Kill Gates!)
Build deterministic, zero-shared-code verification & benchmark suite `verify_m2ml01_05_consolidation.py` (`0` bare `assert`s, `3× -I` exact):
- **Part A (Exact-$\mathbb{Q}$ Algebraic Suite):** Verify ALL identities, Schur-complement inertia theorems, PSD gap certificates, AM-GM equality locus $\{\lambda = a\}$, and exact closed-form $a^*(b)$ optimality over exact `fractions.Fraction` matrices (`>= 500` exact checks + `>= 8` adversarial mutation kills that MUST fail!).
- **Part B (Deterministic CPU Quantization & Multi-Task Consolidation Benchmark — Realistic Power-Law / Outlier Spectra):**
  - Simulate ill-conditioned layer Hessians matching real LLM activation spectra (power-law eigenvalues spanning $10^6\times$ dynamic range + outlier channels + coupled two-task LoRA/weight-edit blocks, seeded across `20` held-out seeds, $d \in \{32, 64\}$, bit-widths $b \in \{2, 3, 4\}$).
  - Compare **5 methods** head-to-head under identical bit budgets:
    1. Unregularized RTN / naive Cholesky GPTQ (`a = 0`, reproducing the Wilkinson blowup!),
    2. Isotropic PC-WSC (`H_a = H + a * h_bar * I`, our prior baseline),
    3. **NEW:** Exact Closed-Form Optimal-Damping PC-WSC ($a^*(b)$ from the Woodbury–Tikhonov AM-GM $4^{-b}$ theorem!),
    4. **NEW:** Anisotropic Haynsworth–Schur Fiber-Aware Damping (`M2ML-01`),
    5. **Matched Nulls:** Random orthogonal rotation null + shuffled diagonal damping null (proving improvement comes from exact spectral alignment, NOT mere diagonal shrinkage!).
  - **Honest Kill Gate:** Report exact mean & worst-case quadratic loss, condition number, argmax sign-flip rate, and cross-task interference across all `20` held-out seeds! If isotropic PC-WSC beats anisotropic in any regime, REPORT THAT REGIME HONESTLY AND PROVE WHY!

### 3. Mandatory `SOP-27` Why-Peel (`L0->L5`) + `LPI-95` Neighbor Sweep (`U-1..U-5`) + `sleep_paper` Weave Section
- Write `SOP27_WHY_PEEL_M2ML01_05.md` (`BEDROCK_MARKER: YES`) + `FUTURE_BACK_UNLOCKS.md` inside `scratch/m2ml01_05_haynsworth_pcwsc/`.
- Write `SLEEP_PAPER_SECTION_WEAVE.md` — a self-contained, theorem-ready section (in `apros` research prose, with exact equations & benchmark tables, zero internal IDs) ready to drop directly into our paused `sleep_paper`!
- Clear `K-15` cleanly for BOTH `math_to_ml_bridge_4m` AND `m2ml01_05_haynsworth_pcwsc` (and any `__emergence` if flagged) via `breakthrough_autopeel_check.py --mark-peeled`.

### 4. Build-in-Public Org PR + Ledger Registration (`SOP-11b`, `SOP-12`, `SOP-24`)
- Ship the verified theorems, verifier, benchmark cert, `WHY_PEEL_ANALYSIS.md`, and `FUTURE_BACK_UNLOCKS.md` as a clean `apros` PR to our appropriate org ML repo (`siliconcordat/siliquant` or `Moissanite-Labs/transverse-interp`, matching repo layout + path-scoped 3-mode CI workflow!).
- Verify `3× -I`, `sha256sum -c SHA256SUMS`, and `$HOME/.local/bin/aletheia audit-check --safety-scan` inside the clone before pushing; open PR via `--body-file - <<'EOF'`; post concise `apros` update to that repo's open Breakthrough Tracker issue; `rm -rf` clone (`CLEANUP_OK`).
- Register **`LPI-120`** cleanly in local `cartography/PI_IDEAS_LEDGER.md` (`ALIVE`), `cartography/PI_INBOX.jsonl`, `cartography/EXPERIMENTATION_QUEUE.md` (queueing `M2ML-02`, `M2ML-03`, `M2ML-04`, strictly keeping `WIP <= 25`!), and `verification/AUDIT_LOG.md`.

### 5. Final Receipt (`<=24L`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml01_05_consolidation_receipt.txt` with: `VERDICT`, exact proved `N1` equations, CPU Stage-1 benchmark numbers vs isotropic PC-WSC & matched nulls (including any honest failure/tie regime!), `PR_URL`, `COMMIT_SHA`, `TRACKER_URL`, `SLEEP_PAPER_WEAVE_PATH`, `VERIFY_3X_I`, `CERT_SHA256`, `AUDIT_CHECK`, `SAFETY_SCAN`, `BEDROCK_MARKER`, `K15_STATUS`, `LEDGERS_UPDATED`, `H4_ZERO_CLAUDE=OK`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK`.
