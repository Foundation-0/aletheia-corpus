# Task: Solve Confounder-Blindness & Information-Mirage Walls in Precision Medicine Diagnostic Assay Design (`clinischur`)

## Civilizational & Industrial Open Problem
Early disease detection (multi-cancer liquid biopsy, ICU sepsis triage, rare-disease screening) and multi-center precision clinical trials lose billions of dollars and suffer tragic false-negative/false-positive failures because of TWO structural mathematical flaws in standard diagnostic panel engineering:
1. **Confounder / Multi-Center Batch Blindness:** Standard biomarker panel selectors (univariate $p$-value/AUC ranking, mRMR, unwhitened variance/D-optimal design, naive LASSO) rank candidate biomarkers without whitening out **spatially/physiologically correlated nuisance covariates** (hospital processing batch, circadian/fasting variation, background non-specific inflammation, reagent drift). Panels that look great in a single-center discovery cohort routinely collapse when deployed to new hospitals with shifted nuisance covariance!
2. **The Diagnostic "Refinery" Mirage (Post-Processing Without Grounding):** Many clinical risk-score pipelines claim major sensitivity breakthroughs by applying increasingly complex score recalibrations to the exact same patient intake data $Y$. By exact finite Shannon conservation ($I(X; Z) - I(X; Y) \le I(X; E \mid Y)$), NO post-processing of $Y$ can cross the information-theoretic ceiling $I(X; Y)$ — only acquiring a genuinely informative new assay $E$ with $I(X; E \mid Y) > 0$ can lower the achievable Bayes error floor!

## Core Mathematical Weapons (Grounded in Our Verified Lean 4 Studies)
From our formally verified Lean 4 studies (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_STIEFEL_PROCRUSTES_INFO_RECEIPT.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_D4_SCHUREIG_LEAN_RECEIPT.md`):
1. **Arbitrary-Dimension Woodbury–Schur Confounder-Whitened $D_s$-Optimal Assay Gain (`SchurEig`):**
   Given disease-signal sensitivity matrix $H \in \mathbb{R}^{p \times r}$ across $p$ candidate assays, signal prior covariance $\Sigma_S$, and correlated nuisance/confounder covariance $\Sigma_N = \operatorname{diag}(\sigma^2) + U_N \Lambda_N U_N^\top$ (multi-center batch, inflammation, circadian drift), selecting a subset $A \subset \{1,\dots,p\}$ of assays yields exact confounder-whitened information gain:
   $$I_{\text{Schur}}(A) = \frac{1}{2} \log\det\!\big(I_r + \Sigma_S^{1/2} H_A^\top \Sigma_{N, AA}^{-1} H_A \Sigma_S^{1/2}\big).$$
   Incremental rank-1 block-Schur updates evaluate the exact marginal gain $\Delta I_{\text{Schur}}(i \mid A)$ (and cost-normalized gain $\Delta I_{\text{Schur}}(i \mid A) / c_i$ where $c_i$ is assay dollar cost or lab turnaround minutes!) in $O(|A|^2)$ — explicitly rewarding **differential / paired confounder-canceling assays** (a biomarker + a correlated nuisance-reference channel whose joint Schur complement cancels shared batch noise by up to $500\times$!!).
2. **Exact Finite Shannon Diagnostic Grounding & Bayes-Error Floor Auditor (`sideBudgetEquality`):**
   For any finite clinical contingency table over $(X, Y, E, Z)$ (true disease state $X$, baseline intake/panel $Y$, candidate follow-up test $E$, proposed clinical decision score $Z$ satisfying Markov chain $X \to (Y, E) \to Z$):
   $$I(X; Z) - I(X; Y) = I(X; E \mid Y) - I(X; (Y, E) \mid Z) \le I(X; E \mid Y).$$
   This provides an exact, assumption-free clinical audit separating: (i) **genuine information gain** ($I(X; E \mid Y)$ unlocked by adding assay $E$), (ii) **decoder compression loss** ($I(X; (Y, E) \mid Z)$ lost by summarizing $(Y, E)$ into score $Z$), and (iii) **zero-MI refinery illusion** ($E = \emptyset \implies I(X; Z) \le I(X; Y)$, bounding achievable misclassification error via exact Fano/Bayes inequalities!).

## Engineering & Scientific Deliverables (Inside `$PWD`: Clean, Self-Contained Open-Source Package `clinischur/`)
Build a rigorous, fast, clinical-biostatistics & diagnostic-design library + realistic multi-center benchmark suite (pure CPU: Python 3 + NumPy/SciPy — ZERO GPU, ZERO external cloud calls, ZERO ML hype — pure statistical decision theory, optimal experimental design, and exact information theory!):

1. **Core Confounder-Whitened $D_s$-Optimal Panel Designer & Adaptive Triage Engine (`clinischur/assay_optimizer.py`, `triage.py`):**
   - Exact incremental Schur-complement greedy selector (`SchurEig-Greedy` + cost-aware `SchurEig-Budget` using exact lazy submodular/supermodular-aware evaluation + `1`-swap local-search refinement).
   - **Real-world estimation under finite-sample noise (CRITICAL — NO ORACLE CHEATING!):** Implement BOTH:
     - Known-covariance theoretical upper bound, AND
     - **Realistic Empirical-Bayes / Ledoit–Wolf Shrunk Empirical Nuisance Estimation** estimated purely from **healthy-control + multi-center calibration replicates** (exactly how clinical assay developers actually measure batch/biological nuisance in the real world — zero leakage from held-out test hospitals!).
   - **Adaptive Sequential Bedside Triage (`triage.py`):** Given a patient's observed baseline labs $Y$, compute in `< 1 ms` via exact conditional Gaussian / Schur-complement update the single next-best assay $E^*$ maximizing conditional information gain per dollar/minute until posterior disease certainty exceeds clinical action threshold (e.g., `99%` rule-out / `95%` rule-in).
   - **Exact Finite Shannon Diagnostic Grounding Auditor (`clinischur/grounding_audit.py`):** Exact rational & high-precision auditor computing $I(X; Y)$, $I(X; Z)$, $I(X; E \mid Y)$, exact saturation gap $I(X; (Y, E) \mid Z)$, exact Bayes error rate of $Y$ vs $(Y, E)$ vs $Z$, and flagging any Markov violation or prefix-omission leakage!

2. **Three Realistic Clinical & Biostatistics Benchmarks (Head-to-Head vs Standard Industry Baselines, Out-of-Center Held-Out Validation):**
   - **Benchmark 1 — Multi-Center Early Cancer Liquid-Biopsy Panel Selection (`p = 500` candidate assays, panel size `k = 4..16`, `6` discovery hospitals -> `4` completely held-out external hospitals with `2×–5×` shifted batch/inflammation nuisance variance):**
     - Compare **`CliniSchur` (Empirical Shrunk-Schur $D_s$-Optimal + Cost-Aware)** head-to-head against: (i) univariate ROC-AUC top-$k$, (ii) mRMR (minimum redundancy maximum relevance), (iii) regularized L1 logistic / sparse LDA selection, and (iv) unwhitened D-optimal selection!
     - Measure strictly on the **held-out external hospitals**: **sensitivity at `95%` specificity** (and `98%` specificity — the real early-cancer screening bar!), ROC-AUC, Brier calibration error, and assay panel dollar cost!
     - Explicitly inspect whether `CliniSchur` automatically discovers **nuisance-reference biomarker pairs** (selecting a "sentinel" confounder marker with ZERO univariate disease signal to cancel batch noise on signal markers — something univariate ranking and mRMR are structurally blind to!).
   - **Benchmark 2 — Adaptive ICU Sepsis Bedside Triage (Dynamic Next-Best-Test vs Static Panel):**
     - `30` clinical assays with realistic costs (`$5` CBC/lactate to `$350` procalcitonin/rapid-PCR) and turnaround times (`2 min` to `90 min`) + correlated systemic inflammation confounder.
     - Compare **`CliniSchur-Adaptive`** against: (i) full static panel, (ii) fixed cheap-first escalation, and (iii) unwhitened greedy triage — measuring **average diagnostic cost ($)**, **median time-to-confident-triage (minutes)**, and **false-negative miss rate** at matched clinical decision confidence!
   - **Benchmark 3 — Diagnostic Grounding Audit & Refinery Mirage Demonstration:**
     - Evaluate clinical risk scores on realistic multi-stage triage contingency tables, proving exact $I(X; Z) - I(X; Y) = I(X; E \mid Y) - I(X; (Y, E) \mid Z)$ to `< 1e-14`, exposing a simulated "complex score recalibration" refinery that cannot beat the exact Bayes error ceiling of $Y$, and showing the exact jump unlocked by a single grounded follow-up assay $E^*$!

3. **Zero-Shared-Code Independent Verification & Determinism Suite (`tests/verify_all.py`):**
   - Independent exact-$\mathbb{Q}$ (`fractions.Fraction`) verification of:
     - Exact Schur-complement incremental update vs direct full matrix inverse (`0` exact-rational error!)
     - Exact `1002001/2001` (`500.75×`) nuisance-reference pair cancellation theorem (proving a zero-univariate-signal reference marker boosts signal precision by `500.75×`!)
     - Exact finite Shannon identity & Markov-violation negative control + prefix-omission paradox witness.
   - Run full verification & benchmarks in `-I -B`, `-I -O -B`, and `-I -B -W error` (`0` bare `assert`s, `0` `__pycache__`, deterministic seeded output).
   - Generate `SHA256SUMS` (`sha256sum -c --strict SHA256SUMS` OK) and clean clinical-engineering `README.md` (with explicit medical-research disclaimer: statistical/computational experimental-design software, NOT a cleared clinical medical device; ZERO `/home/<user>` paths, ZERO internal IDs, ZERO model/CLI names).

## Deliverable
Write a crisp engineering & benchmark receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS16_CLINISCHUR_RECEIPT.md` summarizing:
- Exact held-out multi-center sensitivity at `95%`/`98%` specificity & ROC-AUC (`CliniSchur` vs univariate/mRMR/L1/unwhitened) + whether empirical nuisance estimation recovers nuisance-reference pairs
- Exact adaptive ICU triage savings (`$` cost & minutes saved at matched miss rate)
- Exact diagnostic grounding audit & refinery ceiling results
- Honest statistical limitations (e.g., severe nuisance-covariance misspecification / small-calibration-sample regimes) and `3× -I` + `SHA256SUMS` verification counts.
