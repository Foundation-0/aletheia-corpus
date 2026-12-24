# Autonomous Frontier ML-Theory Strike (`M2ML-11`): Exact-Operator Audits of Post-NeurIPS 2026 Portals (`loop-dropout`, `flash-hadamard`, `OSCAR`, `spectralquant`)

You are an autonomous non-Claude mathematical ML & quantization theorist (`codex`, `gpt-6.3-astra xhigh`, `H4`-strict: ZERO Claude tools/APIs) proving and adversarially stress-testing the exact bare operators linking **4 freshly excavated post-NeurIPS 2026 public repositories** to our verified exact-operator theorems.

## Primary Local Context (Read First, DO NOT Edit Shared Ledgers!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neurips26_portal_sweep_receipt.txt` and targeted sections of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neurips26_portal_sweep/NEURIPS26_CONVERGENCE_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml02_wilkinson_caustic_receipt.txt`, `m2ml03_simplex_snf_receipt.txt`, `m2ml09_looped_quant_receipt.txt`, `m2ml_braid_sleep_paper_receipt.txt`
3. You may read public metadata/files from `NUS-HPC-AI-Lab/loop-dropout`, `latrixlabs/flash-hadamard`, `FutureMLS-Lab/OSCAR`, and `Dynamis-Labs/spectralquant` via public `gh api` (strictly read-only; **`THIRD_PARTY_PRS=0`** — do NOT open issues/PRs on any 3rd-party repo!).

## Three Falsifiable Exact-Operator Theorems & Multi-Seed CPU Tests (`20` Seeds, `< 100 MiB` RAM)
Use exact rational/integer arithmetic (`fractions.Fraction`, `int`, `math.isqrt`) for all algebraic proofs + lightweight multi-seed CPU experiments (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, `20` held-out seeds, small $d \in \{8, 16, 32\}$). Aggressively attempt to **FALSIFY** naive heuristics and report every refutation & obstruction honestly (`Law 3/4/5`)!

1. **Theorem 1 — Stochastic Loop-Dropout Survival Rescaling (`NUS-HPC-AI-Lab/loop-dropout`) $\times$ Quantized Looped-LM Stability (`M2ML-09`):**
   - Model a weight-tied looped residual step with Bernoulli$(1-p)$ execution mask $\xi_t$ and inverted-dropout rescaling $s = 1/(1-p)$:
     $$h_{t+1} = h_t + \xi_t s \alpha \tilde W h_t, \qquad \tilde W = W + \Delta W.$$
   - **Exact Derivations:**
     - Derive the exact **first-moment** evolution $\mathbb{E}[h_T] = (I + \alpha \tilde W)^T h_0$ (unchanged in mean!) AND the exact **second-moment (Kronecker/covariance)** evolution:
       $$\mathbb{E}[h_{t+1} h_{t+1}^\top] = (I + \alpha \tilde W)\,\mathbb{E}[h_t h_t^\top]\,(I + \alpha \tilde W)^\top + \frac{p}{1-p}\,\alpha^2 \tilde W\,\mathbb{E}[h_t h_t^\top]\,\tilde W^\top.$$
     - Prove the exact **mean-square stability cliff $p_{\max}(W, \alpha, \varepsilon)$**: even when the deterministic looped map $I + \alpha \tilde W$ is strictly contractive ($\rho(I + \alpha \tilde W) < 1$), show exact closed-form $(p, \alpha, \lambda)$ witnesses where the variance injection term $\frac{p}{1-p}\alpha^2 \tilde W(\cdot)\tilde W^\top$ pushes the second-moment spectral radius $\ge 1$ (**mean-square blowup despite mean contraction!**)!
     - Derive the exact **damped survival clamp** $s^*(p, \eta)$ that guarantees both bounded mean-square error and non-explosive quantization variance under `FP4_E2M1`, `INT4`, and `INT3`, and compare against unscaled loop-dropout and deterministic tied/fresh loops across `20` seeds!
2. **Theorem 2 — Walsh–Hadamard Channel-Sum Concentration (`latrixlabs/flash-hadamard`) vs 2-Bit Eigenbasis Rotation (`FutureMLS-Lab/OSCAR`) vs Haar-Random Null (`M2ML-02/08a`):**
   - For symmetric PSD matrices $M = Q \Lambda Q^\top$ and logit vectors $x$ under `INT2` and `FP4_E2M1` storage rounding:
     - Compare three orthogonal transforms against matched **Haar-random orthogonal null** (`20` seeds): (a) Identity (no rotation), (b) Deterministic signed `FWHT` ($H D$), (c) Exact eigenbasis rotation ($Q^\top M Q = \Lambda$, diagonalizing $M$ so off-diagonal rounding errors vanish identically!), and (d) Inexact/noisy eigenbasis rotation ($Q_\delta$ perturbed by angle $\delta$)!
     - Prove exact algebraic conditions showing: (i) exact eigenbasis rotation eliminates off-diagonal Wilkinson PSD sign-flip cliffs completely (every diagonal entry rounds independently to $\ge 0$!), (ii) how small an eigenbasis mismatch $\delta$ re-opens the 2-bit / `FP4` Wilkinson non-PD cliff (`\kappa(\Lambda) \sin^2\delta` coupling!), and (iii) exact channel-sum concentration witness where un-dithered `FWHT` **worsens** worst-case per-rival logit-margin box $B$ relative to identity/Haar while random-sign `HD` suppresses spiky outliers!
3. **Theorem 3 — Integer Water-Filling Prefix Slack (`Dynamis-Labs/spectralquant`) vs Exact Weighted Simplex DP (`M2ML-03`):**
   - Under power-law spectral sensitivities $c_i \propto i^{-\beta}$ ($\beta \in \{0.5, 1, 2, 4\}$) and heterogeneous block weights $w_i$ on discrete bit menus (e.g., `{2, 3, 4, 8}` or `{2, 4, 8}` with sparse gaps $g_i$):
     - Prove exact worst-case and realized suboptimality bounds comparing: (a) Continuous water-filling + nearest rounding (measure exact budget overflow rate!), (b) Continuous water-filling + floor + greedy residual fill, and (c) Exact weighted simplex DP (`M2ML-03`, `0` overflow guarantee!), proving sharp rational witnesses where sparse-gap greedy water-filling is strictly suboptimal vs exact DP by a factor approaching $4^{\max g_i}$!

## Strict Verification, SOP-27 Peel & Org PR Rules
1. **ZERO GPU / LOW RAM:** CPU-only, peak verifier RSS `< 100 MiB`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`.
2. **DO NOT edit shared expedition ledgers** (`cartography/*.md`, `verification/AUDIT_LOG.md`, `cartography/PI_INBOX.jsonl`, `crystals/*.md`). Keep all scratch files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml11_neurips26_audits/`.
3. **Full Law 2/3/4/5 + SOP-27 Why-Peel + Neighbor Excavation:**
   - Zero bare `assert`s in verifier scripts! Include >=12 adversarial negative controls & source mutation kills!
   - Run **3x `-I` byte-identical parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS`, and `$HOME/.local/bin/aletheia audit-check --safety-scan` (`0` findings, `PASS`).
   - Write `SOP27_WHY_PEEL_M2ML11_NEURIPS26_AUDITS.md` (`L0 -> L5` to bedrock + `U-1..U-5` neighbor unlocks + explicit `BEDROCK_MARKER: YES`).
4. **Ship Clean PR to `Foundation-0/f0`:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`.
   - Clone `https://github.com/Foundation-0/f0.git` into `$HOME/.cache/aletheia-work/f0_m2ml11_neurips26`, check open PRs (`#96–#100`) so zero conflicts, create branch `feat/neurips26-exact-operator-audits`, place files in `experiments/neurips26_exact_operator_audits/`, commit as `Ahraz Arifuddin <shahid@askaconsult.com>` (`0` internal IDs like `M2ML-*`/`LPI-*`/`SOP-*`/`EXP-*`, `0` host paths, `0` secrets, `0` AI vendor/model names, `0` `Co-Authored-By`).
   - Push, open PR via `--body-file - <<'EOF'`, verify hosted GitHub Actions CI PASS, post a concise `apros` comment on `Foundation-0/f0#82`, and `rm -rf $HOME/.cache/aletheia-work/f0_m2ml11_neurips26` (`CLEANUP_OK=YES`).
5. **Write Final Receipt (`<=20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml11_neurips26_audits_receipt.txt`:**
   Include: `VERDICT`, exact `N1` formulas & honest falsifications across Convergences 1/2/3 (`loop-dropout` $p_{\max}$ mean-square cliff, `OSCAR`/`flash-hadamard` eigenbasis-mismatch $\delta$ cliff vs Haar null, `spectralquant` water-filling vs DP gap), `PR_URL`, `COMMIT_SHA`, `TRACKER_URL`, `VERIFY_3X_I`, `CERT_SHA256`, `HOSTED_CI`, `AUDIT_CHECK`, `SAFETY_SCAN`, `BEDROCK_MARKER: YES`, `H4_ZERO_CLAUDE=OK`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`.
