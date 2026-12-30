# Frontier ML & Inference Architecture GPU Strike (`ASTRA-4`, `H4`-Clean):
# Typed-Feature Graph Coprocessor Router + Trap-5 Differential-LR Capacity Expansion + SNR-Adaptive Observer-Noise Deconvolution

## Context & Standing Hypotheses to Test (Zero Handwaving, Strict Preregistration!)
In `Moissanite-Labs/weft-loom#89` (receipt at `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra3_multilane_spinor_graph_gpu/ASTRA3_PR_RECEIPT.md`), we proved:
1. A deterministic graph/group coprocessor achieves **`1.000`** exact accuracy on `DAG` / `S_4 × Z_2` / `S_5` at lengths `L = 20, 40, 80` where neural backbones collapse to `~0.0`, **but the learned router hit an information-theoretic ceiling of `0.50` (`0.485` measured)** strictly because permutation-invariant pooling made `copy` and `DAG` byte-identical! Adding typed structural features lifted the ceiling to `0.80` in a post-hoc probe.
2. Exact affine regularization scaling `λ' = 2λ + 1` keeps `df_eff = D/(1+λ)` invariant (`Fraction` + empirical), **but fails badly at high SNR (`~20x` worse MSE)**, winning only at low SNR.
3. Path-targeted edge-rewiring nulls drop `reach` balanced agreement to `0.504–0.506` (chance), proving order-permutation nulls were vacuous.

Meanwhile, from the SpinorFlow Guided Capacity Expansion study:
4. Zero-shock One-Way Active expansion + Bessel `ρ`-melt (`ρ = 0.35`) beats from-scratch training on dynamical stability, OOD AUROC, and wall-clock throughput (`+10%` to `+33%` more steps), **but loses slightly on final validation NLL in short fixed-time races due to Trap 5 (Late-Cosine Birth Tax)** when newly born heads inherit a decaying global cosine LR. The proposed cure—a **Differential-LR Birth Schedule** (`lr_new = lr_peak` fresh cosine for newly born weights vs `lr_old = 0.35 * lr_peak` damped recalibration for pre-existing weights)—has NOT yet been tested head-to-head in an equal-wall-clock controlled GPU race!

## Scientific Mission (3 Interlocking, Falsifiable Experiments on RTX 3080 Laptop GPU)

### Experiment 1 — Exact-Ceiling-Breaking Causal Typed-Order Router + Deterministic Graph Coprocessor
- Design a **strictly causal, $O(L)$, zero-task-ID-leakage typed-order router** that computes order-sensitive structural signatures (directed adjacency/back-edge/cycle indicators, non-Abelian commutator/transition asymmetry, token-type bigram entropy, causal recurrence statistics) and routes dynamically between:
  * **Neural Lane** (compact Transformer / Spinor-normed sequence backbone for noisy statistical/copy/language-modeling tasks), and
  * **Deterministic Graph & Group Coprocessor Lane** (exact DAG reachability / topological order / shortest-path + exact non-Abelian group composition on `S_4 × Z_2` and `S_5`!).
- **Controls & Non-Vacuous Nulls:**
  1. Pure neural baseline (matched params & compute),
  2. Permutation-invariant mean-pooled router baseline (reproducing the `0.50` ceiling from `weft-loom#89`),
  3. **Path-targeted edge-rewiring null** AND **scrambled-operator group-table null** (must drop accuracy to chance!),
  4. **Out-of-length OOD evaluation:** train at `L ∈ [12, 24]`, evaluate strictly held-out at **`L = 24, 64, 128, 256`** (zero task-ID hints!).
- **Preregistered Kill Gate (Exp 1):** Router macro accuracy on held-out mixed streams must exceed **`>= 0.95`** (breaking both `0.50` pooled and `0.80` initial probe ceilings!), end-to-end hybrid accuracy at `L = 128/256` on algorithmic tasks must exceed **`>= 0.95`** vs neural **`< 0.25`**, AND path-targeted rewiring + scrambled-operator nulls must collapse to chance!

### Experiment 2 — Equal-Wall-Clock Head-to-Head GPU Race: Curing Trap 5 (Differential-LR Birth Schedule)
- Build a clean, self-contained PyTorch CUDA (`$HOME/.venvs/aletheia-gpu/bin/python3`) sequence benchmark (mixed statistical LM / Markov-order + algorithmic state tracking on RTX 3080, 100% reproducible seeded data, fixed wall-clock budget per arm, e.g. `45s–90s` per arm across **>= 3 independent random seeds**!) comparing **4 arms at IDENTICAL wall-clock budget**:
  * **Arm A (`from_scratch_large`):** Full final width trained from scratch on standard cosine LR.
  * **Arm B (`expand_shared_lr` — Trap 5 Control):** Start at `0.5x` width, perform **Zero-Shock One-Way Active Expansion** (`W_in` active `O(1)`, `W_out = 0`, exact `|ΔL_0| < 1e-5` verified!) at `t = 40%` of wall clock, continuing on the **shared decaying global cosine LR** (testing if Trap 5 reproduces!).
  * **Arm C (`expand_diff_lr_bessel` — Trap 5 Cure):** Same zero-shock one-way active expansion at `t = 40%`, applying **Differential-LR Birth Schedule** (`lr_new = lr_peak` on a fresh cosine decay for newly born parameters; `lr_old = 0.35 * lr_peak` with Bessel `ρ=0.35` stiffness damping on pre-existing parameters!).
  * **Arm D (`braid_diff_lr_plus_coproc` — SOP-22b Braid):** Arm C + Experiment 1's typed-order deterministic graph coprocessor router!
- Measure: steps completed in equal wall-clock time, final held-out statistical Val NLL (mean ± std across seeds, paired wins), held-out `L=128/256` algorithmic accuracy, zero-shock `|ΔL_0|`, fixed-point / perturbation stability, and **real NVML energy telemetry** (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + disclaimer).
- **Preregistered Kill Gate (Exp 2):** Honest verdict — report whether Arm C strictly beats Arm B (curing Trap 5) AND matches or beats Arm A (`from_scratch_large`) on held-out Val NLL at equal wall-clock time, AND whether Arm D strictly Pareto-dominates Arm A on BOTH statistical NLL (within parity/better) AND algorithmic OOD (`L=128/256`) + `tok/J`. If Arm C fails to beat Arm A on Val NLL, report `PARTIAL` or `FALSIFIED` honestly and diagnose the exact mathematical reason (SOP-25)!

### Experiment 3 — SNR-Adaptive Observer-Noise Deconvolution vs Fixed & Affine-Scaled Regularization
- Formalize the exact rational (`fractions.Fraction`) Bayes-optimal Wiener/Tikhonov ridge law under width doubling (`D -> 2D`) and noisy observation channels $y = H x + \eta$:
  * Prove in zero-float `fractions.Fraction` exact arithmetic WHY `λ' = 2λ + 1` keeps `df_eff = D/(1+λ)` invariant yet degrades MSE by `O(SNR^2)` at high SNR, whereas **empirical-Bayes / Stein (SURE) SNR-adaptive deconvolution** $\hat{\lambda} = \hat{\sigma}_\eta^2 / \max(\hat{\sigma}_y^2 - \hat{\sigma}_\eta^2, \epsilon)$ recovers optimal MSE across **ALL SNR regimes** (`SNR ∈ {0.1, 1, 10, 100, 1000}`) with ZERO oracle SNR access!
  * Verify empirically on GPU/CPU across 5 SNR decades (`>= 5` seeds) comparing: unregularized, fixed `λ`, affine `λ' = 2λ + 1` (`weft-loom#89`), oracle Wiener `λ*`, and blind SURE/empirical-Bayes `λ_hat` (plus test embedding the blind deconvolution gate as a front-end denoiser on noisy sequence inputs in Exp 1/2!).
- **Preregistered Kill Gate (Exp 3):** Blind SURE/empirical-Bayes deconvolution must stay within `<= 1.15x` of oracle Wiener MSE across ALL 5 SNR decades (`0.1` to `1000`) AND strictly crush `λ' = 2λ + 1` at high SNR (`>= 10x` lower MSE at `SNR = 1000`) while matching or beating it at low SNR (`SNR = 0.1`)!

## Mandatory Protocols & Host Safety (`K-06`, SOP-12, R4, NVML)
1. **Preregistration First:** BEFORE executing ANY GPU training or evaluation, write `PREREGISTRATION.json` (with all hyperparameters, seeds, exact wall-clock budget, and kill gates) and record its SHA-256! NEVER modify `PREREGISTRATION.json` after execution starts! (Any follow-up diagnostics go into clearly separated `posthoc_*.json`.)
2. **Host Resource Guard & Zero Lean+GPU Overlap (`K-06`):**
   - Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
   - BEFORE touching CUDA, check `pgrep -x lake; pgrep -x leanchecker` are empty (wait up to 120s in a clean loop if a Lean job holds `lean.lock`!), and wrap ALL GPU runs via:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- ...`
   - Also acquire `flock "$HOME/.cache/aletheia-pools/heavy_model_loader.lock"` around the GPU run!
   - Initialize `cuda:0` BEFORE `torch.cuda.reset_peak_memory_stats()`, flush verdict JSON BEFORE teardown, verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` on exit!
   - Log real NVML telemetry (`pynvml` / `nvidia-smi` sampling) — `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + honest laptop-GPU thermal/board-power disclaimer.
3. **Exact Zero-Float Verification + 3x R4 Parity:**
   - Put ALL exact algebraic proofs (Wiener vs `2λ+1` MSE ratio, `df_eff` invariance, zero-shock one-way expansion exactness, typed-router feature separability) in a standalone stdlib-only, zero-float, zero-bare-`assert` script `verify_exact_identities.py`, and verify **3x R4 parity** (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, all RC=0, empty stderr, byte-identical stdout + SHA-256)!
4. **Zero Weights in Repo (`WEIGHTS=0`):** Do NOT save large `.pt`/`.safetensors` checkpoints inside the study folder; save compact JSON telemetry, scripts, exact verifiers, and `SHA256SUMS`.

## Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra04_hybrid_graph_difflr_deconv_gpu/ASTRA04_REPORT.md` with:
- Frozen `PREREGISTRATION.json` SHA-256 + honest PASS/PARTIAL/FALSIFIED verdicts for Exp 1, Exp 2, and Exp 3,
- Exact tables (Exp 1 router & L=24..256 OOD + non-vacuous nulls; Exp 2 equal-wall-clock 4-arm race across seeds + `|ΔL_0|` + NVML `W`/`J/tok`/`tok/J`; Exp 3 5-decade SNR deconvolution exact + empirical),
- 3x R4 parity SHA-256 for `verify_exact_identities.py`,
- Exact file list ready for immediate `Moissanite-Labs/weft-loom` PR packaging (`WEIGHTS=0`).
