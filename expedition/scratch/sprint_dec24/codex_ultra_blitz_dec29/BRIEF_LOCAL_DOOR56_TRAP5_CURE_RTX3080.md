# Door 56 — Guided Capacity Expansion Trap 5 (Late-Cosine Birth Tax) Exact Mathematical Cure & Live RTX 3080 Preregistered Silicon Proof

## Mission & Civilizational Payoff
Online capacity expansion ("Bucket-to-Ocean": starting compact and dynamically growing width/heads/symmetry when saturation triggers fire) already beats from-scratch training on step throughput (`+10%..+32.6%`), fixed-point equilibrium tightness (`1.79x-2.72x`), OOD/contradiction detection (`0.9813` AUROC), and Adaptive-K inference (`1.24x-1.51x`) — **EXCEPT for two concrete unsolved bottlenecks**:
1. **Trap 5 (Late-Cosine Birth Tax):** When newly birthed channels/heads are injected halfway through a single decaying cosine learning-rate schedule, the newborn parameters receive too little high-LR time to percolate, causing expanded models to trail matched fixed-wall-clock from-scratch baselines on raw validation loss (`+0.014` to `+0.043 bpb`).
2. **Width-Scaling `W_mem` Salience Overfitting:** Keeping external salience adapter weight decay `wd_q` fixed while doubling core width $D$ (`480 -> 960`) causes `q_sal` to overfit small paraphrase training sets (`93.8% -> 62.5%` unseen paraphrase recall).

Your mission: **Solve BOTH bottlenecks from first principles mathematically AND prove or falsify the cures live on our NVIDIA RTX 3080 (8 GiB VRAM) under strict preregistered kill gates, matched wall-clock budgets, multi-seed controls, and real NVML energy telemetry.**

## Mandatory Engineering, Safety & Host-Guard Rules (`K-06` + `Laws 1-5`)
1. **STRICT GPU / HOST GUARD:** Wrap EVERY PyTorch/CUDA training or benchmark invocation inside:
   ```bash
   PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
     python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
     --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- \
     "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script.py> ...
   ```
   - Use ONLY `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch/CUDA/NVML/NumPy/SciPy (NEVER `/usr/bin/python3`).
   - Enforce a hard VRAM ceiling (`torch.cuda.set_per_process_memory_fraction(0.70)` — peak VRAM MUST stay `< 5.5 GiB`, zero OOMs!).
   - Explicitly initialize `cuda:0` before `torch.cuda.reset_peak_memory_stats()`, delete tensors + `gc.collect()` + `torch.cuda.empty_cache()` before exit, and verify `torch.cuda.memory_allocated() == 0` AND `nvidia-smi` `< 50 MiB` after every GPU script exits.
   - Keep total wall-clock across all GPU runs concise and disciplined (`<= 12-15 min` total GPU time) while ensuring genuine non-trivial learning regimes and matched wall-clock fairness across arms.
   - **DO NOT invoke Lean (`lake` / `leanchecker`) in this door** (zero Lean + GPU overlap!).
2. **NO BARE `assert`s (`R4`):** Every Python verification script MUST pass `R4` 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout/stderr!
3. **SHA-256 PREREGISTRATION BEFORE TRAINING:** Before running a single GPU training step, write `PREREGISTRATION.json` (containing exact architectures, wall-clock budgets, seeds, arms, hyperparameters, kill gates `KG-1..KG-5`, and `W_mem` width-scaling grid) and seal its SHA-256 into `PREREGISTRATION.sha256`! Never retroactively move a threshold; report honest `PASS` or `KILL` verbatim!

## Part 1: Exact Mathematical Foundations (Exact-Rational Verification)
Derive and verify with independent zero-shared-code exact rational arithmetic (`fractions.Fraction`) in `verify_exact_math.py`:
1. **Zero-Shock Isometric Manifold Embedding & Polar-Column Extension Theorem:**
   - Formalize exact outgoing isolation ($W_o[\text{old}, \text{new}] = 0$, readout$[\text{new}] = 0$) + One-Way Active Channels (full $O(1)$ incoming pathways $W_o[\text{new}, \text{old}]$, $W_{\text{in}}[\text{new}, :]$) on coupled unit-sphere ($S^2$/$S^3$) dynamical blocks (`LLG`/`BAOAB`-style or normalized spinor/recurrent blocks with pulsed tension gate).
   - Prove **Exact Seebeck-Faraday / RMS-Tension Dilution Compensation**: adding $C_{\text{new}} - C_{\text{old}}$ silent polar channels scales mean tension by $C_{\text{old}}/C_{\text{new}}$ and velocity RMS by $\sqrt{C_{\text{old}}/C_{\text{new}}}$; prove exact rational rescaling of $(a_h, b_h, \theta_h)$ cancels output shock identically ($0$ exact in $\mathbb{Q}$, $< 10^{-5}$ in FP32).
   - Prove **Step-1 Wake-Up Saddle Escape**: contrast passive-new-channel $O(\epsilon)$ gradient scaling against One-Way Active $O(1)$ step-1 gradient norm lower bound.
2. **Exact Spectral / Effective-Horizon Analysis of Trap 5 (Late-Cosine Birth Tax):**
   - Derive the exact integrated learning-rate exposure ("percolation time") $\Phi(t_{\text{exp}}, T) = \int_{t_{\text{exp}}}^T \eta(t)\,dt$ under a single global cosine schedule vs. the **Differential-LR Birth Schedule** ($\eta_{\text{new}}(t) = \eta_{\text{peak}} \cdot \text{cos}\left(\frac{\pi (t - t_{\text{exp}})}{2 (T - t_{\text{exp}})}\right)$ with optional warmup, while $\eta_{\text{old}}(t) = \alpha_{\text{old}} \eta_{\text{peak}}$ damped by Bessel $\rho$-melted stiffness $K_g^{\text{new}} = \rho K_g^{\text{old}}$, $\rho = 0.35$).
   - Derive exact stability conditions on $(\alpha_{\text{old}}, \rho, \lambda_{\text{eq}})$ guaranteeing that newborn blocks reach percolation threshold without destabilizing settled pre-existing fixed points (D'Alembert equilibrium residual bound!).
3. **Exact Scale-Invariant `W_mem` Salience Regularization Law:**
   - Analyze why fixed L2 weight decay `wd_q` overfits as core width $D$ grows with fixed sample size $N_{\text{pair}}$ (`SNR ~ sqrt(N_pair / D)`): derive the exact width-invariant regularization scaling (`wd_q(D) = wd_0 * (D / D_0)` AND/OR exact low-rank spherical whitening / variance-normalized cosine ridge) and prove exact invariance of the effective degrees of freedom $\mathrm{df}_{\text{eff}} = \operatorname{tr}(\Sigma (\Sigma + \lambda I)^{-1})$ under width doubling!

## Part 2: Live RTX 3080 Preregistered Silicon Campaign (4 Matched Wall-Clock Arms × 3 Seeds + Real NVML Energy)
Design a clean, pure-PyTorch/CUDA (no external internet downloads required — deterministic local synthetic/structured + real algorithmic & language benchmarks) GPU benchmark harness (`train_trap5_rtx3080.py`) with real NVML power/energy logging (`pynvml`: `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, plus measurement disclaimer):

### Benchmark Suite (3 Distinct Regimes on Real RTX 3080)
1. **Regime A — Character/Byte Sequence Modeling (Real Local Corpus):** Use an actual local text corpus already on disk (e.g. clean concatenated public docs/source files or deterministic local text split with strict held-out validation + OOD corrupted/contradiction probe!) comparing **4 matched fixed-wall-clock arms** across **3 seeds** (`seed = 101, 202, 303`), growing compact -> medium -> wide (`C = 48 -> 64 -> 96` or `D = 192 -> 256 -> 384`, preserving zero-shock isometric expansion + `BAOAB`/damped equilibrium dynamics):
   - **Arm 0 (Control — From-Scratch Wide):** Trains at full target width from $t = 0$ for the exact same wall-clock budget `T_wall`.
   - **Arm 1 (Trap 1 — Naive Freeze Growth):** Expands at same triggers, freezes old weights.
   - **Arm 2 (Trap 5 — Global Decaying Cosine Growth):** Expands with One-Way Active + Bessel $\rho$-Melt ($\rho=0.35$) + temporary D'Alembert $\lambda_{\text{eq}}$ boost, but on a single global decaying cosine LR.
   - **Arm 3 (Proposed Cure — Differential-LR Birth + Bessel $\rho$-Melt + D'Alembert Recalibration):** Same triggers & wall-clock budget, giving newborn parameter groups a fresh peak cosine schedule while old groups run recalibration LR damped by $\rho$-melted Bessel stiffness!
   - Measure: final validation loss (`bpb`), total steps completed in fixed `T_wall`, fixed-point equilibrium residual (`fp` / `K=2x` stability), OOD detection AUROC, kick-recovery contraction, peak VRAM MiB, and real NVML `tok/J` + `Wh`!
2. **Regime B — Non-Abelian Group Composition Percolation (`S_4 x Z_2`, $L_{\text{train}} = 6 \to L_{\text{eval}} \in \{16, 32, 64, 128\}$):**
   - Test late-stage symmetry/head injection (`+4` vs `+2` non-Abelian `SO(4)`/coupled heads) under Arm 2 (Global Cosine Tail) vs Arm 3 (Differential-LR Birth) vs Arm 0 (From-Scratch), measuring exact length-generalization accuracy at `L=16/32/64/128`!
3. **Regime C — `W_mem` External Salience Memory Width-Scaling Audit ($D \in \{256, 512, 1024\}$):**
   - Train the `3D + 2` Salience + Channel-Gated `W_mem` adapter (`InfoNCE + alignment`) on `32` training pairs and evaluate on held-out unseen paraphrase pairs + `8K-32K` long-context needle recall across `D = 256, 512, 1024`, comparing:
     - Unscaled fixed `wd_q = 0.04` (reproducing the width-overfitting collapse!),
     - Linear width-scaled `wd_q = 0.04 * (D / 256)` (`wd_q ∝ D`),
     - Exact effective-df / spherical-ridge normalized salience gate!

### Preregistered Kill Gates (Seal in `PREREGISTRATION.json` BEFORE Running GPU!)
- **`KG-1` (Zero-Shock & Wake-Up):** Isometric expansion loss shock $|\Delta \mathcal{L}_0| < 10^{-5}$, unit norms `1.0 ± 1e-5`, and step-1 newborn gradient norm $> 10\times$ passive-init control.
- **`KG-2` (Trap-5 Cure on Fixed Wall-Clock Loss):** Arm 3 beats Arm 2 (Global Cosine) across `3/3` seeds AND achieves mean validation `bpb` `<=` Arm 0 (From-Scratch) (or closes `>= 80%` of the Trap-5 gap while beating Arm 0 on fixed-point `K=2x` stability AND OOD AUROC — pre-specify BOTH strict beat and gap-closure thresholds explicitly!).
- **`KG-3` (Non-Abelian Percolation Under Late Birth):** On `S_4 x Z_2`, late-stage `+4` head birth under Arm 3 crosses percolation (`>= 95%` at `L=32`) where Arm 2 (Global Cosine Tail) stalls (`< 50%`), AND `+2` sub-critical control remains sub-critical (`< 40%`).
- **`KG-4` (`W_mem` Width-Invariant Paraphrase Recall):** Width-scaled / effective-df `W_mem` maintains `>= 90%` unseen paraphrase recall AND `100%` needle recall at `D = 1024`, improving by `>= +15 pp` over unscaled fixed `wd_q` at `D = 1024`.
- **`KG-5` (Honest Silicon & Energy Hygiene):** Real NVML telemetry recorded for every arm, peak VRAM `< 5.5 GiB`, clean GPU exit (`nvidia-smi < 50 MiB`), and `R4` 3-mode verification (`verify_door56_exact.py`) PASS with adversarial rejection tests!

## Required Deliverables in Working Directory
1. `PREREGISTRATION.json` + `PREREGISTRATION.sha256` (created BEFORE GPU execution!).
2. `verify_exact_math.py` + `verify_door56_exact.py` (zero bare `assert`s, `R4` 3-mode byte-identical stdout -> `R4.txt`, adversarial mutation rejection tests).
3. `train_trap5_rtx3080.py` + `results/summary.json` + `results/arms.csv` + `results/nvml_energy.csv` + `results/wmem_scaling.csv`.
4. `SHA256SUMS` (`sha256sum -c SHA256SUMS` `100% OK`).
5. `DOOR56_TRAP5_CURE_REPORT.md` — concise, honest, crystal-clear scientific report with exact equations, full tables across all 3 regimes and seeds, NVML energy metrics + disclaimer, Law-4 novelty/scope tags (`N0`/`N1`), explicit `PASS`/`KILL` verdict on every kill gate (`KG-1..KG-5`), and clean staging instructions (`STAGING.md`).
