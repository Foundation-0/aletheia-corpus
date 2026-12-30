# ASTRA-16-GPU: Operator-Matched Inertial Wave vs Diffusion × Closed-Form Optimal Skew-Adaptive Preconditioner `gamma*(a,b,c)` × Pre-Sync Mixed-Batch Invariant Graph Layer on RTX 3080

## Scientific Continuity & Mission
Building directly on the exact mathematical laws and boundaries established in `../astra14_gpu_braid/` (shipped in `Moissanite-Labs/weft-loom#93`), you are executing a focused, preregistered, strictly fail-closed RTX 3080 GPU follow-up (`$HOME/.venvs/aletheia-gpu/bin/python3`, **100% OFFLINE** `HF_HUB_OFFLINE=1`, **WEIGHTS=0**, **NO Lean builds**):

1. **`ASTRA-14` E1 Discovery:** Fixed $\gamma = -2$ lost `6.36%` ticks when learned mean $b/a = 0.19136$ sat just below the exact modal crossover $\rho_{-2} < \rho_0 \iff b/a > 2q/(1+q) = 0.19729$. Meanwhile, the causal dilated `InertialWave` arm ($L = aI - \operatorname{diag}(b)S_d$, $d \in \{1,2,4,8\}$) cut WikiText-2 test NLL by **`-0.1496 / -0.1686 / -0.1815` nats** across `T = 64 / 128 / 256` vs `Base`, but lacked an operator-matched first-order control and used a saturated 100%-marked-XOR task.
2. **`ASTRA-14` E2 Discovery:** The serialization-invariant typed graph co-processor achieved **`3,456/3,456` (`100%`)** across `S_perm`, `S_relabel`, `S_interleave` and **`1,152/1,152` (`100%`)** on degree-preserving path-targeted rewiring pairs, missing the `15.0%` text latency gate by only `0.378%` (`15.378%` on Seed 1) due to GPU cue-check synchronization — and did not yet test **mixed batches** combining text and graph queries inside the same batch.

**Goal:** Answer the three sharpest open promotion questions decisively with SHA-256 preregistered gates, exact analytical derivations, real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + hardware disclaimer), ZERO failed NVML intervals, ZERO leaked CUDA bytes even on fault paths (`try/finally` releasing traceback-held tensors), `3× R4` replay, and `>= 40` mutation kills.

---

## Hard Operational & K-06 Host Guard Rules
1. **Working Directory:** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra16_gpu_promotion/` (ZERO writes outside this directory; ZERO GitHub/HF writes; **WEIGHTS=0**).
2. **Host Guard (`K-06`):** Wrap EVERY GPU run with `host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script.py>` (`PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, TF32 off).
   - Initialize `cuda:0` BEFORE `torch.cuda.reset_peak_memory_stats()`.
   - Batch short graph workloads over enough repeats so EVERY metered NVML interval spans `>= 250 ms` (`>= 20` real NVML samples at `~100 Hz`, zero empty intervals!).
   - Wrap every GPU driver in strict `try/finally` clearing local frame refs before `gc.collect(); torch.cuda.empty_cache()`, verifying `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` on BOTH success AND error paths!
   - Flush `STAGE1_VERDICT.json` BEFORE teardown.
3. **SHA-256 Preregistration BEFORE GPU Run #1:** Seal `PREREGISTRATION.json` + `PREREGISTRATION.sha256` locking all seeds (`3` fresh held-out seeds, disjoint from `14011/14029/14057`), equations, datasets, and exact pass/fail thresholds BEFORE launching the first guarded GPU script.
4. **Zero Bare `assert`s & `3× R4` Parity:** All verification scripts must use zero bare `assert`s, pass `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout SHA-256), and reject `>= 40` semantic & source mutations (`100%` kill rate).

---

## Three Preregistered GPU Experiments (Target ~22–28 Min Total Wall Time)

### Experiment 1 — Operator-Matched Inertial-Wave (`BAOAB`) vs First-Order Diffusion Control (Isolating Inertia vs Dilated Links!)
Test whether `ASTRA-14`'s `-0.150..-0.182` nat WikiText-2 NLL leap comes from **second-order inertial wave dynamics** ($\chi\ddot x + \eta\dot x + Lx = r$) OR from the **causal dilated operator** $L = aI - \operatorname{diag}(b)S_d$ ($d \in \{1,2,4,8\}$) itself!
- **Strictly parameter-matched 4-arm comparison on the EXACT SAME operator $L = aI - \operatorname{diag}(b)S_d$ (`3` fresh seeds):**
  1. `E1-BlockBase`: Standard causal attention + block-local $K = aI + bJ$ (`ASTRA-14` Base reference).
  2. `E1-DilatedDiff`: **Operator-matched first-order damped equilibrium** ($\dot x = r - Lx$, Crank-Nicolson / midpoint solve on the EXACT SAME $L$!).
  3. `E1-DilatedInertial`: **Second-order inertial-wave `BAOAB`** ($\chi\ddot x + \eta\dot x + Lx = r$, critically damped $\eta = 2\sqrt{\chi a}$) on the EXACT SAME $L$!
  4. `E1-DilatedUnderdamped`: Underdamped inertial wave ($\eta = 0.7 \cdot 2\sqrt{\chi a}$, oscillatory wave transport control).
- **Non-Saturated Stress Benchmarks (ZERO saturated marked-XOR!):**
  - (a) Real offline WikiText-2 byte-level NLL at `T = 64` (train) and unseen `T = 128, 256` (length extrapolation; reuse offline parquet from `../astra06_braid23_lfm3_gpu/plans/sources.json`).
  - (b) **Unmarked Multi-Flip Cumulative Parity & Delayed-Chain Propagation** (random number of unmarked flips across sequence lengths `T = 64, 128, 256`, where attention without structured propagation fails to extrapolate cleanly!).
- **Registered Gates:**
  - Isolate cleanly: $\Delta_{\text{op}} = \text{NLL}(\text{DilatedDiff}) - \text{NLL}(\text{BlockBase})$ (operator effect) vs $\Delta_{\text{inertia}} = \text{NLL}(\text{DilatedInertial}) - \text{NLL}(\text{DilatedDiff})$ (pure inertia effect).
  - Record exact ticks, setup-inclusive ms/step, decode ms/tok, per-tick norm stability, and NVML `tok/J` & `Wh`.
  - **PASS (Inertia Advantage):** `E1-DilatedInertial` beats `E1-DilatedDiff` on `>= 3/3` seeds by `>= 0.02 nats` on WikiText-2 (`T=128/256`) OR `>= +5 pp` on unmarked multi-flip parity (`T=128/256`) OR `>= 15%` fewer ticks/wall-time. If `E1-DilatedDiff` matches or beats `E1-DilatedInertial` (meaning the `-0.18` nat win belongs to the dilated causal equilibrium operator itself, and first-order is faster!), declare **Inertia `FALSIFIED` / Dilated-Operator `PASS`** cleanly!

### Experiment 2 — Closed-Form Optimal Skew-Adaptive Gyroscopic Preconditioner $\gamma^*(a, b, c)$
Directly exploit `ASTRA-14`'s exact modal contraction identity:
$$\rho_\gamma^2 = \frac{1 - 2c(a - \gamma b) + (1 + \gamma^2)q}{1 + 2c(a - \gamma b) + (1 + \gamma^2)q}, \qquad q = c^2(a^2 + b^2).$$
1. **Exact Derivation (verified in exact `fractions.Fraction`):** Differentiate $\rho_\gamma^2$ with respect to $\gamma$ to obtain the exact closed-form minimizer:
   $$\gamma^*(a, b, c) = \arg\min_{\gamma \in \mathbb{R}} \rho_\gamma^2$$
   (show explicitly how minimizing $\frac{1 + (1+\gamma^2)q}{a - \gamma b}$ gives a clean closed-form quadratic root $\gamma^*(a,b,c)$ with $\text{sign}(\gamma^*) = -\text{sign}(b)$, strictly satisfying $\rho_{\gamma^*}^2 < \rho_0^2$ for **EVERY** $b \neq 0$, ZERO tuning hyperparameters, and smoothly collapsing to $\gamma^* \to 0$ as $b \to 0$!).
2. **End-to-End Trained GPU Verification on BOTH Skew Regimes (`3` fresh seeds each):**
   - **Regime L (Low skew, $b/a \approx 0.19$ — where fixed $\gamma = -2$ FAILED in `ASTRA-14`!):** Confirm that closed-form $\gamma^*(a,b,c)$ eliminates `ASTRA-14`'s `+9.30%` regression (matching or beating $\gamma = 0$!).
   - **Regime H (High skew, $b/a \in [0.6, 2.5]$ — rotary/oscillatory equilibrium block where skew dominates damping!):** Compare strictly parameter-matched arms (`Base γ=0`, `Fixed γ=-2`, **`Adaptive γ*(a,b,c)`**, and `WrongSign -γ*`) on real WikiText-2 + oscillatory sequence modeling!
   - **PASS gate (Regime H):** `Adaptive γ*(a,b,c)` achieves `>= 20%` setup-inclusive wall-time reduction AND `>= 20%` NVML `tok/J` gain over `Base γ=0` across `3/3` seeds with test NLL drift `<= 0.005 nats`, AND does NOT regress (`<= +2%` wall time) on Regime L!

### Experiment 3 — Pre-Sync Mixed-Batch Serialization-Invariant Typed Graph Layer (Closing `ASTRA-14` E2's `0.38%` Gate + Mixed-Batch Real Inference!)
Upgrade `ASTRA-14` E2 to production-grade mixed-batch routing:
1. **Pre-Sync Host/Header Dispatch:** Inspect typed query cues BEFORE GPU synchronization (eliminating `ASTRA-14`'s `15.38%` sync-induced text latency overhead).
2. **Four Unseen Stresses (`3` fresh seeds):** `S_perm`, `S_relabel`, `S_interleave`, AND **`S_mixed_batch`** (50% WikiText-2/MBPP text rows + 50% stressed graph/shortest-path/$S_4$-word queries inside the **SAME GPU batch**, routing text rows purely through the neural backbone — using the best dilated backbone from Exp 1! — and structured rows through the exact GPU sparse Bellman-Ford/$S_4$ co-processor, scattering verified witnesses back without corrupting any text logit!).
3. **SOP-25 Quotient-Safe Null:** Retain exact degree-preserving, weight-multiset-preserving, token-histogram-preserving path-targeted rewiring pairs (verified by exact CPU replay).
4. **PASS gate:**
   - `>= 99.5%` accuracy across ALL 4 stresses (`S_perm`, `S_relabel`, `S_interleave`, `S_mixed_batch`),
   - `100.0%` contrast accuracy on all degree-preserving path-targeted rewiring pairs (`BagPool <= 50%`),
   - Bitwise-identical pure-text logits vs standalone neural backbone,
   - **`< 5.0%` pure-text latency overhead on EVERY seed** (down from `15.38%`!),
   - Zero failed NVML intervals (`>= 20` real NVML samples per metered interval) and `0` leaked CUDA bytes!

---

## Deliverables in `astra16_gpu_promotion/`
1. `PREREGISTRATION.json` + `PREREGISTRATION.sha256` (sealed before GPU run #1).
2. Clean scripts (`exp1_operator_matched_wave.py`, `exp2_adaptive_gamma.py`, `exp3_presync_mixed_graph.py`, `nvml_meter.py`, `guard.sh`, `verify_astra16.py`, `run_r4.py`) with zero bare `assert`s and exact `Fraction` derivation check for $\gamma^*(a,b,c)$.
3. `STAGE1_VERDICT.json`, `NVML_TELEMETRY.json`, `E1.csv`, `E2.csv`, `E3.csv`, `ENERGY.csv`, `R4.json`, `SHA256SUMS`.
4. `ASTRA16_GPU_PROMOTION_REPORT.md` — concise, exact, Law-4 honest report with tables, exact equations, NVML metrics + disclaimer, and concrete promotion recommendations for `Moissanite-Labs/{weft-loom,kernels,holosphere}`.
