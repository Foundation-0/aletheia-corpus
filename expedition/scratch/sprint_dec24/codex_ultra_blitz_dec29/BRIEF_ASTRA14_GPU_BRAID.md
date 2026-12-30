# ASTRA-14-GPU: Signed-Gyroscopic Equilibrium Training × Serialization-Invariant Graph Co-Processor × Spectral Observer Deconvolution on RTX 3080

## Mission & Scientific Context
You are executing a flagship, preregistered, strictly fail-closed **GPU inference-architecture braid** on the local NVIDIA RTX 3080 Laptop GPU (8 GiB VRAM, PyTorch 2.15.0+cu132, CUDA 13.2, Triton 3.9.0 in `$HOME/.venvs/aletheia-gpu/bin/python3`, **100% OFFLINE** `HF_HUB_OFFLINE=1`).

This study directly advances and stress-tests the exact surviving primitives and open boundaries from our prior verified work:
1. **`ASTRA-9` (`../astra09_signed_precond_align_gpu/`)**: Signed gyroscopic preconditioning $B = I + \gamma J$ with locked $\gamma = -2$ passed all 6 held-out precision × seed gates (`-66%` ticks, `-27.8%..-77.3%` setup-inclusive GPU wall-time drop on linear equilibrium + adjoint solves), while $\gamma = +3.25$ falsified universal acceleration. Its explicit next step was: **advance the signed solver to an opt-in end-to-end integration test**.
2. **`ASTRA-4` (`../astra04_hybrid_graph_difflr_deconv_gpu/`) + `CLOUD_C17` (`../cloud_c17_avian_sync_graph_coprocessor/`)**: `ASTRA-4` proved that mean pooling hits a `0.500` Bayes ceiling on structured streams while a 4-way router hit `1.000`, **BUT** exposed two critical walls: (i) re-serializing the identical graph drove `ASTRA-4`'s surface-order router to `0.000`, and (ii) blind isotropic shrinkage raised LM NLL in all 20/20 arms. Meanwhile `CLOUD_C17` proved inertial-wave transport ($\chi\ddot\theta + \eta\dot\theta + J L \theta = 0$, speed $\sqrt{J/\chi}$) propagates consensus in $O(\text{diam})$ vs $O(\text{diam}^2)$ diffusion (`256` vs `30,818` rounds) and typed deterministic graph execution guarantees `100%` discrete answers.
3. **`ASTRA-6` (`../astra06_braid23_lfm3_gpu/`)**: On frozen `LFM3-1.7B` across 3 source-specific offline studies (`wiki`, `python`/MBPP, `arabic`/Ibn al-Baytar in `../astra06_braid23_lfm3_gpu/plans/`), scale-only `M2` cut forward KL by **15.39%** (`0.17348 → 0.14678 nats`, 23/24 windows).

**Your goal:** Do NOT re-run old toy baselines. Braid these primitives into a falsifiable, end-to-end GPU test with SHA-256 preregistered kill gates, matched quotient-safe nulls, real NVML power/energy telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + methodological disclaimer), `3× R4` exact reproducibility, and honest Law-4 verdicts (`PASS` / `PARTIAL` / `FALSIFIED`).

---

## Hard Operational & K-06 Host Guard Rules
1. **Working Directory:** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra14_gpu_braid/` (create subdirectories cleanly; ZERO writes outside this directory; ZERO GitHub/HF writes; **WEIGHTS=0** — never save multi-GB model weights into `expedition/`).
2. **Host Guard (`K-06`):** Wrap EVERY GPU run with:
   ```bash
   time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
     python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
     --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 900 -- \
     "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script.py>
   ```
   - Initialize `cuda:0` BEFORE `torch.cuda.reset_peak_memory_stats()`.
   - Chunk large logit tensors so peak VRAM stays strictly `< 6.8 GiB` on the 8 GiB RTX 3080.
   - At the end of every GPU run: flush `STAGE1_VERDICT.json` BEFORE teardown, call `del ...; gc.collect(); torch.cuda.empty_cache()`, verify `torch.cuda.memory_allocated() == 0`, and confirm `nvidia-smi` returns to `< 50 MiB`.
   - Use **real NVML** (`pynvml` or `nvidia-smi --query-gpu=power.draw --format=csv,noheader,nounits` sampled at `>= 10 Hz` in a background thread during active compute, reporting `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, plus idle-baseline subtraction note / hardware scope disclaimer).
3. **SHA-256 Preregistration BEFORE Running Any GPU Arm:**
   Write `PREREGISTRATION.json` + `PREREGISTRATION.sha256` FIRST locking all hyperparameters, seeds (`>= 3` held-out seeds), dataset/plan hashes, and exact pass/fail thresholds BEFORE launching the first guarded GPU script.
4. **Zero Bare `assert`s & `3× R4` Parity:**
   Every verifier script must use zero bare `assert`s (`if not cond: raise SystemExit(...)`), pass `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout SHA-256, and reject `>= 30` semantic & source mutations (`100%` kill rate).
5. **No Lean builds** inside this worker (strict GPU/Lean isolation).

---

## Three Preregistered GPU Experiments (All Within ~28 Min Total Wall Time)

### Experiment 1 — End-to-End Trained Signed-Gyroscopic Equilibrium Sequence Layer (`ASTRA-9` Opt-In Integration + Inertial Avian Wave Arm)
Integrate `ASTRA-9`'s locked $\gamma = -2$ signed gyroscopic preconditioner into a **real, trainable multi-block implicit equilibrium sequence model** ($L = 4$ equilibrium blocks, $D = 128$, sequence length $T = 64$ train, evaluated at $T \in \{64, 128, 256\}$) with implicit forward equilibrium solve $x' = B(r - K(h)x)$ and exact implicit adjoint backward solve $y' = B^\top(g - K(h)^\top y)$ (stopping when relative residual $< \epsilon$, adaptive-`K` tick cap $K_{\max} = 64$).
- **Data:** Real offline WikiText-2 tokens (`../astra06_braid23_lfm3_gpu/plans/sources.json` cached parquet, strict train/val/test split, zero leakage) AND a synthetic long-range parity/phase-propagation stress benchmark (`T = 64 -> 128, 256`).
- **Four strictly parameter-matched arms (`>= 3` seeds each, same optimizer/budget):**
  - **E1-Base ($\gamma = 0$):** Standard Crank-Nicolson / Cayley damped equilibrium.
  - **E1-Signed ($\gamma = -2$ locked from `ASTRA-9`, zero re-tuning):** Signed gyroscopic preconditioning on BOTH forward equilibrium and backward adjoint solves.
  - **E1-WrongSign ($\gamma = +2$):** Adversarial sign-flip control (tests whether sign specificity survives learned $K(h)$!).
  - **E1-InertialWave (`CLOUD_C17` Avian BAOAB):** Second-order damped inertial-wave coupling ($\chi\ddot\theta + \eta\dot\theta + J L \theta = r$ along causal/dilated sequence links, critically damped $\eta = 2\sqrt{\chi J \lambda_{\min}}$ vs first-order diffusion).
- **Registered Metrics & Kill Gates:**
  - Setup-inclusive training ms/step & decode ms/tok, forward+backward tick counts, held-out WikiText-2 test NLL, `T=128/256` length-extrapolation accuracy, NVML `tok/J` & `Wh`, and intermediate-iterate norm stability (checking EVERY tick, never endpoint-only!).
  - **PASS gate for `E1-Signed`:** `>= 15%` setup-inclusive wall-time reduction AND `>= 15%` NVML `tok/J` improvement over `E1-Base` with held-out WikiText-2 test NLL no worse than `+0.01 nats` (and strictly outperforming `E1-WrongSign` on ticks/wall time). Otherwise honestly classify `PARTIAL` or `FALSIFIED` and diagnose the exact mathematical obstruction (e.g., spectral skewness of learned $K(h)$!).

### Experiment 2 — Serialization-Invariant Typed Graph Co-Processor Layer + Path-Targeted Rewiring Null (Fixing `ASTRA-4`'s Fragility!)
Directly solve `ASTRA-4`'s documented failure (`0.000` accuracy under graph re-serialization) while implementing the PI's vision of a **deterministic graph-based layer complementing probabilistic sequence models**:
- **Task Suite:** Mixed corpus combining (i) natural-language / probabilistic continuation tokens (WikiText-2 / MBPP snippets) and (ii) structured discrete reasoning queries (directed $s$-$t$ reachability, weighted shortest path, and non-Abelian $S_4$ group word product) at depths $H \in \{4, 8, 16, 32\}$.
- **Three Unseen Serialization Stress Tests (never seen during training):**
  1. `S_perm`: Random permutation of edge-list order.
  2. `S_relabel`: Bijective relabeling of vertex IDs.
  3. `S_interleave`: Interleaved probabilistic distractor tokens between structured edge triples + explicit query/type cue.
- **Four Arms (`>= 3` seeds):**
  - **E2-Neural:** Matched Transformer / Equilibrium sequence model (no graph layer).
  - **E2-SurfaceRouter:** `ASTRA-4`-style order-sensitive router + co-processor (control expected to break under `S_perm`/`S_relabel`!).
  - **E2-InvariantGraphLayer:** Permutation-equivariant edge-incidence lift + explicit query/type token routing to an exact batched GPU sparse deterministic executor (Bellman-Ford / BFS / $S_4$ group multiplication) feeding a verified deterministic witness back into the residual stream (with pure probabilistic pass-through on text streams).
  - **E2-BagPool:** Permutation-invariant mean-pooling baseline (Bayes ceiling control).
- **Mandatory SOP-25 Quotient-Safe Null — Path-Targeted Rewiring Null:**
  Construct matched counterfactual graph pairs `(G_pos, G_neg)` with **EXACTLY identical** node count, edge count, out-degree sequence, in-degree sequence, weight multiset, and token histogram (proven by exact Python check!), differing ONLY by a degree-preserving 2-switch rewiring of a critical witness edge that flips reachability / shortest-path parity!
  - **PASS gate:** `E2-InvariantGraphLayer` achieves `>= 98%` accuracy across ALL 3 unseen serializations (`S_perm`, `S_relabel`, `S_interleave`) AND `>= 98%` contrast accuracy on the degree-preserving path-targeted rewiring null (while `E2-BagPool` sits at `<= 55%` and `E2-SurfaceRouter` drops sharply on `S_perm`), with `< 15%` overhead on pure-text pass-through tokens (NVML `tok/J` logged).

### Experiment 3 — Cross-Layer Spectral Observer Deconvolution on Frozen `LFM3-1.7B` (Testing Against `ASTRA-6`'s `M2` Winner & `ASTRA-4`'s Blind-Shrinkage Wall)
Reuse the EXACT frozen offline `LFM3-1.7B` + 3 source-specific study plans (`wiki`, `python`, `arabic`) from `../astra06_braid23_lfm3_gpu/` (ZERO changes to splits or test targets — verify input SHA-256s!).
- Test why `ASTRA-4`'s blind isotropic shrinkage hurt LM NLL while `ASTRA-6`'s `M2` scale-only calibration cut KL by `15.39%`:
  - **E3-Raw:** Raw quantized `LFM3-1.7B` baseline.
  - **E3-M2:** `ASTRA-6`'s scale-only `M2` receiver (pinned benchmark).
  - **E3-SpecDeconv:** Cross-layer / anisotropic Wiener-observer deconvolution in hidden/logit space (estimating quantization/medium noise covariance directly on the 48 train windows only via residual between quantized projection and rank-truncated covariance, optionally paired with a 1-step signed gyroscopic fixed-point denoiser $B = I - 2J$ on the paired residual) — fit strictly per-lineage on 48 train windows, evaluated cold on the 8 untouched test windows per lineage (1,536 targets total).
  - **Matched Null:** Permuted-channel covariance null (must erase gain if anisotropic structure is genuine!).
- **PASS gate:** `E3-SpecDeconv` beats `E3-M2` on BOTH mean forward KL AND held-out test NLL in `>= 2/3` independent source lineages (`>= 18/24` windows) AND beats its permuted-channel null cleanly. If `E3-M2` remains unbeaten on NLL or KL, declare `FALSIFIED` / `PARTIAL` cleanly and extract the exact spectral equation explaining WHY isotropic/anisotropic shrinkage shifts the KL–NLL Pareto frontier!

---

## Required Deliverables in `astra14_gpu_braid/`
1. `PREREGISTRATION.json` + `PREREGISTRATION.sha256` (sealed before GPU run #1).
2. Clean, self-contained scripts (`exp1_signed_eq.py`, `exp2_invariant_graph.py`, `exp3_lfm3_deconv.py`, `nvml_meter.py`, `verify_astra14.py`, `run_r4.py`) with zero bare `assert`s.
3. `STAGE1_VERDICT.json`, `NVML_TELEMETRY.json`, per-experiment CSV/JSON results, `SHA256SUMS`, `R4.json` (`3× R4` byte-identical verifier stdout + `>= 30` mutation kills).
4. `ASTRA14_GPU_BRAID_REPORT.md` — concise, exact, Law-4 honest summary with tables, exact equations, NVML metrics + disclaimer, falsifier outcomes, and concrete architectural next steps for `Moissanite-Labs/{weft-loom,kernels,holosphere}`.
