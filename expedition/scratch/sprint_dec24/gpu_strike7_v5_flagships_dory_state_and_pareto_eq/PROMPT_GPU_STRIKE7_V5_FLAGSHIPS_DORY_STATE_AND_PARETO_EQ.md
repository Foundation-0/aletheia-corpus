# GPU Strike #7 (`SM 86` RTX 3080 Laptop, 8 GiB VRAM) — `SphereMap v5` Flagship Upgrade (`Dory-2.0-4B` + `Nemotron-3.5-8B`), Dory Dynamic-State Continuity Cure, & Pareto-Dominating Equilibrium Looped LM (vs Matched Shallow Control!)

You are executing a rigorous, reproducible real-silicon GPU experiment on our single NVIDIA RTX 3080 Laptop GPU (`SM 86`, 8 GiB VRAM), building directly on the breakthrough discoveries of GPU Strike #6 (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike6_v5_eq_and_dory_bridge/GPU_STRIKE6_RECEIPT.md`, read-only).

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq`
**Primary receipt:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq/GPU_STRIKE7_RECEIPT.md`
**PR-ready deliverable directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq/deliverable` (strictly `WEIGHTS = 0`, ready for `Moissanite-Labs/kernels`)

---

## HARD HOST, VRAM, PRIVACY & HYGIENE CONSTRAINTS (ZERO EXCEPTIONS!)
1. **DO NOT UPLOAD ANYTHING TO HUGGING FACE OR GITHUB!** This strike executes real GPU benchmarks and stages a weight-free PR-ready `deliverable/` locally. Any public HF release requires separate explicit PI sign-off.
2. **Strict `K-06` Single-Slot Guard on EVERY GPU subprocess:**
   - Wrap EVERY GPU invocation with:
     `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds <N> -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B ...`
   - Peak VRAM MUST stay **`<= 5.8 GiB`** (and `< 5.5 GiB` wherever possible; for 8B models, stream quantization layer-by-layer from CPU RAM so peak VRAM never exceeds packed 4-bit inference + activations!).
   - Record **real 100 Hz NVML board telemetry** (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, sample count, achieved `Hz`, `Peak MiB`) on EVERY GPU stage, include the mandatory uncontrolled-laptop board-only disclaimer, and verify `torch.cuda.memory_allocated() == 0` (`Live B = 0`) and `nvidia-smi < 50 MiB` (`Exit MiB <= 10`) after EVERY stage!
3. **Strict Cleanliness Inside `deliverable/` (First-Pass PR-Green Standard!):**
   - `WEIGHTS = 0` (ZERO `.safetensors`, `.bin`, `.pt`, `.pth`, `.ckpt`, `.gguf`, `.o`, `.so`, `.tar.gz`, ELF files, `__pycache__/`, `*.pyc`).
   - ZERO internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`, `#45xx`), ZERO `/home/` host paths, ZERO `ALETHEIA_*` env vars (use neutral `RESOURCE_GUARD_SCRIPT` / `RESOURCE_GUARD_ACTIVE` with graceful direct fallback when unset!), ZERO model/agent/vendor names inside `deliverable/`!
   - ALL `.cu` files MUST compile cleanly with `nvcc -arch=sm_86 -std=c++17 -O3 -Xcompiler=-Wall,-Wextra,-Werror,-Wconversion -c` (explicit `static_cast<unsigned>(...)` on all grid dimensions, ZERO warnings!).
   - ALL `.py` files MUST have **ZERO bare `assert` statements** (AST-verified) and deterministic CPU replay scripts MUST pass byte-identically under `-I -B`, `-I -O -B`, and `-I -B -W error`.
   - ALL `.md` files inside `deliverable/` MUST pass `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` with **`0/0` failures/warnings** (zero em dashes `—`!).
   - Generate `deliverable/SHA256SUMS` covering 100% of files inside `deliverable/` (except `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exit 0.

---

## Three High-Impact Real-Silicon Experiments

### Experiment 1 — `SphereMap v5` (AWQ-Equalized LUT-4, Zero Extra Kernel Cost) on Our Two Flagship Models (`Dory-2.0-4B` & `Nemotron-3.5-Decision-8B`!)
In Strike #6, `SphereMap v5` (fusing activation-RMS equalization `s_j = rms(X_j)^α` into the existing Hadamard sign vector before group-64 LUT-4 packing — **ZERO extra memory traffic, ZERO extra runtime ops!**) cut Qwen2.5-1.5B KL **more than in half** (`0.07575 -> 0.03393`, PPL `8.820 -> 8.478` vs NF4 `8.643`, Top-1 `91.33%`, `132.60 tok/s`) and cut Gemma-4-E2B KL by `36%` (`0.3145 -> 0.2018`).

Now test `SphereMap v5` on our two cached flagship models (find their exact local HF cache / local staging paths read-only — e.g. check `$HOME/.cache/huggingface/hub` and `$HOME/hf-releases/`):
1. **`Dory-2.0-4B` (full 65/65 blueprint — keeping the `layers.51.loop_conditioning.adapter_gate` NF4 exception OR checking if `v5` closes it natively too!):**
   - Compare on matched held-out WikiText-2 evaluation (`>= 2,048` targets, plus calibrated validation `α ∈ {0.0, 0.25, 0.50, 0.75}` selected on a disjoint calibration slice!):
     - BF16/FP16 reference (exact logits saved once for KL/Top-1/Top-5)
     - `NF4` (group-64)
     - `SphereMap v4` (`α = 0.0`, our current live HF release baseline!)
     - **`SphereMap v5`** (`α*` chosen on disjoint validation slice, zero extra runtime cost!)
   - Report exact: bits/param, raw PPL, temperature-calibrated PPL (`T*`), KL vs teacher, Top-1%, Top-5%, per-window win rate vs NF4 and vs `v4`, AND **real SM 86 `B=1` decode `tok/s` & `tok/J`** (interleaved median over `>= 5` runs of `>= 64` tokens, 100 Hz NVML, peak VRAM `<= 5.5 GiB`)!
   - **Kill Gate 1A:** `SphereMap v5` on `Dory-2.0-4B` MUST beat BOTH `NF4` and `SphereMap v4` on KL and Top-1% without regressing `tok/s` by `> 1%` or exceeding `v4` bits/param!
2. **`Nemotron-3.5-Decision-8B` (if cached locally and fits cleanly `<= 5.8 GiB` VRAM in packed LUT-4 via layer-streaming quantization — check cache first; if BF16 teacher exceeds 8 GiB VRAM, run layer-by-layer streaming teacher forward or compare against existing `v3` cached/streamed reference cleanly without OOM!):**
   - Check if `Nemotron-3.5-Decision-8B` BF16 source is locally cached in `$HOME/.cache/huggingface/hub` or `$HOME/hf-releases/`. If available and safe within `<= 5.8 GiB` VRAM (streaming quantization layer-by-layer on CPU -> GPU), measure exact `SphereMap v5` vs `SphereMap v3` (`α = 0`) vs `NF4` on `>= 1,024` held-out targets (KL, Top-1%, Top-5%, raw & calibrated PPL, real SM 86 `tok/s` & `tok/J`!). If full 8B BF16 teacher is not cached locally, fall back cleanly to our second locally cached `>= 3B` / `7B` model (e.g. `Qwen` / `Phi` / `Llama` / `Gemma` in `$HOME/.cache/huggingface/hub`) and document the exact cache inventory honestly!

### Experiment 2 — Cracking the Dory-2.0-4B Live Autoregressive Early-Exit Obstruction (The Dynamic-State Continuity Cure!)
Strike #6 proved a crystal-clear diagnosis on `Dory-2.0-4B`:
- Teacher-forced replay with Rank-256 readout bridge + margin gate achieved **`379/384` (98.7%)** exact matches!
- Live autoregressive decode dropped to **`170/384`** — and isolated perturbation proved **Attention KV (`1/64` flip, `KL = 0.0036`) was minor**, while **freezing Pass-4 Conv1D + Gated-DeltaNet recurrent state caused `10/64` flips (`KL = 0.1052`, 30× larger!)**!

**Now test the exact `SOP-25` Architectural Cure on live autoregressive `Dory-2.0-4B` (`3 × 128 = 384` live tokens + `512` WikiText-2 targets, using `SphereMap v5` or `v4` weights consistently across all arms!):**
Compare **4 matched policies** on the exact same 3 live prompts (`384` tokens total) + `512` WikiText-2 targets:
- **Arm 0 (`fixed-4`):** Full 4 passes (`384/384` baseline, exact `tok/s`, `tok/J`).
- **Arm 1 (`skip-all-p4`):** Strike #6 baseline (skip entire Pass 4 on exit, apply Rank-256 readout bridge).
- **Arm 2 (`mlp-skip-state-keep` — THE DIRECT STATE-CONTINUITY CURE!):** On early-exit tokens (gated by Pass-3 margin/cosine), **SKIP ALL Pass-4 MLP/FFN blocks** (cutting the largest block of Pass-4 weight bandwidth in `B=1` decode!) **WHILE still advancing Pass-4's lightweight Conv1D + Gated-DeltaNet recurrent state (and attention KV)**, and emit the readout via a **fitted Rank-256 MLP-Skip Bridge** `h_p4_nomlp -> h_p4_full`!
- **Arm 3 (`p3-state-transfer` — ZERO-WEIGHT PASS-4 STATE ADVANCE!):** On early-exit tokens, skip ALL Pass-4 layer weights AND instead update Pass-4's Conv1D ring buffer & DeltaNet state by projecting/advancing from Pass-3's hidden state (or fitted lightweight low-rank state bridge `B_state(h^(3))` -> Conv1D/DeltaNet update, zero Pass-4 MLP/Attention matmuls!), plus emit Rank-256 readout bridge!
- **Kill Gate 2 (Strict Honesty!):** Measure BOTH live exact match out of `384`, live PPL/KL on the `512` targets, AND real SM 86 `tok/s` and `tok/J`!
  - PASS requires: live match **`>= 345 / 384` (`>= 90%`)** (vs `170/384` in Strike #6!) **AND** positive real wall-clock `tok/s` speedup over `fixed-4`!
  - If `mlp-skip-state-keep` achieves `>= 345/384` live match AND real speedup, we have **CRACKED LIVE AUTOREGRESSIVE EARLY EXIT ON A HYBRID DELTANET+ATTENTION LOOPED 4B LLM!** If it still shows an obstruction (e.g. attention/DeltaNet cross-coupling or speed overhead), isolate the exact residual term with the same clean perturbation table and report honestly!

### Experiment 3 — Pareto-Dominating Equilibrium Looped LM: Beating BOTH Fixed-Shallow (`K=2`) on Quality AND Fixed-Deep (`K=4`) on Real-Silicon Speed/Energy!
Strike #6 proved 3-seed Equilibrium Arm B delivered **`1.863×` real `tok/s` & `1.861×` real `tok/J` with `3,072/3,072` ZERO FLIPS**, while honestly disclosing: *"Strong damping makes the later passes nearly redundant. This comparison does not establish an advantage over training a fixed shallow model."*

**Now close that exact scientific gap with a 3-seed matched experiment (`seeds = 11, 22, 33`, equal parameter count, equal training token budget!):**
1. **Mixed-Difficulty Benchmark (where Passes 3–4 ACTUALLY DO ESSENTIAL WORK!):**
   Construct a clean, reproducible **mixed-difficulty sequence modeling + algorithmic multi-hop / state-tracking benchmark** (e.g., 50% standard language-modeling / easy 1-hop sequences where `K=2` suffices, interleaved with 50% compositional / multi-hop associative-recall / depth-3–4 state-composition sequences where a `K=2` shallow model CANNOT compute the answer in 2 passes and MUST incur high loss/error unless `K >= 4` passes run — OR standard WikiText-2 + matched `K=2` shallow control alongside the mixed-difficulty suite!).
2. **Compare 4 strictly matched models across `3` seeds (`11, 22, 33`), SAME parameter count (shared recurrent weights!) & SAME training token budget:**
   - **Control S (`fixed-K2-shallow`):** Trained & evaluated at fixed `K = 2` passes (fastest baseline, `2.00` mean passes).
   - **Control A (`standard-K4`):** Standard unconstrained looped LM trained at `K = 4`, evaluated at `K = 4` and `K = 8` (depth-extrapolation control).
   - **Arm B-Eq (`equilibrium-adaptive` — UNCONSTRAINED OR RELAXED DAMPING SO PASSES 3–4 STAY EXPRESSIVE!):** Trained with equilibrium/contraction regularization tuned so **easy tokens converge by pass 2** while **hard multi-hop tokens genuinely refine through passes 3–4** (NO excessive `1.2%` clamp that kills passes 3–4!). Evaluated with zero-`lm_head` contraction early-exit gate at `K = 4` AND extrapolated to `K = 8`!
   - **Arm B-Fixed4 (`equilibrium-fixed-K4`):** Same Equilibrium weights evaluated without early exit (`4.00` passes) to verify early-exit parity (`flips`, `match / N`, `speedup`, `tok/J` gain!).
3. **Kill Gate 3 (The True Pareto Frontier Test!):**
   - **Quality Dominance over Shallow (`K=2`):** Arm B-Eq MUST beat `fixed-K2-shallow` on **all 3 seeds** on the hard/multi-hop accuracy & overall test PPL (proving passes 3–4 do real, irreducible computation!).
   - **Depth Stability over Standard (`K=4`):** Arm B-Eq MUST preserve `K=4 -> K=8` stability (`PPL8 / PPL4 <= 1.05`) while `standard-K4` degrades!
   - **Real-Silicon Adaptive Speed & Energy Dominance over Fixed `K=4`:** Arm B-Eq adaptive exit MUST achieve **`>= 1.25×` real SM 86 `tok/s` AND `>= 1.25×` real `tok/J`** over `equilibrium-fixed-K4` with **`<= 0.5%` flips (ideally 0 flips!)** — showing genuine **difficulty-dependent pass allocation** (`mean_passes(easy) < mean_passes(hard)` separated cleanly on every seed!)!

---

## Deliverable Requirements
1. Write concise, complete executive report `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq/GPU_STRIKE7_RECEIPT.md` covering all 3 experiments, exact tables, per-seed breakdowns, kill-gate PASS/FAIL verdicts, NVML board table (all stages `Live B = 0`, `Exit MiB < 50`, uncontrolled laptop disclaimer), and `SHA256SUMS` hash.
2. Package clean, weight-free PR-ready `deliverable/` (`README.md`, `RESULTS.md`, `src/`, `data/` or `results/`, `reproduce_cpu.sh`, `.gitignore`, `SHA256SUMS`) passing ALL hygiene, `nvcc -Wall -Wextra -Werror -Wconversion`, 0 bare `assert`, 3-mode CPU replay, `verify_apros_gate.py --dupes --strict` (`0/0`), and `sha256sum -c SHA256SUMS` (100% OK) checks!
