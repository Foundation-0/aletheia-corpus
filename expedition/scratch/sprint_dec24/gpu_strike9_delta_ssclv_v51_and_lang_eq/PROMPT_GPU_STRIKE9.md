You are an elite ML systems & CUDA kernel researcher executing **GPU Strike 9** on our local **NVIDIA RTX 3080 Laptop GPU (`SM 86`, `8 GiB` VRAM)**.

Every experiment in GPU Strike 9 directly attacks the three exact structural walls discovered in GPU Strike 8 (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/deliverable/`), turning empirical diagnostics into headline, hardware-verified breakthroughs (or certified tight impossibility bounds).

---

### MANDATORY HARDWARE, SAFETY, AND HYGIENE RULES (NON-NEGOTIABLE)
1. **GPU Admission Control (`K-06`):** Wrap EVERY GPU-touching command in:
   `time env HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1800 -- <cmd>`
   Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch/CUDA/NVML.
2. **VRAM & Teardown:** Keep peak sampled VRAM `<= 5.8 GiB` (`<= 5.5 GiB` preferred). Confirm `torch.cuda.memory_allocated() == 0` AND live `nvidia-smi < 50 MiB` after EVERY stage. NEVER use `cuGraphInstantiateWithFlags` conditional CUDA graph nodes (known crash on SM 86; use static CUDA graphs + pinned flags or explicit kernels).
3. **Real 100 Hz NVML Telemetry + Disclaimer:** Record `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, sample count, and max polling gap on EVERY GPU run, and include the explicit uncontrolled-laptop board-only power disclaimer in `README.md` and `RESULTS.md`.
4. **Zero Weights & Zero Leaks:** `WEIGHTS = 0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (delete any temporary unpacked weight shards before finishing!). Zero ELF/`.so`/`.o` binaries, zero `__pycache__`/`*.pyc`, zero `/home/` host paths, zero internal tracking IDs (`GPU_STRIKE*`, `STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`), zero model/CLI/agent names (`codex`, `astra`, `claude`, `opus`, `gemini`, `vibe`, `mistral`, `nano`, `flash`).
5. **Code Quality & CUDA Hygiene:**
   - All `.cu` files MUST compile cleanly with `nvcc -std=c++17 -O3 -arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror,-Wconversion` (`0` warnings!).
   - All `.py` files MUST have `0` bare `assert` statements, `0` shadowed nested loop variables (`py/nested-loops-with-same-variable`), `0` `shell=True`/`pickle`/`eval`/`exec`/`yaml.load`.
6. **Prose & Replay Gates:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `deliverable/README.md` and `deliverable/RESULTS.md`. Both MUST pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0` errors, `0` warnings). Include `deliverable/reproduce_cpu.sh` (deterministic 3-mode `-I -B`, `-I -O -B`, `-I -B -W error` byte-identical CPU replay!) and `deliverable/SHA256SUMS` (`sha256sum -c --status SHA256SUMS` PASS).
7. **NO HF Uploads & NO GitHub PRs:** Keep existing local release snapshots read-only. Stage all outputs cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/`.

---

### WORKSPACE & REUSABLE PRIOR ART
- Work directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/`
- Clean deliverable package: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/deliverable/`
- Prior reference code & exact local inputs (READ-ONLY):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/deliverable/results/inputs.json` (gives exact local paths for Dory-2.0-4B `v4`, Nemotron-3.5-8B `v3`, tokenizers, and runtime!).
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/deliverable/src/` (reuse the exact proven `dispatcher.cu`, `chunk.cu`, `bridge.py`, `decode.py`, `fusion.py` where appropriate — do NOT waste time reinventing boilerplate!).

---

### EXPERIMENT 1 (HEADLINE SYSTEMS BREAKTHROUGH): DELTA-PASS + SKIP-TAIL BIT-EXACT `SSCLV` ON `Dory-2.0-4B`
**Why GPU Strike 8 hit `0.895×` despite `384/384` exact token match & `72/72` exact final cache match:**
- GPU Strike 8 measured: 1 looped pass (`layers[0:38]`) = `877.1 MiB`, 1 output tail (`layers[38:52]`) = `992.7 MiB`, fixed-4 decode = `4,501 MiB/tok`.
- GPU Strike 8 paid TWO massive avoidable costs:
  1. It ran the `992.7 MiB` output tail (`layers[38:52]`) on EVERY drafted token (`3,624 MiB/tok` draft cost!).
  2. During verification it re-ran ALL `4` loop passes instead of exploiting `kv_cache_mode="per_loop"` (`layers[0:38]` at passes `1..d` ALREADY updated `cache[1..d]` and computed exact post-pass-`d` hidden states `H_d[0..W-1]` for every accepted token!).
  3. Plus `138.4 MiB` of uncompressed adapters ran single-token serial instead of a bit-exact single-weight-read `chunk_gemv_bf16.cu` kernel (which keeps the EXACT same FP32 K-reduction order as `k=1` while reading each BF16 weight row ONCE across all `W` tokens!).

**What to test & prove in Experiment 1:**
1. **Exact Per-Loop Cache Independence Diagnostic (First 5 Minutes):**
   - Explicitly test on live `Dory-2.0-4B` whether `cache[pass 1..d]` at token `t+1` has ZERO dependency on `cache[pass d+1..4]` at token `t` (under `kv_cache_mode="per_loop"`). Record exact max-abs-diff (`0.0` expected!).
2. **Design & Implement `Delta-Pass + Skip-Tail SSCLV` + Bit-Exact `chunk_gemv_bf16.cu`:**
   - **Draft phase (`W` tokens):** Run ONLY loop passes `1..d` (`d ∈ {2, 3}`), saving `H_d[0..W-1]` and updating `cache[1..d]` in place (with cheap rollback on rejection!). Predict each draft token using a **lightweight `< 15 MiB` draft head** directly from `H_d` (e.g., either a trained low-rank `h_d -> h_tail` bridge into `lm_head`, OR a compact distilled/projected draft head fit strictly on held-out calibration text, NEVER on the 3 eval prompts!) — COMPLETELY SKIPPING the `992.7 MiB` 14-layer output tail during drafting!
   - **Delta-Verify phase (ONCE per chunk of `W` tokens):** Run ONLY the remaining `4 - d` loop passes (`p = d+1 .. 4`) over `H_d[0..W-1]` + ONE chunked pass of the `14`-layer output tail (`layers[38:52]`)!
   - **Bit-Exact `chunk_gemv_bf16.cu`:** Implement a clean SM 86 CUDA kernel for uncompressed BF16 linear projections that reads each weight row ONCE across `W` tokens while preserving the **EXACT** `W=1` accumulation order, verifying `0` ULP / `0` changed outputs vs single-token calls (fixing the `1,611,108/51,814,400` cuBLAS rounding drift measured in Strike 8!).
   - Benchmark across `d ∈ {2, 3}` and `W ∈ {4, 6, 8}` (3 paired timed rounds + warmups on the exact 3 prompts × 128 tokens = 384 tokens, plus a fresh unseen 3-prompt × 128-token held-out set!) with 100 Hz NVML.
3. **Pre-Registered Gate 1A (STRICT):**
   - **100% lossless exactness:** `384/384` greedy tokens AND `100%` final cache hash parity (all conv + recurrent + attention states bit-identical to fixed-4 decode!) on BOTH the standard 3 prompts AND fresh held-out prompts!
   - **Real hardware speedup:** **`>= 1.15×` live `tok/s` AND `>= 1.15×` live `tok/J`** vs matched fixed-4 decode (stretch target: **`>= 1.25×`**!).
   - If any part hits a hard roofline or acceptance-rate wall, report the exact measured byte-transfer / acceptance-rate / kernel-launch breakdown honestly!

---

### EXPERIMENT 2 (SOLVING THE `SphereMap v5` KL-vs-PPL PARADOX): STRICTLY DOMINATING `SphereMap v5.1` ON `Dory-2.0-4B`
**Why GPU Strike 8 held back a `v5` release recommendation:**
- On fresh unseen windows (offset `98,304`), `Dory-2.0-4B` `SphereMap v5` (`α=0.75`, `10%` RMS floor) crushed `v4` and `NF4` on **KL (`0.02940` vs `v4` & `NF4`)** and **Top-1 (`90.53%` vs `v4` `88.38%`, `NF4` `87.21%`)** across ALL 8 windows at **`99.67%` of `v4` speed (`100.60%` original-loader `tok/J`)** — YET raw PPL rose `28.4251 -> 28.8245` and fitted PPL rose `27.4504 -> 27.5743`!

**What to test & prove in Experiment 2:**
1. **Per-Token Tail-Loss Diagnostic:** Measure WHERE the `+0.399` raw PPL increase came from (top-1% hardest/lowest-probability ground-truth tokens vs bulk tokens, layer-by-layer sensitivity across looped vs output-tail layers).
2. **Principled `SphereMap v5.1` Sweep (Calibration-only tuning, strictly evaluated on FRESH unseen held-out windows!):**
   - Sweep shrinkage `α ∈ {0.15, 0.30, 0.50, 0.75}`, RMS floor `∈ {0.01, 0.03, 0.05, 0.10}`, AND test **tail-preserving / temperature-matched / Fisher-weighted covariance (`E[w_t x_t x_t^T]` where `w_t` weights high-surprisal tokens so rare ground-truth directions are not starved!)** vs uniform activation covariance!
   - Also check whether keeping `output-tail layers[38:52]` on a gentler `α` than looped layers `layers[0:38]` cures the PPL increase without giving up the KL/Top-1 win!
3. **Pre-Registered Gate 2 (STRICT — ALL FOUR METRICS + ZERO OVERHEAD ON FRESH UNSEEN WINDOWS):**
   - Pick the single best `v5.1` recipe using ONLY the calibration/dev split, then evaluate ONCE on **fresh unseen held-out text** (at least `2,048` tokens across `8` windows disjoint from calibration & Strike 8!) against matched `v4` and `NF4`:
     - Lower **KL** than BOTH `v4` and `NF4`
     - Higher **Top-1 agreement** than BOTH `v4` and `NF4`
     - Lower **raw PPL AND fitted PPL** than BOTH `v4` and `NF4` (solving the Strike 8 paradox!)
     - **`>= 99.5%`** of matched `v4` speed (`tok/s`) AND **`>= 99.5%`** of `v4` `tok/J` efficiency!
   - (Do NOT upload anything to HF; just give an exact, verifiable go/no-go verdict for user sign-off!)

---

### EXPERIMENT 3 (CRACKING REAL-LANGUAGE EQUILIBRIUM LOOPED LM): `128`-TOKEN CAUSAL WIKITEXT-2 + STATIC TWO-GRAPH BATCH-1 DISPATCHER
**Why GPU Strike 8's language test failed:**
- Strike 8 used an 8-token context window (`PPL ~355`), trained with a single-pass / residual-norm threshold where fixed-`K=2` shallow beat adaptive PPL on all 3 seeds and adaptive speed was `0.93–0.95×`.

**What to test & prove in Experiment 3:**
1. **Real `128`-Token Causal Language Modeling on WikiText-2 (3 independent seeds `{11, 22, 33}`, matched `~15–20M` param budget):**
   - Train 3 cleanly matched arms on identical `128`-token WikiText-2 train/val/test splits:
     - **Control A (Shallow `K=2`):** Dedicated 2-pass model (matched parameter count).
     - **Control B (Fixed Deep `K=4`):** Standard 4-pass looped LM.
     - **Challenger (Equilibrium Adaptive `K ∈ {2, 4}`):** Trained with **multi-depth supervision ($\mathcal{L} = 0.35 \mathcal{L}_{K=2} + 0.65 \mathcal{L}_{K=4} + \lambda_{\text{eq}} \mathcal{L}_{\text{D'Alembert}}$)** + **calibrated logit-margin / entropy-stability halting gate** (halt at `K=2` when top-1 margin / entropy / pass-2-vs-pass-1 stability passes threshold calibrated strictly on validation set!).
   - Evaluate BOTH:
     1. **Held-out 128-tok WikiText-2 Test PPL** (adaptive vs `K=2` shallow vs `K=4` deep), AND
     2. **Real RTX 3080 Single-Stream Batch-1 `tok/s` & `tok/J`** using our proven **Static Two-Graph + Pinned-Flag C++/CUDA Dispatcher** (zero conditional graph nodes, 5 paired timed rounds + 100 Hz NVML!).
2. **Pre-Registered Gate 3 (STRICT):**
   - Challenger adaptive test PPL **STRICTLY BEATS Control A (Shallow `K=2`)** on all 3 seeds AND stays within **`<= +1.5%` of Control B (Fixed `K=4`)** (or beats it!).
   - Challenger real single-stream Batch-1 inference achieves **`>= 1.20×` `tok/s` AND `>= 1.20×` `tok/J`** vs matched Control B (`K=4`)!
   - If real language exhibits a genuine depth-vs-entropy Pareto frontier where halting trades PPL smoothly for compute, measure and plot the exact **PPL-vs-`tok/s`-vs-`tok/J` Pareto curve** across 4 calibrated thresholds (e.g., 25%, 50%, 65%, 80% early-exit rates) and check whether Challenger **strictly Pareto-dominates** both `K=2` and `K=4`!

---

### DELIVERABLES & RECEIPT
1. Clean, self-contained deliverable tree in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/deliverable/`:
   - `README.md` (`apros 0/0`), `RESULTS.md` (`apros 0/0`), `reproduce_cpu.sh` (3-mode byte-identical!), `src/` (all `.py` & `.cu` clean, zero bare asserts, zero shadowed nested loops, `nvcc -Wall -Wextra -Werror -Wconversion` 0 warnings), `results/` (raw JSONs + compressed NVML telemetry), `SHA256SUMS` (`sha256sum -c --status SHA256SUMS` PASS).
2. Final concise receipt written to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/GPU_STRIKE9_RECEIPT.md` summarizing every gate verdict (PASS/FAIL honestly), exact tables, VRAM/NVML summary, `SHA256SUMS` & `reproduce_cpu.sh` digests, and clear go/no-go verdict for `SphereMap v5.1`.
