You are running an autonomous real-silicon GPU breakthrough campaign (`GPU_STRIKE10`) on the local NVIDIA RTX 3080 Laptop GPU (`SM 86`, 8 GiB VRAM, `31 GiB` host RAM).

MISSION (`GPU_STRIKE10` — `SphereMap v4-Turbo` Strict 6-Way Dominance over `NF4`, Single-Weight-Read Multi-Token `chunk_lut4_gemv.cu` + `chunk_gemv_bf16.cu` Bit-Exact Speculative Decoding `> 1.5×`, and Depth-Essential Damped-Residual Equilibrium LM Strictly Beating Both Shallow & Deep Controls):
Build a complete, compact (`< 15 MiB`, `WEIGHTS = 0`), reproducible real-silicon study in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/`
designed to ship cleanly as a Draft PR into `Moissanite-Labs/kernels` under `experiments/v4_turbo_chunk_lut4_and_depth_eq/`.

CRITICAL HARDWARE, GUARD & HYGIENE RULES (ZERO EXCEPTIONS!):
1. **Strict Host Guard (`K-06`):** Wrap EVERY GPU stage in:
   `time env HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script>`
   - Peak VRAM strictly `<= 5.8 GiB` (`<= 5.5 GiB` target).
   - At the end of EVERY stage: delete tensors, `torch.cuda.synchronize()`, `torch.cuda.empty_cache()`, verify `torch.cuda.memory_allocated() == 0`, and check post-exit `nvidia-smi` `< 50 MiB` (`~2 MiB`).
   - NO experimental `cuGraphInstantiateWithFlags` conditional CUDA graph nodes (stick to proven static CUDA graphs + 4-byte pinned flag two-graph dispatch).
   - Compile ALL `.cu` kernels with `nvcc -O3 -arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror -Wconversion` (explicit casts, ZERO warnings!).
2. **Real 100 Hz NVML Board Telemetry & Mandatory Disclaimer:**
   - Sample live `pynvml` board power/memory/utilization at ~100 Hz across every timed benchmark stage (save compact `.nvml.json`, `.csv.gz`, `.mib`), computing real `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`.
   - Include the explicit uncontrolled-laptop board-only power/energy disclaimer in **BOTH `deliverable/README.md` AND `deliverable/RESULTS.md`** AND every `.nvml.json` metadata file!
   - Do NOT mention specific laptop/host paths (`[REDACTED_SECRET:unix_home_path]`) in public deliverables. Use generic board label (`8 GiB SM 86 GPU`) in public docs and keep `WEIGHTS = 0` (ZERO `.pt`, `.pth`, `.bin`, `.safetensors`, `.npy`, `.npz` files in `deliverable/` or `expedition/`!).
3. **Prior Verified Assets to Reuse (READ-ONLY — DO NOT MODIFY PRIOR STRIKE DIRS!):**
   - `Dory-2.0-4B` cached locally offline (`HF_HUB_OFFLINE=1`) and `SphereMap v4` exact loader / quantization assets from `gpu_strike8` & `gpu_strike9` (`scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/deliverable/` and `scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/deliverable/`, including our verified `0`-ULP `2.24–2.89×` `chunk_gemv_bf16.cu` and static two-graph `dispatcher.cu`!). Inspect how `gpu_strike9` loads `Dory-2.0-4B` `v4` and `NF4` cleanly in `~3.5–4.3 GiB` VRAM!

THE THREE HIGH-IMPACT REAL-SILICON BREAKTHROUGH EXPERIMENTS:

### Experiment 1 — `SphereMap v4-Turbo`: Beat `bitsandbytes NF4` on BOTH `tok/s` AND `tok/J` With ZERO Quality Loss (`Strict 6-Way Dominance`!)
- **Diagnostic from `GPU_STRIKE9`:** On `Dory-2.0-4B`, `SphereMap v4` ALREADY beats `NF4` on ALL 4 quality metrics (KL `0.05195` vs `0.06046`, Top-1 `87.99%` vs `85.60%`, Raw PPL `21.016` vs `21.206`, Fitted PPL `20.270` vs `20.342`), YET `NF4` beat `v4` on speed (`24.72` vs `19.60 tok/s`, `1.261×`) and energy (`0.3550` vs `0.2680 tok/J`, `1.321×`) purely because of kernel overhead!
- **Goal:** Keep the **EXACT SAME `SphereMap v4` quantized weights (ZERO quality change — bit-exact or `< 1e-4` FP32/BF16 equivalence & `100%` greedy token parity with reference `v4`!)** and engineer a custom SM 86 **`v4_turbo_lut4.cu`** CUDA kernel (plus CUDA-graph / fused dispatch elimination of Python overhead!):
  * Investigate where the `51.0 ms` (`19.60 tok/s`) vs `40.4 ms` (`24.72 tok/s`) gap lives first (`10.6 ms/token` profile breakdown: LUT4 GEMV vs BF16 adapters vs Python launch overhead vs attention/RMSNorm!).
  * Optimize the SM 86 LUT4 GEMV (`uint4` 128-bit coalesced weight loads, register/warp-shuffle 16-entry per-group LUT decode without bank conflicts, optimal warps-per-row / split-K occupancy for `Dory-2.0-4B`'s exact shapes, fused row-scale + bias/residual if lossless, AND static CUDA graph capture of the decode step if clean and lossless!).
  * **Strict Preregistered Gate 1 (6-Way Dominance over `NF4`):**
    1. **Exactness vs Reference `v4`:** `0` greedy token flips across all evaluation prompts (`>= 384` tokens) and max abs logit diff `< 1e-3` (target `< 1e-4` or `0` ULP!), reproducing `v4`'s superior KL, Top-1, Raw PPL, and Fitted PPL over `NF4` on the 8 held-out fresh windows (`2,048` tokens).
    2. **Speed & Energy vs Reference `v4` AND `NF4`:** Paired 6-round × 64-token (or 128-token) interleaved live decode benchmark with 100 Hz NVML comparing `v4_ref`, `NF4`, and `v4_turbo`. Target: **`v4_turbo` strictly beats `NF4` on BOTH `tok/s` (`> 25.0 tok/s`, `> 1.28×` over `v4_ref`!) AND `tok/J` (`> 0.36 tok/J`)!** If `v4_turbo` beats `v4_ref` substantially (e.g. `> 1.20×`) but still trails `NF4` by a hair, report the exact profiling ceiling honestly — zero fudging!

### Experiment 2 — Single-Weight-Read Multi-Token `chunk_lut4_gemv.cu` + `chunk_gemv_bf16.cu` Bit-Exact Speculative Verification (`> 1.50×` Lossless `Dory-2.0-4B` Decode!)
- **Diagnostic from `GPU_STRIKE9`:** `chunk_gemv_bf16.cu` hit `0 / 37.3M` mismatches and **`2.24–2.89×` isolated speedup**, while `SSCLV` failed speed (`0.516×`) because running `d=2` loops + a tiny `14 MiB` head cost `34 ms/draft-token` at only `8–18%` acceptance!
- **Goal:** Build the matching SM 86 **single-weight-read multi-vector `chunk_lut4_gemv.cu`** (`W = 4, 6, 8` tokens sharing ONE read of the `2.0 GiB` LUT4 weight matrix!), verify `0` mismatches (or `< 1e-4` exact parity matching `v4_turbo` width-1!), measure isolated `W = 4, 6, 8` LUT4 speedups (targeting `2.5×–5.0×` over serial width-1!), AND pair `chunk_lut4_gemv.cu` + `chunk_gemv_bf16.cu` with **Zero-Weight Exact Prompt/Suffix-Lookup Speculative Decoding (PLD / Suffix Automaton, `< 0.1 ms` CPU draft cost, `0 B` extra VRAM!)** on `Dory-2.0-4B` (`v4_turbo` baseline!):
  * Benchmark across **TWO distinct held-out prompt suites** (3 repeats × 128 tokens × 3 prompts each = `384` tokens/round, interleaved paired rounds with 100 Hz NVML):
    - **Suite A (Grounded / Code-Edit / Structured-Extraction / RAG Continuations):** realistic prompts where exact context spans recur naturally in the model's own greedy continuation!
    - **Suite B (Honest Zero-Overlap Open-Ended Control):** fresh prose prompts where suffix lookup rarely hits (verifying **zero degradation / clean fallback** — e.g., when no suffix matches, emit standard `W=1` `v4_turbo` with `>= 0.99×` speed, ZERO wasted speculative overhead!!).
  * **Strict Preregistered Gate 2:**
    1. **Bit-Exact Lossless Parity:** **`100%` exact greedy token match** (`384/384` on every round of Suite A & Suite B) AND **`100%` exact final KV-cache hash parity** vs standard `v4_turbo` fixed decoding!
    2. **Isolated `chunk_lut4_gemv.cu` Speedup:** `>= 2.0×` at `W = 4..8` over serial `W = 1` calls!
    3. **End-to-End Speed & Energy:** On Suite A, **`>= 1.50×` `tok/s` AND `>= 1.50×` `tok/J`** over `v4_turbo` (and **`>= 1.90×` over `v4_ref`**!); on Suite B (honest control), **`>= 0.98×` `tok/s`** (clean adaptive fallback — zero slow-path penalty!).

### Experiment 3 — Depth-Essential Damped-Residual Equilibrium Looped LM + Static Two-Graph Batch-1 C++/CUDA Dispatcher (Strictly Beating BOTH Shallow `A` AND Deep `B`!)
- **Diagnostic from `GPU_STRIKE9`:** On 1-epoch WikiText-2, 4-pass `B` (`PPL 85.23`) was WORSE than 2-pass `A` (`PPL 71.75`), making it mathematically impossible for adaptive depth (`C` between 2 and 4 passes) to beat `A`!
- **Goal:** Engineer a **damped-residual zero-init-gated looped transformer** (`h_{k+1} = h_k + tanh(α_k) · Block(RMSNorm(h_k))` with small `α_k` init so extra passes strictly refine rather than destroy representations!) on a **preregistered depth-essential mixed-difficulty causal benchmark** (e.g., mixed **0/1-hop copy & local bigrams [~60–70% easy queries solvable in 2 passes]** + **3/4-hop pointer-chasing / state-composition / nested-bracket depth tracking [~30–40% hard queries mathematically requiring `> 2` sequential hops!]**, 128-token causal sequences, 3 independent seeds `11, 22, 33`, strict held-out test split!):
  * Train 3 matched-parameter arms per seed (`A`: dedicated 2-pass; `B`: fixed 4-pass; `C`: multi-depth supervised + calibrated logit-margin / update-residual halting with Static Two-Graph Batch-1 C++/CUDA dispatcher!).
  * **Strict Preregistered Gate 3 (All 3 Seeds Simultaneously!):**
    1. **Depth-Necessity Precondition (`B` crushes `A`):** On every seed, fixed 4-pass `B` strictly beats dedicated 2-pass `A` on held-out test loss/accuracy by a large margin (e.g. `>= +10 pp` overall accuracy / `>= +25 pp` on hard multi-hop queries!).
    2. **Adaptive `C` Strictly Beats Shallow `A` on Quality:** On every seed, adaptive `C` strictly beats dedicated 2-pass `A` on held-out test accuracy & loss (and matches `B` within `<= 1.0 pp` accuracy / `<= 2%` loss!).
    3. **Adaptive `C` Strictly Beats Deep `B` on Real Silicon Speed & Energy:** On every seed, Static Two-Graph Batch-1 C++/CUDA dispatcher achieves **`>= 1.25×` `tok/s` AND `>= 1.25×` `tok/J`** over single-graph 4-pass `B` with `0` repeat flips across all 5 timed rounds!

4. **Packaging, CodeQL Hygiene, `apros` Prose Gate & Receipt:**
   - Keep total `deliverable/` compact (`< 15 MiB`, `WEIGHTS = 0`), ZERO `.log` files in `SHA256SUMS`, ZERO `__pycache__/` or `.pyc` or compiled `.so` binaries if reproducible (or document exact build script `src/build.sh`), ZERO bare `assert`s and ZERO shadowed nested loop variables in ALL `.py` files, `nvcc -Wall -Wextra -Werror -Wconversion` 0 warnings on ALL `.cu` files!
   - Provide `deliverable/reproduce_cpu.sh` that runs byte-identical across ALL 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `CUDA_VISIBLE_DEVICES=""` and verifies all headline tables & figures from the compact JSON/CSV results!
   - BEFORE writing `deliverable/README.md` and `deliverable/RESULTS.md`, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Ensure BOTH files contain the uncontrolled-laptop board-only NVML disclaimer, ZERO em dashes (`—`), ZERO internal IDs (`GPU_STRIKE10`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), ZERO `/home/` host paths, ZERO model/vendor/agent names, and pass:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md deliverable/RESULTS.md --dupes --strict` with `0/0`!
   - Generate sorted `deliverable/SHA256SUMS` and verify `sha256sum -c SHA256SUMS` exits 0 with 100% OK.
   - Verify live post-teardown `nvidia-smi` shows `< 50 MiB` VRAM and `0%` GPU utilization.
   - Write a thorough, honest, exact final receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/GPU_STRIKE10_RECEIPT.md`
     with exact tables and PASS/FAIL verdicts for Exp 1 (`v4_turbo` vs `v4_ref` & `NF4` on all 6 axes!), Exp 2 (`chunk_lut4_gemv.cu` + `chunk_gemv_bf16.cu` + Suffix-PLD bit-exact speedups on Suite A & Suite B!), Exp 3 (3-seed damped-residual depth-essential LM beating BOTH `A` on accuracy/loss AND `B` on Batch-1 `tok/s` & `tok/J`!), NVML telemetry + peak/teardown VRAM, `WEIGHTS=0`, 3-mode CPU SHA-256 parity, `SHA256SUMS` count, and `apros 0/0`.
