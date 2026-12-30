# ASTRA-24-GPU: Long-Context Crossover Scaling ($T = 1024, 2048, 4096, 8192$) of TwoSum-Compensated ComplexSpinor & Hybrid-Spinor vs KV-Cached Flash SDPA on RTX 3080

## Mission & Scientific Question
In `ASTRA-21-GPU` (shipped cleanly as `Moissanite-Labs/kernels#93`, source artifacts in `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra21_complex_dilated_triton/`), our 1-launch TwoSum + FMA compensated `ComplexSpinor-1Step` (`C`) Triton dilated scan:
- Beat parameter-matched Flash SDPA causal Transformer (`A`) on **15/15 WikiText-2 test NLL comparisons**, with the advantage widening monotonically from `-0.1020` nats/byte at $T=64$ to **`-0.2526` nats/byte at $T=1024$**;
- Cracked `mod-32` `8×` length extrapolation ($T=64 \to 512$): **`765/768` (`R`)** and **`764/768` (`C`)** vs **`0/768`** for Flash SDPA + RoPE;
- Crossed ahead of KV-cached Flash SDPA in decode latency (`1.547` vs `1.662 ms/byte`) and NVML energy (`17.36` vs `16.92 tok/J`) at $T=1024$ with **`98.1×` smaller state cache** (`22,016 B` vs `2,160,640 B`), while `Hybrid-Spinor` (`H`) led $T=1024$ training (`6.58` vs `7.81 ms/step`, `9,081` vs `7,594 tok/J`);
- **Honest gap in `ASTRA-21`:** at $T \le 1024$, `C` did not yet beat `A` across ALL lengths on training speed/energy simultaneously, and we did not yet test long-context associative/needle retrieval (where pure recurrent scans can hit fixed-state bottlenecks vs sparse-attention Hybrids!).

**Core Hypothesis & Falsifiable Target (SOP-25 + SOP-22b):**
Pin down the **exact all-metric crossover length $T^*$** across $T \in \{1024, 2048, 4096, 8192\}$ on a single NVIDIA RTX 3080 (8 GiB VRAM) comparing four strictly parameter-matched causal architectures (`~1.5M–3.0M` parameters, identical byte vocabulary, identical optimizer/batch-token budget, identical seed set):
- **`A` (Baseline):** Flash SDPA Causal Transformer + RoPE + KV Cache (`O(T^2)` train, `O(T)` cache).
- **`C` (Attention-Free):** TwoSum-compensated `ComplexSpinor-1Step` Triton dilated scan (`O(T)` train, `O(1)` fixed ring cache).
- **`R` (Real Ablation):** Matched `RealDial-1Step` Triton dilated scan (real-only control to isolate whether complex phase rotation genuinely helps or is tied with real decay at $T \le 8192$!).
- **`H` (Braided Hybrid — SOP-22b):** `Hybrid-Spinor` interleaving TwoSum `ComplexSpinor-1Step` layers with **1 local/sparse Flash SDPA layer** (testing whether braiding `O(1)` long-range spinor memory + 1 local/global retrieval head simultaneously wins training speed, decode speed, NVML energy, WikiText-2 long-context NLL, AND long-range exact associative recall / Needle-in-a-Haystack up to $T = 8192$!).

## Strict Host-Guard & Execution Discipline (K-06 — MANDATORY!)
1. **Use venv ONLY:** `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
2. **Wrap EVERY GPU execution** via:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- <cmd>`
   (If a single GPU pass fits well inside `900s`, keep each pass clean and modular; NEVER run overlapping GPU processes; verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi` `< 50 MiB` after EVERY run!).
3. **8 GiB VRAM Safety at $T = 8192$:**
   - Chunk cross-entropy logits over sequence blocks (e.g. `1024`-token chunks) so logit tensors NEVER spike above `1 GiB`!
   - Keep batch size matched by **tokens per step** (e.g. `B * T = 8192` or `16384` tokens/step, adjusting `B` as `T` grows, OR recording both fixed-`B=1` and fixed-token-budget timings cleanly!). Explicitly record OOM boundaries if `A` hits 8 GiB VRAM before `C`/`H`!
4. **Real NVML Telemetry (SOP-13):**
   - Measure real NVML board power via `pynvml` (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, plus explicit idle-baseline/board-power disclaimer). Never fabricate or stub power readings.
5. **Preregistration BEFORE running experiments:**
   - Write `PREREGISTRATION.json` (portable, ZERO <code>&#47;home&#47;</code> paths, ZERO internal IDs!) and compute its SHA-256 BEFORE launching GPU runs, fixing:
     - Exact architectures (`A`, `C`, `R`, `H`) and parameter counts (within `<= 1%`),
     - Exact sequence lengths $T \in \{1024, 2048, 4096, 8192\}$ and seeds (at least `3` independent seeds for paired tests),
     - Explicit **Kill Gates (G1–G6)**:
       * **G1 (Kernel Exactness):** Triton TwoSum `ComplexSpinor-1Step` forward/VJP/ring-buffer parity against independent FP64 CPU replay at $T=4096, 8192$ (`max rel err < 1e-5`, zero register spills).
       * **G2 (Training Crossover $T^*_{\text{train}}$):** Measured `ms/step`, peak VRAM MiB, and NVML `tok/J` across $T \in \{1024, 2048, 4096, 8192\}$; establish exact $T^*_{\text{train}}$ where `C` and `H` strictly beat `A` on speed, VRAM, AND `tok/J` simultaneously.
       * **G3 (Decode & Cache Crossover $T^*_{\text{decode}}$):** Cached autoregressive decode latency (`ms/tok`), cache bytes (`B`), and NVML `tok/J` at $T \in \{1024, 2048, 4096, 8192\}$.
       * **G4 (Long-Context WikiText-2 Quality):** Real WikiText-2 (from local cached corpus — check `$HOME/Projects/expedition/` or `$HOME/.cache/huggingface/` offline, `HF_HUB_OFFLINE=1`! Reuse exact dataset/loader conventions from `ASTRA-21`) test NLL (nats/byte) at $T \in \{1024, 2048, 4096\}$ across `>= 3` seeds with paired differences.
       * **G5 (Long-Range Retrieval vs Phase-State Separation — Honest Falsifier!):** Test BOTH:
         (a) **Multi-frequency / `mod-32` phase-composition length extrapolation** ($T_{\text{train}} = 128 \to T_{\text{eval}} = 1024, 2048, 4096$) where `C`/`R`/`H` should crush `A`, AND
         (b) **Verbatim Associative Key-Value Needle-in-a-Haystack** at $T \in \{1024, 2048, 4096\}$ (distance up to `4000` tokens) to honestly test whether pure fixed-state `C` hits an associative-recall ceiling while braided `H` (Spinor + 1 Attention layer) solves BOTH tasks simultaneously!
       * **G6 (Complex vs Real Differential `C` vs `R`):** Paired test on oscillatory/phase-rotation AND WikiText-2 tasks to honestly report whether complex phase beats real decay (`PASS`) or ties (`FAIL / NULL`).

## Portable Verification & Zero-Leak Packaging (SOP-11b / R4)
Write ALL outputs cleanly inside `$PWD`:
- `PREREGISTRATION.json` (zero <code>&#47;home&#47;</code> paths, zero internal IDs)
- Clean, portable study scripts (`kernel_scan.py`, `models.py`, `run_benchmark.py`, `verify_audit.py`, `mutations.py`) — ZERO bare `assert`s (AST-checked!), ZERO <code>&#47;home&#47;</code> host paths in any `.py`, `.json`, `.csv`, or `.md` file!
- Compact CSV tables (`TRAIN_SCALING.csv`, `DECODE_SCALING.csv`, `WIKITEXT_NLL.csv`, `EXTRAPOLATION.csv`, `NEEDLE_RECALL.csv`), `VERDICTS.json`, `CPU_REPLAY.json`, `scan_arrays.npz`, and `SHA256SUMS`.
- Run `verify_audit.py` (CPU-only, `CUDA_VISIBLE_DEVICES=""`, `numpy` + stdlib only, zero GPU/network/host paths) under **`3× R4` parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) confirming byte-identical stdout!
- Run `mutations.py` achieving **`>= 250` mutations killed with `0` survivors** (including CSV row perturbations, sign flips, complex-conjugate bugs, ring off-by-one, verdict inversions, preregistration hash tampering, and source AST tampering).
- Write a thorough, honest, numbers-first report to **`ASTRA24_GPU_REPORT.md`** reporting every `PASS` and every `FAIL` candidly (zero cherry-picking, zero overselling).
