# Track S251 Stage-2B (Mechanistic Replication & Scaling): Zero-Overhead Van Essen Co-Activation Folding (`P_coact` + `S*`) on 3 Real Open-Weight SwiGLU LLMs

**Strict Rules:**
- Work strictly as ONE agent. Do NOT invoke subagents or Claude (HARD NO-CLAUDE-ON-QUANTIZATION RULE!).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
- Wrap live GPU execution strictly with:
  `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 7 --require-gpu-idle --timeout-seconds 600 -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ...`
- **1-Pass GPU Discipline:** First run `--cpu-selftest` (`3x -I`, `0` bare `assert`s!), THEN ONE clean GPU pass loading models **one at a time** with `low_cpu_mem_usage=True`, freeing VRAM (`del model; gc.collect(); torch.cuda.empty_cache(); memory_allocated() == 0`) between models!
- **ZERO DISPLAY MUTATIONS:** Do NOT touch `eDP-1` or `DP-3`.
- **Honest Scientific Accounting:** Strictly disjoint WikiText-2-raw `cal` vs `eval` splits (purging the 64 duplicate strings just like Stage-2!), uniform token-weighted NLL & PPL, **5-seed matched random-permutation null** (mean ± std + z-score + exact permutation p-value!), honest `PASS` / `PARTIAL` / `FALSIFIED` verdict!

## Surprising Discovery from Stage-2 That We Must Replicate, Mechanistically Explain, or Falsify
In `STAGE2_REAL_LLM_REPORT.md` at `3.0 bpw` (`G=64`, `0.000 extra bpw`, `0 ns` runtime cost):
- **`p_coact_bh` (Van Essen Co-Activation Folding + Block-Hadamard)** beat **EVERY OTHER ARM** on **BOTH** real LLMs:
  - `HuggingFaceTB/SmolLM2-360M`: `bh = 59.73 PPL`, `rand_null = 59.67 PPL`, **`p_coact_bh = 53.89 PPL` (`-5.85 PPL` / `-0.103 nats`!)**
  - `Qwen/Qwen2.5-0.5B`: `bh = 44.48 PPL`, `rand_null = 46.79 PPL`, **`p_coact_bh = 43.37 PPL` (`-1.11 PPL` vs `bh`, `-3.42 PPL` vs random null!)**
- Meanwhile, greedy sign-flip `S*` cut `down_proj` crest factor by `20.5%–23.2%`, and we have NOT yet tested the **combined operator `p_coact_sopt_bh` (`P_coact` + `S*` + BH)** or **scaling to `Qwen/Qwen2.5-1.5B` (3× larger!)** or **measuring the exact mechanism** (intra-tile co-firing concentration, intra-tile effective rank, and `down_proj` Hessian-weighted output MSE)!

## Deliverable Inside `$HOME/Projects/expedition/track-s251-cortical-folding-quant/`
Create **`bench_stage2b_vanessen_real_llm.py`** (reusing the clean disjoint WikiText-2 loader & quantization helpers from `bench_stage2_real_llm_gpu.py`, adding `--cpu-selftest` and `--run-live-gpu`):

1. **Exact FP32 Identity Verification Gate:**
   - Run unquantized `(P, S)` identity check on `SmolLM2-360M` in **FP32** on 4 eval sequences to prove algebraic drift `< 1e-5` (separating exact mathematical invariance from BF16 7-bit mantissa addition non-associativity!).

2. **Three Real Open-Weight Models (scaling `360M -> 494M -> 1.54B`, offline `HF_HUB_OFFLINE=1`):**
   - `HuggingFaceTB/SmolLM2-360M` (32 layers)
   - `Qwen/Qwen2.5-0.5B` (24 layers)
   - `Qwen/Qwen2.5-1.5B` (28 layers, `~3.0 GB` BF16 — load directly via `device_map={"": "cuda:0"}` or `.to("cuda:0")` with `low_cpu_mem_usage=True`, chunk logits along sequence dim so peak VRAM `< 5.5 GiB`!).
   *(If `Qwen2.5-1.5B` exceeds safe memory bounds during load, log honestly rather than OOMing — check `torch.cuda.mem_get_info()` before loading!)*

3. **Core Experimental Matrix at `3.0 bpw` (8-level, primary operating point where models are coherent!) AND `4.0 bpw` (16-level, near-lossless regime!) at `G=64` (plus `G=32` & `G=128` sweep on `SmolLM2-360M`!):**
   Compare ALL 8 arms at strictly matched effective `bpw` (`0.000` extra bpw, `0 ns` runtime cost for all fused `(P, S)` arms!):
   1. `bf16_ref` (unquantized)
   2. `rtn` (unpermuted RTN)
   3. `p_coact_rtn` (Van Essen co-activation folding + plain RTN, no Hadamard!)
   4. `bh` (standard unpermuted Block-Hadamard `H_64`)
   5. `rand_ps_bh_null` (**5 independent seeds** random `(P, S)` + Block-Hadamard — report mean, std, min, max!)
   6. `p_coact_bh` (Van Essen co-activation folding `P_coact` + Block-Hadamard `H_64` — **exact Stage-2 winner!**)
   7. `p_coact_sopt_bh` (**NEW COMBINED OPERATOR:** Van Essen `P_coact` + greedy Walsh-Hadamard peak-minimizing sign-flip `S*` + Block-Hadamard `H_64`!)
   8. `p_coact_anti_bh` (**REVERSE-ORDER CONTROL:** anti-clustered / maximally-decorrelated co-activation permutation + Block-Hadamard `H_64` — tests directly whether **pulling co-firing neurons TOGETHER** vs **spreading them APART** is truly what drives the gain!)
   *(Plus test `p_coact_spect_bh`: spectral/Fiedler vs greedy co-activation clustering on `SmolLM2-360M` to see if better Van Essen graph partitioning pushes PPL even lower!)*

4. **Mechanistic Tomography (Proving *WHY* `P_coact` works or fails!):**
   For every model at `3.0 bpw` (`G=64`), measure across all layers on held-out `eval` activations:
   - Mean layer-wise `down_proj` output MSE $\|(W_{\text{down}} - \hat W_{\text{down}}) h\|_2^2 / \|W_{\text{down}} h\|_2^2$ (relative output distortion `dB`!)
   - Mean **intra-tile co-activation correlation** (`mean_{b} mean_{i!=j in b} corr(h_i, h_j)`) for `bh`, `rand_ps_bh`, `p_coact_bh`, and `p_coact_anti_bh`
   - Mean **intra-tile `down_proj` effective rank** (`exp(entropy(singular_values^2))` inside each `G=64` tile!) and **tile crest factor** (peak/RMS of `W_b H_64`)!

5. **Pre-Registered Stage-2B Kill Gates:**
   - **G0 (FP32 Exact Algebraic Invariance):** `|NLL_folded_fp32 - NLL_fp32| < 1e-5`!
   - **G1 (3-Model Scaling Replication at `3.0 bpw`, `G=64`):** `p_coact_bh` (or `p_coact_sopt_bh`) beats BOTH `bh` AND the `5`-seed `rand_ps_bh_null` mean by `> 2σ` on at least `2/3` models (ideal `3/3`!) with strictly `0.000 bpw` overhead!
   - **G2 (Directional Polarity Proof — Cortical Clustering vs Anti-Clustering):** `p_coact_bh` strictly beats `p_coact_anti_bh` (proving co-firing locality *together* beats spreading apart — falsifying chance ordering!).
   - **G3 (Combined Operator Gain):** Test honestly whether `p_coact_sopt_bh` improves over `p_coact_bh` alone (report `PASS` or `FALSIFIED` honestly!).

6. **Outputs:**
   - Run `bench_stage2b_vanessen_real_llm.py --cpu-selftest` under `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Run `--run-live-gpu` wrapped in `host_resource_guard.py --exec --min-mem-gib 7 --require-gpu-idle --timeout-seconds 600`.
   - Save `STAGE2B_VANESSEN_RESULTS.json` & `STAGE2B_VANESSEN_REPORT.md` inside `track-s251-cortical-folding-quant/`.
   - Write concise `<=16`-line receipt with the 3-model `3.0`/`4.0 bpw` PPL table, mechanistic metrics, kill-gate verdicts, and honest `N0/N1/N2` assessment to `$HOME/Projects/expedition/scratch/EXT_S251_STAGE2B_RECEIPT.md`.
