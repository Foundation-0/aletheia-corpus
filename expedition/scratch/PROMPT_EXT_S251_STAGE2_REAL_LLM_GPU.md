# Track S251 Stage-2 (Real Open-Weight LLM GPU Validation): Zero-Overhead Cross-Layer Signed-Permutation Folding `(P, S)`

**Strict Rules:**
- Work strictly as ONE agent. Do NOT invoke subagents or Claude (HARD NO-CLAUDE-ON-QUANTIZATION RULE!).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
- **Single-Loader Host Guard:** Wrap the live GPU execution strictly with:
  `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 7 --require-gpu-idle --timeout-seconds 480 -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ...`
- **1-Pass GPU Discipline:** First run `--cpu-selftest` (synthetic small SwiGLU model verifying exact `(P, S)` invariance `< 1e-6`, Block-Hadamard orthogonality, group quantization, sign-flip anti-interference, and R5 fail-closed controls — `0` bare `assert`s!), THEN run ONE single clean GPU pass evaluating cached offline models (`HuggingFaceTB/SmolLM2-360M` and `Qwen/Qwen2.5-0.5B`) one at a time, freeing VRAM completely (`torch.cuda.empty_cache()`, `memory_allocated() == 0`) between models!
- **ZERO DISPLAY MUTATIONS:** Do not touch `eDP-1` or `DP-3`.
- **Honest Scientific Accounting:** Strictly disjoint `cal` vs `eval` text splits (zero overlap!), uniform token-weighted NLL & Perplexity `exp(NLL)`, paired 3-seed random-permutation matched null, honest `PASS` / `PARTIAL` / `FALSIFIED` verdict!

## Scientific Hypothesis to Test on Real SwiGLU LLMs
In `Track S251 Stage-1` (synthetic) and `Track S252` (real physical sensors), we discovered TWO coupled structural effects:
1. **Zero-Overhead Cross-Layer SwiGLU Signed-Permutation Invariance `(P, S)` (`0.000 bpw`, `0.000 ns` runtime cost):**
   For every SwiGLU layer $\mathrm{MLP}(x) = W_{\text{down}}(\mathrm{SiLU}(W_{\text{gate}} x) \odot (W_{\text{up}} x))$, applying any permutation $P$ of intermediate neurons `{0..d_ff-1}` and any diagonal sign flip $S = \operatorname{diag}(s_1,\dots,s_{d_{\text{ff}}})$ with $s_k \in \{+1,-1\}$:
   - $W'_{\text{gate}} = P W_{\text{gate}}$
   - $W'_{\text{up}} = S P W_{\text{up}}$
   - $W'_{\text{down}} = W_{\text{down}} P^\top S$
   is **100% mathematically invariant before quantization** (since $S^2 = I$ commutes with $\odot$), requires **ZERO extra metadata bits**, and adds **ZERO runtime latency**!
2. **Hadamard Constructive-Interference Duality (discovered in `S252` + `S251 Stage-1`):**
   - **Scale-homophily tile folding (`P_mag` / `P_hess`)** groups hidden neurons of similar quantization scale into the same `G=64` block, slashing within-group max-to-RMS scale waste (`+12 dB` in Stage-1 synthetic!).
   - **Optimal sign-flip anti-interference (`S*`)** chooses signs $s_k \in \{\pm 1\}$ inside each `G=64` tile of `W_down` (along the `d_ff` axis mixed by Block-Hadamard $H_{64}$!) via fast greedy Walsh-Hadamard peak-minimization (`max_abs` reduction of $W_{\text{down}}[:, b] \operatorname{diag}(s_b) H_{64}$), eliminating the $\sqrt{G}$ DC/Walsh constructive-interference spike!
   - **Negative control (`P_vanessen_coact`)**: clustering positively co-activated channels without anti-interference signs tests whether the `S252` constructive-interference penalty also occurs on real LLM MLPs!

## Deliverable Inside `$HOME/Projects/expedition/track-s251-cortical-folding-quant/`
Create **`bench_stage2_real_llm_gpu.py`** supporting `--cpu-selftest` and `--run-live-gpu`:

1. **Offline Cached Models (`HF_HUB_OFFLINE=1`):**
   - Model 1: `HuggingFaceTB/SmolLM2-360M` (32 SwiGLU layers, `~720 MB` BF16)
   - Model 2: `Qwen/Qwen2.5-0.5B` (24 SwiGLU layers, `~980 MB` BF16)
   *(Load via `AutoModelForCausalLM.from_pretrained(..., local_files_only=True, dtype=torch.bfloat16)` directly to `cuda:0`, run eval, then delete & clear VRAM before loading Model 2!)*

2. **Strictly Disjoint Offline `cal` vs `eval` Text:**
   - Inspect `$HOME/Projects/expedition/publish/siliquant-audit116r/harness/build_eval_text.py` (or clean multi-domain offline prose already in `$HOME/Projects/expedition/`), construct strictly disjoint `cal` sequences (`16` seqs × `256` tokens = `4,096` tokens) and `eval` sequences (`32` seqs × `256` tokens = `8,192` tokens, ZERO string/document overlap with `cal`!). Log exact SHA-256 of both splits!

3. **Exact Quantization Arms (quantizing ALL MLP projections `gate_proj, up_proj, down_proj` across ALL layers at `G=64`, tested at `2.0 bpw` (4-level symmetric/asymmetric) AND `3.0 bpw` (8-level) — strictly matched effective `bpw`!):**
   - First verify **Unquantized Identity Gate**: applying `(P, S)` to all MLP layers WITHOUT quantization produces `|NLL_folded - NLL_bf16| < 1e-4` (exact zero-drift proof on real BF16 weights!).
   - Compare **ALL 8 arms** at both `2.0 bpw` and `3.0 bpw` (keep full BF16 weights on CPU/cloned cleanly so each arm starts from exact pristine BF16 weights — NO cumulative quantization drift!):
     1. `bf16_ref` (unquantized reference)
     2. `rtn` (unpermuted per-group `G=64` RTN along input-feature axis)
     3. `p_mag_rtn` (data-free fused scale-homophily `P_mag` + RTN, `0.000 bpw` overhead)
     4. `bh` (standard unpermuted Block-Hadamard `G=64` — smooth lissencephalic sphere baseline!)
     5. `rand_ps_bh` (random `(P, S)` + Block-Hadamard `G=64`, **3 independent seeds**, mean ± std!)
     6. `p_mag_bh` (data-free fused scale-homophily `P_mag` + Block-Hadamard `G=64`, `0.000 bpw` overhead!)
     7. `p_hess_sopt_bh` (calibration-only `P_hess` + greedy Walsh-Hadamard peak-minimizing sign-flip `S*` + Block-Hadamard `G=64`, `0.000 bpw` overhead!)
     8. `p_coact_bh` (calibration-only co-activation clustering without `S*` + Block-Hadamard `G=64` — testing `S252` constructive-interference obstruction!)
   - Also check `p_mag_sopt_bh` (100% DATA-FREE scale-homophily `P_mag` + data-free greedy sign-flip `S*` + Block-Hadamard!) if fast (~5s)!
   - Note on Block-Hadamard fusion: for `down_proj` (shape `d_model x d_ff`), rotating the input dimension (`d_ff`, grouped in `G=64`) is symmetric with rotating `up_proj`/`gate_proj` OR standard weight-only `H_64` encode-quantize-decode (`W_hat = Q(W H_64) H_64^T` — exact zero-runtime-kernel-change dequantized weight test, identical to offline weight-only Hadamard quantization!). Clearly document the exact quantization operator (`Q(W H_64) H_64^T` along the `d_ff` axis for `down_proj` AND along `d_model` for `up_proj`/`gate_proj` — wait: note carefully! `P` permutes **columns** of `down_proj` (`d_ff` axis) and **rows** of `gate_proj`/`up_proj` (`d_ff` axis)! So for `down_proj`, `P` directly changes which `G=64` columns share a quantization group & Hadamard block! For `gate_proj`/`up_proj`, `P` permutes rows, so if quantization groups are along columns (`d_model`), `P` affects `down_proj` directly AND also affects `gate_proj`/`up_proj` if per-row/output-tile grouping is used — test the exact standard input-channel `G=64` quantization so the test is 100% realistic for real LLM kernels like GPTQ/AWQ/SiliQuant/GGUF!).

4. **Measure & Save:**
   - Record real `NLL`, `Perplexity = exp(NLL)`, `delta_NLL_vs_bf16`, `delta_PPL_vs_bh`, layer-wise `down_proj` peak-to-RMS crest factor before/after `(P, S*)`, peak VRAM (`torch.cuda.max_memory_allocated()`), wall time, and NVML GPU power/temp if available.
   - Save `STAGE2_REAL_LLM_RESULTS.json` and `STAGE2_REAL_LLM_REPORT.md` inside `track-s251-cortical-folding-quant/`.
   - Run `bench_stage2_real_llm_gpu.py --cpu-selftest` under `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s!).
   - Write concise `<=16`-line receipt with exact `SmolLM2-360M` and `Qwen2.5-0.5B` NLL & Perplexity tables + honest `PASS`/`PARTIAL`/`FALSIFIED` verdict to `$HOME/Projects/expedition/scratch/EXT_S251_STAGE2_REAL_LLM_RECEIPT.md`.
