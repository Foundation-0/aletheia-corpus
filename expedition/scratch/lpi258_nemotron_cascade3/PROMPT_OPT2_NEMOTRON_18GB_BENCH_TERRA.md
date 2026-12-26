# Mission (Option 2): Stock-Compatible ~18 GiB Nemotron-Labs-Cascade-3-30B-A3B GGUF Build & Controlled Benchmark vs Uniform IQ4_NL

You are executing Option 2 (PI-approved): building and benchmarking a **100% stock-`llama.cpp`-compatible** mixed-precision spine + imatrix GGUF of `nvidia/Nemotron-Labs-Cascade-3-30B-A3B` against a matched plain uniform `IQ4_NL` baseline using the ALREADY-SAVED `model-bf16.gguf` (`59 GB`) and `imatrix.dat` (`106 MB`) in `[REDACTED_SECRET:unix_home_path]/hf-releases/builds/nemotron-cascade-3/`.

## Strict Rules & Host Hygiene (`K-06`, `SOP-13`)
- **ZERO PUBLIC HF UPLOAD!** Do NOT run `hf upload` or push any model to Hugging Face. We only stage/benchmark locally and wait for explicit PI sign-off if our mixed-spine + imatrix build beats uniform `IQ4_NL` cleanly.
- **WEIGHTS=0 inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:** Keep ALL GGUF files, logs, and JSON outputs under `[REDACTED_SECRET:unix_home_path]/hf-releases/builds/nemotron-cascade-3/` (only the small markdown report and receipt go into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/`).
- **ONE SEQUENTIAL `host_resource_guard.py` RUN:** Write ONE clean bash script `[REDACTED_SECRET:unix_home_path]/hf-releases/_build_scripts/run_nemotron_opt2_18gb_bench.sh` and execute it ONCE inside:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 920 -- bash [REDACTED_SECRET:unix_home_path]/hf-releases/_build_scripts/run_nemotron_opt2_18gb_bench.sh`
  NEVER run parallel quantizes or parallel benchmarks!
- **ZERO em dashes (`U+2014`), ZERO en dashes (`U+2013`), ZERO bare `assert`**.
- **Check exact `llama.cpp` binary paths first** by reading `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/RECEIPT_NEMOTRON_GGUF_TOOLCHAIN_PREP.md` and `[REDACTED_SECRET:unix_home_path]/hf-releases/_build_scripts/run_nemotron_stage2_pipeline.sh`.
- **Disk check first (`df -h $HOME/hf-releases`):** Confirm at least `45 GiB` free before creating two `~18 GiB` GGUFs (`~36 GiB` combined). If disk space is tight (`<42 GiB`), quantize + benchmark uniform `IQ4_NL`, record its exact numbers, delete the uniform baseline (keeping ONLY the winning mixed-spine GGUF), then quantize + benchmark the mixed-spine build so peak extra disk stays `<= 20 GiB`!

## Exact Technical Plan Inside the Single Sequential Script
1. **Check Exact `llama-quantize` Tensor-Override Flags** (`llama-quantize --help` + inspect `gguf_tensor_audit.txt` / `quant_8gb.log`):
   - Remember why `IQ4_NL` is the exact stock-compatible floor for the `46` routed expert tensors `[1856, 2688, 128]`: `1856` and `2688` are divisible by `64` (and `32`), NOT `256`.
   - Build **Arm A (Control - Uniform `IQ4_NL`, no imatrix, no spine override):**
     `llama-quantize model-bf16.gguf nemotron-cascade-3-uniform-IQ4_NL.gguf IQ4_NL`
   - Build **Arm B (Candidate - Mixed High-Precision Spine + `imatrix.dat` + `IQ4_NL` Experts):**
     Protect the tiny, ultra-sensitive non-expert spine (token embeddings, output head, Mamba-2 SSM projections / `ssm_in` / `ssm_out` / `ssm_x` / `ssm_dt`, attention `attn_q/k/v/output`, shared experts `ffn_.*_shexp` at `Q6_K` or `Q8_0` via `--output-tensor-type Q6_K --token-embedding-type Q6_K --tensor-type ...` matching exact tensor names in `gguf_tensor_audit.txt` / `convert_bf16.log`!) while quantizing the `46` routed expert tensors with `--imatrix imatrix.dat` at `IQ4_NL`.
   - Verify exact file sizes (GiB and exact bytes) and verify `0` unexpected tensor fallbacks on BOTH builds!
2. **Controlled Benchmark (Identical WikiText-2 Split, Identical Hybrid GPU+CPU Offload Flags):**
   - Run `llama-perplexity` sequentially on BOTH Arm A and Arm B using the EXACT SAME calibration/test file (check what WikiText-2 test text `run_nemotron_stage2_pipeline.sh` already uses - use a fast, statistically solid chunk count, e.g., `--chunks 24` or `--chunks 32` at `-c 512`, so BOTH benchmarks complete cleanly well within our 920s budget!) and identical stock `llama.cpp` RTX 3080 hybrid routing (`-ngl 99 -ot '.ffn_.*_exps.=CPU'`, keeping the entire spine + KV cache on GPU and streaming active 3B experts from RAM!).
   - Wrap each benchmark / generation pass with real **NVML power & energy telemetry** (`nvidia-smi` / `pynvml` inside `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` sampling GPU power during the run -> `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` per `SOP-13`, noting clearly that NVML measures GPU draw only and excludes CPU/RAM draw for CPU-offloaded experts!).
   - Run a short **128-token coherent generation smoke test** on BOTH arms (`llama-cli` or `llama-completion` with deterministic `--temp 0 --seed 42`, concise coding/reasoning prompt) to confirm zero NaN, zero repetition collapse, and exact prompt-eval + decode `tok/s` on RTX 3080 hybrid offload!
3. **Clean Disk Hygiene After Benchmark:**
   - Keep `model-bf16.gguf` and `imatrix.dat` intact (do NOT delete them yet!).
   - Keep the winning `nemotron-cascade-3-spineQ6K-IQ4_NL-imatrix.gguf` on disk if it beats uniform `IQ4_NL`; delete the inferior uniform baseline GGUF after recording its exact SHA-256 and benchmark metrics to save `18 GiB` of disk!
   - Confirm GPU VRAM returns to `<50 MiB` cleanly after exit (`nvidia-smi`).

## Deliverables (ZERO em/en dashes)
Write two clean files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/`:
1. `REPORT_OPT2_NEMOTRON_18GB_BENCH.md`: Exact `llama-quantize` commands, exact tensor-type distribution table, file sizes (GiB & bytes) + SHA-256s, matched WikiText-2 PPL (`Arm B` vs `Arm A`, exact delta & std error), prompt-eval & decode `tok/s` (RTX 3080 `-ot '.ffn_.*_exps.=CPU'`), NVML GPU power/energy telemetry + hybrid CPU-offload disclaimer, 128-token coherence check output snippet, and clear verdict (`GO_FOR_PI_HF_SIGNOFF` vs `NO_GAIN_SKIP_HF`).
2. `RECEIPT_OPT2_NEMOTRON_18GB_BENCH.md` (`<= 18` lines): Verdict, exact file sizes (GiB), exact WikiText-2 PPL (Candidate vs Uniform Control + delta), decode `tok/s`, NVML `W` & `J/tok`, coherence pass/fail, exact winning GGUF path & SHA-256, `WEIGHTS=0` in `expedition/`, `0` HF uploads confirmed.
