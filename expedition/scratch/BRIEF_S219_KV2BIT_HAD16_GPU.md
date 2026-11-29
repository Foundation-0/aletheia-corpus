# Brief: `s219-kv2bit-had16-gpu` — Track S219 (`EXP-Q105b` + `S216` `U-1` Composition): `2.0625 bpw` `Sloane Had.16.3 * D * H_16` vs Sylvester `H_16` vs Unrotated `2-bit` KV-Cache on Live RTX 3080 (`Qwen2.5-1.5B` & `SiliQwen 2.0`)

## Scientific Motivation (`Wave-25` `inkling-1m-mlx` `2611.29092` x `Track S216` `Had.16.3` Anti-Collapse RHT!)
- **Wave-25 (`EXP-Q105b`, Smith `6.1200`):** `inkling-1m-mlx` (`2611.29092`) compresses LLM KV-caches to **`2.0625 bpw` (`7.75×` vs BF16)** using randomized Hadamard/SRFT rotation + per-group `2-bit` quantization.
- **Track S216 (`PROMOTE_TO_STAGE2`, `$HOME/Projects/expedition/track-s216-had16-avx512-rht/`):** Just proved mathematically & in C11/AVX-512 that **`Sloane Had.16.3 * D * H_16`** eliminates Sylvester `H_16`'s Walsh-row collapse (`+12.57 dB` in 16D, `+14.44 dB` in 256D static INT4!).
- **Core Falsifiable Hypothesis (`Track S219`):** On real `Qwen2.5-1.5B` (BF16) and `SiliQwen 2.0` KV-cache tensors (`head_dim = 128`, `8` blocks of `16`, or `128D` block-Kronecker `Had.16.3` + `H_8` / `16D` `Had.16.3 * D * H_16` per `group_size=128` -> `2.0625 bpw` / `group_size=32` -> `2.25..2.50 bpw`):
  1. Does `2-bit` rotated KV-cache (`2.0625..2.50 bpw`, `6.4×–7.75×` KV compression!) preserve **long-context WikiText-2 NLL (`2048–4096` tokens)** AND **multi-depth exact Passkey / Needle-in-a-Haystack retrieval** AND **held-out ARC `L_ans` / `acc_norm`** dramatically better than unrotated `2-bit` KV-cache (`>= 50%` reduction in PPL degradation and `>= +20 pp` retrieval rescue)?
  2. Does **`Sloane Had.16.3 * D * H_16`** (`S216`) strictly outperform or match standard **Sylvester `H_16` / `H_128`** on BOTH real LLM KV-cache SQNR/PPL AND **adversarial Walsh-coherent synthetic KV outlier stress probes** (honestly reporting if real `Qwen2.5-1.5B` KV activations match vs separate `Had.16.3` from Sylvester `H_128`!)?
  3. Does it compose cleanly on **`SiliQwen 2.0`** (`weight-quantized + 2-bit KV-cache` = full memory-compressed inference inside `< 5.5 GiB` VRAM on RTX 3080!)?

## Target Workspace & Reuse (Bounded `<=120L` Slices Only!)
- Create `$HOME/Projects/expedition/track-s219-kv2bit-had16-rht/`.
- Reuse `SLOANE_HAD_16_3_INT` exact integer matrix from `$HOME/Projects/expedition/track-s216-had16-avx512-rht/verify_s216_exact.py`, and reuse the verified offline `Qwen2.5-1.5B` & `SiliQwen 2.0` loaders + NVML energy sampler from `$HOME/Projects/expedition/track-s210-loopquant-siliqwen/`!

## Mandatory Preregistered Arms, Controls & Kill Gates (`PREREGISTRATION.md` Locked First!)
1. **Strict Bitwidth & Calibration Accounting:** Report exact `bpw` (2 bits/elem + exact FP16/FP8 scale+zero overhead per group: e.g., `g=128` symmetric 2-bit = `2 + 16/128 = 2.125 bpw` or `g=128` FP8 scale = `2.0625 bpw` — be 100% exact and honest about overhead!). Calibrate any per-channel/Lloyd-Max `2-bit` centroids (`{-1.5, -0.5, +0.5, +1.5}` Gaussian optimal vs uniform) strictly on `cal` (`WT2` train slice — ZERO peeking at `WT2` test or `eval` passkeys!).
2. **6 Matched KV-Cache Arms (applied identically to ALL `28` layers' Key & Value caches during prefill + autoregressive decode, evaluated on `BF16 Qwen2.5-1.5B` AND `SiliQwen 2.0`):**
   1. `BF16 KV` (exact uncompressed reference)
   2. `Unrotated 2-bit KV` (same exact `bpw`, no rotation — demonstrates raw 2-bit outlier collapse!)
   3. `Sylvester RHT (H_128 / H_16) 2-bit KV` (standard `inkling-1m-mlx` / `QuaRot` Hadamard baseline)
   4. **`Sloane Had.16.3 * D * H_16` 2-bit KV (`S216` Anti-Collapse RHT)** (exact `16D`/`128D` composed `Had.16.3` transform!)
   5. **`Sloane Had.16.3` 2-bit KV on `SiliQwen 2.0`** (full compressed weight + `2-bit` KV composition!)
   6. **`R5 Adversarial Control — Broken / Non-Orthogonal Rotation + Wrong-Inverse Decoy`** (proves exact inverse rotation is load-bearing and detects any silent fallback to unquantized KV cache!)
3. **Evaluation Suite (all deterministic seeds, `HF_HUB_OFFLINE=1`):**
   - **Long-context WikiText-2 Test PPL (`L = 2048` context windows, held-out test split)**
   - **Synthetic Needle-in-a-Haystack / Passkey Retrieval (`N = 40` held-out passkeys across `5` depths `10%..90%` at `L = 1024–2048` context!)**
   - **Real KV Tensor SQNR (`K` and `V` separately across all 28 layers) + Adversarial Walsh-Coherent KV Stress Test** (confirming `Had.16.3` vs `H_128` crest-factor & SQNR advantage on real + coherent KV distributions!)
   - **Held-out ARC subset (`N = 300` deterministic eval subset) `L_ans` & `acc_norm`** on `BF16` + `SiliQwen 2.0`!
4. **Kill Gates (`KG-1..KG-4`):**
   - `KG-1 (2-Bit RHT Rescues KV Collapse):` Rotated `2-bit` KV (`<= 2.25 bpw`, `>= 7.1×` compression) cuts `WT2` PPL degradation by `>= 50%` vs `Unrotated 2-bit KV` AND beats `Unrotated 2-bit KV` on Passkey Retrieval by `>= +20 pp` (`p < 0.01`, exact McNemar/paired perm) AND beats `R5` decoy catastrophically!
   - `KG-2 (Sloane Had.16.3 vs Sylvester H_128 Honest Comparison):` On real `Qwen2.5-1.5B` KV caches, `Had.16.3 * D * H_16` achieves parity or strict improvement (`PPL <= Sylvester + 0.15`, Passkey `>= Sylvester`) AND strictly beats Sylvester `H_128` by `>= +5 dB` SQNR on the adversarial Walsh-coherent KV stress probe (honestly reporting exact real-KV delta vs Sylvester!).
   - `KG-3 (SiliQwen 2.0 Full Weight + 2-Bit KV Composition):` `SiliQwen 2.0` + `Had.16.3` `2-bit` KV retains `>= 80%` of `SiliQwen 2.0` BF16-KV Passkey accuracy with `WT2 PPL` overhead `<= +1.50` inside `< 5.5 GiB` VRAM!
   - `KG-4 (VRAM / NVML / Clean Teardown):` Peak VRAM `< 7.0 GiB` on RTX 3080, mandatory live NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + uncontrollable-variables disclaimer), `torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`.

## 1-Pass GPU & `K-06` Single-Loader Discipline (CRITICAL)
- Python binary: `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- Run AST / `AST_DUP_DEF`, `--cpu-selftest` (exact `Had.16.3` orthogonality, bit-packing round-trip, `bpw` accounting, permutation tests), AND `--torch-selftest` (tiny mock verifying KV hooks actually quantize every layer's K & V and R5 decoy fails!) BEFORE touching real `Qwen2.5-1.5B`!
- Wrap EVERY live GPU run via:
  `time env HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_s219_kv2bit_had16.py --run-live-gpu`
- Flush `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` BEFORE teardown; verify `3x -I --check` bit-identical parity + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s219-kv2bit-had16-rht" --safety-scan --include-host-hygiene` (NEVER `-I` on `audit-check`!).
- Keep context `<320K`.

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Verdict (`PROMOTE_TO_STAGE2` / `PARTIAL_UNLOCK` / `FALSIFIED`), `KG-1..KG-4`, exact `bpw`, `WT2 PPL` (`L=2048`), Passkey Retrieval %, real KV SQNR & Walsh-stress SQNR across all 6 arms (`BF16` + `SiliQwen 2.0`)
- Peak VRAM + live NVML telemetry (`W`, `J/tok`, `tok/J`, `Wh`)
- Paths + SHA-256s of `run_s219_kv2bit_had16.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `audit-check` status
- Immediately call `swarm_wait` in the same final turn.
