# Nanbeige4.3-3B Tier 2 IH-4: Fused Activation-Hadamard + Register-Fused Triton GEMV & R3 Complete-Answer Verification

## Root Cause Found (Expectation-Mismatch Inversion)
In R2 (`FINDINGS_CHAT_EVAL_R2.md`), two issues caused a `HOLD`:
1. **Throughput & Energy Bottleneck:** `nanbeige_spheremap.py:223` runs `F.linear(x, self.decode_rows(0, self.out_features, x.dtype), self.bias)` — which materializes the ENTIRE BF16 weight matrix to global HBM via Triton `decode` (including rotating every row of `W` by `H_64`!) AND then reads the full BF16 weight matrix back in `F.linear` on every single decode step (`308` linear ops/token across the `22L×2` dual loop)! That caused resident 4-bit IH-4 to run at only `6.04 tok/s` / `13.14 J/tok` (SLOWER and HIGHER energy than streaming BF16's `6.46 tok/s` / `8.15 J/tok`!).
   - **Algebraic Fix (Zero Weight Changes!):** Because $H_{64}$ is orthogonal and symmetric ($H_{64}^\top = H_{64}$), for `rotate=True` layers:
     $$y = x (W_{\text{rot}} H_{64}^\top)^\top = (x H_{64}) W_{\text{rot}}^\top$$
     Applying $H_{64}$ to the activation vector $x$ ONCE (cost: $O(K \log 64)$ for a single token!) eliminates 100% of weight-side Hadamard rotations, and a **register-fused Triton `TFP6 IH-4` GEMV kernel** (decoding packed 4-bit weights + scales in registers and accumulating `dot(x_rot, w_dequant)` directly without EVER writing a BF16 weight matrix to HBM!) eliminates 100% of HBM BF16 weight traffic!
2. **P3 Truncation (`max_new_tokens=192`):** On direct P3 (`is_prime`), IH-4 was still writing valid Python when cut off at token 192 (missing its final increment and `return True`), whereas BF16 finished inside 192 tokens. Both passed `P1`, `P2`, `P4` direct (`3/5` vs `4/5`) and `2/2` thinking checks, with `-12.54%` LOWER chat PPL (`119.68` vs `136.84`) and zero triple repeats.

## Your Goal (DO NOT Modify Any Quantized Checkpoint Weights!)
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nanbeige43_v2_release/` and update the staged runtime `nanbeige_spheremap.py` (syncing cleanly to `$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/` ONLY after parity & tests pass — NEVER modify `*.safetensors` weights! Confirm IH-4 checkpoint SHA-256 `a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f` stays 100% unchanged!).

### Step 1: Implement & Unit-Test Exact Activation-Side `H_64` + Register-Fused Triton `IH-4` Decode GEMV
- Inspect `nanbeige_spheremap.py` carefully to see the exact `TFP6 IH-4` packing, group size (`64`), `kind` modes (`tfp6_ih4` / `lut4` / etc.), scales, `aux`, and `rotate` flag.
- Implement a clean, register-fused Triton decode GEMV kernel (`M <= 4`, especially `M == 1` autoregressive decode; keep chunked/fused path for prefill `M > 4` too if helpful, or use `x @ H_64` + tiled decode for prefill and fused GEMV for `M == 1`!).
  - For `rotate=True`: apply exact $H_{64}$ (`1/8` normalized Walsh-Hadamard of block size 64 — verify exact sign/normalization convention against `finish_rotation` in `nanbeige_spheremap.py`!) to `x` ONCE per linear call.
  - Inside the Triton `M == 1` GEMV kernel: load packed 4-bit weights + scales + `aux` in registers, decode `IH-4` inline in FP32, multiply-accumulate with the matching 64-element slice of `x_rot` in FP32, store final `y[row]` in `x.dtype` (plus optional bias). ZERO BF16 weight matrix materialization in HBM!
  - Even better: check if `torch.cuda.CUDAGraph` or clean static-kernel launch + fused `x @ H_64` pushes decode speed even higher, without breaking HF `generate()` or exact parity! (Keep it clean, portable, and readable in `nanbeige_spheremap.py` so any user downloading from Hugging Face gets the real speedup out of the box!)
- **Mandatory Numerical Parity Gate (BEFORE full-model eval!):**
  - Test the fused GEMV against the original `F.linear(x, decode_rows(...))` reference across EVERY layer shape in `Nanbeige4.3-3B` (including `rotate=True` and `rotate=False`, `down_proj`, `q/k/v/o_proj`, `gate/up_proj`, `lm_head` if quantized): require max abs error `< 2e-2` in BF16 (and `< 1e-4` in FP32) and cosine similarity `> 0.99999`!
  - Verify `test_nanbeige43_v2_release_cpu.py` and `verify_nanbeige43_reference.py` still pass 100% under 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s).

### Step 2: Live RTX 3080 Benchmark + Complete-Answer Chat Verification (R3)
Wrap ALL GPU execution in:
`python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 -- ...`
using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `PYTHONDONTWRITEBYTECODE=1`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
Measure on RTX 3080 Laptop GPU (8 GiB VRAM) with real NVML board telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, peak VRAM):
1. **Chat PPL & Logit Parity Parity Check:** Confirm the fused GEMV reproduces R1/R2's chat PPL (`~119.68`), Top-1 (`~79.2%`), KL (`~0.28`), `NaN=0, Inf=0`!
2. **Decode Throughput & Energy Benchmark (warmed up, 128–256 decode tokens):** Measure true resident decode `tok/s`, `avg_w`, `J/tok`, `tok/J`, and peak VRAM vs BF16 streaming (`6.46 tok/s`, `8.15 J/tok`, `7,349 MiB`) and vs unfused R2 (`6.04 tok/s`, `13.14 J/tok`).
3. **Complete-Answer 5-Prompt Chat Eval (`enable_thinking=False`, `max_new_tokens=384` so P2 & P3 finish cleanly to EOS! + Thinking `P1`–`P2` `max_new_tokens=512`):** Run BOTH BF16 streaming (or compare P3 against BF16 at 384 too so apples-to-apples!) and Fused Tier 2 IH-4. Record exact verbatim completions, pass/fail, EOS hit, zero triple repeats, and real NVML energy in `metrics/nanbeige43_v2_chat_eval_r3_receipt.json`.
4. Verify `POST_EXIT_VRAM_MIB < 50`, `WEIGHTS=0` added/changed in `expedition/`, and unchanged IH-4 checkpoint SHA-256 `a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f`.

### Step 3: Sync Runtime & Write `FINDINGS_CHAT_EVAL_R3.md` (`<=35` lines)
- If fused kernel passes numerical parity AND shows clear decode speedup + lower `J/tok` + `>=4/5` direct parity with BF16 (including P3 PASS!), sync the updated `nanbeige_spheremap.py` into `$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/` (and regenerate its release manifest/SHA256SUMS if `nanbeige_spheremap.py` is tracked there — DO NOT modify weights!) and set verdict **`READY_FOR_AUDIT`**!
- Otherwise issue an honest **`HOLD`** explaining the exact bottleneck or regression.
- Write `FINDINGS_CHAT_EVAL_R3.md` (`<=35` lines) with exact before/after decode `tok/s`, `J/tok`, VRAM, chat PPL, per-prompt PASS/FAIL, parity error, `POST_EXIT_VRAM_MIB`, and final verdict.
