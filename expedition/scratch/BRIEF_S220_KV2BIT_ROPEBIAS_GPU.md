# Brief: `s220-kv2bit-ropebias-gpu` — Track S220 (`S219` `SOP-22` Instant Forward-Unlock): Exact `0-bpw` Linear-RoPE `k_bias` Separation + 4-Token Sink + `Sloane Had.16.3` `2.09 bpw` KV-Cache on `Qwen2.5-1.5B` & `SiliQwen 2.0`

## Scientific Motivation (Direct Mechanistic Cure of `Track S219`'s Exact Diagnosis!)
- **`Track S219`** (`$HOME/Projects/expedition/track-s219-kv2bit-had16-rht/`) proved two things on live RTX 3080 (`3.579 GiB` VRAM):
  1. **`Sloane Had.16.3 * D * H_16` beat BOTH Sylvester `H_128` (`+13.60 dB` Walsh stress, `-83.8%` WT2 blowup vs unrotated) AND `sylv_rht` (`+5.37 dB` Walsh stress).**
  2. **Exact Root-Cause Obstruction:** ALL `2-bit` KV arms still collapsed (`PPL >= 23,352`, `Passkey = 0%`) because `Qwen2.5-1.5B` has an enormous static constant `k_bias` (`L0 ||b_k|| = 1,102.7, max = 316`, `L1 = 155.2`) PLUS an unshielded BOS attention sink! Quantizing `RoPE_t(W_k h_t + b_k)` forces the 2-bit range onto the static constant `b_k`, injecting `~375` noise that swamps `W_k h_t` by `> 50×`!
- **Exact `0-bpw` Algebraic Cure (`RoPE` Linearity Identity):**
  - Because rotary position embedding `RoPE_t` is **STRICTLY LINEAR**, for EVERY layer $\ell$ and token position $t$:
    $$\mathrm{RoPE}_t(W_k h_t + b_k) = \mathrm{RoPE}_t(W_k h_t) + \mathrm{RoPE}_t(b_k)$$
  - `b_k` is ALREADY stored once in the model weights (**`0.000 bpw` extra KV-cache storage!**).
  - Therefore we subtract exact `RoPE_t(b_k)` BEFORE rotating (`Had.16.3 * D * H_16`) & `2-bit` quantizing ONLY the zero-bias token signal `RoPE_t(W_k h_t)`, and add back exact `RoPE_t(b_k)` on dequantization!
  - Combine with **4-token attention-sink shielding** (keep positions `t < 4` in BF16 = `+0.027 bpw` amortized at `L=2048` $\implies$ total **`~2.09 bpw`, `7.65×` KV compression!**; ALSO isolate ablations: `k_bias`-only vs `sink`-only vs `k_bias + sink`!).

## Target Workspace & Reuse (Bounded `<=120L` Slices Only!)
- Create `$HOME/Projects/expedition/track-s220-kv2bit-ropebias-had16/`.
- Reuse verified `Qwen2.5-1.5B` & `SiliQwen 2.0` loaders, `Sloane Had.16.3` exact matrix, `WT2 L=2048`, `Passkey N=40`, `ARC N=300`, and NVML sampler from `$HOME/Projects/expedition/track-s219-kv2bit-had16-rht/run_s219_kv2bit_had16.py`!

## Mandatory Preregistered Arms, Controls & Kill Gates (`PREREGISTRATION.md` Locked First!)
1. **Exact Mathematical Pre-Check (`--cpu-selftest`):** Prove exact linearity `||RoPE_t(x + b_k) - (RoPE_t(x) + RoPE_t(b_k))||_max == 0` (to FP32/BF16 precision) AND exact `bpw` accounting (`2.0625 bpw` body + `4/2048 * 14 = 0.0273 bpw` sink = **`2.090 bpw`**, `7.66×` compression)!
2. **8 Clean Ablation & Comparison Arms (`BF16 Qwen2.5-1.5B` + `SiliQwen 2.0`, ALL `28/28` layers K & V quantized identically!):**
   1. `BF16 KV` (exact reference: `WT2 ~ 10.30`, `PK = 100%`, `ARC ~ 43.0%`)
   2. `S219 Baseline (Had.16.3 2-bit, NO bias-sep, NO sink)` (reproduces `WT2 ~ 23,352, PK = 0%`)
   3. `Ablation A: Had.16.3 2-bit + k_bias-sep ONLY (no sink)` (isolates exact `0-bpw` `RoPE(b_k)` contribution!)
   4. `Ablation B: Had.16.3 2-bit + 4-tok sink ONLY (no bias-sep)` (isolates exact sink contribution!)
   5. **`Unrotated 2-bit + k_bias-sep + 4-tok sink`** (proves rotation is STILL load-bearing even after `k_bias` & sink are fixed!)
   6. **`Sylvester RHT (H_128) 2-bit + k_bias-sep + 4-tok sink`** (gold-standard `inkling-1m-mlx` / `QuaRot` baseline WITH our `0-bpw` fix!)
   7. **`PRIMARY — Sloane Had.16.3 * D * H_16 2-bit + k_bias-sep + 4-tok sink` (`2.090 bpw`, `7.66×`)** — run on BOTH **`BF16 Qwen2.5-1.5B`** AND **`SiliQwen 2.0`**!
   8. **`R5 Adversarial Decoy — Wrong-Sign (-RoPE(b_k)) / Wrong-Inverse Rotation`** (proves exact bias-restoration & inverse rotation are load-bearing and detects any silent BF16 fallback!)
   - *(Bonus diagnostic if time < 8 min: also log `per-channel K` vs `per-token K` quantized `RoPE(W_k h_t)` on `cal`, strictly locked in PREREG — note in Qwen2.5/KIVI/inkling, Keys often have channel outliers while Values have token outliers; test `Had.16.3` across `head_dim` AND verify exact `K/V` SQNR per layer `L0..L27`!)*
3. **Strict Kill Gates (`KG-1..KG-4`):**
   - `KG-1 (Rescue From S219 Collapse at ~2.09 bpw / 7.66x):` Primary Arm 7 (`Had.16.3 + k_bias-sep + 4-tok sink`) achieves `WT2 L=2048 PPL <= 16.0` (down from `23,352` — `> 99.9%` collapse elimination!), Passkey Retrieval `>= 75%` (`>= 30/40`, up from `0%`, `p < 1e-6`), AND beats BOTH `Unrotated + fix` (Arm 5) AND `R5 Decoy` (Arm 8) on WT2 & Passkey (`p < 0.01`)!
   - `KG-2 (Ablation Separation & Had.16.3 vs Sylvester Parity+Stress):` `k_bias-sep + sink` strictly beats `sink`-only AND `bias`-only (`Ablations A & B`), AND `Had.16.3` achieves parity or beats `Sylvester RHT` on real WT2/Passkey while retaining `>= +5 dB` advantage on Walsh-coherent stress!
   - `KG-3 (SiliQwen 2.0 Full Weight + 2.09-bpw KV Composition):` `SiliQwen 2.0` + Primary Arm 7 retains `>= 70%` Passkey Retrieval with `WT2 PPL <= 18.0` inside `< 4.5 GiB` VRAM!
   - `KG-4 (VRAM / NVML / Clean Teardown):` Peak VRAM `< 6.5 GiB` on RTX 3080, mandatory live NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + uncontrollable-variables disclaimer), `torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`.

## 1-Pass GPU & `K-06` Single-Loader Discipline (CRITICAL)
- Python binary: `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- Run AST / `AST_DUP_DEF`, `--cpu-selftest` (exact RoPE linearity + `Had.16.3` orthogonality + `bpw` accounting), AND `--torch-selftest` (tiny mock verifying `k_bias` subtraction/re-addition & R5 decoy fails!) BEFORE touching real `Qwen2.5-1.5B`!
- Wrap EVERY live GPU run via:
  `time env HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_s220_kv2bit_ropebias.py --run-live-gpu`
- Flush `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` BEFORE teardown; verify `3x -I --check` bit-identical parity + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s220-kv2bit-ropebias-had16" --safety-scan --include-host-hygiene` (NEVER `-I` on `audit-check`!).
- Keep context `<320K`.

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Verdict (`PROMOTE_TO_STAGE2` / `PARTIAL_UNLOCK` / `FALSIFIED`), `KG-1..KG-4`, exact `bpw`, `WT2 L=2048 PPL`, Passkey Retrieval %, ARC %, and `L0..L27` K/V SQNR across all arms (`BF16` + `SiliQwen 2.0`)
- Peak VRAM + live NVML telemetry (`W`, `J/tok`, `tok/J`, `Wh`)
- Paths + SHA-256s of `run_s220_kv2bit_ropebias.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `audit-check` status
- Immediately call `swarm_wait` in the same final turn.
