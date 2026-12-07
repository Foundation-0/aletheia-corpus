# Brief: `s221-kv2bit-perch-gpu` — Track S221 (`S220` `SOP-22` Forward-Unlock): `0-bpw` Linear-RoPE `k_bias`-Sep + Per-Channel `K` (`10.22 dB`) + `Sloane Had.16.3` `V` (`2.0625 bpw`, `7.76×`) on `Qwen2.5-1.5B` & `SiliQwen 2.0`

## Scientific Motivation (Closing the Last `WT2` Gap From `Track S220`!)
- **`Track S220`** (`$HOME/Projects/expedition/track-s220-kv2bit-ropebias-had16/`) achieved a breakthrough on RTX 3080 (`3.56 GiB` VRAM):
  - Exact `0-bpw` Linear-RoPE `k_bias` separation (`RoPE_t(W_k h + b_k) = RoPE_t(W_k h) + RoPE_t(b_k)`) lifted `L0 K SQNR` by **`+35.8 dB`** (`-27.0 -> +8.73 dB`), cut `WT2 L=2048` blowup by **`99.98%`** (`21,926 -> 14.24`), and achieved **`95.0%` Passkey on BF16 (`kbias`-only `2.0625 bpw`!)** and **`100.0% (40/40)` Passkey on `SiliQwen 2.0` (`WT2 15.35` in `3.560 GiB` VRAM!)**.
  - **AND `S220`'s `cal` diagnostic revealed TWO exact structural wins:**
    1. `0-bpw` `k_bias`-only (`2.0625 bpw`, NO sink!) beat `sink4` (`95.0%` vs `92.5%` PK), and
    2. **Per-channel `K` quantization (`10.22 dB`) beat per-token `Had.16.3`/`Sylvester` `K` (`9.41 dB`) by `+0.81 dB`!** (And what about **per-channel `K` AFTER `0-bpw` `k_bias` sep** — WITH AND WITHOUT `Had.16.3` along the token-group / `head_dim` axis — paired with `Had.16.3` per-token `V`?!)
- **Core Falsifiable Hypothesis (`Track S221`):** Combining **`0-bpw` Linear-RoPE `k_bias` separation** + **per-channel `2-bit` Keys (`g=128` tokens along sequence axis -> `2.0625 bpw`!)** (testing BOTH pure per-channel `K` AND `Had.16.3`-along-sequence-chunk `K`!) + **`Sloane Had.16.3 * D * H_16` `2-bit` Values (`g=128` along `head_dim` -> `2.0625 bpw`!)** pushes `WT2 L=2048 PPL` strictly below **`12.0`** on `BF16 Qwen2.5-1.5B` (vs `10.30` BF16, cutting `S220`'s `14.24` residual gap by `>= 50%`!) and **`<= 12.5`** on `SiliQwen 2.0` (vs `10.71` BF16-KV) while preserving **`>= 95%` Passkey (`>= 38/40`)** and **`ARC >= 41.0%`** at **`<= 2.125 bpw` (`>= 7.5×` KV compression)** inside **`< 4.0 GiB` VRAM**!

## Target Workspace & Reuse (Bounded `<=120L` Slices Only!)
- Create `$HOME/Projects/expedition/track-s221-kv2bit-perch-had16/`.
- Reuse verified `Qwen2.5-1.5B` & `SiliQwen 2.0` loaders, `Sloane Had.16.3` matrix, exact `0-bpw` Linear-RoPE `k_bias` separation, `WT2 L=2048`, `Passkey N=40`, `ARC N=300`, and NVML sampler from `$HOME/Projects/expedition/track-s220-kv2bit-ropebias-had16/run_s220_kv2bit_ropebias.py`!

## Mandatory Preregistered Arms, Controls & Kill Gates (`PREREGISTRATION.md` Locked First!)
1. **Exact `bpw` Accounting:** Be 100% explicit about residual buffer (< `g=128` tail tokens kept BF16 during autoregressive decode, or `g=64`/`g=128` exact amortized `bpw` at `L=2048` — `<= 2.25 bpw`, `>= 7.1×` compression!).
2. **6 Matched Arms (`BF16 Qwen2.5-1.5B` + `SiliQwen 2.0`, ALL `28/28` layers K & V quantized identically!):**
   1. `BF16 KV` (exact uncompressed reference: `WT2 10.30`, `PK 100%`, `ARC 43.0%`)
   2. `S220 Anchor: Per-Token Had.16.3 K + V + k_bias-sep` (`2.0625 bpw`: `WT2 ~15.13`, `PK ~95%`)
   3. **`Per-Channel K (g=128 seq) + Per-Token Had.16.3 V + k_bias-sep`** (`~2.06..2.125 bpw`)
   4. **`PRIMARY — Per-Channel Had.16.3-Rotated K (16-tok Had.16.3 blocks along seq per channel) + Per-Token Had.16.3 V + k_bias-sep`** (tests whether rotating along the sequence axis per channel beats unrotated per-channel `K` on BOTH real KV & adversarial spike/Walsh stress!)
   5. **`SiliQwen 2.0` + Best `cal`-selected Arm (3 or 4)** (full weight-quantized + `~2.1 bpw` KV composition in `< 4.0 GiB` VRAM!)
   6. **`R5 Adversarial Controls`:** (a) No `k_bias`-sep on Arm 4 (proves `0-bpw` `k_bias` sep stays load-bearing even for per-channel `K`!), and (b) wrong-inverse decoy (proves exact dequantization is load-bearing!).
3. **Kill Gates (`KG-1..KG-4`):**
   - `KG-1 (Cuts S220 Residual PPL Gap by >= 50% at <= 2.25 bpw):` `cal`-selected primary achieves `WT2 L=2048 PPL <= 12.20` on BF16 (cutting `S220`'s `14.24 - 10.30 = 3.94` gap by `>= 50%`!), `Passkey >= 95%` (`>= 38/40`), `ARC >= 41.0%`, and strictly beats `S220` per-token anchor & both `R5` controls (`p < 0.01`)!
   - `KG-2 (SiliQwen 2.0 Near-Lossless 7.5x KV Composition):` `SiliQwen 2.0` + primary achieves `WT2 L=2048 PPL <= 12.80` (vs `10.71` BF16-KV), `Passkey >= 95%` (`>= 38/40`), and `ARC >= 40.5%` inside `< 4.0 GiB` VRAM!
   - `KG-3 (Real K SQNR & Walsh-Stress Advantage):` Mean `K_sig` SQNR `>= 10.0 dB` (`+0.6 dB` over `S220`'s `9.40 dB`), AND honestly reports `Per-Channel Had.16.3 K` (Arm 4) vs unrotated `Per-Channel K` (Arm 3) on real KV + Walsh/spike stress!
   - `KG-4 (VRAM / NVML / Clean Teardown):` Peak VRAM `< 6.5 GiB` on RTX 3080, mandatory live NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + uncontrollable-variables disclaimer), `torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`.

## 1-Pass GPU & `K-06` Single-Loader Discipline (CRITICAL)
- Python binary: `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- Run AST / `AST_DUP_DEF`, `--cpu-selftest`, AND `--torch-selftest` BEFORE touching real `Qwen2.5-1.5B`!
- Wrap EVERY live GPU run via:
  `time env HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_s221_kv2bit_perch.py --run-live-gpu`
- Flush `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` BEFORE teardown; verify `3x -I --check` bit-identical parity + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s221-kv2bit-perch-had16" --safety-scan --include-host-hygiene` (NEVER `-I` on `audit-check`!).
- Keep context `<320K`.

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Verdict (`PROMOTE_TO_STAGE2` / `PARTIAL_UNLOCK` / `FALSIFIED`), `KG-1..KG-4`, exact `bpw`, `WT2 L=2048 PPL`, Passkey %, ARC %, `K_sig/V` SQNR across all arms (`BF16` + `SiliQwen 2.0`)
- Peak VRAM + live NVML telemetry (`W`, `J/tok`, `tok/J`, `Wh`)
- Paths + SHA-256s of `run_s221_kv2bit_perch.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `audit-check` status
- Immediately call `swarm_wait` in the same final turn.
