# Brief: `s222-kv-asym-k3v2-gpu` — Track S222 (`S220`/`S221` `SOP-22` Near-Lossless Frontier): `0-bpw` Linear-RoPE `k_bias`-Sep + Asymmetric Per-Channel `2b K` vs Streaming `3b K / 2b V` `Sloane Had.16.3` (`2.5625 bpw`, `6.24×`) on `Qwen2.5-1.5B` & `SiliQwen 2.0`

## Scientific Motivation (Closing the Near-Lossless KV Frontier Diagnosed by `S220` & `S221`!)
- **`S220`** proved exact `0-bpw` Linear-RoPE `k_bias` separation + `Sloane Had.16.3` (`2.06–2.09 bpw`, `7.7×`) lifts `L0 K SQNR` by `+35.8 dB` and rescues `WT2 L=2048` from `21,926 -> 14.24` (`95%` PK on BF16, `100%` PK on `SiliQwen 2.0`, `3.56 GiB` VRAM).
- **`S221`** proved symmetric (`zp=0`) per-channel `2b K` wastes 2 of 4 levels on non-zero-mean low-freq RoPE channels (`PK = 45%`), whereas `R_16 = Had.16.3 * D_bent * H_16` rescued `+27.5 pp` (`72.5%` PK) and pinpointed TWO exact cures:
  1. **Cure A (`~2.125–2.19 bpw`, `~7.4×`):** Mean-centered / **asymmetric** per-channel `2-bit K` (`min/max` or `mean ± s * q` freeing all 4 levels around the non-zero channel mean!) + `R_16` + `2-bit Had.16.3 V` + `0-bpw k_bias` sep.
  2. **Cure B (`2.5625 bpw`, `6.24×`, 100% streaming per-token, ZERO sink/residual buffer!):** **Asymmetric bit-allocation `3-bit K / 2-bit V`** (`Sloane Had.16.3 * D * H_16` per-token Lloyd-Max 8-level Keys + 4-level Values + `0-bpw k_bias` sep!) — because Keys feed exponential `softmax(QK^T / sqrt(d))` while Values aggregate linearly!

## Target Workspace & Reuse (Bounded `<=120L` Slices Only!)
- Create `$HOME/Projects/expedition/track-s222-kv-asym-k3v2-had16/`.
- Reuse verified `Qwen2.5-1.5B` & `SiliQwen 2.0` loaders, exact `0-bpw` Linear-RoPE `k_bias` separation, `Sloane Had.16.3 * D * H_16`, `WT2 L=2048`, `Passkey N=40`, `ARC N=300`, and NVML sampler from `$HOME/Projects/expedition/track-s220-kv2bit-ropebias-had16/` & `track-s221-kv2bit-perch-had16/`!

## Mandatory Preregistered Arms, Controls & Kill Gates (`PREREGISTRATION.md` Locked First!)
1. **Exact `bpw` Accounting (`--cpu-selftest` verified):**
   - Streaming `3b K / 2b V` per-token (`g=128` FP8 E4M3/E5M2 scale): `K = 3 + 8/128 = 3.0625 bpw`, `V = 2 + 8/128 = 2.0625 bpw` $\implies$ **exact average = `2.5625 bpw` (`6.2439×` vs BF16, ZERO sink/residual overhead!)**.
   - Mean-centered asymmetric per-channel `2b K` (`g=128` seq, FP8 scale + FP8 mean): `K = 2 + 16/128 = 2.125 bpw`, `V = 2.0625 bpw` $\implies$ **exact average = `2.09375 bpw` (`7.64×`)** (explicitly log live amortized `bpw` if residual tail or 4-tok sink is used!).
2. **7 Clean Arms (`BF16 Qwen2.5-1.5B` + `SiliQwen 2.0`, ALL `28/28` layers K & V quantized identically!):**
   1. `BF16 KV` (uncompressed reference: `WT2 10.30 | PK 100% | ARC 43.0%`)
   2. `S220 Anchor: 2b/2b Per-Token Had.16.3 + k_bias` (`2.0625 bpw`: `WT2 ~15.13`)
   3. **`Cure A: Mean-Centered Asymmetric Per-Channel 2b K (+R_16) + 2b Had.16.3 V + k_bias`** (`~2.15 bpw`, `7.4×`)
   4. **`PRIMARY — Cure B: Streaming 3b K / 2b V Per-Token Had.16.3 * D * H_16 + 0-bpw k_bias`** (`2.5625 bpw`, `6.24×`, ZERO sink!)
   5. **`Sylvester 3b K / 2b V + 0-bpw k_bias`** (matched `2.5625 bpw` baseline + Walsh stress comparison!)
   6. **`SiliQwen 2.0` + PRIMARY `3b K / 2b V Had.16.3 + 0-bpw k_bias`** (full weight-quantized + `6.24×` KV inside `< 4.0 GiB` VRAM!)
   7. **`R5 Adversarial Controls`:** (a) `3b K / 2b V Had.16.3` WITHOUT `0-bpw k_bias` sep (proves `k_bias` sep is still load-bearing at 3 bits!), (b) `Unrotated 3b K / 2b V + k_bias` (proves `Had.16.3` rotation is still load-bearing at 3b/2b!), and (c) wrong-inverse decoy!
3. **Strict Kill Gates (`KG-1..KG-4`):**
   - `KG-1 (Near-Lossless Streaming 6.24x KV on BF16):` Primary Arm 4 (`3b K / 2b V Had.16.3 + 0-bpw k_bias`, `2.5625 bpw`, ZERO sink) achieves `WT2 L=2048 PPL <= 11.40` (within `+1.10` of BF16 `10.30`, cutting `S220`'s `4.83` gap by `> 77%`!), `Passkey >= 95%` (`>= 38/40`), `ARC >= 41.5%`, AND strictly beats `S220` (`2b/2b`), `R5 No-k_bias`, `R5 Unrotated`, and `R5 Decoy` (`p < 0.01`)!
   - `KG-2 (SiliQwen 2.0 Near-Lossless Full Stack < 4 GiB):` `SiliQwen 2.0` + Primary Arm 4 achieves `WT2 L=2048 PPL <= 11.90` (vs `10.71` BF16-KV!), `Passkey >= 95%` (`>= 38/40`), and `ARC >= 41.5%` inside `< 4.0 GiB` VRAM!
   - `KG-3 (Cure A Diagnosis & Walsh-Stress Advantage):` Honestly evaluates whether mean-centered asymmetric per-channel `2b K` (`Cure A`) rescues `S221`'s `45%` Passkey (`>= 85%`), AND verifies `Had.16.3` beats `Sylvester` by `>= +5 dB` on Walsh stress while matching real `WT2`/`PK` (`<= +0.15` PPL)!
   - `KG-4 (VRAM / NVML / Clean Teardown):` Peak VRAM `< 6.5 GiB`, mandatory live NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + uncontrollable-variables disclaimer), `torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`.

## 1-Pass GPU & `K-06` Single-Loader Discipline (CRITICAL)
- Python binary: `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- Apply ALL hardened verifier lessons from `AUDIT-S220-R1` from Day 1 (`quant_calls`, full schema/type check, `pos_start != 0` support, NVML thread join safety, recursive/ELF dir check, `3x -I --check`).
- Run `--cpu-selftest` AND `--torch-selftest` BEFORE touching real `Qwen2.5-1.5B`!
- Wrap EVERY live GPU run via:
  `time env HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_s222_kv_asym_k3v2.py --run-live-gpu`
- Flush `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` BEFORE teardown; verify `3x -I --check` bit-identical parity + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s222-kv-asym-k3v2-had16" --safety-scan --include-host-hygiene` (NEVER `-I`!).
- Keep context `<320K`.

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Verdict (`PROMOTE_TO_STAGE2` / `PARTIAL_UNLOCK` / `FALSIFIED`), `KG-1..KG-4`, exact `bpw`, `WT2 L=2048 PPL`, Passkey %, ARC %, `K_sig/V` SQNR across all arms (`BF16` + `SiliQwen 2.0` + `Cure A` vs `Cure B`)
- Peak VRAM + live NVML telemetry (`W`, `J/tok`, `tok/J`, `Wh`)
- Paths + SHA-256s of `run_s222_kv_asym_k3v2.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `audit-check` status
- Immediately call `swarm_wait` in the same final turn.
