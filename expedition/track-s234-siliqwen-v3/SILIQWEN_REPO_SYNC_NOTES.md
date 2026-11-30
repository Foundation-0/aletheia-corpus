# SiliQwen Repository Sync Notes (`Moissanite-Labs/siliqwen`)

Public-facing release notes and engineering follow-ups for syncing `Moissanite-Labs/siliqwen` with SiliQwen-3.0 (`ahrazzle/SiliQwen-3.0`) and addressing follow-up review items from `Moissanite-Labs/siliqwen#3`.

## 1. Follow-Up Fixes for `Moissanite-Labs/siliqwen#3`

1. **Remove stale `"drop-in"` wording in module docstrings:** Ensure public module headers and README architecture claims describe quantized inference as accuracy-verified within measured deltas rather than an unconditional `"drop-in"` identity replacement.
2. **Clarify verification attribution in `README.md` and release receipts:** Attribute all benchmark, parity, memory, and safety-gate numbers directly to local reproducible verification artifacts (`verification_receipt.json`, `SHA256SUMS`, `run_siliqwen3_inference.py --verify`) executed on NVIDIA GeForce RTX 3080 Laptop GPU (`sm_86`, 8192 MiB VRAM).
3. **Explicit CPU-only fallback guard (`v2_u1.py` L1660-L1662 equivalence):** Guard any pure-Python / CPU reference forward call behind explicit device availability checks and document CUDA `sm_86` as the primary high-throughput execution target.
4. **Root `config.json` & Long-Context RoPE Parity:** Fix upstream configuration drift by preserving all 19 core architectural keys from `Qwen/Qwen2.5-1.5B-Instruct` verbatim in root `config.json`, notably `rope_theta: 1000000.0`, `max_position_embeddings: 32768`, `eos_token_id: 151645`, and `tie_word_embeddings: true`.

## 2. SiliQwen-3.0 Architecture Highlights (`0-bpw k_bias` + `H_8 x Had.16.3`)

- **Reused `.slqw v2` Weight Blob:** `siliqwen_2.0_u1_mxfp8.slqw` (`912,714,688` bytes, SHA-256 `b3746ebdf3a2bc6849373938b5a1e354e10d192b60a210deb95838d3ef3a0564`, `197` linear tensors: `183` U-1 `4.5 bpw` + `14` MXFP8 `8.25 bpw`, `4.7304 bpw` effective weights, Hamming(72,64) SECDED + IRIS FMIX32 integrity, `0.0s` repack cost).
- **Exact `0-bpw k_bias` RoPE Separation:** Applies RoPE strictly to linear projections `W_k * h` (`b_k` excluded from KV cache), reconstructing `b_k` inner products analytically on the query side via exact 2x2 rotation identity (`q_rot^T RoPE(b_k)`), yielding **zero** extra KV bits per weight and **40/40 (100%)** Passkey NIAH retention vs total collapse (**0/40**, `WT2` PPL `26,464.5` / `64,368.2`) when `b_k` is unseparated (`b_k` folded directly into quantized KV without 0-bpw separation) or misapplied.
- **`H_8 x Had.16.3` Orthogonal KV Cache:** Kronecker-factored 128D Hadamard rotation (`H_8` Sylvester x Sloane `Had.16.3`, crest factor `1`) paired with zero-calibration Gaussian Lloyd-Max centroids (`3bK/3bV` at `3.0625 bpw` / `5.22x` compression; `3bK/2bV` at `2.5625 bpw` / `6.24x`; plus optional `V720-64B` E_8 lattice KV at `4.000 bpw` / `4.00x`).
- **8 GiB VRAM Static Arena Unlock:** Zero dynamic allocation across `1,000` decode steps (`0 B` delta), supporting `B=1 @ 128K` in `1686.44 MiB` static arena (`2076.06 MiB` live VRAM) and `B=16 @ 32K` in `3744.44 MiB` static arena (`4134.06 MiB` live VRAM), with fail-closed rejection at `pos=131072` and `B=16 @ 128K`.
- **Bare-Metal `sm_86` Kernels:** `62` SASS-audited kernels (`<= 48` registers, `0 B` stack/local/spill, `0` `LDL`/`STL`), live `B=1` & `B=16` SECDED DED pre-commit rollback, and full IRIS & BOS contract enforcement.

## 3. Measured Results & Honest Threshold Disclosure (RTX 3080 Laptop GPU, 8192 MiB)

| Configuration | KV BPW | `WT2` PPL (`L=2048`) | `GSM8K` NLL | Passkey (`N=40`) | `ARC-Easy` (`N=300`) |
|---|---:|---:|---:|---:|---:|
| Dense BF16 Anchor (`bf16` KV) | `16.0000` | `9.708` | `1.3236` | `40/40 (100.0%)` | `77.00%` |
| SiliQwen `.slqw v2` (`bf16` KV) | `16.0000` | `10.140` | `1.3303` | `40/40 (100.0%)` | `75.33%` |
| **SiliQwen-3.0 `3b3b` (`H_8 x Had.16.3`)** | **`3.0625`** | **`10.847`** | **`1.3135`** | **`40/40 (100.0%)`** | **`75.00%`** |
| SiliQwen-3.0 `3b2b` (`H_8 x Had.16.3`) | `2.5625` | `12.041` | `--` | `40/40 (100.0%)` | `70.67%` |
| SiliQwen-3.0 `V720-64B` | `4.0000` | `10.779` | `--` | `40/40 (100.0%)` | `75.33%` |
| Ablation (`k_bias_mode="none"`: unseparated, `b_k` folded directly into quantized KV without 0-bpw separation, `3b3b`) | `3.0625` | `26464.503` | `--` | `0/40 (0.0%)` | `--` |
| Ablation (`wrong k_bias`, `3b3b`) | `3.0625` | `64368.240` | `--` | `0/40 (0.0%)` | `--` |

**Throughput & Parity Disclosures:**
- **Throughput (`t=128` / `t=16384`):** `3b3b` reaches `187.90 tok/s` (`B=1, t=128`) and `1263.09 tok/s` (`B=16, t=128`) vs `bf16` `203.01` / `1434.90 tok/s`, and `45.28 tok/s` vs `80.75 tok/s` (`B=1, t=16384`). This cleanly misses strict preregistered `190` / `1300 tok/s` targets by `1.1%` / `2.8%` and shows a `1.78x` decode speed trade-off at `16K` context in exchange for `5.22x` KV compression fitting `B=1@128K` & `B=16@32K` on 8 GiB VRAM.
- **CUDA-vs-Python Parity (`3b3b`):** Held-out `16x64` NLL difference is within budget (`|dNLL| = 0.0327 <= 0.05`), while `last_logit_cos = 0.9766` misses the tight `0.999` preregistered threshold (`min_heldout_last_logit_cos`), and per-step minimum logit cosines (`0.9055` B=1, `0.9533` B=16) and top-1 agreement (`54/64`, `768/1024`) also fall below tight `0.9995` / `0.99` preregistered targets due to U-1/FP32-vs-BF16 quantization boundary rounding. All safety, SECDED/DED rollback, IRIS, and SASS gates pass `100%`.
- **Energy & Power Policy:** Uncontrolled mobile thermal/fan/power telemetry is **not** claimed as an efficiency metric (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`). Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
