# SiliGoedel-V3 Public Hugging Face Release Receipt (`[PRE-AUDIT / LIVE-PREVIEW]`)

- **Date:** `2026-12-05`
- **Status:** **`[PRE-AUDIT / LIVE-PREVIEW]`** — LIVE on public Hugging Face, **READY FOR CONCURRENT BLINDED AUDIT** (`SOP-11b` / `SOP-13` / `apros` applied / `H4` 0-Claude)
- **Live Hugging Face URL:** `https://huggingface.co/ahrazzle/SiliGoedel-V3`
- **Live Commit SHA:** `6a5cb137fc23332ff6c94de4404e359f45a9c267`
- **Collection Registered:** `ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008`
- **Hub Live Checks (`publish_hf_artifact.sh` + `/api/models` + `/tree/main`):**
  - `private = False`, `config = True`, `config_json = True`, `trackDownloads = True`, `untracked_banner = False`
  - `17/17` local files == `17/17` live Hub files (exact byte-size match + exact `3/3` LFS SHA-256 match on `siligoedel_v3.slqw`, `lora_k1_recovery.safetensors`, and `tokenizer.json`)
- **Staging Directory:** `$HOME/hf-releases/SiliGoedel-V3/` (`WEIGHTS=0` in `expedition/`, `PYCACHE=0`)
- **Builder Script:** `$HOME/Projects/expedition/scratch/siligoedel_build_and_eval.py` (`3x -I` mock selftest bit-exact `sha256:4aabcf2af8aee224fdc81766b291b44f0e9724dd70e835dce414bb7cad6b6535`, `hf_transformers_max_diff = 0.0`, `sili-vertical` codec parity `0.0`)

---

## 1. Upstream Provenance & License Cleanliness

- **Primary Upstream Model:** `PrincetonPLI/Goedel-Prover-V3 @ a3c768ef80fa584bee63777bc68eecaf6c0858ca` (`Apache-2.0`, base `Qwen/Qwen3.8-27B @ 37561816e66b`, `Apache-2.0`).
- **Dead Vision Encoder Stripped:** `333` unused `model.visual.*` tensors (`460,730,096` params = `878.77 MiB` BF16) removed; `config.json` sets `"language_model_only": true`; `851` text tensors (`26,895,998,464` params = `50.098 GiB` BF16) packed.
- **Strictly Disjoint Apache-2.0 Calibration/Validation/Eval Dataset:** `project-numina/NuminaMath-LEAN @ 51fa67f1f647ae1ecd81eef9f19306aa8a7b3a94` (`Apache-2.0`, `0` overlapping UUIDs or SHA-256 content hashes across `eval` `16,384` tok / `19` rows, `val` `8,192` tok / `11` rows, `cal` `49,152` tok / `48` rows). The `CC BY-SA 4.0` `PrincetonPLI/Goedel-Prover-V3-train` dataset was intentionally excluded so all distributed artifacts remain cleanly `Apache-2.0`.
- **Mandatory License Files Bundled:** `LICENSE` (Apache-2.0) and `NOTICE_UPSTREAM_LICENSE.txt`.

---

## 2. Quantization, Gauge Equilibration & `K=1` LoRA Recovery Metrics

- **Exact 4-Family `PostTrain-KN` Diagonal Gauge Equilibration:** `1,774,592` DOFs (`s_clamp = [0.25, 4.0]`), `bf16_max_logit_delta = 0.9375`, `bf16_mean_logit_delta = 0.023541`, energy `5,267,543.85 -> 5,264,683.52`.
- **Archive (`siligoedel_v3.slqw`, `.slqw v4`):**
  - Footprint: `8,505,647,488 B` (**`7.9215 GiB`** = `6.7002 GiB` GPU payload + `1.2211 GiB` CPU-mmap `embed_tokens` payload), **`2.5299 bpw`** (`6.32x` vs. `50.098 GiB` text BF16; `6.43x` vs. `50.956 GiB` full upstream BF16).
  - Integrity: `max_lattice_rt_err = 0.0` across all `851/851` tensors; `payload_crc32 = 2034414899`, `iris_step_fmix32 = 0xe8352ec3`, `iris_full_fmix32 = 0x3d12f40c`.
  - Per-Group Mean SQNR: `norms_and_small` `120.00 dB`, `gdn_gate_ab_mat` `31.5171 dB`, `embed_tokens` `31.5098 dB`, `full_attn_kv_mat` `20.9910 dB`, `lm_head` `20.9555 dB`, `full_attn_qo_mat` `9.9928 dB`, `gdn_linear_attn_mat` `9.9911 dB`, `dense_mlp_mat` `9.9841 dB`.
- **Sidecar (`lora_k1_recovery.safetensors`):** `101,788,256 B` (`97.07 MiB`, `192` rank-16 BF16 adapters = `50,855,936` params on `in_proj_qkv`/`q_proj`, `out_proj`/`o_proj`, `mlp.down_proj`; trained `3` epochs / `288` micro-steps in `278.03 s` on Blackwell; selected strictly on disjoint `val` split `1.3305 -> 1.0942` NLL, `kept_by_val_gate = True`).
- **Held-Out Lean 4 Perplexity & KL (`16,384` tokens) + Pure-`Init` Lean `4.36.0` Compilation (`6` theorems, greedy, zero thinking, no Mathlib):**
  - BF16 Teacher (`50.96 GiB`): `NLL = 1.0358`, `PPL = 2.8174`, `4/6` live Lean `4.36.0` PASS (`p2`, `p3`, `p4`, `p5`).
  - Zero-Shot Quantized (`7.92 GiB`): `NLL = 1.3523` (`+0.3165`), `PPL = 3.8662`, `top64_KL = 0.3876`, `2/6` PASS (`p4`, `p5`).
  - **Final `SiliGoedel-V3 + K=1 LoRA` (`8.02 GiB` / `6.80 GiB` GPU):** **`NLL = 1.0595` (`+0.0237`)**, **`PPL = 2.8848` (`+2.39%`)**, **`top64_KL = 0.1549`**, **`3/6` PASS** (`p2`, `p3`, `p4`, bit-consistent on both `96 GiB` Blackwell and local `8 GiB` RTX 3080).

---

## 3. Live Local `8 GiB` RTX 3080 Laptop 3-Pass Cold / Warm / Soaked + NVML Telemetry

Executed under `host_resource_guard.py --min-mem-gib 5 --require-gpu-idle --timeout-seconds 600 --exec` against compiled zero-spill Ampere `sm_86` `libsili_vertical.so` (`<= 48` regs, `LDL=0/STL=0`, synthetic end-to-end FP32 CUDA parity `1.34e-06`; temp build dir `/tmp/siligoedel_build` removed post-run):

| Pass | Cold Load | Peak VRAM (Alloc / Res) | Host RAM (`VmRSS` / `VmHWM`) | Decode Throughput | Avg Power / `J/tok` / `tok/J` / `Wh` (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`) | Peak Temp & Mask |
| :--- | :---: | :---: | :---: | :---: | :--- | :--- |
| **Pass 1 (Cold)** | `2.7805 s` | `7.1961 / 7.2402 GiB` | `1.7405 / 1.7405 GiB` (`+225` `majflt`) | `5.348 tok/s` | `67.54 W` / `31.89 J/tok` / `0.0314 tok/J` / `0.4252 Wh` (`2,229` @ `98.36 Hz`) | `75.0 °C`, `0x404` |
| **Pass 2 (Warm + 3x Det + 6 Lean)** | — | `7.2335 / 7.3008 GiB` | `1.6963 / 1.7420 GiB` | `5.11–5.45 tok/s` | `77.19 W` / `32.45 J/tok` / `0.0308 tok/J` / `3.9576 Wh` (`18,216` @ `98.69 Hz`) | `80.0 °C`, `0x404` |
| **Pass 3 (Soaked, `24,519` bursts)** | — | `7.1961 / 7.3008 GiB` | `1.6381 / 1.7420 GiB` | `5.300 tok/s` | `66.73 W` / `48.24 J/tok` (incl. soak) / `0.0207 tok/J` / `0.6432 Wh` (`3,426` @ `98.72 Hz`) | `76.0 °C`, `0x404` |

- **Determinism:** `3x` Warm greedy token IDs exact (`true`), `3x` Warm + Cold + Soaked first-step FP32 logits SHA-256 identical (`d9b0e2fb3a0d530c35c7c4854bdff184f9b1cd515abd65bba78b0d1a5ebff6ba`).
- **Teardown:** Recorded run left `512 B` (`inv_freq`) before process exit (`nvidia-smi` post-exit `2 MiB / 8192 MiB`, `0` compute apps); `verify_siligoedel_v3.py` updated to clear `self.inv_freq = None` inside `close()` and disclosed transparently in `README.md`.
- **NVML Disclaimer (Verbatim):** *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*

---

## 4. HF Jobs Spend Accounting (`<= $8.00` Cap)

| Job ID | Flavor | Rate | Outcome | Wall Time | Est. Cost |
| :--- | :--- | :---: | :--- | :---: | :---: |
| `ahrazzle/6b13d1275f905d980059e1ed` | `rtx-pro-6000` | `$2.75/hr` | `CANCELED` (early missing-`numpy` catch) | `~1m 25s` | `~$0.07` |
| `ahrazzle/6b13d18b5f905d980059e3ad` | `rtx-pro-6000` | `$2.75/hr` | `COMPLETED` | `11m 46s` | `$0.54` |
| **Total HF Jobs Spend** | — | — | **`0` active jobs; temp staging repo deleted** | `~13m 11s` | **`~$0.61` (`7.6%` of `$8` cap)** |

---

## 5. Fast Hygiene & Integrity Gates + Complete `SHA256SUMS`

- **`3x -I` Bit-Exact Pure-Stdlib Verifier (`verify_siligoedel_v3.py verify`):** `PASS` (`sha256:e4569ff0acf4550e026268557b17b020f866328a52d95f9533bcc6d798583e95`).
- **`publish_hf_artifact.sh` Fail-Closed Gates:** `GATE_ROOT_CONFIG=PASS`, `GATE_LICENSE=PASS`, `GATE_README_FETCH=PASS`, `GATE_NO_PYCACHE=PASS`, `GATE_LEAK_SCAN=PASS`, `GATE_INTERNAL_IDS=PASS` (`15` files), `GATE_SHA256SUMS=PASS`, `GATE_SHA256SUMS_COMPLETE=PASS` (`16` entries), `LIVE_CHECK=PASS`.
- **`aletheia audit-check --safety-scan`:** `10/10` non-binary staging files `PASS` (`0` leaks/secrets/host paths).
- **`apros` External-Writing Gate:** Applied strictly to `README.md` (`composed research prose`, zero generic filler/signposting, exact scope boundaries, zero unrelated biography).

```text
c3cf9e34abf4f9e36c2d72165aa9c132d3e2a725b6c2586aaa3a8af9d7a81041  chat_template.jinja
81333c74233924c69016eade9d356e29e137050c46f6d19221a111fa6c09e179  cloud_build_telemetry.json
420ec5c289e2384744001ecbe9f19175f1269f3b5a63d2df0dca69344dd7e672  config.json
e70c136c1b78ddc1fb0905bac8e733a4dc448d4f852a5dd75143fffc70be550e  generation_config.json
c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4  LICENSE
e70887e499b18054b92047ee6cbd2d275602e61b3a70f0a24adbf13c8e709a83  lora_k1_recovery.safetensors
a9d356d7bdf1ef4949e3e748e95b8e10ad9d4e2e838eddc38a0a7b6b94d1db8d  merges.txt
687a0410bc71c5137c31f38cd90507bd8c44a836fc1aed89f066e46c20793e91  NOTICE_UPSTREAM_LICENSE.txt
75e8c18db9853863aa8222f90f35dc7859026bca35cd7bbbd41297a43acc0b3a  README.md
4d9edee475c0cc301b6620fe5da28a9bc36712043549d2b580fb7b440a0d1c7d  rtx3080_8gb_3pass_nvml.json
a993366057614ce8b18f8d6e96e9f73180bbed08ee0503041b0d927b66d73830  siligoedel_v3.slqw
eddcbc51110b9c7e93625e7f320bd370ae7b7ba0706b084a318b7d8fcc520f91  STAGE1_VERDICT.json
b11349aafa7cdc6a320767cf7ceb29ed82f7eda5d65e8e0819e76f0ce947bf27  tokenizer_config.json
0997f410c57a1f4e53b09e4be8f4a172d90edd9564368fb0847030937229b9f3  tokenizer.json
a52c645eabadb25c04f03d87cc6cca71440200f50ed47e7d949bf827c5a58fd1  verify_siligoedel_v3.py
ce99b4cb2983d118806ce0a8b777a35b093e2000a503ebde25853284c9dfa003  vocab.json
```
