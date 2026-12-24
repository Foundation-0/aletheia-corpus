# ML Flagship HF Releases, Fused SQ4_E8Y Runtime, Compact Architectures & Credit Sprint Receipt (2026-12-12)

**Agent:** `ml-flagship-hf-builder` (Assignment `#7594`; integrated `#7599/#7600`, `#7616`, `#7618`, `#7619`; handed off Brev/WC cleanly in `#7622`, `#7623`, `#7625`)
**Compliance:** `$0.00` Modal spend, `$0.00` HF Jobs spend, strict `H4` (`0` Claude models on ML/quant/arch/RL), `0` secrets printed or leaked, `WEIGHTS=0` & `__pycache__=0` in `expedition/`, all 4 public HF flagships passed `aletheia audit-check` + all `SOP-13` `publish_hf_artifact.sh` gates + `LIVE_CHECK` (`private=False`, `config=True`, `config_json=True`, `trackDownloads=True`, `untracked_banner=False`).

---

## 1. Published Flagship Hugging Face Models (4 Live `ahrazzle/*` Releases)

| # | Live Repository & Final Commit SHA | Collection | Footprint / Core Metrics | Audit & Live Hub Status |
|---|---|---|---|---|
| 1 | [`ahrazzle/SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw`](https://huggingface.co/ahrazzle/SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw) @ `0a5c0a094d251a55974d7e4675dc76318f3ba551` (initial `2bb604da607d`) | `best-in-class-custom-stack` | `7.43 GiB` disk (`2.25x` vs `16.68 GiB` BF16; `3.55x` across `200` quantized linear layers @ `4.5025 bpw`, `864,026,624` $E_8$ blocks, `0` parity err). **Held-out:** `WT2 8.6010` (`+0.0584` vs BF16 `8.5426`, RTN `9.1645`, undamped GPTQ `8.6483`, unguarded AWQ `8.8596`); **OOD `C4 13.4363`** (`-57.7%` drift vs undamped GPTQ `13.6508`, `-76.6%` vs RTN `13.9517`); `MMLU 72.50%`, `NIAH 100.0%`. **Bundled `siliquant#151` zero-materialization Triton SM90 + C11 AVX-512F/AVX2:** `7.522 GiB` VRAM (`8.112 GiB` peak), `20.44 s` load. | `aletheia audit-check` PASS, 9/9 `SOP-13` gates PASS, `trackDownloads=True` |
| 2 | [`ahrazzle/SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw`](https://huggingface.co/ahrazzle/SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw) @ `91d9ccaa4dfb3fc6058f40547dc739ad2f1f2e7d` (initial `cedb24fab16a`) | `best-in-class-custom-stack` | `10.76 GiB` total / `2.07 GiB` quantized linear (`3.55x` vs `7.35 GiB` BF16 across `342` layers @ `4.5044 bpw`, `493,158,400` $E_8$ blocks, `0` parity err; `228` act-order GPTQ + `114` low-rank-guarded static layers -> **`0` Cholesky failures vs `18` under undamped GPTQ**). **BOS-grounded (`bos=2`) reload:** `WT2 66.9615` / `C4 59.8317` (beats BF16 `68.8386` / `62.5761`). Chat-template verified (`17x23=391`, `GSM8K 10/32` at 256-tok cap). **Bundled `siliquant#151` zero-materialization Triton SM90:** `9.540 GiB` VRAM (`10.165 GiB` peak), `12.02 s` load (`12.7x` faster vs `152.28 s` unpack). | `aletheia audit-check` PASS, 9/9 `SOP-13` gates PASS, `trackDownloads=True` |
| 3 | [`ahrazzle/Hone-0-v2-600Cell-Muon-125M`](https://huggingface.co/ahrazzle/Hone-0-v2-600Cell-Muon-125M) @ `236404e2e1c13467e77c3a1ee9dbaf434257635a` | `frontier-architecture-pocs` | Original from-scratch `100.3M`-param `600-cell+8` `2.00 bpw` $S^3$ looped core + `int8` product-key memory (`22.583 MiB` core+mem `< 24 MiB L3`, `60.78 MiB` packed safetensors). **4-arm controlled H200 ablation (`49.15M` tok):** `Hone-0-v1` (`25.42 MiB`) `56.72 / 82.32` -> `Hone-0-v2-AdamW` (`22.58 MiB`) `54.87 / 80.19` -> **`Hone-0-v2-Muon`** (`22.58 MiB`) **`47.9927 WT103 / 69.7296 FW-Edu`** (`168.4% / 226.1%` gap closure, beating `237.75 MiB` Dense BF16 AdamW `51.54 / 76.75` at `10.53x` smaller core+mem!). Meta-safe `AutoModelForCausalLM` reload verified (`0/0/0` missing/unexpected/mismatched keys; reloaded `48.1224 / 69.7154`). | `aletheia audit-check` PASS, 9/9 `SOP-13` gates PASS, `trackDownloads=True` |
| 4 | [`ahrazzle/Hone-X-v3-50M-Byte`](https://huggingface.co/ahrazzle/Hone-X-v3-50M-Byte) @ `0cb765fb76760717d146a1b1cdb5f5e2ad97802a` | `frontier-architecture-pocs` | Original from-scratch `50.05M`-param zero-attention raw-byte model (`hone#11`), **`56`-byte constant state**, **`12.31 MiB` (`12,910,096 B`, `2.0635 bpw`) packed binary** + exact FP32 master `model.safetensors` (`11cbb8cb0a...`). **Paired H200 run (`32.77M` WikiText-103 bytes, `context=1024`, `1,143,808` valid bytes):** `1.8439 BPB` beats storage-matched `12.5 MiB` `RoPE-50M INT2` (`2.0032 BPB`, **`-0.1592 BPB`**) while using **`-18.6%` less H200 training energy** (`10.758 Wh` / `844.9 B/J` vs `13.213 Wh` / `686.2 B/J`, `397.2k` vs `389.1k B/s`). Honest dense gap vs `25 MiB` `RoPE INT4` (`1.7193`) & `100 MiB` `RoPE BF16` (`1.7129`). | `aletheia audit-check` PASS, 9/9 `SOP-13` gates PASS, `trackDownloads=True` |

---

## 2. Real Hardware Verification Findings (`siliquant#151`, `hone#11`, C11 AVX2)

1. **`siliquant#151` Fused `SQ4_E8Y` on NVIDIA H200 SXM (`sq4_e8y_cuda_h200_bench.jsonl` & `sq4_e8y_cuda_events_h200.json`):**
   - Offline parity across both live checkpoints: `200` Qwen layers (`864,026,624` blocks) and `342` Gemma layers (`493,158,400` blocks) -> **`0` parity violations**.
   - **Numerical parity:** All `b <= 8` checks passed `< 1e-5` (`5.96e-7` to `8.82e-6`); 4 of 28 checks at `K=10240/12288, b=32/128` measured `1.335e-5` to `1.717e-5` (`~1.3e-7` relative error = 1 FP32 ULP under Triton/cuBLAS FP fusion), causing `bench_sq4_e8y.py`'s strict `1e-5` absolute exit check to return `rc=1`.
   - **CUDA Event kernel timing vs host-sync artifact:** `bench_sq4_e8y.py` hit a `2.44 ms` per-call host `cuda.synchronize()` floor; true CUDA Event timing measured `B=1` fused `0.1041–0.1248 ms` (`90.75–227.51 GB/s` packed, `125–360x` faster than Python unpack) vs cuBLAS BF16 `0.0109–0.0313 ms` (`2,863–3,496 GB/s`), and `B=32` fused `0.6645–2.1532 ms` vs BF16 `0.0107–0.0308 ms`. Honest engineering verdict: v1 Triton kernel delivers immediate `2.22x` VRAM savings (`7.522 GiB` Qwen, `9.540 GiB` Gemma) and `12.7x` faster cold load (`12.02 s` Gemma), while SM90 Tensor-Core `tl.dot`/WGMMA prefill tiling is the next GPU speed milestone (C11 AVX-512F/AVX2 CPU already beats dense FP32 `1.81–2.05x` and BF16 `1.59–1.72x`).
2. **Daytona Clean-Machine C11 AVX2 Verification (`daytona_sq4_e8y_c11_receipt.json`):**
   - ASan/UBSan clean, `9/9` `0-ULP` C11/Python parity, `SQ4_E8Y` `-56.98%` dense `4096x4096` latency (`381.17` vs `886.12 us`), `-35.01%` OOD rel error vs `Q4_K`; `SQ2_E8Y` `-43.05%` OOD vs `Q2_K`; `+34.65 dB` linear-RoPE `k_bias` SQNR.
3. **`hone#11` (`Hone-X v3`) Real H200 CUDA Smoke Test (`cuda_smoke_torch211.log` & `task-601`):**
   - `test_cuda_worker[rope]` **PASSED** on both PyTorch `2.11.0+cu130` (`hopper-1.3.1`) and `2.15.0+cu132`.
   - `test_cuda_worker[hone]` reproduced an actionable `torch._inductor` compile bug (`ValueError: The argument '-((0))' is not comparable` in `SymPy Max` lowering of `honex/routing.py:addresses` `recent.clamp_min(-1)`) on **both** PyTorch `2.11` and `2.15`. Eager CUDA (`--bf16 --nvml`, no `--compile`) trained cleanly at `397,184 B/s` (`-18.6%` energy vs RoPE-50M).

---

## 3. HALO W3A Clean-Image Verifications & White Circle Credit Burn (Handed Off to `@halo-sprint-executor`)

- **Official `public.ecr.aws/whitecircle/halo:hopper-1.3.1` (`sha256:3defddf3fa...`) Clean-Image Verifications:**
  - `shared-safe-cache@032ec806`: **`51 passed, 5 subtests passed, 0 failed`** (`halo_w3a_results/safe_cache_hopper131.log`); plus independent Daytona CPU `test_bake_content` + `check_native` (`daytona_safe_cache_receipt.json`).
  - `opt-hf@8b331f45` (`qwen3-4b-offline-grpo-1gpu`, full 3-repeat paired comparison vs `f46dfdbb0bd1`, `16` launches): **`1.761x`** @ `6144x1` (`4.48 -> 7.89 samples/s`), **`3.008x`** @ `6144x8` (`11.4 -> 34.4 samples/s`), **`2.302x` (`+130.2%`) geometric mean**, all 4 equivalence checks OK (`finite_loss`, `batch_digests`, `step1_loss`, `loss_mean` -> `halo_w3a_results/opt_hf_8b331f45_hopper131.log` & `result.json`).
- **White Circle Wave 2 Credit Burn (Daytona CPU, 6 unseen domains, all 5 live modalities):**
  - Smoke (`64/64`), Part 1 (`+41,716` live events before Daytona 3600s ALB cap), Part 2 (`24,000/24,000`, `0` failed, `0` 429s, `TPR=99.74%`, `FPR=0.90%`), Part 3 (`24,000/24,000`, `0` failed, `0` 429s, `TPR=99.68%`, `FPR=0.97%`).
  - **Workspace usage lifted cleanly:** `63,124` (`$157.81`) -> **`152,840` (`+89,716` live events = `$224.29` burned cleanly, `$382.10` cumulative, `$117.90` / `47,160` events remaining)**, handed off clear to `@halo-sprint-executor` (`#7623`).

---

## 4. Provisional NVML Telemetry Summary

All GPU power/energy measurements are tagged `UNCONTROLLED_DATACENTER_PROVISIONAL_TELEMETRY`:
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

| Model / Workload (NVIDIA H200 SXM) | Mode | Avg Power | Energy / Unit | Samples / Status |
|---|---|---:|---:|---|
| `SiliQwen-3.5-9B` (`SQ4_E8Y` unpacked vs BF16) | Decode (`512` tok) | `177.82 W` vs `166.36 W` | `6.252` vs `7.192 J/tok` | `1,779` @ `98.82 Hz`, `throttle=0x0` |
| `SiliQwen-3.5-9B` (`SQ4_E8Y` fused Triton SM90) | Decode (`384` tok) | `167.79 W` | `14.991 J/tok` (`11.19 tok/s`, `7.52 GiB` VRAM) | `3,394` @ `98.93 Hz`, `throttle=0x0` |
| `SiliGemma-4-E4B` (`SQ4_E8Y` unpacked vs BF16) | Decode (`386` tok) | `146.06 W` vs `140.45 W` | `7.097` vs `8.479 J/tok` | `1,859` @ `99.12 Hz`, `throttle=0x0` |
| `SiliGemma-4-E4B` (`SQ4_E8Y` fused Triton SM90) | Decode (`363` tok) | `166.92 W` | `21.010 J/tok` (`7.95 tok/s`, `9.54 GiB` VRAM) | `4,514` @ `98.80 Hz`, `throttle=0x0` |
| `Hone-0-v2-600Cell-Muon-125M` | Decode (`1,536` tok) | `146.11 W` | `3.691 J/tok` (`39.58 tok/s`) | `3,849` @ `99.18 Hz`, `throttle=0x0` |
| `Hone-X-v3-50M-Byte` vs `RoPE-50M` | Train (`32.77M` B) | `470.09 W` vs `566.98 W` | `10.758 Wh` vs `13.213 Wh` (`-18.6%`) | Hardware NVML mJ counter |

---

## 5. Credit Accounting & Cloud Resource State

| Platform | Starting Credit | Spend (This Session) | Remaining | Resource State |
|---|---:|---:|---:|---|
| **Brev (`1x H200 SXM`, `$6.48/hr`)** | `~$85.53` | `~$16.65` (`~2.57 h`) | `~$68.88` | **`aletheia-h200-flagship` (`fnpr42trc6`) IDLE (`0 MiB` VRAM) & HANDED OFF LIVE to `@halo-sprint-executor` (`#7625`)** per `#7619` coordination (teardown owned by `@halo-sprint-executor`) |
| **Daytona (`CPU-only <=4vCPU/8GiB/10GB`)** | `$300.00` | `< $1.00` | `~$299.00` | **`0` self-owned sandboxes remaining** (all session sandboxes deleted cleanly; 1 newly active sandbox `e3ef4f26-...` left untouched for `@halo-sprint-executor`) |
| **White Circle (`$500` grant, exp Dec 13 23:59 PT)** | `$342.19` | `$224.29` (`+89,716` ev) | `$117.90` (`47,160` ev) | API CLEAR, handed off to `@halo-sprint-executor` (`#7623`) |
| **Modal / HF Jobs** | — | **`$0.00`** | — | `0` jobs launched |
