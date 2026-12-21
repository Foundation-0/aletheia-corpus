---
library_name: transformers
license: apache-2.0
license_link: https://huggingface.co/Qwen/Qwen3.5-9B/blob/main/LICENSE
pipeline_tag: text-generation
base_model:
  - Qwen/Qwen3.5-9B
language:
  - en
tags:
  - moissanite-labs
  - pc-wsc
  - e8-lattice
  - sq4-e8y
  - wishart-ridge
  - awq-guard
  - gptq
  - hadamard
  - qwen3_5
  - safetensors
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/quant">Moissanite Quant</a> |
  <a href="https://github.com/Moissanite-Labs/pc-wsc">PC-WSC</a> |
  <a href="https://huggingface.co/Qwen/Qwen3.5-9B/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/Qwen/Qwen3.5-9B/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs

## In plain words

Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs is a compressed copy of Qwen's Qwen3.5-9B, a text generation model that reads a prompt and writes a continuation. It keeps the hybrid architecture (24 linear-attention layers and 8 full-attention layers) and stores 200 of its projection matrices at about 4.5 bits per weight in a custom Gosset lattice format, shrinking the checkpoint from 16.68 GiB in BF16 to 7.43 GiB. It is meant for researchers who want a 9B model in roughly half the memory, on a GPU or a modern CPU. It is not a drop-in for every tool: loading it needs the bundled runtime, since the weights are packed rather than standard BF16. Running the fused Triton path on an H200 used 7.522 GiB of VRAM at 8.112 GiB peak, while a C11 CPU backend is included for AVX-512F and AVX2 machines. The honest trade-off is a small quality cost plus slower GPU throughput: WikiText-2 perplexity is 8.6010 versus 8.5426 for BF16 (+0.0584), out-of-distribution C4 is 13.4363 versus 13.2793, and the v1 Triton kernel reaches 11.19 tok/s until Tensor Core tiling is added.

| Quick read | Result |
| :--- | :--- |
| Base model | `Qwen/Qwen3.5-9B` |
| Format | `SQ4_E8Y`, 144 B per 256 weights |
| Checkpoint size | 7.43 GiB (`7,973,535,744 B`) vs 16.68 GiB BF16 |
| Effective bitrate | 4.5025 bpw |
| WikiText-2 PPL | 8.6010 vs 8.5426 BF16 |
| OOD C4 PPL | 13.4363 vs 13.2793 BF16 |
| MMLU STEM (120) | 72.50% vs 70.83% BF16 |
| Fused runtime VRAM | 7.522 GiB allocated, 8.112 GiB peak |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **Gosset `E_8` lattice:** `E_8` is the densest way to place points in eight dimensions, so rounding a group of eight weights to the nearest legal point wastes less than rounding each weight on its own. It is the 8D analogue of stacking oranges tightly.
- **Register-direct, zero lookup tables:** each 256-weight block is stored as 144 bytes of packed nibbles plus scales, laid out exactly like the familiar `block_q4_K` so the decoder reads bytes straight into registers instead of chasing a lookup table. Fewer memory stalls is why the C11 AVX2 check measured `-56.98%` decode latency on `4096x4096` matrices.
- **Even-sum coset with a parity mask:** only points whose coordinates sum to an even number are legal, and a small coset mask records the offset. A separate check confirmed `0` parity violations across `864,026,624` blocks.
- **Wishart ridge damping:** the calibration matrix is nudged by a small multiple of its average eigenvalue before inversion, which stops near-zero directions from blowing up. It is like adding a little water to a thin sauce so it does not burn.
- **Act-order superblock error feedback:** after quantizing one block, its error is passed to the next block, processed in order of how much each weight matters, then the columns are put back in their original order with no metadata cost.
- **Realised-error AWQ guard:** rather than trusting a proxy, each layer measures the actual output error for several scaling exponents and keeps the best one, and layers with a low-rank calibration matrix take a static guarded path instead.

Code and technical detail: [Moissanite Quant](https://github.com/Moissanite-Labs/quant) and [PC-WSC](https://github.com/Moissanite-Labs/pc-wsc) for the format and the weight-space compiler.


Compressing a hybrid linear-attention and full-attention transformer to four-bit wire budgets usually breaks in two separate places: undamped calibration Hessians amplify out-of-distribution drift on dormant channels, whereas unconstrained salient-channel rescaling can worsen realised layer output error by crushing non-salient coordinates. **Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs** quantises `200` two-dimensional transformer projections of [`Qwen/Qwen3.5-9B`](https://huggingface.co/Qwen/Qwen3.5-9B) (`6,912,212,992` weights) directly from FP32 master tensors into the zero-LUT register-direct Gosset lattice format **`SQ4_E8Y`** (`144` bytes per `256` weights = `4.5000` payload bpw, `4.5025` effective bpw including per-channel inverse scales), packing the full checkpoint to `7.43 GiB` (`7,973,535,744` bytes vs `16.68 GiB` BF16, `2.25x` full-model compression and `3.55x` across quantised linear layers) with **`0` $E_8$ parity violations across all `864,026,624` lattice blocks**.

On strictly disjoint held-out splits on NVIDIA H200, this release outperforms matched four-bit round-to-nearest (`RTN`), undamped GPTQ ($a = 0$), and unguarded AWQ ($\alpha = 0.5$) across both in-domain WikiText-2 (`8.6010` vs `8.5426` BF16, `+0.0584` PPL) and out-of-distribution C4 (`13.4363` vs `13.2793` BF16, cutting OOD degradation by `57.7%` against undamped GPTQ and `76.6%` against RTN) while holding `100.0%` (`9/9`) Needle-in-a-Haystack retrieval and `72.50%` (`87/120`) MMLU STEM accuracy (`70.83%` BF16).

* **Register-Direct Zero-LUT Gosset $E_8$ Packing (`SQ4_E8Y`, `144 B / 256w`)** – Every eight-weight group lies in the even-sum lattice coset $2 E_8 = \{2 n + c \mathbf{1}_8 - 16 \mathbf{1}_8 : n \in \{0,\dots,15\}^8,\; \sum n_k \equiv 0 \pmod 2,\; c \in \{0,1\}\}$, matching `block_q4_K` byte-for-byte (`4 B` FP32 super-scale + `8 B` sub-scales + `4 B` coset mask + `128 B` packed nibbles) with zero lookup-table cache thrashing. Independent C11 AVX2 verification on clean cloud CPU hardware records `-56.98%` decode latency on `4096x4096` dense matrices (`381.17` vs `886.12 us`) and `-35.01%` OOD relative error against `Q4_K` at `0` ULP scalar/SIMD discrepancy.
* **Wishart Ridge Damping & Act-Order Superblock Error Feedback** – Calibration Gram matrices $H = \frac{1}{N} X^\top X$ are collected strictly on disjoint `wikitext-2` training tokens (`96 x 512 = 49,152` tokens) and damped via $H_a = H + 0.15\,\bar{h}\,I$ alongside diagonal micro-ridge $h_{a,j} = (h_j + 0.015\,\bar{h})/1.015$. Superblocks execute blocked Schur-complement Cholesky error feedback in descending diagonal-Hessian order (`act_order`), then restore canonical column order with zero permutation metadata overhead.
* **Realised-Error AWQ Guard & Low-Rank Layer Protection** – Because continuous proxy scaling can worsen realised quantisation error, each layer evaluates realised output MSE $\operatorname{tr}((W - \hat{W}) H_a (W - \hat{W})^\top)$ in the exact non-commuting order $(W D_a) H_8$ across continuous exponents $\alpha \in \{0, 0.125, 0.25, 0.375, 0.5\}$ and exact dyadic power-of-two grids (`147` layers selected $\alpha=0.5$, `51` selected $\alpha=0.375$, `2` selected dyadic $\alpha=0.25$). Layers whose calibration Gram exhibits low effective rank (`eff_rank < 32`, `41/200` layers, minimum `1.60` on early linear-attention output projections) are protected by a static guarded lattice path rather than sequential error feedback, preventing low-rank error amplification.

## **Models Overview**

| Property | Specification |
| :--- | :--- |
| **Base Model** | [`Qwen/Qwen3.5-9B`](https://huggingface.co/Qwen/Qwen3.5-9B) (`32` layers: `24` Gated DeltaNet linear attention + `8` full attention) |
| **Quantisation Format** | `SQ4_E8Y` (`144 B / 256` weights = `4.5000` payload bpw; `4.502503` effective bpw incl. FP16 inverse column scales) |
| **Preconditioning & Damping** | Exact non-commuting `(W D_a) H_8`, Wishart ridge $a_{\mathrm{col}} = 0.015$, $a_{\mathrm{hess}} = 0.15$, `act_order` superblock-256 Cholesky |
| **Quantised Linear Layers** | `200` layers (`6,912,212,992` weights; `864,026,624` Gosset $E_8$ blocks; `0` parity violations) |
| **Untouched BF16 Components** | Embeddings, `lm_head`, RMSNorm weights, convolutional/gate 1D parameters, and biases (`3.80 GiB`) |
| **Checkpoint Footprint** | `7,973,535,744 B` (`7.43 GiB` across `2` safetensors shards, `2.25x` vs `16.68 GiB` BF16) |
| **Max Pack/Unpack Round-Trip Diff** | `0.00390625` (`<= 1/256` from FP16 storage of `col_inv_scale`; `0` $E_8$ parity violations) |

## **Benchmark Results & Pareto Evaluations**

All arms were evaluated on the exact same NVIDIA H200 (`141 GB`) instance using strictly disjoint held-out splits: `wikitext-2-raw-v1` `test` (`64 x 1024 = 65,472` tokens), `allenai/c4` `validation` (`64 x 1024 = 65,472` OOD tokens), `120` held-out `cais/mmlu` STEM questions (`abstract_algebra`, `college_computer_science`, `college_physics`, `machine_learning`), `48` held-out `openai/gsm8k` test problems (`max_new_tokens=192`, greedy), and `9` deterministic Needle-in-a-Haystack retrieval checks (`1024/2048/4096` tokens x `15%/50%/85%` depth).

| Arm (`Qwen/Qwen3.5-9B`, `200` linear layers) | Held-Out WT2 PPL ($\downarrow$) | Held-Out OOD C4 PPL ($\downarrow$) | MMLU-STEM-120 ($\uparrow$) | GSM8K-48 ($\uparrow$)* | NIAH (`1k–4k`) | Notes |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `BF16` Reference | `8.5426` | `13.2793` | `70.83%` (`85/120`) | `6.25%` (`3/48`) | `100.0%` (`9/9`) | `16.68 GiB` full BF16 |
| `RTN-4bit` Group-32 (Naive) | `9.1645` (`+0.6219`) | `13.9517` (`+0.6724`) | `70.00%` (`84/120`) | — | `100.0%` (`9/9`) | Symmetric 4-bit RTN |
| `Unguarded AWQ` ($\alpha=0.5$, no guard) | `8.8596` (`+0.3170`) | `13.7421` (`+0.4628`) | `73.33%` (`88/120`) | — | — | No $E_8$, no $H_8$, no guard |
| `Undamped GPTQ` ($a = 0$) | `8.6483` (`+0.1057`) | `13.6508` (`+0.3715`) | `69.17%` (`83/120`) | — | — | `0` Cholesky failures, `2.36x` higher OOD drift |
| **`Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs`** | **`8.6010` (`+0.0584`)** | **`13.4363` (`+0.1570`)** | **`72.50%` (`87/120`)** | **`8.33%` (`4/48`)** | **`100.0%` (`9/9`)** | **`7.43 GiB` (`159` act-order GPTQ + `41` C2-guarded static)** |

*\*Scope note on GSM8K-48: `Qwen/Qwen3.5-9B` defaults to verbose chain-of-thought reasoning traces; under a fixed `192`-token greedy budget, both BF16 (`3/48`) and the quantised release (`4/48`) truncate on long derivations before emitting the final line, so this column verifies parity under the matched token cap rather than peak unconstrained math accuracy.*

### **Energy Efficiency & Power Profile**

**Provisional Uncontrolled Datacenter Telemetry (Not a Controlled Efficiency Claim)** (`provenance_tag = UNCONTROLLED_DATACENTER_PROVISIONAL_TELEMETRY`, live `~99 Hz` NVML polling over `512` greedy generated tokens across `4` technical prompts; full log in `nvml_telemetry.json`):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`°C`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `NVIDIA H200` (`141 GB`) | `BF16` Reference (`512` gen tok, `2,191` samples @ `98.98 Hz`) | `166.362` | `7.192177` | `0.1390` | `1.022887` | `37.0` | Provisional NVML telemetry (`throttle_mask=0x0`) |
| `NVIDIA H200` (`141 GB`) | `SQ4_E8Y` Unpacked BF16 Runtime (`512` gen tok, `1,779` samples @ `98.82 Hz`) | `177.815` | `6.252087` | `0.1599` | `0.889186` | `39.0` | Provisional NVML telemetry (`throttle_mask=0x0`) |
| `NVIDIA H200` (`141 GB`) | `SQ4_E8Y` Fused Zero-Materialization Triton (`384` gen tok, `3,394` samples @ `98.93 Hz`) | `167.789` | `14.990875` | `0.0667` | `1.599027` | `35.6` | Provisional NVML telemetry (`7.522 GiB` VRAM, `8.112 GiB` peak, `throttle_mask=0x0`) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

### **Bundled Zero-Materialization Runtime (`Triton SM80–90` + `C11 AVX-512F/AVX2`)**

This repository ships the standalone fused runtime bundle (`*_e8y_runtime.py`, `sq4_e8y_triton.py`, `sq4_e8y.c`, `sq4_e8y.h`) that keeps all `200` quantised projections packed in `uint8` and computes the activation preconditioning $(X D_a^{-1}) H_8$ once per forward pass instead of materialising dense BF16 weights (`fused_triton_qwen_verification.json`, `sq4_e8y_cuda_events_h200.json`, `sq4_e8y_cuda_h200_bench.jsonl`):

- **Zero-materialisation GPU footprint & load time (NVIDIA H200, `backend="triton"`):** Loads in `20.44 s` with **`7.522 GiB` VRAM allocated (`8.112 GiB` peak)** vs `16.68 GiB` BF16 (`2.22x` lower VRAM), `0` parity violations, and `0` missing/unexpected keys.
- **Measured H200 CUDA-event kernel latencies:** At `B=1` decode, the v1 register-unpack Triton kernel runs `4096x4096` in `0.1041 ms` (`90.75 GB/s` packed), `12288x4096` in `0.1248 ms` (`226.94 GB/s`), and `4096x12288` in `0.1245 ms` (`227.51 GB/s`), with FP32 max absolute error `5.96e-7` to `8.82e-6` for `b <= 8` (`1.53e-5` to `1.72e-5` at `b=32..128` on `K=12288`, `~1.3e-7` relative error). Because this first-generation Triton kernel does not yet tile onto SM90 Tensor Cores (`tl.dot` / WGMMA), cuBLAS BF16 remains faster per projection (`0.0109–0.0313 ms` at `B=1`; `0.0107–0.0308 ms` vs `0.6645–2.1532 ms` at `B=32`); use `backend="triton"` when VRAM capacity (`< 8.2 GiB`) is the primary constraint, or compile the bundled C11 AVX-512F/AVX2 shared library for CPU serving (`1.81–2.05x` faster than FP32 and `86–124x` faster than Python unpack on 1 thread, `2.43–2.99x` scaling at 4 threads).

```bash
# Optional: compile native C11 AVX-512F/AVX2 backend beside *_e8y_runtime.py for CPU serving
cc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -fopenmp -fPIC -shared sq4_e8y.c -lm -o libsq4e8y.so
```

## **Getting Started**

Download the full repository (including root `config.json`, packed safetensors shards, tokenizer files, runtime verifier, benchmark receipt, and `SHA256SUMS`) and verify every file checksum and $E_8$ lattice parity bit offline before running:

```bash
hf download ahrazzle/Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs --local-dir ./Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs
cd ./Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs
sha256sum -c SHA256SUMS
python3 -B *_e8y_runtime.py verify .
```

Load and run inference in PyTorch + `transformers`:

```python
import torch
from transformers import AutoTokenizer
# The repository ships one *_e8y_runtime.py; import its loader:
from <runtime module> import <e8y loader>

MODEL_DIR = "./Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs"
tokenizer = AutoTokenizer.from_pretrained(MODEL_DIR)
model, info = <e8y loader>(MODEL_DIR, device="cuda", dtype=torch.bfloat16)
print("Verified parity violations:", info["parity_violations"])

inputs = tokenizer(
    "Derive the closed-form solution of ridge regression H_a = X^T X + a I and its eigenvalue shift:",
    return_tensors="pt",
).to("cuda")
with torch.inference_mode():
    out = model.generate(**inputs, max_new_tokens=128, do_sample=False)
print(tokenizer.decode(out[0, inputs["input_ids"].shape[1]:], skip_special_tokens=True))
```

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Lattice Quantisation & ECC** | **Moissanite Quant** | Register-direct `SQ4_E8Y` (`144 B / 256w`) Gosset $E_8$ format & C11 AVX2/AVX-512F oracle | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Weight-Space Compiler** | **PC-WSC** | Wishart ridge damping ($H_a = H + a I$) & low-rank layer protection | [`Moissanite-Labs/pc-wsc`](https://github.com/Moissanite-Labs/pc-wsc) |
| **Exact Quantisation Certificates** | **AWQ & GPTQ Certs** | Realised-error salient scaling guard & damped Cholesky conditioning bounds | [`Moissanite-Labs/awq-salient-channel-scaling-certs`](https://github.com/Moissanite-Labs/awq-salient-channel-scaling-certs) · [`Moissanite-Labs/gptq-hessian-cholesky-quant-certs`](https://github.com/Moissanite-Labs/gptq-hessian-cholesky-quant-certs) |
| **Verification & Audit Harness** | **Aletheia** | Disjoint split verification, checksum sealing, & hygiene scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |

## **Usage, Scope & Honest Limitations**

* **Intended Usage** – Research evaluation of zero-LUT Gosset $E_8$ lattice quantisation, Wishart-damped Hessian error feedback, and realised-error salient-channel guards on hybrid linear/full-attention language models.
* **Fused Runtime Tradeoffs** – The bundled `*_e8y_runtime.py` + `sq4_e8y_triton.py` keeps all `200` quantised projections packed in `7.522 GiB` VRAM (`backend="auto"` / `"triton"` on CUDA SM80+, `backend="cpu"` with `libsq4e8y.so` on AVX-512F/AVX2 CPUs, or `backend="reference"` for bit-exact BF16 unpack parity). While C11 CPU inference already outperforms dense FP32 (`1.81–2.05x`) and BF16 (`1.59–1.72x`), the v1 Triton GPU kernel trades throughput (`11.19 tok/s` end-to-end on H200) for `2.22x` VRAM reduction until Tensor-Core WGMMA prefill tiling is added.
* **Calibration & Evaluation Scope** – Hessians were calibrated on `49,152` `wikitext-2` training tokens. GSM8K-48 scores reflect a `192`-token cap on a thinking-enabled base model and should not be read as unconstrained reasoning ceilings.
* **License Inheritance** – Inherited under the Apache License 2.0 from `Qwen/Qwen3.5-9B`; see `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt`.

## **Citation**

```bibtex
@misc{moissanitelabs2026qwen35e8y,
  title={Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs}}
}
```
