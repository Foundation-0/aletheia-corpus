---
license: apache-2.0
library_name: pytorch
pipeline_tag: text-generation
language:
  - en
  - code
tags:
  - holosphere-v4
  - zero-hbm-vocab
  - monarch-fwht
  - a16-blockh4
  - cayley-su2
  - safetensors
  - sm86-cuda
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Holosphere-v4-Monarch2-sm86-15M-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/aletheia-frontier-architectures-geometric-models-6b0780934b8ce0469f85e9b2">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/holosphere">GitHub</a> |
  <a href="https://github.com/Moissanite-Labs/kernels">Kernels</a>
  <br>
  <b>License</b>: Apache 2.0 |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# HoloSphere-V4 Monarch-2 `15M` (`0 B` Stored HBM Input & Output Vocabulary Tables)

## In plain words

HoloSphere-V4 Monarch-2 15M is a small byte-level language model that predicts the next byte of text, with no stored vocabulary tables in GPU memory at all, neither for input nor output. It computes the byte-to-vector mapping on the fly and factors the output projection into two small blocks kept in fast on-chip memory. It follows the HoloSphere-V3 design and trades a little accuracy for a much smaller memory footprint. It is a research checkpoint for efficient inference and hardware verification, not a general assistant. It runs on one consumer GPU, an NVIDIA RTX 3080 Laptop, with only `24.81 MiB` peak allocated VRAM, and a PyTorch reference path exists for portability. The honest trade-off: it reaches `2.7412 BPB` at `T=8192` against `3.5933` for RoPE-nGPT, but that is `+0.1581 BPB` worse than the dense-head HoloSphere-V3.

| Quick read | Result |
| :--- | :--- |
| Size | `15,110,144` parameters |
| Checkpoint | `8,904,848 B` at `4.5 bpw` backbone |
| Vocabulary storage | `0 B` HBM input and `0 B` HBM output tables |
| Hardware | One consumer GPU, NVIDIA RTX 3080 Laptop, `24.81 MiB` peak VRAM |
| Speed | `1,863.17 tok/s` raw, `2,145.83 tok/s` with CUDA Graph |
| Quality at `T=8192` | `2.7412 BPB` against `3.5933` for RoPE-nGPT |
| Cost against V3 | `+0.1581 BPB` at `T=8192` for the smaller head |
| Power | `43.43 W`, `0.02029 J/tok` |
| License | Apache 2.0 |

### What is new here, in simple terms

- **Computed input vocabulary**: the model never stores the 256 byte vectors. It generates them from a fixed Walsh-Hadamard pattern, like writing a word from a rule instead of keeping a dictionary on the desk.
- **Monarch-2 output head in shared memory**: the final projection is split into two small 16x16 blocks held in `16,896 B` of fast on-chip memory instead of a full matrix in GPU memory, so one big multiplication becomes two small ones.
- **Step-0 A16 Block-H4 backbone**: the same 4.5 bits per weight scheme with error correction, applied from the first training step.
- **Verified receipts and rollback**: checkpoint digests are checked in memory before weights are built, and hardware faults are healed in place or rolled back by 16 bytes.

Code and technical detail: [Moissanite-Labs/holosphere](https://github.com/Moissanite-Labs/holosphere) for the architecture and formal proofs.

**HoloSphere-V4 Monarch-2 `15M`** is a `15,110,144`-parameter hyperspherical byte language model featuring **zero stored HBM input vocabulary tables** and **zero stored HBM output vocabulary tables**, paired with Step-0 Extended Hamming `[16, 11, 4]` `A_16 Block-H4` (`4.5 bpw`) backbone weights (`D=512, H=16, L=6, d_ff=800, vocab_size=256, unique_input_vectors=256`).

Key **architectural and systems advances**:

* **`0 B` Stored HBM Input Vocabulary** – Analytical `H_256 x bent4` byte injection scaled by `1/sqrt(32)` ($\mathbf{M}\mathbf{M}^\top = 8\mathbf{I}$) followed by a `2,048`-parameter strictly causal depthwise byte convolution (`kernel = 4`), bounding input IDs fail-closed to `[0, 259]`.
* **`0 B` Stored HBM Output Vocabulary (`16,896 B` CTA-SMEM Head)** – Replaces dense `D x V` logits matrices with a shared-memory-resident `FP16` 2-stage Monarch-`16x16` projection (`8,448` params = `16,896 B`), unit-orthonormal `H_256` ($\pm 1/16$), `512 B` byte-unigram bias, and matrix-free warp-shuffle `FWHT_256 x bent4`.
* **Step-0 `A_16 Block-H4` Backbone & Zero-Spill `sm_86` Head** – Packs all `54` backbone linears (`936,960` blocks, `0` syndrome errors) and executes the Monarch-2 head in `27` registers, `1` hardware CTA barrier resource, `20,480 B` SMEM, `0 B` stack/spills, and `0` `LDL`/`STL`.
* **Single-Pass TOCTOU-Free Receipt Verification & `16 B` Rollback** – `from_pretrained` verifies in-memory SHA-256 digests (`config.json`, `model.safetensors`, `verification_receipt.json`, `ptxas_v4_head_zero_spill_receipt.json`) before weight construction, and live `sm_86` hardware recovers from `16/16` SEC faults (`0.0` drift) and `1/1` DED fault (`64/64` exact tokens via `16 B` `Pi_{t0}`).

## **Models Overview**

| Property | Specification |
| :--- | :--- |
| **Architecture & Scale** | `HoloSphereV4ForCausalLM` (`D=512`, `H=16`, `L=6`, `d_ff=800`, `vocab_size=256`) |
| **Parameters & Vocab Storage** | `15,110,144` total (`0 B` HBM input vocab, `0 B` HBM output vocab, `8,448` `FP16` Monarch-2 head params) |
| **Quantized Backbone** | `54` `A_16 Block-H4` layers (`8,432,640 B`, `936,960` blocks, `0` syndrome errors) |
| **Artifact Footprint** | `8,904,848 B` (`model.safetensors`, `4.5 bpw` backbone) |
| **Verified `model.safetensors` SHA-256** | `aaf36f6772d39a3527055fe66170181cb3826c44246be787d04e23c34b8783d3` |
| **Parity & Decode Speed (`RTX 3080`)** | `64/64` export (`2.861e-6`) & `sm_86` (`1.907e-6`); `1,863.17 tok/s` raw / `2,145.83 tok/s` CUDA-Graph |

## **Benchmark Results & Pareto Evaluations**

Evaluated across `600` training steps (`19,660,800` UTF-8 tokens, `seed=2026`, exact `FP16` head evaluation) on an open-license multi-domain corpus (`wikitext-2-raw-v1`, Python stdlib, SymPy/SciPy/NumPy, and `Apache-2.0`/`MIT` systems code):

| Model (`15M`, `19.66M` Tokens) | HBM Input Vocab (`B`) | HBM Output Vocab (`B`) | `T=512` BPB | `T=2048` (`tail512`) BPB | `T=8192` (`tail1024`) BPB |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `Row0_RoPE_nGPT` (FlashAttn baseline) | `266,240` | `266,240` | `3.7362` | `3.6543` | `3.5933` |
| `HoloSphere-V3` (dense `A_16` head) | `0` | `74,880` (`A_16`) | `2.9011` | `2.9422` | `2.5832` |
| **`HoloSphere-V4` (Monarch-2 + Bias + FWHT)** | **`0`** | **`0`** | **`3.0208`** | **`3.0772`** | **`2.7412`** |

* At `T=8192`, `BF16` head evaluation records `2.7413 BPB` (`1300886/474549`, exact `FP16`-vs-`BF16` diff `6.383e-05 BPB`). Exact rational baselines and deltas are stored in `verification_receipt.json`.
* **Live Fault Recovery (`sm_86`):** `16/16` SEC heal (`0.0` logit drift, `32/32` exact tokens, `512` `.sys` SEC events, `0` DED) and `1/1` DED rollback (`t=40 -> t_0=32` via `16 B` `Pi_{t0}`, `0.0` state drift, `64/64` exact tokens, `64`-epoch latch).

### **Energy Efficiency & Power Profile**

Measured directly on `NVIDIA GeForce RTX 3080 Laptop GPU (GA104M, sm_86)` as sole GPU occupant (`24.81 MiB` peak allocated VRAM, `0` SECDED SEC/DED faults across `936,960` `A_16` blocks) via `100 Hz` NVML INA3221 rail trapezoidal integration and `100 ms nvidia-smi` cross-check:

| Hardware Target | Workload / Regime | Throughput | Avg / Peak Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp / Clock |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `RTX 3080 Laptop GPU` | `B=1` CUDA Graph (`16`-step capture, `12,288` tok) | `2,141.86 tok/s` | **`43.43 W`** (`peak 46.70 W`) | **`0.02029 J/tok`** | **`49.30 tok/J`** | `0.06924 Wh` (`249.27 J`) | `66 °C` / `1710 MHz` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

*(Cross-checks & calibration: `100 ms nvidia-smi` measured `43.299 W` avg; raw `nvmlDeviceGetTotalEnergyConsumption` counter delta measured `47.81 W` / `0.02235 J/tok` / `44.74 tok/J` due to GA104M idle/offset drift; single-laptop operational measurement.)*

## **Getting Started**

Requires Python `>= 3.10`, `torch`, and `safetensors`:

`pip install -U torch safetensors`

```bash
hf download ahrazzle/Holosphere-v4-Monarch2-sm86-15M-mlabs --local-dir ./holosphere-v4-15m
cd ./holosphere-v4-15m
python3 -B run_e2e_inference.py --verify
python3 -B run_e2e_inference.py --weft-rollback-demo
python3 -B run_e2e_inference.py --generate --prompt "def cayley_su2(omega):" --max-new-bytes 32 --backend auto
```

<details>
<summary>HF Hub Cache Symlink Loading & Standalone Kernel Details</summary>

If running directly inside a standard `huggingface_hub` `snapshots/<rev>/` symlink cache (pointing to `../../blobs/<sha>`), pass `--allow-hf-hub-cache-symlinks` (strictly scoped to regular files inside sibling `blobs/`, still rejecting outside-cache symlinks).

Note: `modeling_holosphere_v4.py` caches two non-persistent `256 x 256` `FP32` convenience buffers (`512 KiB` runtime memory) for portable `F.linear` evaluation, whereas the bare-metal `sm_86` head kernel (`kernels/holosphere_v4_monarch2_head_launcher_sm86.cu`) computes `H_256` and `FWHT_256 x bent4` matrix-free via warp shuffles (`0 B` HBM matrix storage).

</details>

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Architecture & Formal Proofs** | **HoloSphere** | `SU(2)` hypersphere transformer, Cayley-Stiefel transport, `0 B` HBM `FWHT_256 x bent4` + Monarch-2 head, & `Lean 4.36.0` proofs | [`Moissanite-Labs/holosphere`](https://github.com/Moissanite-Labs/holosphere) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` PTX/SASS CUDA & Intel `AVX-512` kernels (`A_16` SECDED, fused Monarch-2 head, `.sys` canaries) | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | `[16, 11, 4]` Extended Hamming `A_16` + `Block-H4` lattice quantization & `A16-HF-v1` tooling | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Verified Zero-Spill Compiler** | **HoloEmit** | Formally verified pure-`Init` `Lean 4.36.0` compiler targeting zero-spill `sm_86` & `AVX-512` | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Metrology & Telemetry** | **Moissanite Sense** | Pure-stdlib hardware metrology, governor, contention sentinel, & `.sys` fault-canary telemetry | [`Moissanite-Labs/sense`](https://github.com/Moissanite-Labs/sense) |
| **Bounded Adaptation** | **ML Weft / Weft-Loom** | Deterministic weight-space bounds, `16 B` `Pi_t` digests, & zero-drift `DED` rollback | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Research workbench OS & host hardware exoskeleton | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, mutation auditing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification ([`loom`](https://github.com/siliconcordat/loom) · [`weft`](https://github.com/siliconcordat/weft) · [`warp`](https://github.com/siliconcordat/warp) · [`exo`](https://github.com/siliconcordat/exo) · [`mde`](https://github.com/siliconcordat/mde)) | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Input Basis Size & `256..259` Aliasing** – Because `H_256 x bent4` is a complete `256`-element basis of $\mathbb{R}^{256}$ and `db = d_idx ^ ((lane & 7) << 5)` satisfies `popcount(33 & db) mod 2 == (d_idx >> 5) & 1`, the `sp_flip` term maps input IDs `256` (`BOS`), `257`, `258`, `259` bit-identically onto UTF-8 bytes `33 ('!'), 32 (' '), 35 ('#'), 34 ('"')` across all `512` coordinates; `forward()` rejects out-of-range IDs outside `[0, 259]` fail-closed.
* **Gap vs. Dense-Head `HoloSphere-V3`** – Eliminating the `74,880 B` `A_16` HBM output table (`133,121` dense params -> `8,448` Monarch-2 params) trades `+0.1197 BPB` (`T=512`), `+0.1349 BPB` (`T=2048`), and `+0.1581 BPB` (`T=8192`) relative to dense-head `HoloSphere-V3` (within the `<= 0.25 BPB` target), while outperforming `RoPE-nGPT` by `+0.7154 / +0.5771 / +0.8521 BPB`.
* **Training Regime & Reference CLI Scope** – Trained for `600` steps (`19,660,800` tokens, single seed `2026`) on UTF-8 bytes (`0..255`). `run_e2e_inference.py` executes the portable PyTorch reference runtime and does not JIT-compile `kernels/*.cu`; direct host callers of the standalone `.cu` kernels must supply valid bounded indices (`0..259` / `0..255`). `--weft-rollback-demo` is a portable CPU/PyTorch synthetic smoke test, distinct from the hardware `.sys` canary measurements recorded in `verification_receipt.json`.
* **Telemetry Scope** – `sm_86` decode throughput and NVML energy/power readings (`43.43 W`, `0.02029 J/tok`, `49.30 tok/J`, `66 °C` peak) are single-device uncontrolled-laptop operational measurements, subject to thermal, ambient, fan, and dynamic power-limit variation.

## **Citation**

```bibtex
@misc{moissanitelabs2026holospherev4,
  title={HoloSphere-V4 Monarch-2 15M: Zero Stored HBM Input and Output Vocabulary Hyperspherical Language Model},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Holosphere-v4-Monarch2-sm86-15M-mlabs}}
}
```
