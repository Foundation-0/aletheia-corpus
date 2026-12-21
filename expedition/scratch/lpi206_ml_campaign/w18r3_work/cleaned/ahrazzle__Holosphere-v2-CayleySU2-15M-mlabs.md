---
license: apache-2.0
library_name: pytorch
pipeline_tag: text-generation
language:
  - en
tags:
  - holosphere
  - su2-holonomy
  - cayley
  - byte-level
  - pytorch
  - cuda
  - sm86
  - aletheia
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Holosphere-v2-CayleySU2-15M-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/aletheia-frontier-architectures-geometric-models-6b0780934b8ce0469f85e9b2">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/holosphere">GitHub</a> |
  <a href="https://github.com/Moissanite-Labs/kernels">Kernels</a>
  <br>
  <b>License</b>: Apache 2.0 |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# HoloSphere-V2-CayleySU2-15M

## In plain words

HoloSphere-V2-CayleySU2-15M is a small, from-scratch language model that predicts the next byte of text. Instead of the usual fixed position encodings, it tracks where it is by rotating a unit quaternion (a compact way to describe a 3D rotation) as it reads, so position becomes a running geometric state on a sphere. It is a research checkpoint at `14.98M` parameters, meant for studying long-context behavior and reproducible kernels, not for chat or instruction following. It runs on one consumer GPU, an NVIDIA RTX 3080 Laptop with 8 GiB, and also on CPU through the PyTorch backend. The honest trade-off: it gives the best `4x` context extrapolation at `T=2048` (`2.5697 BPB` against `2.9428` for the RoPE-2D-nGPT baseline), but a plain pre-norm RoPE model is still better in-distribution at `T=512` (`2.5846` against `2.6295` for this checkpoint) and uses less energy.

| Quick read | Result |
| :--- | :--- |
| Size | `14,979,137` parameters (`14.90M` non-embedding) |
| Checkpoint | `59,967,263 B`, `158` FP32 tensors |
| Vocabulary | Raw UTF-8 bytes (`260` tokens including specials) |
| Hardware | One consumer GPU, NVIDIA RTX 3080 Laptop (`8 GiB`) |
| Speed | `180,651.8 tok/s` inference at `T=512` |
| Long-context quality | `2.5697 BPB` at `T=2048` against `2.9428` for RoPE-2D-nGPT |
| In-distribution quality | `2.6295 BPB` at `T=512` against `2.5846` for RoPE-2D-Std (worse) |
| Energy | `0.57368 mJ/tok` gross at `T=512` |
| License | Apache 2.0 |

### What is new here, in simple terms

- **SU(2) holonomy scan**: each byte applies a small rotation, and the running product of those rotations carries position forward, like dead reckoning with a compass instead of reading street signs.
- **Trig-free Cayley map**: turning any vector into a unit quaternion needs only multiplication and division, `(1 - ||w||^2, 2w) / (1 + ||w||^2)`, so the code never calls `sin` or `cos`. Analogy: scaling a stick to length one by dividing by its length, instead of measuring an angle.
- **Zero-spill kernels**: all `27/27` Ampere `sm_86` CUDA/PTX kernels keep intermediates in registers, with no spills to local memory, which is the slow scratch space.
- **Lean-checked algebra**: `36/36` pure-`Init` `Lean 4.36.0` theorems prove the quaternion identities over integer quaternions, so the arithmetic is checked independently of the training code.

Code and technical detail: [Moissanite-Labs/holosphere](https://github.com/Moissanite-Labs/holosphere) for the architecture and formal proofs.

**HoloSphere-V2-CayleySU2-15M** is a from-scratch `14.98M`-parameter (`14.90M` non-embedding) byte-level normalized hypersphere language model (`HoloSphere-V2-CayleySU2-Unlooped`, seed `42`). It drives a data-dependent path-ordered $SU(2) \cong S^3$ holonomy prefix scan via the **trig-free pure-rational Cayley map** $\delta u_t = (1 - \|\omega_t\|^2,\, 2\omega_t) / (1 + \|\omega_t\|^2) \in S^3$ with zero `sin`/`cos` transcendental calls, delivering strong `4x` context-length extrapolation (`2.5697 BPB` at `T=2048`).

Key **architectural and formal advances**:

* **Trig-Free Rational Cayley $SU(2)$ Holonomy** – Replaces transcendental `sin`/`cos` quaternion updates with an exact rational Cayley retraction onto $S^3$, preserving unit norm across long prefix scans.
* **Verified Zero-Spill Kernel Stack** – Backed by `27/27` zero-spill Ampere `sm_86` CUDA/PTX kernels (`0` PTX `ld/st.local`, `0` SASS `LDL`/`STL`) and `24/24` isolated 3-mode CPU parity checks.
* **Formally Checked Algebra (`Lean 4.36.0`)** – Accompanied by `36/36` pure-`Init` `Lean 4.36.0` exact algebraic invariants over integer quaternions `QuatZ` ($\mathbb{Z}$) in [`Moissanite-Labs/holosphere`](https://github.com/Moissanite-Labs/holosphere) (`51/51` in latest `main`).

## **Models Overview**

| Property | Specification |
| :--- | :--- |
| **Architecture** | `HoloSphereTransformer` (`d_model=320`, `n_heads=8`, `n_layers=12`, `base_d_ff=784`, `SLERP` residual) |
| **Tokenization & Vocabulary** | Raw UTF-8 bytes `0..255` + `BOS=256`, `EOS=257`, `PAD=258` (`vocab_size=260`) |
| **Parameters** | `14,979,137` total (`14,895,937` non-embedding, `83,200` embedding; `158` `FP32` tensors) |
| **Artifact Footprint** | `59,967,263 B` (`holosphere_v2_15m_best.pt`) |
| **Verified Checkpoint SHA-256** | `3194cea40c305b47fcf539f58822b3a669c27965f287c1d45429fd960e29adb8` |
| **Training Corpus (Disjoint)** | `2,570,357` UTF-8 bytes train (`505a4b67...`) / `1,662,594` B eval (`522a66e9...`) |

## **Benchmark Results & Pareto Evaluations**

All arms were evaluated on an `NVIDIA GeForce RTX 3080 Laptop GPU (GA104M, 8 GiB, driver 615.78.08)` with isolated hardware telemetry across `3` seeds `{42, 137, 2026}`, rotated per-seed arm order, and `+-0.18%` non-embedding parameter parity (`14.88M-14.92M`). The locked preregistered primary arm `HoloSphere-V2-SU2-Unlooped` passed all three gates (`T=2048` `2.6484 BPB`, `-10.00%` vs `RoPE-2D-nGPT` `p_t=0.00076`; `T=512` `2.6545 BPB`, `p_t=0.00823`), while this exploratory trig-free Cayley checkpoint (`seed 42`) achieved the lowest equal-wall-clock `4x` OOD perplexity (`2.5697` seed-42 / `2.6098` 3-seed mean at `T=2048`).

| Model Arm (`14.88M-14.92M` Non-Emb) | Eq-WC Steps | `T=512` BPB | `T=2048` BPB (`4x` OOD) | `T=2048` vs `RoPE-2D-nGPT` (`p_t`) | Inf `T=512` Gross/Net `mJ/tok` | Inf `T=2048` Gross/Net `mJ/tok` | Gate Outcome |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`HoloSphere-V2-CayleySU2-Unlooped`** *(Exploratory, 3-seed)* | `887.0` | `2.6203` | **`2.6098`** | **`-11.31%`** (`t=-15.43, p=0.00418`) | `0.5733 / 0.4562` (`0.80x` nGPT) | `0.6789 / 0.5361` (`0.84x` nGPT) | **`PASS / PASS / PASS`** |
| **-> This Checkpoint (`seed 42` Best)** | `888` | `2.6295` | **`2.5697`** | `-20.16%` 3-seed vs `RoPE-2D-Std` | `0.5737 / 0.4629` | `0.6927 / 0.5562` | — |
| **`HoloSphere-V2-SU2-Unlooped`** *(Primary Anchor)* | `886.3` | `2.6545` | `2.6484` | **`-10.00%`** (`t=-36.22, p=0.00076`) | `0.5478 / 0.4322` (`0.76x` nGPT) | `0.6701 / 0.5273` (`0.83x` nGPT) | **`PASS / PASS / PASS`** |
| `HoloSphere-V2-Stage1a-Cayley2x2` *(Exploratory)* | `848.3` | `2.6495` | `2.6245` | `-10.81%` (`t=-25.38, p=0.00155`) | `0.5714 / 0.4512` (`0.80x` nGPT) | `0.6897 / 0.5396` (`0.86x` nGPT) | `PASS / PASS / PASS` |
| `HoloSphere-V2-Full-Entity` (`r=3`+MTP8) | `519.3` | `2.7282` | `2.6963` | `-8.38%` (`t=-16.42, p=0.00369`) | `0.9384 / 0.7582` (`1.31x` nGPT) | `1.0936 / 0.8770` (`1.36x` nGPT) | `PASS / PASS / FAIL` |
| `RoPE-2D-nGPT` *(Anchor Baseline)* | `600.0` | `2.7525` | `2.9428` | `0.00%` (anchor) | `0.7178 / 0.5596` (`1.00x`) | `0.8056 / 0.6235` (`1.00x`) | Baseline |
| `RoPE-2D-nGPT+MarkovMTP8` *(Control)* | `572.0` | `2.7388` | `2.9623` | `+0.66%` (rules out MTP-8 confound) | `0.7413 / 0.5824` (`1.03x`) | `0.8448 / 0.6618` (`1.05x`) | Control |
| `RoPE-2D-Std` *(Pre-Norm Baseline)* | `1,173.0` | **`2.5846`** | `3.2687` | `+11.08%` (`4x` blowup) | **`0.4755 / 0.3831`** (`0.66x` nGPT) | **`0.6102 / 0.4867`** (`0.76x` nGPT) | Baseline |

* **Equal-Step (`600` steps) Parity:** `T=2048` `2.7328 BPB` (`-7.14%` vs `RoPE-2D-nGPT` `2.9428`, `t=-21.59, p_t=0.00214`; `seed 42`: `2.7170 BPB`); `T=512` `2.7544 BPB` (`seed 42`: `2.7465 BPB`).

### **Energy Efficiency & Power Profile**

Measured directly via NVML hardware telemetry (`P_idle = 20.01 W`, `0` thermal throttles, `clean_hardware_run=true`) on the RTX 3080 Laptop GPU (`GA104M`):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `RTX 3080 Laptop (GA104M)` | Inference `T=512` (`seed 42`, `180,651.8 tok/s`) | `103.64` | `0.00057368` (`0.57368 mJ/tok` gross; `0.46290 mJ/tok` net) | `1,743.1` gross (`2,160.3` net) | `Not recorded separately` | `NVML verified (candidate receipt)` |
| `RTX 3080 Laptop (GA104M)` | Inference `T=2048` (`seed 42`, `146,567.5 tok/s`) | `101.53` | `0.00069270` (`0.69270 mJ/tok` gross; `0.55615 mJ/tok` net) | `1,443.6` gross (`1,798.1` net) | `Not recorded separately` | `NVML verified (candidate receipt)` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

Install [`Moissanite-Labs/holosphere`](https://github.com/Moissanite-Labs/holosphere) (`torch>=2.3`):

`pip install "git+https://github.com/Moissanite-Labs/holosphere.git"`

Load `holosphere_v2_15m_best.pt` directly into `HoloSphereTransformer` (verified against the training harness to `max_abs_logit_diff = 6.676e-6` and `100%` top-1 match):

```python
import torch
from huggingface_hub import hf_hub_download
from holosphere import HoloSphereConfig, HoloSphereTransformer

ckpt_path = hf_hub_download(
    repo_id="ahrazzle/Holosphere-v2-CayleySU2-15M-mlabs",
    filename="holosphere_v2_15m_best.pt",
)
state_dict = torch.load(ckpt_path, map_location="cpu", weights_only=True)

cfg = HoloSphereConfig(
    arm_name="HoloSphere-V2-CayleySU2-Unlooped",
    vocab_size=260,          # raw UTF-8 bytes 0..255 + BOS=256, EOS=257, PAD=258
    d_model=320,
    n_heads=8,
    n_layers=12,
    base_d_ff=784,
    width_profile="cylinder",
    pos_mode="su2_holonomy",
    su2_map_mode="cayley",
    transport_v=False,
    angle_scale=0.5,
    residual_mode="slerp",
    ngpt_qk_norm=True,
    loop_mode="none",
    use_markov_mtp=False,
    compensate_su2_dff=False,
    backend="torch_cpu",     # or "auto" with Ampere sm_86 kernels built
)
model = HoloSphereTransformer(cfg).eval()
missing, unexpected = model.load_state_dict(state_dict, strict=False)
if unexpected or missing != ["rand_pass_rots"]:
    raise RuntimeError(f"Unexpected state_dict diff: missing={missing}, unexpected={unexpected}")

prompt = b"The holonomy on SU(2) preserves unit norm: "
tokens = torch.tensor([list(prompt)], dtype=torch.long)
with torch.inference_mode():
    logits, _ = model(tokens)
next_byte = int(logits[0, -1, :256].argmax().item())
print("Next predicted UTF-8 byte:", repr(bytes([next_byte])))
```

<details>
<summary>Offline Integrity Verification (`SHA256SUMS` & Bundle Manifest)</summary>

```bash
hf download ahrazzle/Holosphere-v2-CayleySU2-15M-mlabs --local-dir ./holosphere-v2-15m
cd ./holosphere-v2-15m
sha256sum -c SHA256SUMS
```

* `holosphere_v2_15m_best.pt` — `FP32` PyTorch `state_dict` (`158` tensors, `59,967,263` B)
* `config.json` — Architecture, hyperparameter, corpus, and hardware provenance schema
* `candidate_config_and_eval.json` — Training-run evaluation record for `seed 42`
* Disjoint Eval Corpus (`SHA-256: 522a66e9d61918401c10aef0f8619038a75b5cdb4802a391e3d71be03e28132c`): `wikitext2_test` (`1,290,546` B) + `python_code` (`250,282` B) + `json_traces` (`121,766` B).

</details>

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Architecture & Formal Proofs** | **HoloSphere** | $SU(2)$ hypersphere transformer, trig-free Cayley state transport, & pure-`Init` `Lean 4.36.0` invariants | [`Moissanite-Labs/holosphere`](https://github.com/Moissanite-Labs/holosphere) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` PTX/SASS CUDA (`27/27` kernels) & Intel `AVX-512` kernels | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | Companion `[16, 11, 4]` Extended Hamming `A_16` + `Block-H4` lattice quantization | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Verified Zero-Spill Compiler** | **HoloEmit** | Formally verified pure-`Init` `Lean 4.36.0` compiler targeting zero-spill `sm_86` & `AVX-512` | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Metrology & Telemetry** | **Moissanite Sense** | Pure-stdlib hardware physics metrology, governor, & fault-canary telemetry | [`Moissanite-Labs/sense`](https://github.com/Moissanite-Labs/sense) |
| **Bounded Adaptation** | **ML Weft / Weft-Loom** | Deterministic weight-space bounds & zero-drift rollback safeguards | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Research workbench OS & host hardware exoskeleton | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, mutation auditing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification ([`loom`](https://github.com/siliconcordat/loom) · [`weft`](https://github.com/siliconcordat/weft) · [`warp`](https://github.com/siliconcordat/warp) · [`exo`](https://github.com/siliconcordat/exo) · [`mde`](https://github.com/siliconcordat/mde)) | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **In-Distribution vs. Extrapolation Trade-Off** – Pre-Norm `RoPE-2D-Std` (`1,173` equal-wall-clock steps) beats every HoloSphere-V2 arm in-distribution at `T=512` (`2.5846` vs `2.6203 BPB`) and consumes lower absolute energy (`0.4755` / `0.6102 mJ/tok`; `CayleySU2` uses `1.21x` / `1.11x`), before suffering severe `4x` length-extrapolation degradation (`3.2687` vs `2.6098 BPB`).
* **Falsified Non-Abelian Group Word-State Tracking** – In a companion `30`-run word-state tracking study (`6L d=256 H=8`, `5` arms x `2` groups x `3` seeds), full covariant $(Q, K, V)$ transport ranked `#1/5` on $S_3$ OOD (`35.30%` vs `RoPE-2D-nGPT` `19.48%`, `+15.81 pp, p_t=0.00943`) but missed the pre-registered `>= 50.0%` threshold and `+15.0 pp` margin over `QK`-only (`31.06%`, `p_t=0.291`), while $A_5$ OOD remained near `1.67%` chance (`2.42%-2.58%`), consistent with a softmax convex-hull group-closure obstruction.
* **Trig-Free vs. SFU-Free Hardware Precision** – On Ampere `sm_86`, `cayley_su2` eliminates transcendental `MUFU.SIN`/`MUFU.COS` instructions, while rational normalization `1 / (1 + ||w||^2)` and reciprocal square root still lower to `MUFU.RCP`/`MUFU.RSQ`; it is therefore **trig-free**, not SFU-free.
* **Scale & Domain Scope** – Trained at `14.98M` parameters on a `2.57 MB` UTF-8 byte corpus (`n=3` seeds) for reproducible architectural and kernel verification, not general-purpose chat or instruction following.

## **Citation**

```bibtex
@misc{moissanitelabs2026holospherev2,
  title={HoloSphere-V2-CayleySU2-15M: Trig-Free Rational SU(2) Holonomy Hypersphere Language Model},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Holosphere-v2-CayleySU2-15M-mlabs}}
}
```
