---
library_name: transformers
license: apache-2.0
pipeline_tag: feature-extraction
language:
  - en
tags:
  - caelis
  - hyperspherical
  - cayley-menger
  - gauge-invariance
  - relational-reasoning
  - safetensors
  - custom_code
  - lean4
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Caelis-v1-CayleyMenger-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/frontier-architecture-pocs">Collection</a> |
  <a href="https://github.com/Foundation-0/continuum">GitHub</a> |
  <a href="https://huggingface.co/ahrazzle/Caelis-v1-CayleyMenger-mlabs/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/ahrazzle/Caelis-v1-CayleyMenger-mlabs/blob/main/LICENSE">Apache 2.0 (Original From-Scratch Architecture)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Caelis v1 (`ahrazzle/Caelis-v1-CayleyMenger-mlabs`)

## In plain words
Caelis is a 175,000-parameter model for problems where the rule is real but the notation is arbitrary. Standard models can learn the surface form and fail when the same structure is rotated, rescaled, or renamed. Caelis compares three-way relations directly, so it fits structure matching, algebraic rules, and tests of whether a system learned a pattern or only memorized how it was written.

| Quick read | Result |
| :--- | :--- |
| Size | 174,999 parameters (`771,604 B`) |
| What it does | Structure matching and relational reasoning on vectors, graphs and operators |
| Not for | General-purpose text generation |
| Mean held-out (OOD) accuracy | 0.9861 (unified checkpoint 0.9906) |
| Best baseline | 0.3184 (discrete-token transformer) |
| Energy per query | 0.008093 J vs 8.763784 J for a 2B LLM |
| Evaluation hardware | NVIDIA A10 |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **3-body triangle lift:** instead of comparing points two at a time, Caelis looks at triangles of three points together. Two-hop comparisons can be fooled when the same middle point serves two paths, and a triangle sees all three edges at once, like checking that a triangle closes rather than checking each side separately.
- **Cayley-Menger determinant:** this is a classic formula that turns the six pairwise distances of a triangle into an area-like number. It is computed here in factored form, so no giant 5D tensor is ever built.
- **Gauge invariance:** rotations, rescalings and renaming of coordinates should not change the answer. Caelis is built so they do not, and measured drift under 32 random rotations was `1.07e-6` in FP32.
- **Woodbury-Cayley transport:** a cheap way to apply an orthogonal (length-preserving) change to each vector, built from a few small matrices instead of one huge one.
- **Walsh-Hadamard mixing:** a fast, exactly reversible mixing of feature directions, like shuffling a deck in a fixed pattern that can be undone.
- **Machine-checked proofs:** `177/177` theorems in Lean 4.36.0 with empty axiom sets back the invariance and determinant claims, so the core algebra is checked by a proof assistant, not just by tests.


Coordinate representations, discrete radices, and arbitrary basis frames are artifacts of notation rather than properties of the underlying structure; models that bind their features to those artifacts fracture the moment an equivalent problem arrives under a new rotation, scale, or symbol alphabet. **Caelis** (*Cayley + Holosphere-v5-A16-BlockH4-SECDED-mlabs + Caelum*) is a from-scratch hyperspherical relational architecture operating natively on the unit sphere $\mathbb{S}^{d-1}$, coupling exact $SO(d)$- and positive-scale-invariant 3-body Cayley-Menger triangle lifts with skew-symmetric Woodbury-Cayley orthogonal transport and orthonormal Walsh-Hadamard isotropic mixing.

Pairwise relational attention removes coordinate and radix drift, yet it still hits an expressivity wall on 3-body laws such as algebraic associativity $(a * b) * c = a * (b * c)$, because 1-WL message passing cannot conjoin two 2-hop paths through a shared intermediate witness. Caelis resolves that obstruction with three relational triangle stages (`174,999` parameters, `771,604` bytes in `model.safetensors`, zero positional embeddings): a Layer-0 task-agnostic, $S_L$-equivariant existential 2-hop bilinear triangle lift (`tanh(2 * sum_k ...)` over outgoing, shared-source, and shared-target contractions feeding a SwiGLU conjunction stem) followed by two spherical 3-body Cayley-Menger blocks computing exact factored $\det G_{ijk} \ge 0$ and cyclic triple product $p_{ijk} = g_{ij} g_{jk} g_{ki}$ contractions without 5D tensor materialisation.

This release delivers:

* **Exact $SO(d)$ and Positive-Scale Gauge Invariance** – Empirical FP32 max logit drift `1.07e-6` across 32 Haar rotations $Q \in SO(8)$ and multi-decade positive rescalings, `9.15e-9` mean held-out orbit drift (`0.0000` prediction flip rate), backed by `177/177` Pure-`Init` Lean `4.36.0` theorems with literal empty (`[]`) axiom sets and zero external dependencies.
* **3-Body Cayley-Menger Associativity Breakthrough** – Lifts held-out out-of-distribution (OOD) `E1` algebraic associativity accuracy from `0.6104` (pairwise Stage-1 baseline) to **`0.9583`** across 3 seeds (`1.0000` on `E2`, `1.0000` on `E3`, **`0.9861`** overall OOD mean) on NVIDIA A10; the published unified multi-task `model.safetensors` checkpoint reaches **`0.9750`** (`E1`), **`1.0000`** (`E2`), and **`0.9969`** (`E3`) (**`0.9906`** overall OOD mean) from one `174,999`-parameter model.
* **Out-of-Family Baseline Contrast & Real NVML Energy Telemetry** – Measured side-by-side on the same NVIDIA A10 against discrete-token (`B0`, `0.3184`), Euclidean (`B1`, `0.2549`), and `google/gemma-4-E2B-it` BF16 zero-shot (`B2`, `0.2656`) baselines, achieving **`+72.05` percentage points higher OOD accuracy** alongside **`1,082.9x` lower measured energy per query** (`0.008093 J/query` vs `8.763784 J/query`) via real ~49 Hz hardware NVML polling.
* **Drop-In `transformers` & Cross-Domain Structural Matching** – Standard `AutoConfig`/`AutoModel` (`trust_remote_code=True`) and `CaelisModel.from_pretrained("ahrazzle/Caelis-v1-CayleyMenger-mlabs")` over `safetensors`, plus `caelis_interpose.py` for $SO(d)$-invariant cross-domain operator isomorphism scoring with radial pre-norm zero-hit gating.

## **Models Overview**

For unit vectors $u_i, u_j, u_k \in \mathbb{S}^{d-1}$ with pairwise Gram invariants $g_{ij} = \langle u_i, u_j \rangle \in [-1, 1]$, Caelis computes the cyclic triple product $p_{ijk} = g_{ij} g_{jk} g_{ki}$ and the $3 \times 3$ spherical Gram / Cayley-Menger determinant:

$$\det G_{ijk} = 1 + 2 g_{ij} g_{jk} g_{ki} - g_{ij}^2 - g_{jk}^2 - g_{ki}^2 = (1 - g_{ij}^2) + 2 g_{ij} (g_{ik} g_{kj}) - g_{ik}^2 - g_{kj}^2 \ge 0$$

Because every term separates into a product of functions over $(i, j)$, $(i, k)$, and $(k, j)$, the 3-body weighted triangle contraction $\frac{1}{L}\sum_k \det G_{ijk}\,\phi(e_{ik}) \odot \psi(e_{kj})$ executes as four exact batched matrix multiplications with zero 5D tensor allocation. Node representations remain on $\mathbb{S}^{d-1}$ through norm-preserving rank-$4$ skew-symmetric Woodbury-Cayley transport $y = x + \alpha U (I - \tfrac{\alpha}{2} V^T U)^{-1} V^T x$ and orthonormal Walsh-Hadamard mixing $H_d / \sqrt{d}$.

| Property | Specification |
| :--- | :--- |
| **Architecture** | `CaelisModel` (from-scratch original, Apache-2.0) |
| **Dimensions** | `d_model = 64`, `d_edge = 32`, `n_layers = 2` (+ Layer-0 existential 2-hop SwiGLU lift = 3 triangle stages), `n_heads = 4`, `d_ff = 128`, `cayley_rank = 4` |
| **Parameters / Weights** | `174,999` parameters (`0.175M`; `771,604` bytes in `model.safetensors`, zero positional embeddings) |
| **Input Interfaces** | Relational `(node_features: [B, L, 12], edge_features: [B, L, L, 9])` OR raw vectors `input_vectors: [B, L, D]` (auto-lifted via exact $O(D)$ + scale + radial-warp invariants) |
| **Formal Proofs** | Pure-`Init` Lean `4.36.0` (`CaelisCayleyTriangle.lean`: `177/177` literal `[]` zero-axiom theorems, `0` warnings, `leanchecker --fresh RC=0`) |
| **Evaluation Hardware** | Live NVIDIA A10 GPU (35 epochs × 3 seeds `101, 202, 303` per task + 40-epoch unified multi-task checkpoint) |

## **Benchmark Results & Pareto Evaluations**

All tasks enforce strictly disjoint held-out out-of-distribution (OOD) gauge shifts:
- **E1 (Algebraic Law Recovery):** Order-4 magmas (Commutative/Non-Commutative $\times$ Associative/Non-Associative) evaluated on unseen radices `{3, 7, 13}`, disjoint symbol bijections, shuffled triple orderings, and held-out unseen algebraic families.
- **E2 (Geometric Invariants):** 6-point configurations in $\mathbb{R}^4$ under held-out scales $[10^{-3}, 10^{-1}] \cup [10, 10^3]$, Haar $O(4)$ rotations, and nonlinear radial power warps $r \mapsto s\,r^\gamma$.
- **E3 (Signed-Cycle Topology):** Connected 6-node signed graphs under random $S_6$ vertex permutations, odd edge weight distortions, and nonlinear monotone node warps.

| Configuration / Arm | Params | E1 OOD Acc | E2 OOD Acc | E3 OOD Acc | Mean OOD Acc | OOD Orbit Drift (TV) | Pred Flip Rate |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `B0` (Discrete-Token Transformer, 3-seed A10) | `83,460` | `0.2260` | `0.2250` | `0.5042` | `0.3184` | `0.3935` | `0.4507` |
| `B1` (Euclidean Transformer, 3-seed A10) | `76,868` | `0.2594` | `0.2594` | `0.2458` | `0.2549` | `0.3340` | `0.3684` |
| `B2` (`google/gemma-4-E2B-it` BF16 zero-shot, A10) | `~2B` eff. | `0.2656` | `0.2500` | `0.2812` | `0.2656` | `0.1316` | `0.0521` |
| Pairwise Spherical Baseline (Stage-1 CPU ref) | `~85k` | `0.6104` | `1.0000` | `1.0000` | `0.8701` | `0.0012` | `0.0000` |
| **`Caelis-v1` (3-seed per-task mean, NVIDIA A10)** | **`174,999`** | **`0.9583`** | **`1.0000`** | **`1.0000`** | **`0.9861`** | **`9.15e-9`** | **`0.0000`** |
| **`Caelis-v1` Unified Checkpoint (`model.safetensors`)** | **`174,999`** | **`0.9750`** | **`1.0000`** | **`0.9969`** | **`0.9906`** | **`2.36e-9`** | **`0.0000`** |

*(Minimum effective rank `r_eff` across all 9 `Caelis-v1` per-task seeds is `6.08` vs `1.50` for `B0` and `1.20` for `B1`, confirming isotropic hyperspherical representations without dimensional collapse.)*

### **Shuffled-Label Null Control Disclosure (`E4a`)**

To check for label leakage, `Caelis-v1` was trained on uniformly permuted training labels (`torch.randperm`) for each task (single seed `101` per task on NVIDIA A10). Per-task OOD null accuracies were `0.3750` (`E1`), `0.3844` (`E2`), and `0.2562` (`E3`), with a 3-task mean of `0.3385` (`<= 0.35`) and worst-of-3 maximum `0.3844` (`> 0.35`, so the strict worst-of-3 automated flag in `eval_report.json` honestly records `false`). Under an independent CPU shuffle (`n_train = 480`), `E2` null accuracy fell below chance at `0.1083`. Both directions reflect exact gauge-orbit collapse into 4 tight invariant fibers on $\mathbb{S}^{d-1}$: when every sample in a geometric class maps to the same orbit fiber, fitting random shuffled labels assigns each fiber its random training plurality label, yielding a discrete $\tfrac{1}{4}\operatorname{Binomial}(4, \tfrac{1}{4})$ distribution (mean `0.250`, std `0.217`) rather than independent per-sample Bernoulli noise.

### **Cross-Domain Structural Interposition Ablation (`caelis_interpose.py`)**

Evaluated across three verified cross-domain operator pairs (Harrison quadratic middle-temperature curvature $\leftrightarrow$ weight-space quadratic curvature; omnidirectional Moore-Penrose nullspace $\leftrightarrow$ benign-nullspace orthogonal projection; Brocot unimodular $SL(2, \mathbb{Z})$ ratios $\leftrightarrow$ stratified lattice quantization scales) against three non-isomorphic decoys under a random cross-domain orthogonal rotation $Q \in SO(16)$ and scale factor $s = 7.25$, using the published unified `model.safetensors`:

| Matcher | Max $SO(16)$ + Scale Drift | Mean Pos (Rotated) | Mean Neg (Rotated) | Rotated Separation Margin | Perfect Separation |
| :--- | :---: | :---: | :---: | :---: | :---: |
| Euclidean Cosine Baseline | `1.1916` | `-0.1890` | `-0.1187` | `-0.2672` | `False` |
| **`Caelis` 3-Body Cayley Triangle** | **`1.52e-9`** | **`0.9425`** | **`0.7313`** | **`+0.1776`** | **`True`** |

### **Energy Efficiency & Power Profile**

Measured directly via `pynvml` on the same NVIDIA A10 GPU (~49 Hz polling over `> 2.5s` sustained compute windows following explicit CUDA warm-up and `torch.cuda.synchronize()`, `unknown_bits = 0`; `provenance_tag = PROVISIONAL_CLOUD_GPU_NVML`):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Query (`J/query`) | Queries / J | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`°C`) | Samples / Hz |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| NVIDIA A10 (`24 GB`) | **`Caelis-v1` OOD batch (`40,320` q / `645,120` tok)** | `129.87` | **`0.008093`** | **`123.56`** | **`0.000506`** | **`1,977.02`** | `0.09064` | `48.0` | `123` / `48.95 Hz` |
| NVIDIA A10 (`24 GB`) | `google/gemma-4-E2B-it` OOD (`43` q / `14,383` tok) | `148.55` | `8.763784` | `0.1141` | `0.026201` | `38.17` | `0.10468` | `54.0` | `124` / `48.88 Hz` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

Download the full release repository (including root `config.json`, custom modeling modules, `model.safetensors`, `eval_report.json`, `nvml_telemetry.json`, `verification_receipt.json`, and `SHA256SUMS`) and verify checksums offline before execution:

```bash
hf download ahrazzle/Caelis-v1-CayleyMenger-mlabs --local-dir ./Caelis-v1-CayleyMenger-mlabs
cd ./Caelis-v1-CayleyMenger-mlabs
sha256sum -c SHA256SUMS
```

Install dependencies:

```bash
pip install -U torch transformers safetensors numpy
```

Load directly with `transformers` (`AutoModel`, `trust_remote_code=True`):

```python
import torch
from transformers import AutoConfig, AutoModel

config = AutoConfig.from_pretrained("ahrazzle/Caelis-v1-CayleyMenger-mlabs", trust_remote_code=True)
model = AutoModel.from_pretrained("ahrazzle/Caelis-v1-CayleyMenger-mlabs", trust_remote_code=True)
model.eval()

# Raw 3D/8D point or operator vector sets are lifted automatically via exact SO(d)+scale invariants
x = torch.randn(2, 6, 8)
with torch.no_grad():
    out = model(input_vectors=x)
print(out.logits.shape, out.pooled_embedding.shape, float(out.cayley_det_mean))
```

## **Formal Verification & Scope Disclosures**

<details>
<summary>Pure-Init Lean 4.36.0 Theorem Summary (177/177 literal zero-axiom proofs)</summary>

- **File:** `CaelisCayleyTriangle.lean` (zero Mathlib, zero external packages, zero `sorry`, zero `axiom`, `leanchecker --fresh RC=0`).
- **Lagrange & Arbitrary-Dimension Cauchy-Schwarz:** Exact integer Lagrange sum-of-squares identity `lagrange_identity` yielding unconditional `gramDet2_nonneg` and `cauchy_schwarz_int` in any dimension $d$.
- **Exact $O(d)/SO(d)$, Scaled-Orthogonal & Positive-Rescaling Gauge Invariance:** Zero algebraic residual theorems `tripleProd_orth_zero_drift`, `gramDet3_orth_zero_drift`, `gramDet3_positive_rescale_ratio_exact`, `gramDet3_orth_and_rescale_ratio_exact`, and `gramDet3_scaled_orth_ratio_exact`.
- **Unconditional 3x3 Gram PSD Non-Negativity:** Exact Schur-complement factorization `gramDet3_schur_identity` proving `0 <= gramDet3 d u v w` and `0 <= sphereGramDet3 S a b c` in arbitrary dimension $d$.
- **Cayley-Menger Chord & Tetrahedron Identities:** Exact Heron triangle identity `cm3_eq_4_gramDet2_diff` (`cm3_nonneg`), origin-tetrahedron identity `cm4Origin_eq_8_gramDet3`, full $S_3$ symmetry, coplanar zero theorem `gramDet3_coplanar_zero`, and orthogonal triad maximizer `gramDet3_orthogonal_eq_prod`.
- **Constructive 3-Body Associativity Separation:** Exhibits two explicit commutative order-4 Latin-square magmas (`z4Magma` associative vs `nonAssocQuasigroup4` non-associative) with identical 1-hop pairwise degree `4` across all `16 x 9` channels and identical self-match histogram `(1, 3, 3, 3, 6)`, separated cleanly with gap `32` (`64` vs `32`) by the 3-body associativity invariant, plus exact $S_4$ symbol-bijection invariance.

</details>

**Honest Scope & Limitations:**
- `Caelis-v1` is a compact (`174,999`-parameter) geometric relational encoder designed for coordinate-, radix-, and frame-invariant structural reasoning and operator matching; it is not a general-purpose autoregressive text language model.
- Exact $O(d)$ invariance applies to orthogonal transformations of the input vector space (and covariant transformations of card-plus-anchor frames in `caelis_interpose.py`); non-orthogonal shear deformations are outside the $O(d)$ gauge group.
- `B2` (`google/gemma-4-E2B-it`) was evaluated in zero-shot single-digit classification mode without task fine-tuning, contrasting a general-purpose ~2B-effective LLM against a purpose-built `175k`-parameter invariant architecture on extranumeric OOD gauge shifts.

## **Custom Infrastructure Stack & Source Repositories**

| Component | Public Repository | Role |
| :--- | :--- | :--- |
| **Caelis Package & Lean `4.36.0` Theory** | [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) | Python package, 3-body Cayley triangle proofs, and CI verification |
| **Pure-Init Formal Foundations** | [`Foundation-0/ground0`](https://github.com/Foundation-0/ground0) | Zero-axiom Pure-`Init` Lean `4.36.0` mathematical library collection |
| **Hyperspherical Architecture Lineage** | [`Moissanite-Labs/holosphere`](https://github.com/Moissanite-Labs/holosphere) | Unit-hypersphere Cayley-Woodbury & Walsh-Hadamard transport lineage |
