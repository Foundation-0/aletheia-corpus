---
library_name: transformers
license: apache-2.0
pipeline_tag: feature-extraction
language:
  - en
base_model:
  - ahrazzle/Caelis-v1-CayleyMenger-mlabs
tags:
  - caelis
  - hyperspherical
  - faddeev-leverrier
  - cayley-menger
  - su2-cayley
  - gauge-invariance
  - chirality
  - relational-reasoning
  - safetensors
  - custom_code
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/ahrazzle/Caelis-v1-CayleyMenger-mlabs">Parent Checkpoint (Caelis v1)</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/holosphere">GitHub</a> |
  <a href="https://huggingface.co/ahrazzle/Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/ahrazzle/Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs/blob/main/LICENSE">Apache 2.0</a> |
  <b>Parent Lineage</b>: <a href="https://huggingface.co/ahrazzle/Caelis-v1-CayleyMenger-mlabs">ahrazzle/Caelis-v1-CayleyMenger-mlabs</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Caelis v2 (`ahrazzle/Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs`)

## In plain words

Caelis v2 is a small geometry model (241,891 parameters) that takes a cloud of points or a relational graph and turns it into a mathematical summary, an embedding, that a downstream task can classify. It is built directly on Caelis v1: all 174,999 of v1's weights are kept unchanged, and 66,892 new parameters are added behind a gate that stays off unless they help. It removes three limits of v1 at once: the cubic time and memory cost of comparing every triple of points, crashes when a point cloud is degenerate (every point on one line, for example), and blindness to mirror-image (chirality) and 3-body structure. It is for research on geometric and relational benchmarks (the synthetic E1, E2, E3 and E5 suites), not a general language or vision model. It runs on CPU or a single NVIDIA L4 through transformers with trust_remote_code=True, and the checkpoint is about 1 MB. The honest trade-off: on the new chiral E5 benchmark it scores 1.0000 against 0.2500 for v1, lifting the four-task mean from 0.805469 to 0.992969, but at small point counts the full relational mode is slower than v1 (14.85 ms vs 9.29 ms at N = 16).

| Quick read | Result |
| :--- | :--- |
| Parameters | 241,891 (174,999 inherited from v1 plus 66,892 new) |
| Checkpoint size | 1,042,668 bytes |
| Input | Point clouds or relational graphs, turned into embeddings |
| Hardware | CPU or one NVIDIA L4 GPU |
| Scaling at N = 512 | 4.42x faster and 3.62x less peak memory than v1 |
| Linear mode at N = 512 | 56.02x faster, 119.5x less peak memory |
| Numerical stability | 0% failures where Cholesky fails 98% to 100% |
| E5 chiral benchmark | 1.0000 vs 0.2500 for v1 |
| E1 to E3 mean | 0.990625, unchanged from v1 |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **Faddeev-LeVerrier resolvent:** instead of inverting a matrix with Cholesky (which breaks when the matrix is singular), the method reads the answer off polynomial coefficients of a small d x d matrix. It is like solving an equation by factoring a polynomial rather than dividing by something that may be zero.
- **Exact SO(4) chiral volume:** a signed volume built from a small frame of vectors flips sign under a mirror reflection and stays fixed under a rotation, so the model can tell a shape from its mirror image.
- **SU(2) rational Cayley transport:** quaternions (four-number rotations) are updated with a division-only formula that keeps their length exactly one, without sin, cos, exp or sqrt.
- **Schmitt-Cayley hysteresis guard:** a two-threshold switch that engages only when drift is high and releases only when it is clearly low, so the model does not flip back and forth at the boundary (16 flips down to 1).
- **Parity-even ancestry gate:** the new parameters are scaled by a factor computed only from reflection-symmetric features, so adding them cannot break v1's existing behaviour on its benchmarks.

Pairwise inner products and global covariance spectra discard two pieces of geometry at once: third-order relational witnesses and spatial orientation. [`ahrazzle/Caelis-v1-CayleyMenger-mlabs`](https://huggingface.co/ahrazzle/Caelis-v1-CayleyMenger-mlabs) solved the 1-WL 3-body obstruction on relational graphs and radial point clouds (`0.9750` on `E1`, `1.0000` on `E2`, `0.9969` on `E3`), yet two structural limits remained built into its lift and blocks: first, materialising `(B, L, L, L)` spherical Cayley-Menger tensors and running `eigvalsh` on `(L, L)` Gram matrices imposed $O(L^3)$ time and memory alongside singular-matrix fragility; second, restricting inputs to unsigned $O(d)$ invariants left it unable to separate mirror-image $SO(4)$ chiral classes once two-body multisets and Gram eigenvalues were held strictly equal.

**Caelis v2** compounds four exact algebraic operators directly onto [`ahrazzle/Caelis-v1-CayleyMenger-mlabs`](https://huggingface.co/ahrazzle/Caelis-v1-CayleyMenger-mlabs) (`commit 88efa4fa`, `model.safetensors` SHA-256 `21c18a41...cb908169`). All 109 inherited tensors (`174,999` parameters) are transferred verbatim and held frozen (`0.000000` weight drift across all three unified training seeds), while `66,892` newly added zero-gated residual parameters are routed through a strictly $O(d)$- and $S_L$-invariant parity-even residual gate (`v2_gate`). That keeps `v1`'s exact decision manifold on `E1`, `E2`, and `E3` (`0.990625` mean, zero regression) while opening full capacity on the new `E5` 24-cell $S^3$ Ruzsa-Weyl 2-body-blind chiral stress benchmark (`0.2500 -> 1.0000`, `+75.00` percentage points over `v1` zero-shot and `+51.77` points over fine-tuned `v1`).

What changes in this release:

* **Ancestry-Preserving Compounding (`0.000000` Parent Drift)** – Transfers 109/109 keys from [`ahrazzle/Caelis-v1-CayleyMenger-mlabs`](https://huggingface.co/ahrazzle/Caelis-v1-CayleyMenger-mlabs), matches downloaded `v1` identically on `E1` (`0.9750`), `E2` (`1.0000`), and `E3` (`0.9969`) across all 3 seeds (`std = 0.0000`), and reaches **`1.0000 ± 0.0000`** (`640/640`, exact binomial $p = 0.25^{640} \approx 1.48 \times 10^{-386}$) on `E5`, lifting the 4-task OOD mean to **`0.992969`**.
* **Zero-Cholesky Faddeev-LeVerrier $O(N d^2)$ Continuum Resolvent** – Replaces `(B, L, L, L)` triangle tensors and `eigvalsh` with exact polynomial adjugates of the $d \times d$ moment matrix $S = \frac{1}{N} \sum_j u_j u_j^\top$: $\det(I_d + \lambda S)\, u^\top (I_d + \lambda S)^{-1} u = \sum_{m=0}^{d-1} \lambda^m u^\top B_m(S) u$. Achieves **`0%` failure** and `< 2.78e-15` resolvent residual across 200 rank-1, rank-2, duplicate-pair, and $10^{-10}$ near-singular clouds where Cholesky fails **`98%–100%`** of the time, and at `N = 512` on NVIDIA L4 runs **`4.42×` faster (`79.67 ms` vs `352.42 ms`) with `3.62×` lower peak VRAM (`1104.2 MB` vs `3999.9 MB`)** in full relational mode, or **`56.02×` faster (`6.29 ms`) with `119.5×` lower peak VRAM (`33.5 MB`)** in pure $O(N d^2)$ resolvent-only mode (`forward_resolvent_only`).
* **Exact $SO(4)$ Chirality + $SU(2)$ Rational Cayley Transport & Schmitt-Cayley Hysteresis** – Adds $SO(4)$-invariant signed Krylov-Jacobian volume channels (`SO(4)` max logit drift `1.43e-6`, `SO(8)` `9.54e-7`, `v2_gate` exact $O(4)$ mirror invariance `0.0`), $SU(2)$ Euler-4-square rational quaternion transport $q(h, \omega) = (h^2 - \|\omega\|^2, 2h\omega)/(h^2 + \|\omega\|^2)$ with exact $\|\,q\,\|_2 = 1$ conservation (`2.66e-15` error), and a dual-threshold `SchmittCayleyHysteresisGuard` cutting deterministic boundary chatter `16 -> 1` and 100-seed noisy trajectory chatter **`5.99×`** (`13.35 -> 2.23` flips).
* **Quotient-Safe Nulls & Bit-Exact Cold Reload** – Exact 24-permutation $S_4$ OOD null sits at **`0.250000`** on all four tasks (`E1`, `E2`, `E3`, `E5`), 16-seed feature-scrambled OOD nulls sit in `[0.2434, 0.2537]`, and reloading `model.safetensors` (`1,042,668` bytes) through both `CaelisV2Model.from_pretrained` and `AutoModel.from_pretrained(..., trust_remote_code=True)` gives **`0.000000`** max logit and embedding delta.

---

## **Architecture & Mathematical Formulation**

For a unit-normalised point cloud $u_1, \dots, u_N \in \mathbb{S}^{d-1}$ with empirical second-moment operator $S = \frac{1}{N} \sum_{j=1}^N u_j u_j^\top \in \mathbb{R}^{d \times d}$ and pairwise Gram cosines $g_{ij} = \langle u_i, u_j \rangle$:

1. **Zero-Cholesky Faddeev-LeVerrier Resolvent ($O(N d^2)$):**
   Rather than inverting $I_d + \lambda S$ via Cholesky or forming an $N \times N$ eigendecomposition, the characteristic coefficients $e_1, \dots, e_d$ and adjugate polynomials $B_0, \dots, B_{d-1}$ are evaluated directly from $\operatorname{tr}(S^k)$ via Newton-Faddeev recursion:
   $$\det(I_d + \lambda S) = \sum_{k=0}^{d} \lambda^k e_k(S), \qquad \det(I_d + \lambda S)\, u^\top (I_d + \lambda S)^{-1} u = \sum_{m=0}^{d-1} \lambda^m\, u^\top B_m(S)\, u.$$
   Because $\det(I_d + \lambda S) \ge 1$ for every PSD $S \succeq 0$ and $\lambda > 0$, division never crosses zero even when $\operatorname{rank}(S) = 1$ or rows are duplicated verbatim. The 3-body Cayley-Menger contractions push forward identically to $O(L^2 d)$ with zero `(B, L, L, L)` allocation:
   $$\frac{1}{L}\sum_{k=1}^L g_{ij} g_{jk} g_{ki} = g_{ij}\,(u_i^\top S u_j), \qquad \frac{1}{L}\sum_{k=1}^L \det G_{ijk} = 1 - g_{ij}^2 - u_i^\top S u_i - u_j^\top S u_j + 2\, g_{ij}(u_i^\top S u_j).$$

2. **Exact $SO(4)$ Signed Chiral Krylov-Jacobian Volume:**
   Constructing the $S_L$-equivariant, $O(4)$-covariant Krylov moment frame $F_i(u) = [u_i,\, (Su_i),\, (S^2 u_i),\, w_i] \in \mathbb{R}^{4 \times 4}$ (with $w_i$ a nonlinear radial-cube anchor $\frac{1}{L}\sum_k g_{ik}^3 u_k$ so rank does not collapse on symmetric polytopes such as the 24-cell) gives a global pseudoscalar $M(u) = \frac{1}{L}\sum_i u_i^\top \otimes \dots$ satisfying $\det(F(u Q^\top)) = \det(Q)\det(F(u))$. Under $Q \in SO(4)$ ($\det Q = +1$) the invariant is exact; under mirror reflection ($\det Q = -1$) it reverses sign cleanly.

3. **Parity-Even Ancestry Gate & Frozen-Parent Compounding:**
   Every `ahrazzle/Caelis-v1-CayleyMenger-mlabs` parameter (`109` tensors, `174,999` parameters) stays frozen at its published value. Newly added operators — per-block Faddeev-LeVerrier resolvent heads, $SU(2)$ rational Cayley quaternion transport, chorded closing-edge gating, pre-edge-to-node injection, and input/readout adapters — are modulated by a single scalar $g(x) \in (0, 1)$ computed strictly from the parity-even channels (`node_features[..., :10]` and `edge_features`) so $g(X Q^\top) = g(X)$ identically for every $Q \in O(d)$. Functional ancestry distillation (`KL` at $T = 2.0$ strictly on `E1` and `E3` training splits) and exact $O(4)$ reflection symmetrisation on `E2` training batches keep `v1` intact while giving `v2` clean capacity on `E5`.

4. **$SU(2)$ Rational Cayley Transport & Schmitt-Cayley Hysteresis Guard:**
   On each 4-channel quaternion block, $q(h, \omega) = (h^2 - \|\omega\|^2, 2h\omega_1, 2h\omega_2, 2h\omega_3)/(h^2 + \|\omega\|^2)$ maps $\mathbb{R}^3 \to \mathbb{S}^3$ algebraically without `sin`, `cos`, `exp`, or `sqrt`. For sequential frame-locking under drift signal $s_t$, `SchmittCayleyHysteresisGuard` engages at $s_t \ge \theta_{\mathrm{high}} = 0.80$ and releases only when $s_t \le \theta_{\mathrm{low}} = 0.30$, enforcing an exact Lipschitz dwell lower bound $\lceil (\theta_{\mathrm{high}} - \theta_{\mathrm{low}})/d_{\max} \rceil$ (`3` steps at $d_{\max} = 0.20$).

---

## **Head-to-Head Verification Against `ahrazzle/Caelis-v1-CayleyMenger-mlabs`**

All benchmarks below were evaluated on the exact same held-out splits (`data_seed = 202612`) on a single NVIDIA L4 GPU (`24 GB`, PyTorch `2.5.1+cu124`), loading [`ahrazzle/Caelis-v1-CayleyMenger-mlabs`](https://huggingface.co/ahrazzle/Caelis-v1-CayleyMenger-mlabs) directly from Hugging Face Hub (`sha256: 21c18a41...cb908169`). Checkpoint selection across the 3 unified training seeds (`101, 202, 303`) used strictly in-distribution validation (`val_id_mean + 0.25 * val_id_min`, zero OOD peeking).

### **1. Ancestry Compounding (`E1–E3`) & New `E5` Benchmark**

| Task | Description | `ahrazzle/Caelis-v1-CayleyMenger-mlabs` (Downloaded Zero-Shot) | `ahrazzle/Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs` (Unified Flagship, Seed 101) | `Caelis-v2` Unified 3-Seed Mean ± Std | `v2` vs `v1` Delta |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **`E1`** | 4-element magma associativity (OOD relabelled) | `0.9750` (`312/320`) | **`0.9750`** (`312/320`) | `0.9750 ± 0.0000` | `0.00 pp` |
| **`E2`** | 4D point-cloud $O(4)$ + radial power-warp | `1.0000` (`320/320`) | **`1.0000`** (`320/320`) | `1.0000 ± 0.0000` | `0.00 pp` |
| **`E3`** | Directed 3-cycle / transitive closure (OOD) | `0.9969` (`319/320`) | **`0.9969`** (`319/320`) | `0.9969 ± 0.0000` | `0.00 pp` |
| **`E1–E3` Mean** | Parent benchmark suite | `0.990625` | **`0.990625`** | `0.990625 ± 0.0000` | **`0.00 pp` (zero regression)** |
| **`E5`** | 24-cell $S^3$ Ruzsa-Weyl 2-body-blind + $SO(4)$ chiral | `0.2500` (`160/640`) | **`1.0000`** (`640/640`) | **`1.0000 ± 0.0000`** | **`+75.00 pp`** |
| **All-4 Mean** | `E1 + E2 + E3 + E5` | `0.805469` | **`0.992969`** | **`0.992969 ± 0.0000`** | **`+18.75 pp`** |

*Exact binomial p-value for `Caelis-v2` on `E5` (`640/640` vs 4-class chance `0.25`): $0.25^{640} \approx 1.48 \times 10^{-386}$ (`< 1e-300`; Axis-1 3-body `640/640`, $p = 2.19 \times 10^{-193}$; Axis-2 chiral `640/640`, $p = 2.19 \times 10^{-193}$).*

### **2. `E5` 6-Arm Ablation & Null Suite (3 Seeds: `101, 202, 303`)**

The `E5` benchmark constructs 4 classes of 8 unit vectors on $S^3(\mathbb{Q})$ from the 24-cell (`A+, A-, B+, B-`) whose per-node sorted 2-body cosine multisets and exact covariance/Gram spectra ($\operatorname{tr} G^2 = 39/2$, $\operatorname{tr} G^3 = 53$) are provably identical across all 4 classes over exact $\mathbb{Q}$, while the positive-hemisphere 3-body triple sum separates `A` (`49/2`) from `B` (`101/4`, gap `3/4`) and $SO(4)$ orientation separates `+` from `-`:

| Model / Arm (3 Seeds on `E5` OOD, `n = 640`) | 4-Class OOD Acc | Axis-1 (3-Body `A` vs `B`) | Axis-2 (Chiral `+` vs `-`) | Diagnosis |
| :--- | :---: | :---: | :---: | :--- |
| `EuclideanTransformerBaseline` | `0.2526 ± 0.0273` | `0.5312 ± 0.0184` | `0.4802 ± 0.0318` | Chance under $SO(4)$ rotations |
| `TwoBodyGramBaseline` (2-body + Gram spectrum) | `0.2531 ± 0.0044` | `0.4990 ± 0.0015` | `0.5000 ± 0.0000` | Provably blind to both axes |
| `ahrazzle/Caelis-v1-CayleyMenger-mlabs` (Fine-Tuned on `E5`) | `0.4823 ± 0.0078` | `1.0000 ± 0.0000` | `0.4823 ± 0.0078` | Solves 3-body (`1.00`), blind to chirality |
| `Caelis-v2` (`chiral_scale = 0.0` Ablation) | `0.5005 ± 0.0128` | `0.9995 ± 0.0007` | `0.5010 ± 0.0133` | Confirms Axis-2 causal mechanism |
| `Caelis-v2` (Shuffled-Label Train Null) | `0.2979 ± 0.0656` | `0.5568 ± 0.1067` | `0.5698 ± 0.0683` | Collapses toward chance |
| **`Caelis-v2` (Ancestry-Compounded)** | **`1.0000 ± 0.0000`** | **`1.0000 ± 0.0000`** | **`1.0000 ± 0.0000`** | **Separates both axes cleanly** |

### **3. `E4` Quotient-Safe Nulls & Exact $SO(d)$ Invariance**

| Task | 24-Perm $S_4$ Quotient-Safe Null | 16-Seed Feature-Scrambled OOD Null | Held-Out Pred Flip Rate |
| :--- | :---: | :---: | :---: |
| **`E1`** | `0.250000` (`std = 0.2422`) | `0.2537 ± 0.0254` | `0.0000` (`orbit TV 1.03e-8`) |
| **`E2`** | `0.250000` (`std = 0.2500`) | `0.2434 ± 0.0268` | `0.0000` (`orbit TV 6.65e-5`) |
| **`E3`** | `0.250000` (`std = 0.2490`) | `0.2467 ± 0.0249` | `0.0000` (`orbit TV 4.26e-9`) |
| **`E5`** | `0.250000` (`std = 0.2500`) | `0.2516 ± 0.0129` | `0.0000` (fresh $\sigma = 0.024$ twin noise) |

Pure Haar rotation trials (`n = 32`, `seq_len = 12`):
* **$SO(4)$ invariance:** max logit diff `1.43e-6`, max embedding diff `1.02e-7`, max prob TV `3.38e-8`.
* **$SO(8)$ invariance:** max logit diff `9.54e-7`, max embedding diff `8.20e-8`, max prob TV `1.90e-9`.

### **4. Zero-Cholesky Near-Singular Stability (`200` Adversarial Clouds)**

| Singular Regime (`50` Clouds Each, `N = 16, d = 4`) | Cholesky Failure Rate | Faddeev-LeVerrier Failure Rate | Max FL Resolvent Residual | `CaelisV2Model` Outputs All Finite |
| :--- | :---: | :---: | :---: | :---: |
| Rank-1 collinear cloud | `100.0%` | **`0.0%`** | `0.00e+00` | `true` |
| Rank-2 planar cloud | `100.0%` | **`0.0%`** | `4.44e-16` | `true` |
| Duplicate-pair cloud | `100.0%` | **`0.0%`** | `2.00e-15` | `true` |
| Near-singular ($\sigma = 10^{-10}$) | `98.0%` | **`0.0%`** | `2.78e-15` | `true` |

### **5. Large-$N$ GPU Scaling & Schmitt-Cayley Hysteresis (`NVIDIA L4`)**

| $N$ Points | `Caelis-v1` Full ($O(N^3)$) | `Caelis-v2` Relational ($O(N^2 d)$) | `Caelis-v2` Resolvent-Only ($O(N d^2)$) | Speedup (`v2_rel` / `v2_lin`) | VRAM Reduction (`v2_rel` / `v2_lin`) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `16` | `9.29 ms` (`24.5 MB`) | `14.85 ms` (`24.5 MB`) | `6.26 ms` (`23.6 MB`) | `0.63×` / `1.49×` | `1.00×` / `1.04×` |
| `64` | `10.02 ms` (`41.7 MB`) | `15.71 ms` (`39.5 MB`) | `6.34 ms` (`23.8 MB`) | `0.64×` / `1.58×` | `1.06×` / `1.75×` |
| `128` | `13.00 ms` (`112.3 MB`) | `15.27 ms` (`91.3 MB`) | `6.34 ms` (`24.3 MB`) | `0.85×` / `2.05×` | `1.23×` / `4.62×` |
| `256` | `54.83 ms` (`569.0 MB`) | `18.32 ms` (`294.1 MB`) | `6.33 ms` (`26.3 MB`) | `2.99×` / `8.67×` | `1.93×` / `21.67×` |
| **`512`** | **`352.42 ms` (`3999.9 MB`)** | **`79.67 ms` (`1104.2 MB`)** | **`6.29 ms` (`33.5 MB`)** | **`4.42×` / `56.02×`** | **`3.62×` / `119.46×`** |

At small $N \le 128$, the extra `v2` relational blocks (`fl_head`, `su2_cayley`, `v2_gate`) add ~`2–5 ms` of kernel-launch overhead over `v1` in full relational mode; once $N \ge 256$, removing `v1`'s `(B, L, L, L)` materialisation takes over decisively. In `forward_resolvent_only`, latency stays flat at `~6.3 ms` and memory stays near `24–33 MB` across the entire `16..512` range.

**Schmitt-Cayley Hysteresis (`theta_low = 0.30, theta_high = 0.80, h = 5.0`):**
* Deterministic deadband boundary sweep: **`16 -> 1`** flip, exact Lipschitz dwell `3` steps, quaternion norm error `2.66e-15`.
* Noisy trajectories (`100` seeds × `64` steps): mean flips cut from `13.35` to `2.23` (**`5.99×` chatter reduction**).

---

## **Provisional Cloud GPU NVML Telemetry**

Measured on the same NVIDIA L4 instance via real ~50 Hz hardware NVML polling (`pynvml`, `160–161` samples per `~3.2 s` steady-state window, zero synthetic power estimates; see `nvml_telemetry.json`):

| Workload (`NVIDIA L4`) | Avg Power (W) | Poll Rate (Hz) | Energy / Sample (J) | Energy / Tok (J) | Run Energy (Wh) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `caelis_v1_e1_L16` | `72.51` | `49.9` (`160` samp) | `0.003823` | `0.000239` | `0.064573` |
| `caelis_v2_e1_L16` | `72.02` | `49.9` (`160` samp) | `0.004507` | `0.000282` | `0.064100` |
| `caelis_v2_e5_L8` | `71.25` | `49.8` (`160` samp) | `0.001497` | `0.000187` | `0.063604` |
| `caelis_v1_largeN_128` | `69.24` | `49.9` (`160` samp) | `0.730139` | `0.005704` | `0.061656` |
| `caelis_v2_rel_largeN_128` | `71.73` | `49.8` (`161` samp) | `0.314886` | `0.002460` | `0.064377` |
| `caelis_v2_lin_largeN_128` | `46.22` | `50.0` (`160` samp) | `0.018617` | `0.000145` | `0.041122` |

> **Energy Measurement Disclaimer:** Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits). Cloud GPU NVML figures above are board-level provisional measurements (`PUE` excluded) collected without fixed clock locks (`throttle_mask = 4`, GPU temperature `61.2–63.0 °C`).

---

## **Quickstart**

### **Download via Hugging Face CLI**

```bash
hf download ahrazzle/Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs --local-dir ./Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs
cd ./Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs && sha256sum -c SHA256SUMS
```

### **Drop-In `transformers` Usage**

```python
import torch
from transformers import AutoModel

model = AutoModel.from_pretrained("ahrazzle/Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs", trust_remote_code=True).eval()

# 1. Full O(N^2 d) Zero-Cholesky relational + SO(4) chiral forward pass
vectors = torch.randn(4, 16, 4)
with torch.no_grad():
    out = model(input_vectors=vectors)
print("logits:", out.logits.shape, "pooled:", out.pooled_embedding.shape)

# 2. Pure O(N d^2) linear-in-N Faddeev-LeVerrier continuum encoder (handles rank-1 & N=512+)
large_cloud = torch.randn(2, 512, 4)
with torch.no_grad():
    emb = model.forward_resolvent_only(large_cloud)
print("resolvent_only:", emb.shape, "norm:", emb.norm(dim=-1))
```

---

## **Artifacts, Checksums & Reproducibility**

* `model.safetensors`: `1,042,668` bytes (`241,891` parameters, `148` tensors), SHA-256 `486c2ef6aa620b5d5a03dba9c717752b7955257c6d6fc350a90d0efb777c6ac8`.
* `config.json`, `configuration_caelis_v2.py`, `modeling_caelis_v2.py`, `caelis_interpose.py`: self-contained Hugging Face custom model code (`AutoConfig` / `AutoModel`).
* `eval_report.json` & `nvml_telemetry.json`: full machine-readable evaluation logs across all 6 gates, 3-seed unified runs, 6-arm `E5` ablations, `E4` nulls, near-singular stability, large-$N$ L4 scaling, and ~50 Hz NVML polling.
* `SHA256SUMS` & `verification_receipt.json`: cryptographic file digests and outer-seal receipt.
* `LICENSE` & `NOTICE_UPSTREAM_LICENSE.txt`: Apache 2.0 license and explicit attribution to [`ahrazzle/Caelis-v1-CayleyMenger-mlabs`](https://huggingface.co/ahrazzle/Caelis-v1-CayleyMenger-mlabs).
* Full verification scripts, exact-$\mathbb{Q}$ oracles, 36-mutant test suite, and study write-up live in [`Moissanite-Labs/holosphere`](https://github.com/Moissanite-Labs/holosphere) under `studies/Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs-compounding/`.

---

## **Limitations & Scope**

* **Synthetic Geometric & Algebraic Benchmarks:** `E1`, `E2`, `E3`, and `E5` are controlled synthetic stress tests designed to isolate 3-body relational composition, radial power-warps, $O(4)$ vs $SO(4)$ chirality, and near-singular numerical stability. Strong accuracy on these suites does not imply general language or vision capability.
* **4D Exact Adjugate vs Higher-Dimensional Truncation:** In `compute_continuum_node_invariants_v2`, the exact 4-term Faddeev-LeVerrier adjugate $B_0, \dots, B_3$ is exact for all $d \le 4$; for $d > 4$, the node lift falls back to the $O(d^2)$ degree-4 characteristic invariants $(e_1, \dots, e_4)$ paired with a first-order isotropic-anchored resolvent expansion, while the $SO(4)$ chiral determinant is computed on the leading 4D coordinate slice (`d = 4` exact).
* **Small-$N$ Overhead in Full Relational Mode:** For small sets ($N \le 128$), `Caelis-v2` full relational mode is slower than `Caelis-v1` (`14.85 ms` vs `9.29 ms` at `N = 16`) due to the extra per-block `fl_head` and `su2_cayley` kernels; use `forward_resolvent_only` when $O(N d^2)$ throughput is the priority, or full relational mode at $N \ge 256$ where `v2` is both faster and lighter.
* **Uncontrolled Cloud Energy Figures:** NVML measurements were recorded on a single shared cloud NVIDIA L4 without clock locking or facility PUE accounting and should be treated as provisional telemetry rather than controlled hardware efficiency certification.
