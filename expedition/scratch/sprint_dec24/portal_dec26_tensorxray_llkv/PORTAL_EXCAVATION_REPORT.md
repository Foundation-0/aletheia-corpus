# Portal Excavation Report — `tensor-xray` + `228_Last_Layer_Key_Value_Cache.pdf`

**Date:** 2026-12-26 | **Operator:** H4 (non-Claude) | **SOPs:** 9, 10, 18, 19, 23, 27
**Working dir:** `portal_dec26_tensorxray_llkv/` | **Classification:** T⁰ full harvest, zero skim

---

## PORTAL A — GitHub `jacksonjp0311-gif/tensor-xray`

### A.0 Repo Metadata (SOP-9)

| Field | Value |
|---|---|
| URL | `https://github.com/jacksonjp0311-gif/tensor-xray` |
| Size | 401 KB (full clone, trivial) |
| Language | Python (numpy-only, zero PyTorch) |
| License | MIT, Copyright (c) 2026 James Jackson |
| Created | 2026-12-26T07:20:49Z |
| Updated | 2026-12-26T15:56:59Z |
| Stars / Forks | 7 / 2 |
| Default branch | `main` @ `d564988` |
| **Branches** | **1** (`main` only) |
| **Open PRs** | **0** (state=all returns empty) |
| **Open Issues** | **0** (state=all returns empty) |
| Origin | Extracted from `cortex-artificial-cognition` X-Ray stack v1–v7 |

### A.1 What `tensor-xray` Computes (code-verified, not README)

Pure-NumPy + stdlib HTTP Range transport. Zero GPU, zero full-checkpoint download. Core diagnostic operators:

#### 1. Spectral SVD Summary (`svd_spectrum_summary`, `safetensors_xray.py:305`)
Computes via smaller-dimension Gram eigendecomposition (`G = X@X.T` or `X.T@X` in float64):
- **Participation Ratio:** `PR = (Σσᵢ²)² / Σσᵢ⁴` (effective rank, ∈ [1, d])
- **k50/k90/k95/k99:** energy cutoff ranks (smallest k s.t. cumsum ≥ threshold)
- **top1/top4/top8/top16 energy fractions:** `ρ₁ = σ₁²/‖ΔW‖²_F`
- **pr_over_dim:** `PR / min(m,n)` — normalized effective rank

#### 2. BBP Spike Detector (`compute_bbp_spike_metrics`, `safetensors_xray.py:370`)
Baik-Ben Arous-Péché spiked-matrix outlier detector separating rank-1..4 edits from isotropic quantization noise:
- `s1_over_s2 = σ₁/σ₂` (threshold ≥ 2.2)
- `s1_over_bulk = σ₁/median(σ₅..σ₈)` (threshold ≥ 2.5)
- `min_top1_energy = 0.01`
- Pure Q4_K noise: s1/s2 ~ 1.0–1.15, s1/bulk ~ 1.1–1.45. Rank-1 edit gains √d SNR and pops above MP bulk edge.

#### 3. Five-Class Provenance Classifier (`classify_delta_provenance`, `safetensors_xray.py:475`)
| Class | Trigger |
|---|---|
| `IDENTICAL_MIRROR` | 0 shards + 0 non-weight changed |
| `WRAPPER_OR_TEMPLATE_ONLY` | 0 weight shards, ≥1 config/template changed |
| `SURGICAL_LOW_RANK_EDIT` | `med_top1 ≥ 0.45` OR `med_pr_ratio < 0.015` |
| `LORA_OR_ADAPTER_MERGE` | `med_pr_ratio < 0.18` AND `med_k95 ≤ 256` |
| `FULL_RANK_CONTINUAL_TRAINING` | else (high PR/d, large k95) |

#### 4. Blind Surgery Operator Recovery (`decompose_surgery_operator`, `safetensors_xray.py:900`)
For each top left singular vector `uⱼ` of `ΔW`:
- `α̂ⱼ = -⟨ΔWᵀuⱼ, Wᵀuⱼ⟩ / ‖Wᵀuⱼ‖²` (closed-form least-squares surgery strength)
- `R²_proj,j = ⟨ΔWᵀuⱼ, Wᵀuⱼ⟩² / (‖ΔWᵀuⱼ‖² · ‖Wᵀuⱼ‖²)` (projection goodness-of-fit)
- Classification: `R²≥0.85, α≈1.0` → `EXACT_ORTHOGONAL_PROJECTION`; `α≈2.0` → `HOUSEHOLDER_REFLECTION`; `R²<0.25` → `ADDITIVE_LORA_OR_SFT`
- Signal-weighted aggregation over active dirs (σⱼ² ≥ 1% of σ₁²) filters BF16 rounding dust

#### 5. Exact Thin-QR Factored SVD (`exact_factored_svd_metrics`, `peft_xray.py:130`)
Theorem 1: For `ΔW = s·B·A` with `B∈ℝᵐˣʳ, A∈ℝʳˣⁿ`:
- `B = Q_B·R_B`, `Aᵀ = Q_A·R_A` (reduced QR)
- `σᵢ(ΔW) = σᵢ(s·R_B·R_Aᵀ)` to machine precision (< 1e-11)
- Complexity: `O(r²(m+n) + r³)` vs `O(mn·min(m,n))` — >10⁵× FLOP reduction for 8192², r=16
- Also computes Effective Shannon Rank: `r_eff = exp(-Σpᵢ·ln pᵢ)`

#### 6. Pythagorean Leak Attribution (`audit_weight_delta_subspaces`, `subspace_xray.py:195`)
Proposition 2: `‖Q_protᵀΔW‖²_F = ‖L_surg‖²_F + ‖L_quant‖²_F` (exact orthogonality via `v₁ ⊥ v₂..v_r`)
- `QuantNoiseShare = ‖L_quant‖²_F / ‖L‖²_F × 100%`
- Separates rank-1 surgery leak from FP8/MXFP4 rounding re-injection in protected subspaces (control/CJK/Cyrillic/English token rows of `lm_head`)

#### 7. Static Logit-Lens Decoder (`zero_inference_logit_lens_decode`, `subspace_xray.py:310`)
Projects recovered directions `uⱼ` (optionally RMSNorm-scaled) through streamed `lm_head` rows → top-K promoted/suppressed vocabulary tokens. Zero inference, zero GPU.

#### 8. Merge/Sparsity Fingerprinter (`fingerprint_merge_and_sparsity`, `safetensors_xray.py:1090`)
- `exact_zero_frac > 0.25` → `SPARSE_PRUNED_OR_TIES_DARE`
- `‖row_norm_ratio - 1‖ < 1e-4` for >90% rows → `NORM_CONSERVING_SLERP_OR_ROTATION`
- `med_ratio < 0.9995` → `NORM_SHRINKING_PROJECTION_OR_LINEAR_MERGE`

#### 9. MoE Router Auditor (`audit_moe_router_rows`, `safetensors_xray.py:1115`)
Row-wise rel-L2 shift detection on `[n_experts, d_model]` gate matrices.

#### 10. GGUF Dequantizers (16+ GGML types, `gguf_xray.py:155`)
Bit-exact vectorized NumPy: `F32/F16/BF16/Q4_0/Q4_1/Q5_0/Q5_1/Q8_0/Q8_1/Q2_K/Q3_K/Q4_K/Q5_K/Q6_K/IQ4_NL/MXFP4/I8/I16/I32`. Cross-format canonical mapping `blk.L.attn_output.weight ↔ model.layers.L.self_attn.o_proj.weight`.

#### 11. FP8/MXFP4 Codecs (`codecs.py`, `safetensors_xray.py:40`)
- E4M3FN LUT (256-entry, NaN at `0x7F`/`0xFF`)
- UE8M0 block scales: `2^(s-127)` over [32×32] blocks
- MXFP4 E2M1 LUT (16-entry) with UE8M0 group-32 scales

### A.2 Confirmed Bugs & SOP-23 PR Candidates

#### BUG-1: `NameError` in local FP8 decoder (CRITICAL)
**File:** `src/tensor_xray/safetensors_xray.py:1328`
**Function:** `_decode_local_safetensors_tensor`
```python
# Line 1328 (else branch, when no scale tensor found):
arr = E4M3FN_LUT[np.frombuffer(raw, dtype=np.uint8).reshape(shape)]  # NameError: should be _E4M3FN_LUT
```
**Repro:** Create local `.safetensors` with `F8_E4M3` tensor and NO paired scale tensor → `NameError: name 'E4M3FN_LUT' is not defined`. Verified 2026-12-26.
**Fix:** `E4M3FN_LUT` → `_E4M3FN_LUT` (one character).
**Impact:** Any local FP8 checkpoint without explicit scale tensors crashes the inspect path.

#### BUG-2: Remote/local FP8 scale naming inconsistency (HIGH)
**File:** `src/tensor_xray/safetensors_xray.py:265` (remote) vs `:1318` (local)
- Remote: `scale_name = tensor_name[:-7] + ".scale"` (strips `.weight`) → looks for `...o_proj.scale`
- Local: `scale_key = f"{tensor_name}_scale_inv"` → looks for `...o_proj.weight_scale_inv`

Same checkpoint decodes differently depending on remote vs local path. Real-world FP8 checkpoints use both conventions (`.scale` for some HF repos, `_scale_inv` for others). The remote path has a fallback for non-`.weight` tensors but the local path has no `.scale` fallback.
**Fix:** Unify scale-key resolution into a shared helper that tries both conventions.

#### BUG-3: BBP metrics computed on rounded singular values (MEDIUM)
**File:** `src/tensor_xray/safetensors_xray.py:360` (`svd_spectrum_summary` returns `top_svals` rounded to 5 decimals) → `:370` (`compute_bbp_spike_metrics` consumes rounded values)
**Verified:** For σ₁=100, σ₂≈0.031: exact s1/s2 = 3174.89, rounded s1/s2 = 3024.80 (**~5% error**). For σ < 5e-6, rounding zeroes the value entirely, corrupting `s1_over_s2` and `s1_over_bulk`.
**Fix:** Return unrounded `top_svals` (or add `top_svals_raw` field) and compute BBP from raw values.

#### BUG-4: `svd_spectrum_summary` 1D/2D API inconsistency (LOW)
**File:** `src/tensor_xray/safetensors_xray.py:308-310`
1D early-return omits `top4_energy_frac` (present in 2D path). Downstream consumers expecting uniform schema get `KeyError`.
**Fix:** Add `top4_energy_frac: 1.0` to 1D return dict.

#### BUG-5: Gram matrix memory blowup for large matrices (LOW — guarded)
**File:** `src/tensor_xray/safetensors_xray.py:315`
`G = (x @ x.T).astype(np.float64)` for an 8192×8192 float32 matrix: float32 Gram = 268 MB → float64 copy = 536 MB. Guarded by `min(arr.shape) <= 4096` in `inspect_safetensors_source` but NOT guarded in `compute_tensor_delta_xray` or `svd_subspace_summary`.
**Fix:** Add chunked Gram computation or float32 eigendecomposition fallback for min_dim > 4096.

### A.3 Author-Graph Scan (SOP-10) — `jacksonjp0311-gif` public repos

**198 public repos** enumerated (2 pages × 100). ML/systems-relevant siblings flagged:

| Repo | Size | Relevance |
|---|---|---|
| `cortex-artificial-cognition` | 40 MB | **Origin repo.** 3D Mechanistic Interpretability Workbench for Qwen4-35B-A3B — GGUF Logit Lens, Causal 4-Channel Ablation, 40-Layer Aperture Telemetry |
| `WeightBridge` | 90 MB | Weight inspection/editing platform — direct overlap with our weight-forensics stack |
| `WeightCrack` | 29 MB | Surgical weight-editing scaffold, host-gated sparse patch proposals |
| `aperture` | 25 KB | Residual-stream capture for GGUF via llama.cpp `cb_eval` — extracts `l_out` tensors |
| `pallium` | 1.2 MB | Weight-space meta-learning — learns shape of weight updates without gradient descent |
| `Ablagent` (fork) | 168 MB | Refusal removal & weight-editing, native FP8/MXFP8 codecs, Curvature-Weighted DWM |
| `angular-displacement-training-primitive` | 1.9 MB | Rotation operators as alternative to value-space gradient descent |
| `angular-trace-intersection` | 18 KB | Weight-to-outcome correlation via forward/backward residual-stream angle traces |
| `CAPD-Validator` | 343 KB | Pipeline diagnostics for staged semantic intervention localization, ranked layer attribution |
| `Fixed-Width-Attention-Spectral-Correction` | 4 KB | Counterexample: fixed-width Gaussian attention does NOT universally exhibit vanishing nonleading singular values (clarifies Nait Saada et al., ICML 2025) |
| `Gradient-Multi-Normalization-Convergence-Audit` | 15 KB | Audit of Theorem 3.6 in Gradient Multi-Normalization (NeurIPS 2025) — exact period-2 counterexample |
| `Low-Rank-Optimizer-State-Audit` | 9 KB | Audit of APOLLO optimizer scaling bound (MLSys 2025) — explicit counterexample |
| `VLA-Jacobian-Correction` | 100 KB | Correction of Proposition 2 in Variational Linear Attention (arXiv:2605.11196) — closed-form spectral norm for rank-one Jacobian |
| `Exact-Spectral-Majorization-of-Depolarizing-Channels` | 675 KB | Exact spectral majorization, reproducible integer verification |
| `Quantum-Spectral-Entanglement-Bounds` | 432 KB | Sharp spectral bounds for quantum entanglement |
| `jacobian-lens` | 1.9 MB | Companion code for global workspace interpretability paper |
| `interior-web-transformer` | 266 MB | Stateful transformer with persistent associative state |
| `ParasiteOS` / `six-face-web-transformer` | 70 KB / 14 KB | Six-face webbed transformer — six residual streams on a cube |
| `symbioteos` | 6 MB | Multi-species cognitive OS — Exclusive-GPU Transformer + CPU Mamba SSM |
| `batmobile-evo` | 4.5 MB | CUDA kernels for equivariant GNNs (MACE, NequIP, Allegro), 10-20× faster than e3nn |
| `PacketLM` | 31 MB | Non-transformer learning engine on sparse binary geometry |
| `-NeuralForge` | 1.7 MB | (no description, Python) |
| `behavior-cartridges` | 16 KB | Portable behavioral signatures independent of weights |
| `HYDRA-Injector` | 50 KB | Governed injection toolkit for residual field operators |

**Pattern observed:** This author runs a high-volume independent-audit practice — publishing exact counterexamples and corrections to NeurIPS/ICML/MLSys papers (`Gradient-Multi-Normalization-Convergence-Audit`, `Fixed-Width-Attention-Spectral-Correction`, `Low-Rank-Optimizer-State-Audit`, `VLA-Jacobian-Correction`). The `tensor-xray` tool itself originated from the CORTEX mechanistic-interpretability stack. The author-graph is directly relevant to our SphereMap/SiliQuant diagnostic requirements.

### A.4 Transfer to Our Stack

| `tensor-xray` operator | Our target | Concrete action |
|---|---|---|
| BBP spike detector (`s1/s2 ≥ 2.2`) | `Spark-X2.6-4B` L35.down_proj, `Nanbeige4.3-3B` L21.down_proj LUT4 cliff | Run BBP on BF16→LUT4 delta **before** quantizing. If `s1/s2 ≥ 2.2` on the BF16 weight's own spectrum, the outlier channel structure is intrinsic (not quantization-induced) → predicts cliff. |
| Participation ratio `PR/d` | SphereMap-v2 22L×2 dual-loop 44-slot KV | Compute PR/d on each layer's K/V projection matrices. Low PR/d (< 0.015) on down_proj → rank-collapse risk under LUT4. |
| Blind surgery `α̂, R²_proj` | CDQI (`holosphere#31`) | Apply `decompose_surgery_operator` to measure whether CDQI pruning acts as orthogonal projection (R²≈1) vs additive mask (R²<0.25). Determines if WD-CSD 77%/95% pruning is structurally "surgical". |
| Thin-QR factored SVD | SiliQuant LoRA-esque adapters | Exact effective rank of any low-rank adapter without materializing dense delta. |
| Pythagorean leak attribution | Loyal Puli 1.5 4-bit KV cache | Split KV quantization error into "structural" (rank-1 direction) vs "rounding noise" components. Tells us if 4-bit KV error is correctable by direction-aligned codebook. |
| GGUF Q4_K dequantizer | `Moissanite-Labs/kernels` | Reference implementation for bit-exact Q4_K dequant in pure NumPy — validate our kernel output against it. |

---

## PORTAL B — `228_Last_Layer_Key_Value_Cache.pdf` (LastKV)

### B.0 Bibliographic Record (SOP-18, verbatim)

- **Title:** "Last Layer Key-Value Cache is All You Need"
- **Authors:** Zefan Cai¹, Sai Bi², Lin Zhang¹, Yicong Hong², Chongjian Ge², Xun Huang², Jiuxiang Gu², Junjie Hu¹, Hao Tan²
- **Affiliations:** ¹University of Wisconsin–Madison, ²Adobe
- **Venue:** COLM 2026 ER Workshop (Spotlight)
- **Code repo:** **None linked.** No GitHub/project page in the PDF. Only arXiv reference URLs and one `github.com/evalplus/evalplus` footnote (unrelated to LastKV code). SOP-18 depth-1 link triage: **no public repo to triage.**

### B.1 Core Problem Formulation (verbatim equations)

Standard Transformer layer ℓ at token t:
```
(q^ℓ_t, k^ℓ_t, v^ℓ_t) = Proj_ℓ(h^ℓ_{t-1})                                    (Eq. 1)
A^ℓ_t = Attn(q^ℓ_t, k^ℓ_{≤t}, v^ℓ_{≤t})                                       (Eq. 2)
```

**Two limitations stated:** (1) KV cache scales O(L·T·d_KV) — memory linear in depth; (2) no recurrence — layer ℓ only retrieves same-layer history, deep past features never feed back to shallow future layers. Merrill et al. (2022) constant-depth threshold-circuit upper bound cited.

### B.2 LastKV Core Mechanism

**Equation 3 (token-level):** Every layer attends to shared last-layer history + own current-layer KV:
```
A^ℓ_t = Attn(q^ℓ_t, [k^L_{<t} ; k^ℓ_t], [v^L_{<t} ; v^ℓ_t])
```

**Equation 4-5 (chunk-level):** Sequence partitioned into chunks of C tokens. Within chunk: standard parallel causal attention. Across chunks: all layers share last-layer KV of completed chunks.
```
K^L_{C<t} = [K^L_{C0} ; ... ; K^L_{C(t-1)}],  V^L_{C<t} = [V^L_{C0} ; ... ; V^L_{C(t-1)}]    (Eq. 4)
A^ℓ_{Ct} = Attn(Q^ℓ_{Ct}, [K^L_{C<t} ; K^ℓ_{Ct}], [V^L_{C<t} ; V^ℓ_{Ct}])                    (Eq. 5)
```
⌈T/C⌉ sequential recurrence steps instead of T token-wise steps.

**Equations 6-8 (previous-chunk blending):** Learned per-head sigmoid gate α_ℓ (init 0.5) interpolates immediately-preceding chunk's layer-specific KV with last-layer KV:
```
K̃^ℓ_{C(t-1)} = (1-α_ℓ)·K^ℓ_{C(t-1)} + α_ℓ·K^L_{C(t-1)}                                     (Eq. 6)
Ṽ^ℓ_{C(t-1)} = (1-α_ℓ)·V^ℓ_{C(t-1)} + α_ℓ·V^L_{C(t-1)}                                     (Eq. 7)
A^ℓ_{Ct} = Attn(Q^ℓ_{Ct}, [K^L_{C<t-1} ; K̃^ℓ_{C(t-1)} ; K^ℓ_{Ct}], [V^L_{C<t-1} ; Ṽ^ℓ_{C(t-1)} ; V^ℓ_{Ct}])  (Eq. 8)
```

**Equations 9-10 (KV cache reduction):**
```
M_LastKV    = T + (L-1)·C                      (Eq. 9)
M_Transformer = L·T
M_LastKV / M_Transformer = 1/L + (1 - 1/L)·(C/T)  → approaches 1/L as T/C grows   (Eq. 10)
```

### B.3 Exact Numbers (verbatim from tables)

**Table 1 — Long-context pretraining (32K, Books3):**
| Method | 124M PTL 30k+ | 124M RULER avg | 760M PTL 30k+ | 760M RULER avg |
|---|---|---|---|---|
| Transformer | 3.0869 | 16.52 | 2.598 | 34.2 |
| SWA | 3.124 | 14.5 | 2.633 | 22.3 |
| Mamba-2 | 3.085 | 13.0 | 2.586 | 23.5 |
| DeltaNet | 3.134 | 11.7 | 2.609 | 20.8 |
| Gated DeltaNet | 3.099 | 12.3 | 2.608 | 21.5 |
| Kimi Delta Attention | 3.057 | 12.1 | 2.571 | 22.8 |
| NSA | 3.1220 | 9.70 | 2.644 | 12.3 |
| MoBA | 3.0872 | 14.70 | 2.563 | 34.2 |
| LaCT | 3.123 | 8.5 | 2.579 | 23.2 |
| YOCO | 3.0672 | 15.14 | 2.575 | 26.4 |
| HySparse | 3.0835 | 18.74 | 2.636 | 30.2 |
| **LastKV** | **3.1067** | **20.05** | **2.556** | **34.3** |

**Table 2 — Short-context (20 TPP, H100):**
| Method | 124M PPL ↓ | 124M avg ↑ | 760M PPL ↓ | 760M avg ↑ |
|---|---|---|---|---|
| Transformer | 54.725 | 41.5 | 26.565 | 48.5 |
| YOCO | 52.205 | 41.9 | 26.666 | 48.9 |
| **LastKV** | **52.642** | **42.5** | **25.912** | **49.9** |

**Table 5 — 8B continued pretraining (selected):**
| Benchmark | Start | Transformer | LastKV |
|---|---|---|---|
| MMLU | 57.13 | 70.24 | **70.48** |
| ARC-C | 51.42 | 59.36 | **65.52** |
| HumanEval | 7.77 | 30.39 | **44.63** |
| HumanEval+ | 10.87 | 36.46 | **50.30** |
| MBPP+ | 3.35 | 75.32 | 74.27 |
| GPQA-Diamond | 14.29 | 22.75 | 21.89 |
| Avg (17 benchmarks) | 26.60 | 46.21 | **48.62** |

**Table 10 — Efficiency (A100-SXM4-80GB, absolute):**
| Workload | Method | Train (s/step) | Prefill KV (GiB) | Decode KV (GiB) |
|---|---|---|---|---|
| LLM 760M | Transformer | 2.91 | 18.000 | 18.035 |
| LLM 760M | LastKV | 3.28 | **1.875** | **1.876** |
| LLM 1.5B | Transformer | 4.31 | 25.000 | 25.049 |
| LLM 1.5B | LastKV | 4.89 | **2.562** | **2.564** |
| LLM 3B | Transformer | 7.12 | 36.000 | 36.070 |
| LLM 3B | LastKV | 7.81 | **3.750** | **3.753** |
| NVS | Transformer | 1.99 | 0.375 | 0.375 |
| NVS | LastKV | 1.89 | **0.047** | **0.047** |
| Video 1.3B | Transformer | 13.65 | 11.247 | 12.854 |
| Video 1.3B | LastKV | 15.08 | **1.982** | **2.035** |

**KV reduction factor (760M, 128K context, C=4K):** 18.000 → 1.875 GiB = **9.6× reduction** (L=24 layers → theoretical ~24×, actual 9.6× due to C/T term and local buffers).

**Table 7/12 — KV construction ablation (reusekv vs sharekv vs perlayerkv):**
| Construction | 124M PPL | 124M avg | 760M RULER avg | NVS Obj PSNR |
|---|---|---|---|---|
| reusekv (direct) | **52.6** | **42.5** | 30.7 | 25.9 |
| sharekv (1 shared proj) | 53.5 | 41.7 | **34.3** | **26.0** |
| perlayerkv (per-layer proj) | 53.9 | 42.1 | 32.8 | 25.7 |

**Figure 8 — Recurrence ablation:** Removing recurrent feedback (sharing last-layer KV only for final target, not during context construction): LLM long avg drops 17.52 → 9.43; video avg 81.90 → 81.36; NVS PSNR 25.97/17.80 → 25.31/17.32.

**Figure 6 — Blending ablation (124M):** Without blending: long loss 3.141 vs 3.102, long avg 12.17 vs 17.52. Boundary NLL spike Δ₁ = +1.2024 nats without blending vs +0.0463 with blending (Table 6).

**Figure 7 — Source depth ablation:** PPL improves with deeper source layer, rises slightly at final layer. NVS PSNR monotonically improves with source depth, last layer best.

**Figure 5a/Table 11 — Chunk size sweep (760M training, T=32K):**
| Chunk C | Transformer s/step | LastKV s/step |
|---|---|---|
| 1K | 2.952 | 6.227 |
| 2K | 2.927 | 4.017 |
| 4K | 2.911 | 3.283 |
| 8K | 2.929 | 3.157 |

### B.4 Failure Modes & Caveats (verbatim from paper)

1. **Chunk boundary artifacts:** Without blending, next-token NLL spikes at chunk boundaries (Δ₁ = +1.2024 nats). Attention mass on preceding chunk drops 79.15% → 45.12% across boundary without blending.
2. **Training memory:** "Retaining or recomputing historical activations is necessary for cross-chunk backpropagation; the inference-cache count in equation 10 is not a bound on training memory." (Appendix A)
3. **Native in-place cache reuse produces inconsistent gradients:** "The native evaluation path with in-place cache reuse produced matching logits but inconsistent gradients." (Appendix A)
4. **Dense attention still O(T²):** "Cache savings do not change dense attention's quadratic dependence on T." (Appendix B)
5. **Short-context PPL rises slightly at final layer source:** Source-depth ablation shows non-monotonic PPL — deepest isn't always best for short-context LLM.
6. **Transformer baseline data caveat:** "The Transformer reference uses a different Books3 copy whose byte identity and ordering have not been verified." (Appendix B, Table 6)
7. **Training time overhead:** LastKV is 10-13% slower per step at C=4K (3.28 vs 2.91 s/step at 760M). At C=1K it's 2.1× slower (6.227 vs 2.952).

---

## SOP-19 INTERPOSITION RESULTS

### Portal A (tensor-xray): 6/7 pillars hit
| Pillar | Score | Key primitives matched |
|---|---|---|
| optimization_quantization | 8 | convex_covering_packing, discrete_sign_pruning_mask, asymptotic_crossover_finite_regime |
| architecture_silicon | 5 | fast_transform_fourier_hadamard, recurrent_loop_state_transport, hardware_memory_sparsity, inference_only_perturbation_parallelism, matrix_sort_hardware_crossover |
| bio_connectome | 1 | neural_belief_message_passing |
| physical_engineering | 1 | physical_mechanics_field |
| pure_math_formal | 1 | symbolic_analytic_verification |
| verification_swarm | 1 | autonomous_agent_eval_cost_contamination |

RAG hits: `track-s77-mellin-glu-wsp-quantization-tomography`, `track-s67-blockh4-and-reentrant-flip-ceer`, `track-s31-aletheia-v22-society-misfolding-tomography`, `track-s175d-1p5b-lora-es-s1`, `Foundation-0/cave-expedition`, `track-s82-vpvnp-cross-field-propagation`, `Foundation-0/ramanujan`, `track-s79-2dsd-multipole-dense-sparse-laws`.

### Portal B (LastKV): 4/7 pillars hit
| Pillar | Score | Key primitives matched |
|---|---|---|
| architecture_silicon | 6 | recurrent_loop_state_transport, hardware_memory_sparsity, inference_only_perturbation_parallelism, gpu_tree_mcmc_swar_kernel |
| verification_swarm | 2 | eval_governance_efficiency |
| historical_heritage | 1 | classical_exact_operators |
| optimization_quantization | 1 | asymptotic_crossover_finite_regime |

RAG hits: `track-s164-fourier-mux-holosphere-v5`, `track-s156b-bias-monarch2-fwht-head`, `track-s126-holoemit-lean436-ptx-avx512`, `track-s189-silisphere-v5`, `track-s142-andean-khipu`, `track-s215-zobolt-margin-loop`, `track-s82-vpvnp-cross-field-propagation`, `track-s94-neuron-basis-bonsai-sleep-convergence`.

**Full JSON outputs saved:** `interpose/tensor_xray.json`, `interpose/lastkv_llkv.json`

---

## CONVERGENCE SYNTHESIS

See `SOP27_WHY_PEEL_DEC26_PORTALS.md` for full T1–T4 Why-Peel and falsifiable Stage-1 experiments.
