# SOP-27 Retrodictive Why-Peel — DEC-26 Portals

**Portals:** `tensor-xray` (A) + `LastKV` (B)
**Sieve:** T1–T4 False-Bedrock
**Date:** 2026-12-26

---

## T1 — Strip Branding: Raw Mathematical Operators

### Portal A (tensor-xray) → raw operators

| Branded term | Raw operator |
|---|---|
| "Spectral provenance fingerprint" | Eigendecomposition of Gram matrix `G = ΔW·ΔWᵀ`; participation ratio `PR = (Σλᵢ)²/Σλᵢ²` where `λᵢ = σᵢ²` |
| "Blind surgery recovery" | Least-squares regression of `ΔWᵀuⱼ` onto `Wᵀuⱼ`: `α̂ = -⟨y,x⟩/‖x‖²` |
| "BBP spike detection" | Ratio test `σ₁/σ₂ ≥ τ` against Marchenko-Pastur bulk edge |
| "Pythagorean leak attribution" | Orthogonal projection onto subspace `Q`: `‖QᵀΔW‖² = ‖Qᵀ(σ₁u₁v₁ᵀ)‖² + ‖Qᵀ(ΔW - σ₁u₁v₁ᵀ)‖²` (exact by SVD orthogonality) |
| "Thin-QR factored SVD" | `σᵢ(sBA) = σᵢ(s·R_B·R_Aᵀ)` where `B=Q_BR_B, Aᵀ=Q_AR_A` — singular value invariance under orthogonal multiplication |
| "Static logit lens" | Linear functional `z = W_lm·ũ` — inner product of direction with unembedding rows |
| "Cross-format diff" | Canonical tensor-name isomorphism + dequantization to common float32 space, then `‖W₁-W₂‖_F` |

### Portal B (LastKV) → raw operators

| Branded term | Raw operator |
|---|---|
| "Last-layer KV cache sharing" | Replace per-layer key/value sets `{K^ℓ, V^ℓ}ⁿᴸ₌₁` with single shared set `{K^L, V^L}` broadcast to all layers |
| "Recurrence across depth and time" | Feedback loop: output of layer L at chunk t becomes input context for all layers at chunk t+1 — a depth-unrolled recurrent state transition |
| "Previous-chunk blending" | Convex combination `K̃ = (1-α)K^ℓ + αK^L` with learned gate α — interpolation between layer-specific and shared representations |
| "Chunk-parallel processing" | Block-sequential recurrence: `⌈T/C⌉` sequential steps, each step internally parallel — tradeoff between parallelism and recurrence depth |
| "KV cache reduction 1/L" | Memory complexity reduction from `O(L·T·d)` to `O(T·d + L·C·d)` — sharing reduces depth factor |

---

## T2 — What is the TRUE structural invariant?

### Portal A: The invariant is **singular-value energy concentration**

Every `tensor-xray` diagnostic reduces to one question: **how is the energy of `ΔW` distributed across its singular directions?**

- Rank-1 surgery → energy concentrated in σ₁ (PR≈1, top1≈1.0)
- LoRA merge → energy in few directions (PR≈r, top1 moderate)
- Full-rank training → energy spread (PR≈d, top1≈1/d)
- Quantization noise → energy spread isotropically (PR high, top1 low, but s1/s2≈1.0 flat MP tail)

The BBP detector adds a second invariant: **is σ₁ separated from the bulk?** A rank-1 signal pops above the Marchenko-Pastur edge; isotropic noise does not. This is the *same* mathematical structure as random matrix theory's spiked covariance model.

**Does this predict our L35.down_proj / L21.down_proj LUT4 cliff BEFORE quantizing?**

**Yes, conditionally.** The BBP framework says: if the BF16 weight matrix `W` itself has a spiked spectrum (σ₁/σ₂ ≥ 2.2, top1_energy ≥ 0.01), then quantization to 4 bits will disproportionately destroy the spike direction because:
1. The spike direction has the largest dynamic range → largest quantization error in absolute terms
2. 4-bit LUT quantization allocates codebook points by density, not by singular-value importance
3. The outlier channel structure (high-kurtosis channels in down_proj) manifests as spectral spikes

**Falsifiable prediction:** Run `svd_spectrum_summary` + `compute_bbp_spike_metrics` on the BF16 `L35.down_proj.weight` of Spark-X2.6-4B and `L21.down_proj.weight` of Nanbeige4.3-3B. If `s1_over_s2 ≥ 2.2` or `top1_energy_frac ≥ 0.01`, the LUT4 cliff is predicted. If both are below threshold, the cliff is quantization-induced (not intrinsic), and a different intervention (outlier-aware codebook) is needed.

### Portal B: The invariant is **sufficient statistic for future computation**

LastKV's claim is that the last-layer KV `(K^L, V^L)` is a **sufficient statistic** of the entire preceding computation for the purpose of future token generation. The paper's evidence:

1. **Empirical sufficiency:** LastKV matches/beats Transformer across LM, state tracking, NVS, video — the last-layer KV preserves task-relevant information.
2. **Gradient connectivity:** VJP probes show future losses backpropagate through shared last-layer KV into earlier computation (BPTT-like credit assignment across time AND depth).
3. **Recurrence ablation:** Removing recurrent feedback (but keeping last-layer KV for final target) drops LLM long avg from 17.52 → 9.43 — the *recurrent use* of the shared state matters, not just its existence.

**Where does it break?**

| Failure mode | Mechanism | Our relevance |
|---|---|---|
| **Needle-in-a-haystack** | Last-layer KV may not preserve low-layer positional/lexical detail needed for exact retrieval | RULER 4K: LastKV 26.99 vs Transformer 23.82 (124M) — LastKV actually *better*; but at 760M 4K: 39.2 vs 41.7 — LastKV *worse* at short-range retrieval |
| **Multi-hop overwrite** | Each chunk's last-layer KV overwrites the "summary" of previous chunks; information from chunk t-2 must survive two rounds of deep processing | State tracking tasks show LastKV competitive (43.2 vs 40.7 FSA) — recurrence compensates |
| **Induction heads** | Induction requires comparing current token with previous occurrence — needs layer-specific QK dynamics that may be lost when all layers share last-layer K | Not directly tested in paper |
| **Dual-loop models (Nanbeige4.3-3B, Dory 2.0)** | Layers loop back (22L×2 dual-loop, 44-slot KV) — "last layer" is ambiguous when layer L feeds back to layer 1 | **Directly relevant.** LastKV assumes feedforward depth; dual-loop architectures have no unique "last layer" — the recurrent state IS the loop-carried state. LastKV's chunk-level recurrence is structurally identical to what dual-loop models already do at layer level. |
| **Gemma-4 KV-shared layers** | Some layers already share KV — LastKV generalizes this to ALL layers | Gemma-4's partial sharing is a ablation point between Transformer (no sharing) and LastKV (full sharing) |

---

## T3 — Convergence Check Against Our Stack

### CDQI (`Moissanite-Labs/holosphere#31`) × tensor-xray

CDQI prunes KV channels. `tensor-xray`'s `decompose_surgery_operator` can classify whether CDQI acts as:
- **Orthogonal projection** (R²_proj ≥ 0.85, α̂ ≈ 1.0): CDQI removes a direction from the KV space — structurally identical to abliteration surgery
- **Additive mask** (R²_proj < 0.25): CDQI adds a sparse mask — structurally identical to TIES/DARE

**Action:** Run `decompose_surgery_operator` on `(W_base_K, W_CDQI_K)` pairs. If R²_proj ≥ 0.85, CDQI is a projection operator and its error is *directional* — correctable by rotating the codebook to align with the preserved subspace. If R²_proj < 0.25, CDQI is additive and error is *isotropic* — needs different mitigation.

### WD-CSD exact-safe KV pruning (77%/95%) × LastKV

WD-CSD prunes 77%/95% of KV entries exactly-safely. LastKV reduces KV by ~L× (9.6× measured at 760M). These are **orthogonal axes**:
- WD-CSD: prune along **token dimension** (which positions to keep)
- LastKV: prune along **layer dimension** (which layers store KV)

**Convergence:** Apply both — LastKV for layer-dimension reduction (L× → 1× storage), then WD-CSD for token-dimension pruning (77%/95% of remaining). Combined: `L × (1-0.77)` = up to **~100× KV reduction** vs baseline. The paper's Eq. 10 gives the layer-sharing ratio; WD-CSD gives the token-pruning ratio. They compose multiplicatively.

**Caveat:** LastKV requires *training* with shared KV (it's an architecture change, not inference-only). WD-CSD is inference-only pruning. They operate at different stack levels.

### SphereMap-v2 (Dory-2.0-4B, Spark-X2.6-4B, Nanbeige4.3-3B 22L×2 dual-loop 44-slot KV, Gemma-4 KV-shared) × LastKV

| Our model | Structure | LastKV applicability |
|---|---|---|
| Dory-2.0-4B | 22L×2 dual-loop, 44-slot KV | "Last layer" ambiguous — loop-carried state already serves recurrence role. LastKV's chunk-recurrence is isomorphic to dual-loop layer-recurrence. |
| Spark-X2.6-4B | Standard feedforward + L35.down_proj outlier | LastKV applicable as architecture variant. BBP predictor for LUT4 cliff applies independently. |
| Nanbeige4.3-3B | 22L×2 dual-loop + L21.down_proj outlier | Same as Dory — dual-loop complicates "last layer" definition. |
| Gemma-4 | Partial KV-shared layers | Exists on the Transformer→LastKV spectrum. Gemma-4's sharing pattern is a data point for "how much sharing is safe". |

**Key insight:** LastKV's recurrence-across-depth is **structurally identical** to what dual-loop architectures (Dory, Nanbeige) already implement at the layer level. LastKV does at chunk-level what dual-loop does at layer-level. The convergence is: **both are unrolled recurrent state transitions**, differing only in the loop granularity (chunk vs layer).

### Loyal Puli 1.5 4-bit KV cache × tensor-xray Pythagorean leak attribution

Loyal Puli 1.5 allocates 4-bit KV cache. `tensor-xray`'s Proposition 2 splits quantization error into:
- `‖L_surg‖²` — error along dominant singular direction (structural, correctable)
- `‖L_quant‖²` — isotropic rounding noise (intrinsic to 4-bit grid)

**Action:** Run `audit_weight_delta_subspaces` on `(BF16_K, 4bit_K)` pairs for Loyal Puli 1.5. If `quant_noise_share_of_leak_pct > 70%` (as the paper finds for FP8), the 4-bit KV error is predominantly rounding noise — an outlier-aware codebook (non-uniform LUT) would recover most of the loss. If `rank1_share_of_leak_pct` is high, the error is directional — rotation-aligned codebook needed.

### SiliKernels / M1 Max `orda-aska` × both portals

- `tensor-xray` GGUF dequantizers (Q4_K, Q6_K, etc.) are pure-NumPy reference implementations → validate `SiliKernels` metal shaders against them bit-for-bit.
- LastKV's chunk-parallel attention pattern → candidate for `SiliKernels` fused kernel (shared KV read + layer-local write in one pass).
- M1 Max unified memory: LastKV's 9.6× KV reduction directly translates to larger effective context on 64GB unified memory.

---

## T4 — False-Bedrock Sieve: What would falsify each claim?

### Portal A claims

| Claim | Falsifier |
|---|---|
| "BBP s1/s2 ≥ 2.2 predicts LUT4 cliff" | Run BBP on 10+ down_proj layers across Spark-X2.6-4B and Nanbeige4.3-3B. If high-BBP layers do NOT cliff under LUT4, or low-BBP layers DO cliff, the predictor is false. |
| "PR/d < 0.015 identifies surgical edits" | Apply to known LoRA merges and known full-rank fine-tunes. If classification accuracy < 90%, thresholds need recalibration. |
| "Pythagorean leak split is exact" | The proof relies on `v₁ ⊥ v₂..v_r` (SVD orthogonality). In float32 arithmetic with rounded singular values (BUG-3), the orthogonality is approximate. Measure actual `<L_surg, L_quant>_F` — if > 1e-6 relative, the "exact" claim is false in practice. |

### Portal B claims

| Claim | Falsifier |
|---|---|
| "Last-layer KV is sufficient statistic" | Needle-in-a-haystack at 128K+ with rare token retrieval. If LastKV fails where Transformer succeeds on exact-copy tasks, sufficiency is false for retrieval heads. |
| "Recurrence across depth improves computation" | The recurrence ablation (Fig. 8) shows long-context tail loss unchanged (3.10 vs 3.10) when recurrence removed. If recurrence only helps short-context/state-tracking but not long-context LM, the "increased effective depth" claim is task-specific, not universal. |
| "1/L KV reduction" | Eq. 10 shows ratio = `1/L + (1-1/L)(C/T)`. At C=4K, T=128K, L=24: ratio = 1/24 + (23/24)(4/128) = 0.042 + 0.030 = 0.072 → **13.9× reduction**, not 24×. The "1/L" claim is asymptotic (T→∞); at practical context lengths the reduction is significantly less. Measured: 9.6× at 760M/128K. |
| "Matches or outperforms Transformer" | Table 1 shows LastKV 124M PTL 3.1067 vs Transformer 3.0869 — LastKV is **worse** on tail loss at 124M. The "matches or outperforms" claim is scale-dependent. |

---

## TOP-3 FALSIFIABLE STAGE-1 EXPERIMENTS

### EXP-1: BBP-predicts-LUT4-cliff (Portal A → SiliQuant)

**Hypothesis:** `tensor-xray`'s BBP spike detector (`s1/s2 ≥ 2.2` OR `top1_energy ≥ 0.01`) on BF16 down_proj weights predicts which layers will cliff under LUT4 quantization.

**Protocol:**
1. Extract BF16 `down_proj.weight` for all layers of Spark-X2.6-4B and Nanbeige4.3-3B
2. Run `svd_spectrum_summary` + `compute_bbp_spike_metrics` on each
3. Quantize each to LUT4 (our existing pipeline)
4. Measure per-layer output MSE after LUT4

**Kill gate:** If Spearman correlation between BBP score (s1/s2) and LUT4 MSE is < 0.5 across all layers, the predictor is falsified. If L35 (Spark) and L21 (Nanbeige) — our known cliff layers — score BELOW threshold while non-cliff layers score ABOVE, the predictor is actively misleading.

**Success criterion:** ρ ≥ 0.7 and known cliff layers (L35, L21) score in top quartile of BBP.

### EXP-2: LastKV-style layer-sharing on dual-loop models (Portal B → SphereMap-v2)

**Hypothesis:** For dual-loop models (Dory-2.0-4B, Nanbeige4.3-3B), the loop-carried state already provides LastKV-style recurrence. Adding explicit last-layer KV sharing *within* each loop iteration provides additional benefit beyond what dual-loop already gives.

**Protocol:**
1. Take Nanbeige4.3-3B (22L×2 dual-loop, 44-slot KV)
2. Variant A: baseline (44-slot KV, no sharing)
3. Variant B: share last-layer KV across all 22 layers within each loop iteration (22-slot KV per loop → 44 total but shared within loop)
4. Variant C: share across both loops (single 22-slot KV total)
5. Evaluate on RULER 4K/8K/16K + WikiText PPL + state-tracking synthetic

**Kill gate:** If Variant B/C drops > 5% on any RULER length vs baseline, layer-sharing is falsified for dual-loop architectures. If Variant C (maximum sharing) matches Variant A within 1%, the dual-loop structure already saturates the recurrence benefit and LastKV adds nothing.

**Success criterion:** Variant B matches baseline within 2% on all metrics while reducing KV by 2×.

### EXP-3: Pythagorean KV-quant error decomposition for Loyal Puli 1.5 (Portal A × Portal B → Loyal Puli)

**Hypothesis:** 4-bit KV cache error decomposes into directional (rank-1, correctable by codebook rotation) + isotropic (rounding, intrinsic) components. The ratio predicts whether outlier-aware LUT rescues accuracy.

**Protocol:**
1. Extract BF16 K/V matrices for 5 representative layers of Loyal Puli 1.5
2. Quantize to 4-bit (current Loyal Puli scheme)
3. Run `audit_weight_delta_subspaces` on `(BF16, 4bit)` pairs
4. Measure `quant_noise_share_of_leak_pct` and `rank1_share_of_leak_pct`
5. Apply outlier-aware LUT (non-uniform codebook weighted by singular value magnitude)
6. Measure PPL recovery

**Kill gate:** If `quant_noise_share > 90%` AND outlier-aware LUT recovers < 50% of the BF16→4bit PPL gap, the error is intrinsic to 4-bit and no codebook strategy will help — pivot to 5-bit or residual quantization. If `rank1_share > 30%` AND outlier-aware LUT recovers > 80% of the gap, directional error dominates and codebook rotation is the correct intervention.

**Success criterion:** Clear separation — either `quant_noise_share > 90%` (pivot to more bits) or `rank1_share > 30%` with >80% recovery via rotated codebook (deploy codebook fix).

---

## LAW-4 CAVEATS (honest)

1. **tensor-xray is v1.0.1, created 2026-12-26** (same day as this excavation). Zero PRs, zero issues, 7 stars. The code has confirmed bugs (BUG-1 through BUG-5). Treat all thresholds (BBP 2.2/2.5, PR/d 0.015, etc.) as **untuned heuristics** until validated on our specific models.
2. **LastKV is a COLM 2026 ER Workshop Spotlight paper** — not a main-conference paper. No public code release. All results are from the paper's own experiments; no independent reproduction exists.
3. **LastKV requires architecture change + retraining.** It is NOT an inference-only optimization. Our WD-CSD 77%/95% pruning IS inference-only. They are not directly comparable interventions.
4. **The "1/L" KV reduction is asymptotic.** At practical (C=4K, T=128K, L=24), measured reduction is 9.6×, not 24×. Eq. 10's `C/T` term is non-negligible.
5. **BBP thresholds are calibrated on Q4_K GGUF noise**, not on our LUT4 scheme. The Marchenko-Pastur bulk edge depends on the noise distribution — LUT4 (non-uniform codebook) produces different noise geometry than Q4_K (uniform-ish scalar quantization).
6. **Dual-loop architectures break LastKV's premise.** "Last layer" is undefined when layer L feeds back to layer 1. The paper does not address recurrent-depth architectures.
