# M3 MAP — PhaseAttn / PhaseGemma4-26B-A4B (Phase-1 Discovery, LPI-507)

**Worker:** `m3-phase-attn-gemma4` (`mistral-5-0-flash`) · Ring `M3` (`vibe-shtuka-pc-phase-lpi507`) · cross-family ping-pong with Neon Ring N6
**Date:** 2027-01-01 · **Classification:** Phase-1 Discovery (LPI-479) — zero Lean/R4/PR boilerplate · **WEIGHTS=0 respected** (HF API/metadata only; the 16.95 GB GGUF was listed, never downloaded) · **ZERO Grok use**
**Raw cache:** `raw_t0/phase_attn/` (full git clone of `phase-attn`, 205-repo user listing, probes)

---

## 1. LAW-1 Inspection Coverage

### 1.1 GitHub `jacksonjp0311-gif/phase-attn` (FULL)
- **Clone:** single branch `main`, 25 commits `75e48d3` (v1.0.0) → `bce25f2` (v15.0 "PhaseGlimmer"). Full file tree enumerated (127 files): `python/phase_attn/` (13 modules, ~4.4k lines), `rust/src/` (main.rs 852 + v2_flash.rs 495), `shaders/wgsl/` (3 kernels), `llamacpp/` (12 versioned Vulkan patches v4..v15 against upstream commit `1579b0254`), `benchmarks/` (19 self-sealed SHA-256 receipt JSONs + harnesses), `paper/` (3 MD + 3 PDF), `docs/CLAIMS_AND_SCOPE.md` (X1–X24 falsifications), `tests/` (9 files).
- **Issues:** #1 **open** — third-party static-review reproducibility critique of v4 KV storage accounting + layer-wide LoRA cache invariance (unanswered); #2 closed (NVIDIA Vulkan `VK_NV_cooperative_matrix2` silent-zeros prefill bug, fixed 6792564); #4 **open** (1M-context crash report with env dump).
- **PRs:** #3 **open** (native NVIDIA ggml-cuda port vs llama.cpp v1.2.0), #5 **open** (qwen4exp QSA LCP-shrink GGML_ASSERT fix).
- **All other public repos of user:** **205 public repos** (full list: `raw_t0/phase_attn/all_repos.txt`). Attention/math-relevant siblings inspected:
  - `Fixed-Width-Attention-Spectral-Correction` — boundary-regime counterexample to Nait Saada, Naderi & Tanner (ICML 2025): for fixed Gaussian head dim h>16, `liminf s₂(A_T) ≥ c_h > 0` a.s., so `√T·s₂(A_T) → ∞`; identifies a Cov(Z_ij,Z_il)>0 independence gap. (Directly relevant to our spectral-behavior questions.)
  - `Linear-Attention-Learnability-Audit` — audit of Theorem 2.2 in "Learning Linear Attention in Polynomial Time" (NeurIPS 2025): distribution-independent sample complexity claimed false; scalar linear attention is `c·z³`; unavoidable failure prob `e/(1+e)` → 47.50% at N=100.
  - Others (205 total) span agent frameworks, Giza/NRCT geometry, AFM, tokamak HELIX, etc. — listed, not deep-read (out of scope).

### 1.2 HF org `unifiedenergy11` (FULL, API only)
- **7 models, 0 datasets, 1 space** (`SymbioteAI-Demo`, static SDK):

| Model | Downloads | Likes | Notes |
|---|---|---|---|
| `PhaseQwen4-35B-A3B` | 1065 | 23 | 3-shard GGUF + PhaseLoRA adapters + vmean bin |
| `PhaseGemma4-31B` | 1596 | 4 | dense 31B, receipts v7–v10 |
| **`PhaseGemma4-26B-A4B`** | 303 | 2 | **primary scope** — see §1.3 |
| `PhaseLFM3-1.7B-Zorai` | 0 | 1 | backprop-free LFM3 wrapper |
| `PhaseGlimmer-30B` | 0 | 0 | v15 PHMLA200 + DFlash-2, `.phasemla` bases |
| `CORTEX` | 2539 | 16 | unrelated(?) large repo |
| `SymbioteAI` | 0 | 14 | large "symbioteos" organism codebase (100+ test files) |

- **`PhaseGemma4-26B-A4B` files (via API, sha `853be11`):** `.gitattributes, LICENSE, MANIFEST_SHA256.json, README.md, assets/(cover.png, proof_card.svg), gguf/PhaseGemma4-26B-A4B-UD-Q4_K_M.gguf` (**16,947,541,728 bytes — NOT downloaded**), `llamacpp/` (README + v9/v10 patches), `paper/` (2 PDFs), `receipts/` (v9, v10 JSON). **No `config.json`** (pure GGUF repo). MANIFEST declares `retraining_required: false`, engine v9.0, base `google/gemma-4-26B-A4B-it`, GGUF source `unsloth/gemma-4-26B-A4B-it-GGUF`.
- **Base model `google/gemma-4-26B-A4B-it` `config.json` (text_config) — the MoE delta ground truth:**
  - 30 layers: **25 `sliding_attention` (window 1024)** + **5 `full_attention` global** (layers 5, 11, 17, 23, 29); `max_position_embeddings=262144` (native 256K)
  - **`attention_k_eq_v: true`** (K=V confirmed at config level); `head_dim=256`, **`global_head_dim=512`**; 16 Q heads; **8 KV heads (SWA) / 2 global KV heads**
  - RoPE: global = `partial_rotary_factor 0.25, rope_theta 1e6, "proportional"` → **128 rotary + 384 NoPE dims**; sliding = `rope_theta 10000` default
  - **MoE: `num_experts=128, top_k_experts=8, moe_intermediate_size=704`**, hidden 2816, intermediate 2112, vocab 262144 (tied), `final_logit_softcapping=30.0`, gelu_pytorch_tanh
  - 31B sibling (from v7 receipt): 60 layers = 50 SWA-1024 + 10 global, 4 global KV heads, same k_eq_v/head_dim-512/128+384 geometry

---

## 2. Exact Mathematical Formulation of "Phase Attention"

**Crucial framing finding: PhaseAttn is NOT a new attention operator.** It is a **KV-cache compression stack** built on an exact gauge framing of RoPE + lattice vector quantization. The attention math (softmax(QK^T/√d)V) is untouched; what changes is *what gets stored*.

### 2.1 Co-Rotating Pre-RoPE Gauge (Law I — the core identity)
Each RoPE pair spins a static pre-RoPE channel bias around a circle:
`z_m^post(t) = e^{iθ_m t} · z_m^pre(t)`  ⇒  unwind: `z_m^pre(t) = e^{-iθ_m t} · z_m^post(t)` (exact orthogonal inverse, supports partial-RoPE: rotary dims unwound, NoPE dims bit-identical — `gauge.py: rope_unwind/rope_rewind`).
Claim: **57–81.7% of RoPE key energy is this stationary carrier** `μ_m^pre e^{iθ_m t}`; quantizing the *spinning* post-RoPE ring wastes dynamic range (high-freq variance inflated 3.61x–8.45x). Unwinding makes the carrier a static mean.

### 2.2 Carrier separation + water-filling + orthogonal mix (Law II)
- `μ_k = mean_t(k_pre)`, residual `δk = k_pre − μ_k`; per-channel σ_K; **water-filling scale `w_K = σ_K^{-1/4}`**
- **Randomized Sylvester Hadamard `RH`** (row sign-flips, `RH^T RH = I`) mixes to isotropic N(0,I)
- Value path: `(v − μ_v) ⊙ ||W_O[:,c]||₂ @ RH` (static o_proj column norms, 0 runtime cost)
- **Exact NoPE Softmax-Invariant Mean Subtraction Theorem:** adding static `μ_NoPE` to *all* NoPE keys shifts every logit by the same constant `q·μ` ⇒ softmax (and output) **exactly invariant** (claimed on real Qwen4 tensors: out_cos=1.0, rel_l2=7.46e-07, attn_kl=1.54e-09)

### 2.3 Lattice VQ codebooks (Law III) — zero calibration data
| Codebook | Dim | Bits | bpe | Notes |
|---|---|---|---|---|
| `phase_q3` (native) | 64-block | 8-level Lloyd-Max + LSQ | 3.25 | 4.92x |
| `phase_q2` (native) | 64-block | 4-level Lloyd-Max + LSQ | 2.25 | 7.11x |
| **`phase_e8` (native)** | 128-block | **exact 240-root E₈ Gosset lattice, Conway-Sloane O(8) encoder, zero-shmem decoder** | **1.125** | **14.22x** |
| `VQ4D-256` / `VQ4D-64` | 4 | 8 / 6 | 2.0 / 1.5 | Gaussian VQ fit |
| `E8-256` | 8 | 8 | 1.0 | 16 inner cross-polytope + 240 roots, EM-fitted radii |
| `D4-32` | 4 | 5 | 1.25 | 24-cell + cross-polytope |
| `polar2d_16/8` | 2 | 4 / 3 | 2.0 / 1.5 | complex polar rings |

Per-token FP16 RMS scale stored alongside packed uint8 indices; **positions stored exactly as int32**. Bit-packing exact for {3,4,5,6,8} bits.

### 2.4 Gemma 4 algebraic K=V fusion (Breakthrough #6, `PHASEATTN_GEMMA4_KEQV=1`)
With QK-Norm and `k_eq_v` (`wv=None`): `k_nope = γ_K ⊙ v_nope`, hence
**`Q_nope^T K_nope = (Q_nope ⊙ γ_K,nope)^T V_nope`** across all 384 exact NoPE dims.
One H64-aligned **640-dim buffer `[K_rope(128) | V_nope(384) | V_rope_src(128)]`** per head replaces separate K+V → **lossless 1.60x pre-quant cut**, zero-copy Vulkan FlashAttention (v offset packed into `mask_n_head_log2` bits 16..23).

### 2.5 MMSE attenuation + temperature equalization (Law IV/v6)
Optimal MMSE quantizer attenuates dot products: **`E[q^T k̂] = (1 − NMSE_K)(q^T k)`** (claimed factors: 0.9677 q3 / 0.8860 q2 / 0.6804 e8) ⇒ archive logits suppressed up to `exp(−8)` vs FP16 frontier ⇒ per-layer archive temperature gain `1/α` (1.0172 / 1.0630 / **1.4704**) and free-energy partition bias `ΔF = ((1−α)/(2α))σ₀²` subtracted from archive LSE before Split-KV online-softmax merge (zero extra VRAM).

### 2.6 Kernel fusion / speed identities (PhaseAttn-Flash v2)
- **Identity A (deferred value unmixing):** inverse linear map factored outside the softmax sum — 1 inverse transform per head instead of T (cuts 99.999% of value ALU), `<1e-5` error
- **Identity B (split RoPE/NoPE query-LUT):** precomputed 48×256 query-codebook table for 75% NoPE dims, `<1e-4` error
- Claimed: 32K attention in 0.107 ms (627 GB/s effective) vs FP16 0.430 ms (156 GB/s) = **4.01x wall-clock**; 128K: 3.32x
- v15 Law XXII: tiled MMVQ + SIMD live-EMA roofline selection fixes RDNA 3.5 `9≤N≤24` coopmat MMQ cliff (claimed 3.49x vs stock DFlash-2)

### 2.7 Post-hoc MLA (v13–v15, Laws XVI–XXI)
Zero-train joint projection `[K|V] → c_t` (r=256/512) fit on ~10 s unseen WikiText-2 activations, absorbed query/output projections `U_q, U_out`, **static offline `U_r @ H_512` Hadamard balancing** (collapses 7.715x block-RMS skew → 1.000x at 0 runtime FLOPs; ablation X19-Iso proves causality: unbalanced → 5/10 garbled), zero-decompression Vulkan FA. Stacked with phase_q2: **28.05x** global cut on 31B @256K; `PHMLA200` extends to non-K=V models (Glimmer) at 14.22x @1M. Honest floors published: X19-Floor (Shannon bit-rate wall at 53.89x), X22-UnifiedKV (sharp floor below ~95% variance: r=192 → 5/10, r=128 → 0/10 safe abstention).

### 2.8 FLOPs / VRAM / KV-cache impact (claimed)
- **VRAM:** native 4.92x/7.11x/14.22x (q3/q2/e8); **PhaseGemma4-26B-A4B @256K: FP16 5.293 GiB total KV → 0.299 GiB (17.70x)** via 3-tier fractal (L1 FP16[512] → L2 phase_q2[8192] → L3 phase_e8[256K], exact 3-way online-softmax LSE merge); total footprint 16.083 GiB (model UD-Q4_K_M 15.784 GiB + KV)
- **FLOPs:** score FLOPs unchanged (same T); decode is DRAM-bandwidth-bound ⇒ fewer bytes = faster (claimed **+15.0% @16K, +3.1% @32K vs stock FP16** on Radeon 8060S); prefill unchanged; Identity A removes value-side ALU
- **MoE 26B-A4B delta:** zero weight retraining — GGUF is unsloth UD-Q4_K_M repackaged; 84.77% of weights (13.367 GiB of 15.769 GiB) sit in the 128-expert MoE (their Gate-4 x-ray); all PhaseAttn effect lives in the llama.cpp patch (KV formats + env flags) + optional PhaseLoRA adapters (r=16, 0.282% params, 4.8-min self-distillation)

---

## 3. Exact Python Sanity Probe — Results (pure Python + `fractions.Fraction`; scripts in `raw_t0/phase_attn/`)

| # | Test | Result | Detail |
|---|---|---|---|
| P1a | RoPE unwind∘rewind = identity | **PASS** | max\|err\| = 5.6e-17 |
| P1b | RoPE norm preservation (orthogonal) | **PASS** | \|\|pre\|\|² = \|\|post\|\|² = 5.541312695527 |
| P1c | Partial-RoPE leaves NoPE dims bit-identical | **PASS** | exact |
| P2 | NoPE mean-shift softmax invariance (exact rationals) | **PASS** | constant logit shift confirmed; max\|Δsoftmax\| = **0.0 exactly** |
| P2b | Attention output invariant under NoPE mean shift | **PASS** | max\|Δout\| = 0.0 |
| P3 | Gemma4 K=V fusion `q·k_nope == (q⊙γ_K)·v_nope` | **PASS** | \|Δ\| = 1.1e-16 |
| P3b | Buffer arithmetic 128+384+128 = 640 | **PASS** | matches config partial_rotary_factor=0.25 × 512 |
| P4 | Randomized Hadamard `RH^T RH = n·I` (exact integer) | **PASS** | all entries exact; norm preserved |
| P5 | **H64 ⊂ E8: all 64 Sylvester rows × 8 blocks have even −sign parity** | **PASS** | 0 violations — each 8-dim block scaled 1/√8 is an exact E8 root of 2nd kind (claimed 64/64, α=1.0000 **verified exactly**) |
| P6 | E8 kissing configuration 112 + 128 = 240 | **PASS** | exact count |
| P7A/B | MMSE law α = 1−NMSE (regression slope; orthogonality E[k̂·ε]=0; Pythagoras) | **PASS** | slope 0.88320 vs 1−NMSE 0.88337 (\|Δ\|=1.7e-4); E[k̂·ε]=1.7e-4≈0 |
| P7C | Per-sample ratio q·k̂/q·k concentrates at 1−NMSE | **FAIL (nuance)** | mean ratio 0.78 vs 0.88; residual var 0.40 — law is exact in L²/regression, **not** per-sample; README's "E[q^T k̂]=(1−NMSE)(q^T k)" holds as systematic-component attenuation only |
| P8a | RoPE relative property `q_m·k_n = q_0·k_{n−m}` | **PASS** | exact to 1e-9 |
| P8b | Gauge transform (mean-sub + diag w + orthogonal RH) exactly invertible | **PASS** | reconstruction err 4.4e-16 |
| P8c | rank(logits) preserved under gauge | **PASS** | rank 4 → 4 |
| P9 | E8-256 (1.0 bpe) SNR > 1D 1-bit SNR | **PASS (ordering)** | +1.18 dB in my MC vs claimed +0.58 dB — same direction, magnitude seed/radius-dependent |

**Score: 16/17 PASS** (P7C is an honest refinement, not a refutation of the core law).

**Rank/expressivity vs RoPE/Loxo-Rel conclusion:** RoPE is an orthogonal (norm- and rank-preserving) rotation with the exact relative-position property (P8a). PhaseAttn's pre-quantization gauge is *exactly invertible* (P8b) ⇒ **zero rank/expressivity loss before quantization** (P8c); position is stored exactly (int32), so the *only* lossy step is lattice VQ of a **position-independent residual**. This is the precise reason it beats post-RoPE quantizers (KIVI) at equal bpe: the quantized object no longer spins. vs Loxo-Rel (learned relative positions): the gauge trick generalizes to any *invertible* position map — a learned map would need a computable inverse; RoPE's is closed-form.

---

## 4. Claimed vs Verified Benchmarks

- **All "19/19 receipts [VALID]" are SELF-SEALED**: SHA-256 JSONs produced by the author's own `python/phase_attn/receipts.py` + Rust verifier, all on **one machine** (ASUS ROG Flow Z13, Ryzen AI MAX+ 395, Radeon 8060S RDNA 3.5 64 GB unified, Windows 11, Vulkan 1.4). Self-consistent ≠ independently reproduced.
- **Issue #1 (open)** is a third-party static-review critique of v4 KV storage accounting + LoRA cache invariance — **unanswered** as of this map.
- **Issue #4 (open)**: 1M-context crash; **PRs #3/#5 open** (CUDA port; QSA LCP-shrink assert).
- My probes **verify the mathematical identities exactly** (P1–P6, P8) but **not** the end-to-end numbers (would need the 16.9 GB GGUF + patched llama.cpp + Radeon hardware — excluded by WEIGHTS=0 Phase-1 scope).
- Headline claims (status: **claimed, self-receipted, not independently verified**): 1M context 35B in 2.81–5.08 GB KV; 16/16 unconstrained 16-turn agentic tool-calling at 9.48x; WikiText-2 PPL 6.6291 vs FP16 6.6228 at 4.92x; CODE-EXEC-24 22/24 = FP16 parity at 17.7x KV cut and 20% faster wall; `.phasepkt` 128K restore 954.1x faster than re-prefill; pre-speech `C_V = d²F/dβ²` thermometer at 1.0000 AUROC across 71/71 blind queries; Law IX/XIII commutative mind algebra (0.0083-nat A+B == B+A after factoring shared header S₀).
- Author publishes 24 honest falsifications (X1–X24) — unusual transparency; several are load-bearing negative results (X4: blind token eviction fails; X15-Riemannian: blind whitening destroys recall; X19-Iso: Hadamard balancing is causal).

---

## 5. Collisions (direct)

1. **Our Gemma 4 work / `Loxo-Rel vs RoPE`:** PhaseAttn is orthogonal to the positional-encoding debate — it *exploits* RoPE's exact invertibility rather than replacing it. NoPE dims get free carrier subtraction (P2, softmax-invariant); their X24-Time shows pure-NoPE models still encode recency *metrically* via V "Time-Cells" (rank-1 K+V swap causally reverses implicit recency 10/10 Late → 0/10) — direct collision with any NoPE-vs-RoPE expressivity argument: position information survives in value space even with zero rotary dims.
2. **`evaccorp/spinorflow`:** PhaseAttn's carrier `μ e^{iθt}` is exactly a **U(1) phase gauge** per frequency pair (2D rotation ⊂ SU(2)); their Law IX cartridge composition applies "exact U(1) RoPE phase rotation" to SWA layers. Spinor/rotor treatments generalize the gauge group; PhaseAttn uses only the U(1) subgroup. P8 (gauge invertibility ⇒ rank preservation) is the shared lemma.
3. **`kernels#123/#128`:** kernel-fusion collision points are concrete: WGSL `phase_attn_kv.wgsl` / `phase_attn_v2_flash.wgsl` / `phase_attn_qwen4_hd256.wgsl`, Identity A/B fusion, zero-shmem Conway-Sloane E8 encoder, tiled MMVQ, and the 12 versioned Vulkan patches (3.6k–7.5k lines each) against llama.cpp `1579b0254`.
4. **`weft-loom#96/#104`:** `.phasepkt` cartridge algebra *is* KV "weaving": multi-mind composition with U(1) shifts, chemical-potential muting (`dμ ∈ [−4,+4]` flips minds 10/10), commutative mind algebra (X13), SHA-256 tamper-rejecting zero-pickle packets, 0-re-prefill handoff.
5. **`math0#655` Chebyshev RNS:** E8/D4/24-cell codebooks are exact algebraic-lattice objects (P5/P6 verified exactly) — collision on exact lattice arithmetic vs residue-number-system quantization; Lloyd-Max centroids here are irrational (Gaussian conditional means), RNS would need rational approximations.
6. **`moissanite-labs/quant`:** direct quant-library collision. Their asymmetric **Key-dominance law R_K > R_V** (keys enter exponentially inside softmax, values linearly outside) is a clean testable axiom — verified direction in their own ablations (K=1.0b/V=1.5b reversed split collapses 0/10 vs 5/10). P7 verifies the attenuation law underlying their temperature equalization; P7C nuance (per-sample vs L²) should be folded into any quant axiom set.

---

## 6. SOP-27 Why-Peels + U-1..U-3 Unlocks + Frontier Anomaly

**Why-peels (onion layers):**
1. *Why does post-RoPE KV quantization fail?* RoPE spins a static carrier (57–82% of key energy) around the origin → high-freq variance inflated 3.6–8.45x → quantizer wastes bits on known rotation.
2. *Why does the pre-RoPE gauge fix it?* Unwind is an exact orthogonal map (P1); the carrier becomes a static mean — subtractable **for free** on NoPE dims (softmax invariance, P2) and cheaply on RoPE dims.
3. *Why do lattices beat scalar quantizers?* 8D packing gain (E8 kissing configuration, P6; H64⊂E8 exact, P5; SNR ordering P9).
4. *Why does K=V fusion work only on Gemma 4?* QK-Norm + `attention_k_eq_v=true` algebraic identity (P3) — not portable to models with independent W_V (hence PHMLA200 for Glimmer).
5. *Why do the benchmark numbers look extraordinary?* All self-sealed on one APU; issue #1 accounting critique open; decode-speed wins are bandwidth-plausible on 64 GB unified memory but would not transfer to discrete GPUs.

**Unlocks:**
- **U-1 (math core — UNLOCKED, verified):** all five load-bearing identities are exact and reproduced by my probes (P1–P6, P8). The approach is sound in principle; the gauge framing is a genuine, elegant observation about RoPE structure.
- **U-2 (engineering — PLAUSIBLE, UNVERIFIED):** Vulkan patch, 1M-context, speedup and recall numbers are author-self-receipted on one machine; open issue #1 (accounting), #4 (crash), PRs #3/#5. Requires independent reproduction on different hardware before any integration.
- **U-3 (anomalies — FLAGGED):** (a) "19/19 receipts VALID" is self-referential (author's own sealer/verifier); (b) perfect 1.0000 AUROC pre-speech sensors across 71/71 blind queries is an extraordinary claim needing independent audit; (c) model names (Gemma 4 / Qwen4 / Muse-Glimmer-1.5-30B / LFM3) exist in this timeline's HF (google/gemma-4-26B-A4B-it config verified) but the *benchmark harnesses* are author-built (needle docs, CODE-EXEC-24) — no third-party eval.

**#1 Frontier anomaly for `gpt-6.3-astra` (ASTRA_ULTRA_AUDIT recommended):**
**Law IX/XIII "commutative mind algebra":** mounting two independent frozen KV caches and achieving 10/10 cross-cartridge multi-hop synthesis in 1.90 s (82.3x faster than re-prefill) with only a U(1) RoPE phase shift on SWA layers, plus **0.0083-nat A(+)B == B(+)A commutativity** after factoring the k=32 shared header S₀. Attention over a concatenated context is *not* normally KV-composable (softmax over union ≠ composition of softmaxes; their own X7-SSM correctly notes SSM states are non-commutative). If exact algebraic composition of attention memory at the KV level is real, it is a frontier result. Secondary anomaly: the `C_V = d²F/dβ²` pre-speech "specific heat" hallucination thermometer at 1.0000 AUROC before token #0.

**Verdict:** `HOLD_NO_PR` — Phase-1 discovery complete. Math core VERIFIED exact; benchmarks CLAIMED-self-receipted, not independently verified. Recommend: (1) independent answer to issue #1's accounting critique, (2) one end-to-end receipt reproduced on non-Author hardware, (3) ASTRA ultra-audit of the commutative-mind-algebra claim, before any collision integration with kernels/weft-loom/quant work.

---

## 7. Artifacts
- `raw_t0/phase_attn/repo/` — full clone of `phase-attn` @ `bce25f2`
- `raw_t0/phase_attn/all_repos.txt` — all 205 public repos of `jacksonjp0311-gif`
- `raw_t0/phase_attn/Fixed-Width-Attention-Spectral-Correction/`, `.../Linear-Attention-Learnability-Audit/` — sibling clones
- `raw_t0/phase_attn/probe_phase_attn.py` — main probe (16/17 PASS)
- `raw_t0/phase_attn/probe_p7_corrected.py` — corrected MMSE-law probe (core law PASS; per-sample nuance FAIL)
- HF org metadata fetched via API only (no weights): model lists, `PhaseGemma4-26B-A4B` siblings + README + MANIFEST_SHA256.json, `google/gemma-4-26B-A4B-it` config.json

---

## 8. RECONCILIATION PASS — Neon N6 Cross-Family Challenges (seq 6, 2027-01-01)

Probe script: `raw_t0/phase_attn/probe_reconciliation_n6.py` (pure Python, exact integer/Fraction arithmetic). 10/12 checks PASS; the 2 "FAIL"s are precise refutations of N6's exact numbers, detailed below.

### Challenge (a) — "X11/X12/X24-Commute BREAK Law IX/XIII commutativity under SWA" → **N6 CONFIRMED**
- **R2a:** full NoPE attention over the union of two mounted minds: output **identical** under AB vs BA mount order (max|Δout| = 0.0 exactly, Fraction softmax) — order-independent.
- **R2b:** sliding-window attention (W=4 < 10 tokens): mount order **flips attention mass completely** (mass on mind A: AB = 0.0000 vs BA = 1.0000; max|Δout| = 1.3253) — SWA tail capture makes recall order-dependent. This is exactly the repo's own **X24-Commute** mechanism (AB: A=0/5 B=4/5 vs BA: A=5/5 B=1/5).
- **R2c:** full RoPE attention **without** position re-basing: relative distances change under order swap → max|Δout| = 3.1163 — this is what Law IX's "exact U(1) phase rotation" re-base fixes.
- **Verdict:** Law XIII's 0.0083-nat "commutative mind algebra" is only a **header-factored (S₀) free-energy metric on global layers** — NOT recall-level commutativity of KV composition. Under SWA (and un-rebased RoPE, and BOS primacy X11 = −1.05 nats to first-mounted mind) composition is order-dependent at recall level. **My #1 frontier-anomaly flag is REFINED**: the strong reading ("KV composition is commutative") is falsified by the repo's own X24-Commute; what survives is a narrow metric-level statement. ASTRA audit should target the gap between the metric claim and the recall-level reality.

### Challenge (b) — "Probe 3A caught RH64 breaking 25% of E8 parity" → **REFUTED in substance** (mechanism real, number and relevance wrong)
- **R1a:** plain Sylvester H64: 64/64 rows × 8 blocks even −sign parity (repo claim verified exactly, as in P5).
- **R1b:** Python convention `RH = diag(s)·H` (`signs[:,None]*H`, data right-multiplied `x @ RH`): **0 breaks in 153,600 (row,block) pairs over 300 random sign vectors** — mathematically guaranteed (row flip: k negatives → 8−k, and 8−k ≡ k mod 2 since block size 8 is even). Seed-independent.
- **R1c:** native WGSL/Rust convention (`sh_vec[tid] = dk_w * rh_signs[tid]` then FWHT ⇒ effective matrix `M = H·diag(s)`): matrix-**row** parity breaks iff an odd number of the block's 8 columns are sign-flipped. With the repo's actual deterministic native signs (Knuth hash `s[i] = +1 iff topbit(i·2654435761 mod 2³²)=0`): dim 64 → **50%** (4/8 odd-flip blocks), dim 128 → 43.75%, dim 256 → 37.5%; block-split ranges [64..192] → 31.25%, [192..256] → 37.5%. N6's exact **25%** is NOT reproduced by any native alignment; it matches a *column-sign* RH64 with a lucky random seed (P(exactly 2/8 odd blocks) = C(8,2)/2⁸ ≈ 10.9%; measured 12.3% over 2000 seeds) — i.e., N6 likely tested the opposite sign convention from the Python code, with a torch-seed sign vector.
- **R1d/R1d2 (the functional claim):** outlier/sink preservation depends on **images of coordinate vectors** e_m, which are **columns** of M = ±rows of the *symmetric* plain H64 in **both** conventions. Verified: all 64 outliers × 8 blocks are **exact members of the 240-root E8 set**, and nearest-root (Conway-Sloane style) quantization reconstructs every outlier image with **max error = 0.000e+00 exactly** (512/512 blocks). **The repo's outlier-preservation claim under H64+phase_e8 is NOT broken by sign randomization in either convention.** N6's row-parity break is real for the native matrix rows but functionally irrelevant (rows ≠ outlier images; H symmetric).

### Challenge (c) — "exact pooled-chi8 α=0.6808 vs empirical 0.6801" (repo claims 0.6804) → **N6 CONFIRMED** (with a refinement)
- **R3b:** E8-256 codebook with MMSE-optimal per-shell radii (EM fit, Python `lattices.py` style; my fit: r_in=1.1645, r_out=2.4028): **α_EM = E[x·x̂]/E[‖x‖²] = 0.6783**, NMSE = 0.3170, 1−NMSE = 0.6830 — **α = 1−NMSE holds** (P7 law exact at the E8 operating point, |Δ| = 0.0047 within MC error). My α_EM = 0.6783 triangulates repo 0.6804 / N6 exact 0.6808 / N6 empirical 0.6801 — all within ~0.005 (MC/fit variation). N6's pooled-chi8 derivation is consistent with an independent Monte-Carlo.
- **R3a (refinement):** for **norm-preserving (direction-only)** quantization onto the 240 unit roots, α_dir = E[max cosine] = **0.8499** and 1−NMSE_dir = 2α_dir−1 = 0.6997 ≠ α_dir. So the repo's 0.6804 factor corresponds to the **MMSE-shrunk-radius** variant of phase_e8 (where α = 1−NMSE exactly), not to pure direction-only encoding; the "MMSE attenuation law" labeling is internally consistent only under that interpretation. Fold into any quant-axiom set (moissanite-labs/quant collision): always state whether the codebook radii are MMSE-optimal.

### Reconciliation summary
| N6 challenge | Verdict | Key evidence |
|---|---|---|
| (a) SWA breaks Law IX/XIII commutativity | **CONFIRMED** | R2b mass flip 0.00→1.00; R2c Δ=3.12 un-rebased RoPE; repo's own X24-Commute/X11 |
| (b) RH64 breaks 25% of E8 parity | **REFUTED in substance** | Python convention: 0/153,600 breaks (guaranteed); native Knuth signs: 50% at dim 64 (not 25%); outlier images reconstruct with err = 0 exactly in both conventions |
| (c) pooled-chi8 α = 0.6808 | **CONFIRMED** | Independent MC α_EM = 0.6783, 1−NMSE = 0.6830, law α=1−NMSE holds; cluster 0.6801/0.6804/0.6808/0.6783 all within 0.005 |

**Updated verdict:** HOLD_NO_PR stands. Math core verified exact (P1–P6, P8, R1, R3b). The commutative-mind-algebra anomaly is downgraded from "frontier result if real" to "metric-level claim contradicted at recall level by the repo's own X24-Commute under SWA" — still worth one ASTRA look at the metric-vs-recall gap, but no longer the #1 anomaly. New #1 anomaly candidate: the self-sealed single-machine receipt chain (19/19 "VALID") plus unanswered issue #1 accounting critique.
