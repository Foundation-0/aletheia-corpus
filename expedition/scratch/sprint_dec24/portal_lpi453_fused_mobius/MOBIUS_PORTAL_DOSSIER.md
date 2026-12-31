# MOBIUS PORTAL DOSSIER — T0 Primary-Source Harvest (LPI-346)

**Portal:** `lianglongwu01/fused-mobius-transformer` · **Harvested:** 2026-12-31 (UTC) · **Method:** direct clone + `gh api` + PDF text extraction + live RAG interposition. No numbers fabricated; all values below are verbatim from primary sources.

---

## 1. Repo Identity (Step 1 — Clone & Inspect)

- **URL:** https://github.com/lianglongwu01/fused-mobius-transformer
- **HEAD commit:** `352bff0ee5e6f6613c00fd1a0af861699cca95fd` — "Verify Prediction 2 at iso-step: 17.4x Selective NoPE-Only LastKV crushes 5.9x LastKV by -0.06 BPC" (2026-12-30 22:00:23 +0800)
- **Total commits:** 10, all on `main` (history: initial release → enwik8 3-seed benchmark → LastKV combo → causal dissection → W8A8 outliers → 3 parallel experiments → Prop 6 verification → commutator test → Prediction 2)
- **License:** MIT (Copyright (c) 2026)
- **GitHub metadata:** created 2026-12-30T11:19:41Z, pushed 2026-12-30T14:00:21Z, 1 star, 0 forks, 0 open issues, no topics, no homepage
- **Requirements:** `torch>=2.4.0`, `triton>=3.0.0`, `numpy>=1.26.0`

### File tree (verbatim, `.git` excluded)

```
README.md  LICENSE  requirements.txt  .gitignore  make_plots.py
kernels/__init__.py  kernels/triton_mobius.py (284 L)  kernels/triton_rmsnorm.py (196 L)
bench.py (488 L)  bench_2x2_muon.py (302 L)  bench_round2.py (336 L)  bench_round3.py (264 L)
bench_enwik8.py (189 L)  bench_lastkv_mobius.py (392 L)  bench_dissect_muon_rope.py (272 L)
bench_w8a8_outliers.py (185 L)  bench_wsl_triton.py (181 L)
exp1_decay_shapes.py (397 L)  exp2_suppress_outliers.py (320 L)  exp3_sparse_global.py (448 L)
exp4_prop6_warm_unroll.py (225 L)  exp5_commutator_test.py (141 L)  exp6_dual_manifold_kv.py (370 L)
data/tinyshakespeare.txt
assets/extrapolation_enwik8.png  assets/wallclock_enwik8.png
results/ (15 JSON files: results.json, results_2x2_muon.json, results_enwik8_9m.json,
  results_dissect_muon_rope.json, results_lastkv_mobius.json, results_exp1..6*.json,
  results_round2/3*.json, results_w8a8_outliers.json, results_wsl_triton.json)
```

---

## 2. Core Mathematics — Verbatim

### 2.1 The fused kernel operator (`kernels/triton_mobius.py`, FP32 exact)

For row vectors `x` (state, ‖x‖ = √D) and `F` (sublayer output), scalar raw gain `gamma_raw`:

```
gamma   = softplus(gamma_raw)                       # numerically stable: linear branch if gamma_raw > 20
u       = gamma * ||F|| * (0.5 / V_MAX)              # V_MAX = 0.40
alpha   = V_MAX * tanh(u)                           # tanh via exp(-2|u|): unconditional stability
c_unit  = alpha / (||F|| * inv_sqrt_d + EPS)        # EPS = 1e-5
a2      = alpha^2
ps      = c_unit * (inv_sqrt_d^2) * <F, x>          # inv_sqrt_d = 1/sqrt(D)
inv_den = 1 / (1 + 2*ps + a2)
a_s     = (1 - a2) * inv_den
a_F     = 2 * (1 + ps) * c_unit * inv_den
y       = a_s * x + a_F * F                         # ===> ||y|| = sqrt(D) preserved (radius_err 2.48e-5)
```

Backward: single-pass scalar chain rule recomputing forward scalars in registers; per-row `d_gamma` summed and multiplied by `sigmoid(gamma_raw)` (exact softplus gradient). FP32 exactness vs PyTorch eager: fwd 2.15e-6, dx 1.43e-6, dF 2.03e-6, dgamma_rel 8.34e-6.

**Decoded identity:** with `z = c_unit·F` (‖z‖ ≈ alpha·√D) and curvature `c = 1/D` (ball radius R = √D), the update is exactly the **Möbius gyrovector addition `y = z ⊕_c x`** in the Poincaré ball, with `x` on the boundary sphere ‖x‖ = √D. In normalized units (unit ball, ‖s‖=1) this is the paper's canonical form:

```
M_p(s) = [ (1 - ||p||^2) s + 2 (1 + <p,s>) p ] / (1 + 2<p,s> + ||p||^2),   p = V~ * tanh(gamma*||F|| / (2 V~)) * F/||F||
```

### 2.2 Source paper equations (evaccorp/spinor_loop_transformer, `spinor_loop_transformer.pdf`, extracted verbatim)

- **Eq. (3.5)** (Theorem 3, O(D) conformal Spin⁺(D,1) Möbius boost):
  `M_{p_i}(s) ≡ [ (p_{0,i} − ||p_i||²) s + 2(p_i·s + p_{0,i}) p_i ] / (p_{0,i} + ||p_i||² + 2 p_{0,i} p_i·s)`, with `p_{0,i} ≡ 1 + ¼||p_i||²`.
- **Sec 3.3 canonical normalized form (matches kernel exactly):** `M_p(s_gyro) = [ (1−||p̃||²) s_gyro + 2(1 + p̃ᵀ s_gyro) p̃ ] / (1 + 2 p̃ᵀ s_gyro + ||p̃||²)` with `p̃(F_tot) ≡ ṽ_max tanh( γΔt ||F_tot|| / (2 ṽ_max) ) · F_tot/||F_tot||`; `||p̃|| = tanh(χ/2) ∈ [0,1)` under rapidity `tanh(χ/4) = ½||p||²`.
- **Remark 2 (light-cone derivation):** embed S^{D−1} as the x0=1 slice of the future light cone in ℝ^{1,D}; apply Lorentz boost `Λ(n,χ) ∈ SO⁺(D,1)`: `x0' = x0 cosh χ + x∥ sinh χ`, `x' = (x0 sinh χ + x∥ cosh χ) n̂ + x⊥`; dividing by x0' reproduces `M_p(s)`; **"SO⁺(D,1) is the full orientation-preserving conformal automorphism group of S^{D−1} … (the Riemann sphere PSL(2,ℂ) ≅ SO⁺(3,1) at D = 3 …)"**.
- **Exact differential (Sec 3.3):** `dM_p(s) δs = [(1−||p̃||²)/||s+p̃||²] H_{s+p̃} δs`, `H_u = I − 2uuᵀ/||u||² ∈ O(D)` (Householder); all D−1 tangent singular values equal the conformal factor `σ_conf ∈ [e^{−χ}, e^{+χ}]`; **pointwise Jacobian condition number ≡ 1**; cross-sphere range **κ_conf = ((1+ṽ_max)/(1−ṽ_max))² = (1.4/0.6)² = 5.44× at ṽ_max = 0.40** (matches the code comment `v_max: float = 0.40  # Safe rapidity ceiling (kappa_conf = 5.44x)`); ṽ=0.90 would give κ=361× and exponential gradient collapse.
- **D=3 collapse:** paper states the construction "collaps[es] at D = 3 to single-Hamiltonian Landau–Lifshitz–Gilbert flow on S²" (Theorem 2 integrates D=3 LLG on S² via rational SL(2,ℂ) ≅ Spin⁺(3,1) conjugation).
- **Other paper machinery (NOT implemented in the distilled repo):** interior Poincaré-ball LLB dynamics (Sec 4); ε-Loxo-Rel Doppler-survival transport + chiral SU(2) POVM doublets + Chiral-Pair 2:1 GQA (Sec 5); spin-1/2 gating / pure bilinear FFN (Sec 6); Clifford Zeeman anchoring, Macaron–Strang splitting, Huginn fixed-point loops (Sec 7); MP-2S Kronecker preconditioning (Sec 8); Ewald–Global causal splitting (Sec 9). Also a "tangent Cayley retraction" alternative (Remark 2) which the paper shows overshoots at large fields.
- **CRITICAL CAVEAT (verbatim from source README):** *"This is a conceptual, LLM-generated working paper. Korobochka makes no claims regarding its validity; it is released purely for informational purposes…"* Authors listed: Gemini Neon (Author), Korobochka (Research Director), December 2026. The distilled repo's README additionally notes the original comparison was confounded (baseline on AdamW vs proposed on MP-2S) and shipped no code.

### 2.3 Model architecture (FairLM / FastAttention, bench_2x2_muon.py + bench_round2.py)

- Residual stream constrained to sphere: embedding normalized to `x * (sqrt_d / (||x|| + 1e-5))`; every sublayer update is a Möbius boost (`gamma_a` for attention, `gamma_m` for FFN; init `gamma_raw = log(expm1(0.35 * inv_sqrt_d))`, single scalar per block, trained by AdamW since 0-dim).
- Attention: Q,K **L2-normalized to unit sphere per head** (cosine-similarity logits), per-head learned scale `sqrt(d_h) * softplus(logit_scale + 0.5413)` (init = √d_h = 8 for d_h=64); **2:1 GQA** (6 Q heads / 3 KV heads via repeat_interleave); **RoPE on 4 heads + 2 NoPE heads** (last 2 Q / last 1 KV); **Damped decay bias** `-gamma_h·(i−j)` (ALiBi-style, linear in relative distance) with per-head half-lives `[16,16,64,64,256,256]`, `gamma_h = softplus(decay_raw)`, causal-masked; SDPA with explicit additive mask.
- FFN: SwiGLU, d_ff = 1024. D=384, L=6, H=6 (d_h=64), 2:1 GQA → 9.93M params (enwik8) / 6.68M (TinyShakespeare, L=4).
- Optimizer: **HybridMuonAdamW** — 2D hidden matrices via Muon (Nesterov + 5-step quintic Newton–Schulz `(a,b,c)=(3.4445,−4.7750,2.0315)`, scale `0.25·sqrt(max(d_in,d_out))`), everything else (embeddings, lm_head, gammas, logit_scale, decay_raw) via AdamW.

---

## 3. Benchmark Claims (verbatim from README + results JSONs — cross-checked, they match)

**enwik8, 9.93M params, 3 seeds (42/123/2026), 50 s iso-time, zero-shot 8× extrapolation (256→2048), Δ = BPC(2048)−BPC(256):**

| Arm | 256 BPC | 2048 BPC | Δ(2K−256) |
|---|---|---|---|
| M0 RMSNorm+RoPE+AdamW | 2.1458±0.0014 | 2.7608±0.0404 | +0.6150 |
| M1 Möbius+Damped/NoPE+AdamW | 2.0939±0.0167 | 2.0687±0.0239 | −0.0252 |
| M2 RMSNorm+RoPE+Muon | 2.0608±0.0094 | 2.8341±0.0842 | +0.7732 |
| **M3 Möbius+Damped/NoPE+Muon** | **2.0295±0.0111** | **1.9906±0.0076** | **−0.0389** |

M2 LR sweep (7.5e-4 → 3.0e-3): 2048-collapse +0.83 / +0.67 / +0.65 BPC — collapse is not an LR artifact. Kernel micro-bench (BF16 fwd+bwd, B=16,T=256,D=384): Möbius eager 1.219 ms → **Triton 0.397 ms (3.07×)**; fused Add+RMSNorm Triton 0.573 ms; Möbius is **1.44× faster than fused Add+RMSNorm** because it has only a scalar γ (no [M,D] `dw_part` reduction in backward).

**Causal dissection (D0–D5, seed 42):** ~90% of the 8× collapse fix comes from the **Damped decay bias** (D2: Δ=−0.0214 vs D0 +0.6413); Möbius alone (D1: +0.5350) and NoPE2 alone (D3: +0.5696) do NOT prevent collapse; D5 = Möbius+Damped+NoPE2 wins every length (2048: 1.9860, Δ=−0.0469).

**LastKV combo (L0–L3):** M3 + LastKV 6L→1L cures LastKV+RoPE+Muon's collapse (−0.8177 BPC vs L1 at 2048) with 5.94× smaller KV (144.0→24.2 MB @32K).

**Prediction 2 / Selective NoPE-only LastKV (P1 vs P2, 396 iso-steps):** P2 (4 damped-RoPE heads keep sliding window r=64; only 2 NoPE heads share donor KV) = **8.27 MB KV @32K (17.4×, −94.3%)**, beats plain LastKV P1 (24.23 MB) by −0.042…−0.060 BPC at every length.

**Honest negative results (README §7):** pure bilinear FFN +0.097 BPC worse; chiral-pair GQA worse at 4× extrapolation; nGPT-style chordal sphere update +0.222 BPC worse; **"Möbius eliminates Linear-layer outliers" BUSTED** (kurtosis drop comes from Muon, not Möbius).

### Caveats / gaps / bugs noticed (my audit)

1. **Scale:** 6.7M–9.9M params, byte-level, 35–50 s training (~400–900 steps). README itself warns against extrapolating to 7B–70B. No scaling study exists.
2. **Attribution honesty:** their own dissection shows the headline extrapolation fix is ~90% the damped decay bias (an ALiBi-style additive mask), not the Möbius operator. Möbius-only arm still collapses (+0.535).
3. **Reproducibility gap:** `bench_enwik8.py` hardcodes `/mnt/e/spinor_wsl_env/data/enwik8` (WSL mount); GPU model not stated in main README (siblings say RTX 3060); enwik8 itself not bundled.
4. **Throughput gap:** end-to-end M1 is ~4% slower than M0 despite the 1.44× kernel win, due to SDPA's explicit causal decay `attn_mask`; author notes a fused FlashAttention-style decay kernel would close it (not implemented).
5. **Source-paper validity:** the 101-page origin paper is self-described as an LLM-generated conceptual draft with explicit no-validity-claims notice; its headline claims (E0–E6, 1.8652 bpc @4K etc.) are **not** reproduced in this repo — only the Möbius-kernel fragment is distilled and tested.
6. **exp5 commutator test (honest negative):** 50%+50% warm-unrolling of a layer slab does NOT beat the R=1 baseline (C0 final Δ=+0.0024, gates drift a1→0.97/a2→0.19); commit 52386a7 records "Verify Proposition 6 (1+eps collapse) and disprove untested 50%+50% warm-unroll fix".
7. **Numerical notes (verified in code):** eps=1e-5 in `den_r` is safe as F→0 (alpha→0 linearly); bf16 eager variant (`mobius_boost_bf16`) skips FP32 — less exact than the Triton kernel; W8A8 drift eval is zero-calibration per-tensor INT8 only (no per-channel calibration).

---

## 4. SOP-9 — Full-Branch / PR / Issue / Release Excavation

- **Branches:** `main` only (verified via `gh api …/branches` and local clone; no non-main branches, no main-vs-branch diffs possible).
- **Pull requests:** 0 (state=all). **Issues:** 0 (state=all). **Releases:** 0.
- Repo is single-branch, single-author, no review history.

## 5. SOP-10 — Author Graph (`lianglongwu01`)

Profile: no name/bio/blog/location/company/twitter set; account created 2018-08-27; 0 followers, 0 following; **6 public repos**:

| Repo | Lang | Stars | Updated | Relevance |
|---|---|---|---|---|
| fused-mobius-transformer | Python | 1 | 2026-12-31 | root portal |
| **selective-nope-lastkv** | Python | 0 | 2026-12-31 | **direct sibling**: Single-SDPA Selective NoPE-Only LastKV, 17.4× KV reduction, **fused ragged Triton kernel** `selective_lastkv/triton_selective_lastkv.py` (6.85–14.69× vs zero-padded SDPA; deterministic zero-atomic backward) |
| **zero-fixpoint-banach** | Python | 0 | 2026-12-31 | **direct sibling**: router-free dynamic depth for Looped Transformers; strict spectral contraction ‖W_v‖₂+‖W_s‖₂<1, bias=False zero-fixpoint, row-stochastic attention; **Lean proof draft** `lean/Theorem8_BanachCert.lean` (explicitly NOT compiler-checked — `lean`/`lake` not installed); 100% zero-shot 2×+ depth extrapolation on pointer-chasing/XOR-parity (synthetic tasks only — honestly scoped) |
| examples-of-web-crawlers | Python | 0 | 2026-05-22 | unrelated (web crawlers) |
| pentagi | – | 0 | 2026-10-13 | unrelated (pentest agents) |
| rea | – | 0 | 2026-10-07 | unrelated (reverse-engineering agents) |

All relevant repos are single-branch (`main`), MIT-licensed.

## 6. SOP-18 — Nested-Link DAG

Full machine-readable DAG saved to **`NESTED_LINKS_DAG.json`** (this directory). Summary:

- `fused-mobius-transformer` → distills `evaccorp/spinor_loop_transformer` (78 stars, no license, files: README.md + spinor_loop_transformer.pdf only; PDF downloaded, 1,036,514 bytes, text-extracted for §2.2) and combines with `Zefan-Cai/LastKV` (476 stars, MIT).
- LastKV → HF collection `ZefanCai/lastkv` + models `LastKV-Qwen4-Preview` (Apache-2.0, base Qwen/Qwen4-35B-A3B, 20 likes), `LastKV-H3` (MIT, text-to-video), `LastKV-NVS-DL3DV`, `LastKV-NVS-Objaverse` (both MIT) + blog `zefancai.com/en/blog/lastkv/` ("Last Layer KV Cache is All You Need").
- Datasets: enwik8 (referenced, external path), TinyShakespeare (bundled `data/tinyshakespeare.txt`).
- No arXiv links, no other outbound links found in READMEs or code comments (grep-verified across all three repos).

## 7. SOP-19 — Turn-0 Domain-Stripped Interposition

Stage-B bare-operator text (gyroaddition in Poincaré ball, SO⁺(D,1) boost on celestial sphere, Householder/conformal Jacobian with κ_conf, fused Triton fwd+bwd with scalar-only gain, spherical cosine attention with decay bias + RoPE + GQA, cross-layer KV sharing with sliding window, Newton–Schulz polar optimizer, Banach fixed-point recurrent variant) was run through `portal_ingest_interpose.py` → **`interpose_hits.json`** (this directory). Result: **5/7 pillars hit**, RAG archive live (14.8 MB sqlite, 880-node claim).

| Pillar | Hit | Score | Matched primitives | Archive nodes surfaced |
|---|---|---|---|---|
| architecture_silicon (HoloSphere/SiliKernels) | **HIT** | 7 | fast_transform (kernel, spectral), recurrent_loop_state_transport (contraction, fixed-point, recurrent), hardware_memory_sparsity (cache) | Track S164 FWHT/Monarch HoloSphere-V5, S156b Monarch bias, S126 HoloEmit PTX/AVX-512, S189 SiliSphere |
| pure_math_formal (math0/quotient-lp/incentre) | **HIT** | 3 | riemannian_sectional_curvature ("sectional curvature"), formal_lean_certificate (certificate, unconditional) | S204 Farkas peeling, S21h Lean certificate compiler, S21d Krawczyk/Sylvester, S105 Chow matroid |
| optimization_quantization (SiliQuant/Weft) | **HIT** | 2 | convex_covering_packing ("quantization"), asymptotic_crossover_finite_regime ("bf16") | S77 siliquant lattice quantization, S67 BlockH4, S31 weight-space misfolding, S175d LoRA-ES |
| bio_connectome | HIT (weak) | 1 | neural_belief_message_passing ("damping" — lexical only) | S162/S102 MaleCNS connectome, Portals P221/P106 — **lexical false-positive, no operator match** |
| verification_swarm | HIT (weak) | 1 | eval_governance_efficiency ("cache" — lexical only) | S160, S168, S201, S147 — **lexical false-positive** |
| historical_heritage (Bayt al-Hikma) | **miss** | 0 | — | — |
| physical_engineering | **miss** | 0 | — | — |

Direct RAG hits were mostly lexical noise (ramanujan, cave-expedition, S122 x/π, S138 heritage fractals…). **Archive keyword probe (my direct sqlite query):** ZERO nodes for `mobius`, `gyrovector`, `lorentz`, `loxo`, `gilbert`; nearest exact-operator nodes: `op:cayley_su2_unitary` ("[SU(2)] Rational Cayley SU(2) Unitary Holonomy (S^3) — SFU-free rational Cayley map into unit quaternions SU(2) ≅ S^3, Hopf residual, associative prefix holonomy", is_verified_cert=1), `hf:ahrazzle/holosphere-v2-cayleysu2-15m`, Track S131 (rational Cayley spherical residual steering), Portal P115 (Hopf-S³ micro-LM), Portal P200 (local-hopf-problem on S²×S²), Track S119 (spinor-Barrington SU(2)), Track S23b (Poincaré-disk SL(2,ℤ)).

### Pillar convergence & obstruction assessment

**(a) SpinorFlow / Loxo-Rel / S²-S³ LLG-BAOAB / Cayley-Möbius / Hopf lift — STRONG conceptual convergence, exact-operator obstruction.**
The source paper *derives* exactly our pillar-(a) mathematics: SO⁺(D,1) as the full conformal automorphism group of S^{D−1}, PSL(2,ℂ) ≅ SO⁺(3,1) at D=3 collapsing to **Landau–Lifshitz–Gilbert flow on S²** (Theorem 2), Clifford boost elements in Spin⁺(D,1), Majorana spin-½ boundary realization, and a tangent **Cayley retraction** (Remark 2). The kernel's gyroaddition `p ⊕ s` on the sphere is the Lorentz-boost action on the celestial sphere — the same conformal group action our SpinorFlow/Cayley-Möbius pillars study. **Obstructions:** (i) the archive has no Möbius/gyrovector/Lorentz node — nearest is the *associative* Cayley SU(2)≅S³ holonomy, while gyroaddition is **non-associative/gyrocommutative** (the repo's own exp5 commutator test shows composition order matters: 50+50 unroll fails to recover baseline); (ii) the repo implements only the damped decay bias, **not** the paper's ε-Loxo-Rel Doppler-survival transport or LLB interior dynamics; (iii) origin paper is an unverified LLM-generated draft.

**(b) SiliKernels / HoloSphere / Weft / SiliQuant — partial convergence.** Converges on: single-pass fused fwd+bwd Triton kernels with FP32 accumulate, scalar-only parameterization eliminating the [M,D] `dw_part` intermediate (their stated 1.44× kernel win), tanh-saturation boundary stability with measured sphere preservation (radius_err 2.48e-5), κ_conf=5.44× gradient-conditioning bound, and zero-calibration W8A8 drift evaluation. **Obstructions:** their kernel is elementwise O(D) per row — no SRAM-tiled matmul/attention tiling analysis; quantization studied only as per-tensor INT8 drift on Euclidean weights, **not** quantization on the curved manifold; sibling `selective-nope-lastkv` does add a fused ragged attention Triton kernel (6.85–14.69×) — the strongest kernel-systems convergence point.

**(c) math0 / quotient-lp / incentre / hyperbolic / exact-obstructions — partial.** Hyperbolic geometry (Poincaré ball, curvature −1/D) is present and the κ_conf bound is an exact closed-form obstruction-style result; sibling `zero-fixpoint-banach` includes a Lean Banach-certificate proof draft. **Obstructions:** no Lean/mathlib formalization in the main repo; the Banach draft is explicitly not compiler-checked; no exact-obstruction theorems (the paper's theorems are unverified draft claims).

**(d) Bayt al-Hikma — MISS, correctly.** Zero primitive matches; no historical-geometry vocabulary smuggled in. No exact operator match → excluded per Law-5 guard.

### Steelman hypotheses & falsifiable kill gates (for gpt-6.3-astra follow-up)

1. **H1 (sphere-constrained residual):** Constraining the residual stream to S^{D−1} with conformal-boost (gyroaddition) updates is a strict, norm-preserving generalization of Add+RMSNorm with condition-number-1 pointwise Jacobian. **Kill gate:** at ≥50M params on FineWeb-Edu with ≥4K context, iso-FLOP/iso-time Möbius arm must beat fused-RMSNorm arm by ΔBPC ≤ −0.05 at the longest extrapolation across ≥3 seeds; if Δ ≥ 0 or within seed noise → dead.
2. **H2 (collapse attribution):** The RoPE+Muon 8× extrapolation collapse is driven by unbounded RoPE phase/logit growth and is ~90% curable by bounded per-head decay bias. **Kill gate:** larger-scale dissection must show Damped-only arm recovers ≥90% of the fix while Möbius-only and NoPE-only arms fail; if Möbius-only matches Damped-only → attribution falsified.
3. **H3 (κ_conf gradient bound):** Backward gradient conditioning is governed by κ_conf = ((1+V)/(1−V))². **Kill gate:** V-sweep {0.2, 0.4, 0.6, 0.9} at fixed everything else must produce extrapolation stability monotone in κ_conf, including predicted collapse at V=0.9 (κ=361×); if no collapse at V=0.9 → the paper's gradient-conditioning claim is falsified.
4. **H4 (selective KV sharing):** Position-free heads can share donor-layer KV (17.4× compression) without quality loss while position-sensitive heads keep local windows. **Kill gate:** independent 2-seed × 2-corpus replication with a single fused SDPA must show P2 ≤ P1 at every eval length; any regression → dead.
5. **H5 (geometric exactness):** The kernel update equals the SO⁺(D,1) Lorentz-boost action on the light-cone slice to FP64 precision (paper Remark 2). **Kill gate:** numerical check of kernel vs explicit Lorentz-boost formula must agree to <1e-12; any mismatch → the geometric interpretation (and H1's justification) collapses.
6. **H6 (looped unrolling obstruction):** Repeating a trained slab with gated rescaling cannot beat the single-pass baseline at iso-compute (non-associativity/gyrocommutativity obstruction). **Kill gate:** if any warm-unroll scheme beats R=1 baseline at iso-compute across seeds → H6 dead, looped-depth scaling revives.

---

## 8. Harvest artifacts in this directory

- `NESTED_LINKS_DAG.json` — SOP-18 link graph (nodes + edges + fetched metadata)
- `interpose_hits.json` — SOP-19 raw interposition output (pillar matrix + RAG hits)
- `interpose_stderr.log` — interposition stderr (empty)
- `MOBIUS_PORTAL_DOSSIER.md` — this file
- `VIBE_NANO_MOBIUS_RECEIPT.md` — ≤25-line executive receipt
- `BRIEF_VIBE_NANO_MOBIUS_EXCAVATE.md`, `vibe_nano_mobius_excavate.log` — pre-existing
