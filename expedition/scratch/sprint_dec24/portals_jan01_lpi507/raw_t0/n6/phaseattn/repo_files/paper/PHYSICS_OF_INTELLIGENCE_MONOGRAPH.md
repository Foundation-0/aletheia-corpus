# The Physics of Intelligence: Ten Thermodynamic, Geometric, and Algebraic Laws of Finite-Energy Neural Memory

**Author:** James Jackson (`@unifiedenergy11`, Independent Systems & Physics Researcher)  
**Engine & Patch:** PhaseAttn Engine v10.0 (`llama.cpp` Vulkan/CPU commit `1579b0254` + `llamacpp/phaseattn_llamacpp_vulkan_v10_1579b0254.patch`)  
**Verification:** 13 Cross-Language Python + Rust (`phaseattn-gpu.exe`) SHA-256 Sealed Receipts on AMD Radeon 8060S (Vulkan 1.4, RDNA 3.5)  
**Master Receipt #13:** `benchmarks/phaseattn_v10_intelligence_physics_receipt.json` (`sha256: 942be23667dd00d9...`)  
**Ecosystem:** `github.com/jacksonjp0311-gif/phase-attn` | `huggingface.co/unifiedenergy11/PhaseGemma4-26B-A4B` | `PhaseGemma4-31B` | `PhaseQwen4-35B-A3B`

---

## Abstract

Across **13 bare-metal GPU receipts**, **5 real unmodified pretrained models** spanning **4 distinct architectures** (`Qwen2.5-1.5B/7B`, `Llama / SmolLM2-1.7B`, `Qwen4-35B-A3B`, `Gemma 4 31B`, and `Gemma 4 26B-A4B`), and **8 openly published falsifications (`X1` through `X8`)**, we crystallize a **ten-law physical framework** governing neural attention, memory persistence, and finite-energy cognition.

While Laws I through VII (Engine v1.0 through v9.0) established *Phase Memory Physics* (reducing `256K` KV VRAM by `17.7x` to `0.299 GiB` while beating uncompressed FP16 speed by `+15.0%` and blind coding wall time by `20.0%`), **Engine v10.0 adds Laws VIII, IX, and X**, proving that the same symmetry, lattice, and softmax-thermodynamics laws govern **uncompressed FP16 cognition**, **multi-mind algebraic composition**, and **offline memory consolidation**:

1. **Law VIII (Excitatory / Inhibitory Phase Transitions in Uncompressed FP16 Cognition):** Using a zero-confounder causal pre-decision probe (`prompt_n=1` on the final `<thought|>` token strictly *before* Token `#0` is sampled), pure FP16 archive free-energy pull ($\Delta F = \text{LSE}_{\text{arch}} - \text{LSE}_{\text{front}}$) achieves **`1.0000` AUROC** separating present memories from adversarial absent traps at `5.6K`, `20.1K`, and `39.3K` tokens on `Gemma 4 26B-A4B` (`L23=1.00, L29=1.00`) and at `12.2K` on dense 60-layer `Gemma 4 31B`. On `31B`, per-layer causal AUROC reveals an exact cognitive E/I circuit: **`L35 (0.98) -> L41 (1.00 Excitatory Ignition) -> L47 (0.07 = 0.93 Inverted Inhibitory Negative-Cone Gate) -> L53 (1.00) -> L59 (1.00 Synthesis Lock)`**. At `39.3K` pure FP16 context rot (`fact_07 -> NOT_FOUND`), pre-decision `df_m` dips to the lowest of all 10 facts (`+0.398`) while MoE router entropy spikes to the #1 highest of all 20 queries (`4.211`) before a single output token is generated.
2. **Law IX (Associative Memory Algebra & Composable Multi-Cartridge `.phasepkt` Minds):** Mounting two completely independent frozen `~16K`-token minds (`Mind A = 17,477 tok`, `Mind B = 14,946 tok`, `0` archive re-prefill tokens) collapsed `0/10` until exact Law I `U(1)` RoPE phase shifting (`freq_base_swa = 10,000, dim = 256`) was applied to the 25 local SWA layers, instantly unlocking **`10/10` Single-Cartridge recall and `10/10` (`40/40` fields) Cross-Cartridge Multi-Hop Synthesis** in **`1.90s - 2.30s`** (`67.9x - 82.3x` faster than `156.29s` re-prefill, `28.9 - 30.0 t/s` on `phase_q2`; `10/10` Single & `7/10` Cross-Hop / `10/10` Mind B with global `U(1)` shift on `1.125b phase_e8`).
3. **Law X (Live GPU L4 "Sleep" Consolidation & High-Dimensional Multipole Geometry):** On real `20,121`-token `Gemma 4 26B-A4B` archives, offline L4 "Sleep" consolidation (protecting BOS sinks + cross-layer `V_nope` semantic-surprise spans verbatim while merging routine runs into compact centroids) holds **`10/10` exact recall at `2x`, `4x`, AND `8x` global token compression (`36.07 t/s`, `+23.8%` faster than `1x`)** AND **`10/10` on `1.125b phase_e8 + 4x` L4 Sleep (`~88.6x` combined global KV compression at `31.94 t/s`)**, while blind eviction and naive 1-moment mean pooling collapse to **`0/10`**. On maximally dense, non-repetitive real WikiText-2 encyclopedia prose (`14,522` tokens), L4 Sleep lifts `2x` recall **`7x` over blind eviction (`1/10 -> 7/10`)** and exposes the honest Shannon entropy floor at `4x` (`3/10` vs. `0/10`). Meanwhile, Gate 3A cleanly falsifies unscaled Cauchy-Schwarz block routing (`X8-Cauchy`: `1/8` in `D=512` due to $\sqrt{D}=22.6$ blowup) while verifying `8/8` (`cos=1.0000`) directional/cumulant `F(q,B)` capture at just `5%` of blocks (`2.56x - 4.00x` tile speedup).
4. **Gate 4 Weight & MoE Router X-Ray:** On real `Gemma 4 26B-A4B` weights (`15.769 GiB`), `84.77%` (`13.367 GiB`) sit in MoE experts while all routers/norms occupy `43 MiB` (`0.27%`). `H64` collapses `blk.23.attn_k` kurtosis (`6.082 -> 3.363`, `alpha = 0.679` E8 / `0.889` Q2), projecting `8.384 GiB` (`H64+Q2` experts) or `5.393 GiB` (`H64+E8` experts), and Law IV variance-matched scaling cuts MoE router entropy drift `~100x` (`+0.052 -> +0.0001` nats).

---

## 1. The Ten Laws of Finite-Energy Neural Memory (Unified Summary)

| Law | Name | Core Mathematical Invariant | Verified Bare-Metal Proof (Receipts #1 - #13) |
| :---: | :--- | :--- | :--- |
| **I** | Lossless Gauge Reduction | Strip `U(1)` RoPE, NoPE shift, `8x` QSA pooling, `1.60x` `K=V` adjoint symmetry before quantizing | `6.6228 == 6.6228` QSA parity; `1.60x` lossless `Gemma 4` `K=V`; `0/10 -> 10/10` SWA `U(1)` mount |
| **II** | Isotropic Crystal Packing | `H64` mixing + `2 KB` `E8` LUT; exact Sylvester-Gosset `H64` $\subset$ `E8` (`64/64` roots, $\alpha=1.0$) | `2.10x` 32K Vulkan decode (`3.18 -> 6.67 t/s`); weight kurtosis `6.08 -> 3.36` (`alpha=0.680`) |
| **III** | Biphasic Stability | Separate closed-loop FP16 L1 working frontier (`78.5%` mass) from open-loop episodic archive | `0.000000` L3 CPU diff; token-#1 post-restore wake-up (`0/10 -> 10/10`) |
| **IV** | Free-Energy Equalization | Stein/Pythagorean $\Delta F = \frac{1-\alpha}{2\alpha}\sigma_0^2$ (`+0.4704` nats predicted) + $\beta_{\text{ent}} = \alpha^{-1/2}$ | `+0.44..+0.50` nats live on GPU; `+0.0042` nats `phase_q2`; `~100x` MoE router entropy cut |
| **V** | Depth Anatomy & `.phasepkt` | Static spectral bus ranking (`Qwen4 L35` #1, `Gemma4-26B L23` #1) + signed portable packets | `132 MB` Qwen4 32K (`1.65s`); `222 MiB` Gemma4 122K (`1.73s`, `954x` faster) |
| **VI** | Zero-Flag REM-Thermometer | $\phi_f(h) = \text{LSE}_f - \ln(n_{\text{front}})$ auto-calibrates negative-cone heads (`phi_f < 1.0`) | `40/40` exact across `31B` + `26B-A4B`, `7.2148` PPL `Qwen4-35B`, ZERO manual flags |
| **VII** | 3-Tier Fractal Hierarchy | `L1 FP16[512] -> L2 Q2[8K] -> L3 E8[256K+]` exact 3-way online-softmax Split-K merge | `0.299 GiB` 256K (`17.7x` cut), `+15.0%` faster than FP16 @ 16K, `20.0%` faster `CODE-24` |
| **VIII** | FP16 E/I Cognitive Phase | Causal pre-decision $\Delta F(l,h)$ separates Present vs. Absent (`1.0000` AUROC) & maps E/I circuit | `31B`: `L41(1.00) -> L47(0.07 Inhibitory) -> L53/59(1.00)`; `39.3K` rot: MoE `H=4.211` (#1) |
| **IX** | Associative Memory Algebra | Independent `.phasepkt` minds compose via SWA `U(1)` rotation + global NoPE/LSE fusion | `17.5K + 14.9K -> 32.4K` in `1.90s` (`82.3x` faster), `10/10` Single + `10/10` (`40/40` fields) Cross-Hop |
| **X** | L4 Sleep & Multipole Law | Cross-layer `V_nope` surprise preserves rare spans verbatim while merging routine runs into centroids | `10/10` at `8x` (`36.1 t/s`) & `~88.6x` (`E8+4x`); `7x` over blind eviction on WikiText-2 (`7/10` vs `1/10`) |

---

## 2. Universal Isomorphism Matrix: Physics, Transformer Silicon, and Biology

To keep science strictly separate from metaphor, the table below labels every cross-domain link as either a **Mathematical Identity** (the exact same equation holds) or a **Structural Convergence** (distinct physical substrate obeying the same finite-energy engineering constraint):

| Universal Principle | Mathematical Physics | Transformer Silicon (PhaseAttn v10) | Biological Neuroscience | Epistemic Status |
| :--- | :--- | :--- | :--- | :--- |
| **Symmetry Stripping** | Quotienting continuous gauge orbits (`U(1)`, $\mathbb{R}^d$) | Unwinding RoPE carriers, `K=V` NoPE fusion, `8x` QSA pooling | Retinal / cortical predictive coding (subtracting stationary DC signals before spiking) | **Structural Convergence** (shared rate-distortion optimality) |
| **Closed-Loop vs. Episodic Split** | Fast-slow dynamical timescale separation | L1 FP16 Working Frontier (`512`) -> L2 `Q2` Session (`8K`) -> L3 `E8` Deep Archive (`256K+`) | Prefrontal Working Memory (ms-s) -> Hippocampal Active Session (min-hr) -> Neocortical Archive | **Structural Convergence** (forced by closed-loop stability & bandwidth) |
| **E/I Homeostatic Gain Control** | Two-moment free-energy balance in Boltzmann partition sums ($\exp(\beta E)$) | Excitatory ($\phi_f > 1$) vs. Inhibitory Negative-Cone ($\phi_f < 1$, e.g. `31B L47` `0.07` inverted) + $\Delta b_{\text{auto}}$ | Cortical Excitatory (Glutamate) vs. Inhibitory (GABA) E/I homeostasis preventing runaway background noise | **Mathematical Identity** on partition-sum stability; **Structural Convergence** on substrate |
| **Associative Composable Recall** | Associativity of log-sum-exp partition fusion across disjoint ensembles | Multi-cartridge `.phasepkt` mounting (`10/10` 4-field cross-brain synthesis, `0` re-prefill) | Combining distinct episodic schemas inside working memory without re-experiencing either episode | **Mathematical Identity** in LSE space (up to non-commutative causal cross-attention) |
| **Surprise-Gated Sleep Consolidation** | Rate-distortion compression proportional to local Shannon surprise | Offline L4 Sleep (`V_nope` surprise preservation + routine centroid merging: `10/10` @ `8x`, `7/10` on WT-2) | Hippocampal sharp-wave ripple replay consolidating high-salience episodes during sleep while pruning redundancy | **Structural Convergence** (both bounded by Shannon information density!) |

---

## 3. Complete Honest Falsification & Boundary Registry (`X1` - `X8`)

1. **`X1` - `X4` (v1.0):** Cross-head SLSC (`0/3`), `avg_pool(9)` high-pass, single-pass Logit-Lens (`0.50-0.61` AUROC), and query-agnostic token eviction (`H2O 0/5`, `SnapKV-blind 0/5`).
2. **`X5` (v8.0):** Naive late-rank static water-filling (`[L53, L41]`) collapsed `0/10` on `Gemma 4` ISWA under `b=0`, revealing the Hybrid-SSM vs. ISWA Boundary Law (`[L59, L5]` `10/10`).
3. **`X6-Active` & `X6-Confab` (v10.0 Gate 1):** Active `cone:0.20:1.0` bias left pure-FP16 `39.3K` recall unchanged (`8/10`, `10/10` traps), proving negative-cone damping is specifically a mixed-precision quantization stabilizer. Further, scalar `df_m` detects **Type-I Context-Rot Drop** (`fact_07`, `1.0000` AUROC) but does NOT catch **Type-II Neighbor Confabulation** (`fact_02` copying `fact_01`, where `df_m = +0.548` stays locked onto the wrong real neighbor).
4. **`X7-SSM` & `X7-E8` (v10.0 Gate 2):** Recurrent SSM states (e.g., `Qwen4` Gated DeltaNet) are non-commutative and path-dependent; multi-cartridge algebraic composition natively targets ISWA / pure-attention architectures (`Gemma 4`: `10/10` Single + `10/10` Cross-Hop in `phase_q2`, dropping to `7/10` Cross-Hop in `1.125b phase_e8`, and zero cross-cartridge prefill interaction prior to query time).
5. **`X8-Cauchy` & `X8-Shannon` (v10.0 Gate 3):** Unscaled Cauchy-Schwarz block routing (`q^T k_mean + ||q|| r_B`) FAILS in `D=512` (`1/8` to `4/10` capture) due to $\sqrt{D} = 22.6$ isotropic blowup, whereas directional/cumulant `F(q,B) = q^T k_mean + 0.5*||q||^2*sigma_B^2` achieves `8/8` (`cos=1.0000`) at 5% blocks. Likewise, offline L4 Sleep obeys Shannon information density: `10/10` up to `8.0x` (`~88.6x` with `E8`) on redundant telemetry, dropping to `7/10` (`2x`) and `3/10` (`4x`) on maximally dense non-repetitive WikiText-2 prose (still `7x` higher than blind eviction `1/10` / `0/10`).
