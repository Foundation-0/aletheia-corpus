# `/boost` Deep Research Synthesis — 6 Portals / 7 URLs (2026-12-02)

Verified read-only deep investigation + adversarial audit across all 7 user-provided URLs (`Law 4` `N0` prior art, `SOP-9`/`SOP-10`/`SOP-16`/`SOP-18`/`SOP-19`, `Law 5` anti-smuggling).

## 1. Portal Summary & Verified Technical Highlights

1. **P1 — `arXiv:2405.07987v5` (*The Platonic Representation Hypothesis*, Huh et al., MIT):**
   - Binary-NCE / InfoNCE under deterministic bijective observation converges to PMI kernel; symmetric Eq. (6) forces constant $c_X$: $\langle f_X(x_a), f_X(x_b)\rangle = K_{\mathsf{PMI}}(x_a, x_b) + c_X$.
   - `mKNN` adopted because CKA showed weak alignment; lossy/stochastic projections and alignment metrics remain open (Sec. 6).
   - Repo: `minyoungg/platonic-rep` (`★748`, public); `SOP-10` siblings: `vqtorch`, `LTE`, `overparam`.
   - `SOP-19` Law-5 guard: `architecture_silicon (kernel)` is a lexical false positive (`REJECTED_LEXICAL_SMUGGLE`); `SOP-16`: `NO_FORCED_BRIDGE`.

2. **P2 — `Plato's Key` (`hazyresearch.stanford.edu/blog/2026-11-25-platos-key`, Cheng, Liu, Yau, Ré) — `Portal 129` Law-1 Re-Entry:**
   - Closed-form $O(d)\times\mathbb{R}_+$ Procrustes map $\hat{z}_B = \mu_B + sR(z_A - \mu_A)$ across 20 model pairs, 8,800 facts / 16 relations, `<5,000` train facts, and **12 base LLMs (8 families)** extracted from `__NEXT_DATA__` + 112 SVG tooltips: **`Qwen2.5-1.5B`**, `Qwen2.5-7B`, `Qwen2.5-14B`, `Gemma-2-9B`, `Gemma-2-27B`, `Llama-3.2-3B`, `Llama-3.1-8B`, `Mistral-7B`, `DeepSeek-7B`, `Falcon3-7B`, `Granite-3.1-2B`, `GLM-4-9B`.
   - Exact **`Qwen2.5-1.5B`** anchor scores: `1.5B→7B` `43%` (self `65%`), `7B→1.5B` `39%` (self `63%`), `14B→1.5B` `38%` (self `63%`), 3-hop `1.5B→7B→14B` `99.2%` retention (`44.1% vs 44.5%`).
   - Headline metrics: `41%` median swap (`73%` of `55%` self-swap; `75%` cross-family); `mKNN` layer selection collapses to **`4.5%`** (peaks at `5%` depth vs functional swap at `22–38%` depth); 47 3-hop chains median `99%` (max **`103.4%`** on `Gemma-2-27B→Llama-3.1-8B→Llama-3.2-3B`); dark memories `56%` stored, `18%` (`267/1,463`) recovered via rotated donor keys vs `<=1.1%` controls.
   - Clean local `Track S121` Probe B baseline (`$HOME/Projects/expedition/track-s121-wave11-loopcd-plato/w11_live_loopcd_platosphere_results.json`): `ols_over_frob_ratio = 0.9674–0.9855`, `N_train <= 49` (`28,28,49,28`), `32` test swaps, `Frob = OLS = ShellNorm = 0.3116`, **`SphereMap` quadrupole removal `FALSIFIED` (`0.2447`, `-6.69 pp`)**, dark memory `0/111` vs random `2/111`.
   - Nested links: `arXiv:2607.10034` (`HazyResearch/hebbian-mlps`), `2503.04429`, `2503.15299`, `2304.14767`, `1805.11222`; siblings: `HazyResearch/{intelligence-per-watt (2511.07885), m2 (Monarch Mixer), based, lolcats, flash-fft-conv, ThunderKittens, HipKittens, Megakernels, ncm, cartridges, minions}`. `SOP-16`: `NO_FORCED_BRIDGE`.

3. **P3 — `arXiv:2403.17844v2` (*MAD: Mechanistic Design and Scaling of Hybrid Architectures*, Poli et al.):**
   - 6 synthetic iso-state (`4,096`) tasks validated across `500+` models (`70M–7B`) on The Pile.
   - **Decisive Footnote 8 (Sec. 4.1 / Fig. 4.2):** Pure IsoFLOP optimal attention ratio is `25%`, **and state-optimal striping shifts the optimal ratio to `10%`** (converging with `Zoology`'s `6.3–10%`!).
   - Byte-level reversal (Sec. 4.3): pure attention `Transformer++` loses at ALL byte-level IsoFLOP budgets (corroborating `HoloSphere-V3` `-1.0102 BPB`).
   - Repo: `athms/mad-lab` (`★153`, public, open PR `#6: Fix weight decay`); `SOP-10` siblings: `learning-from-brains`, `xai-brain-decoding-benchmark`, `fast.cu`. `SOP-19` Law-5 guard: `physical_engineering (manipulation)` is a lexical false positive; `SOP-16`: `NO_FORCED_BRIDGE`.

4. **P4 — `arXiv:2312.04927v1` (*Zoology: Measuring and Improving Recall in Efficient Language Models*, Arora et al.):**
   - AR Hits (`6.4%` of tokens) explain `82%` of the PPL gap between attention and gated convolutions; exact MQAR complexity bounds (Prop. 4.3, Thm. 4.4–4.5).
   - Adding `6.3–10%` attention beats pure Attention (`8.59 vs 9.44` PPL at `-18%` FLOPs); selective sparse attention (`k=256`) closes `85%` (programmatic) / `72%` (learned) of the AR-slice gap (`97.4%` overall).
   - `HazyResearch/zoology` (`★296`, pushed `2026-03-22`, 5 non-`main` branches audited): `main` now hosts a full **2026 synthetic MQAR mixer suite** (`deepseek_nsa.py`, `delta_net.py`, `gated_delta_net.py`, `gla.py`, `mamba2.py`, `rwkv5.py`, `rwkv7.py`, `ttt.py`, `based.py`, `slide_attn.py`). `SOP-16`: `NO_FORCED_BRIDGE`.

5. **P5 — `github.com/tobi/dgx-station-autoresearch` (`main @ c0de06e6`):**
   - Public (`★116`, `Cargo.toml:21` `Apache-2.0`, no root `LICENSE` so GitHub API `license: null`). `DeepSeek-V4.1-Flash-1017` (`475.24 GiB`, 4-layer shared KV `[2,8,14,20]` -> `3.125 GiB/1M-ctx`) on `GB300 + RTX PRO 2000` sidecar (`CUDA_DEVICE_MODALITY=ATS`): `5s` vs `~250s` boot, `383.9–434.1` vs `253.6 tok/s`, MMLU-Pro `84.0% (168/200)`.
   - **Verified Primitives:**
     - `mattzcarey/everystate` (`MIT`, `★1,133`): **`16` TLA+ modules, `23` safety+liveness specs (`16` safety + `7` liveness), `27` broken/deadlock mutations** (`scripts/verify_specs.sh`) + Rust conformance tests.
     - Compute-kernel pointer-table expert hot-swap removes **`+0.50–0.70 ms/step`** Copy-Engine HOL stall (`#48`) + LFU shadow slab + `+3 GiB` graph-capture headroom.
     - Lock-free GPU-scope **last-arriver reduction** (`atom.global.acq_rel.gpu.add.u32`, PTX 7.0+ Ampere `sm_86` portable!), streaming cache hints (`ld.global.nc.L1::no_allocate.L2::256B`, `st.global.cg`), `2-UVA+4-HBM` wave interleaving (`#37`, `+96 tok/s`), cuBLASLt `5%` hysteresis (`#52`), lossless draft Cauchy–Schwarz pruning (`#45`).
     - **Critical `sm103_static_audit.ts` Blind Spots (`sm103-kernels-and-audit.md`):** `MMA` misses `mma.sync.aligned.m16n8k16`, `LDGSTS/TMA` misses `ldmatrix`, `BAR` conflates `MEMBAR/FENCE/SYNCS` — MUST fix before porting to `sm_86`! Caught `ffn_router_hc_megakernel_16` spilling `Stack 8 B, Spill S/L 8/8` despite zero-spill banner.
     - **Governance Lesson:** Single-scalar gating (`decode_tps_c1`) wrongly discarded best TTFT (`1,837 ms`) and concurrency (`C=16 599.6 agg`) runs `#54/#55`; adopt multi-metric Pareto gate + measured-negatives ledger. `SOP-16`: `NO_FORCED_BRIDGE`.

## 2. Prioritized Actionable Boosts
1. **Immediate (`EXP-Q129`):** Amend `PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`PRH v5`, `Plato's Key` + `Qwen2.5-1.5B` `38–43%`, `2607.10034`, `2503.04429`, `2503.15299`, `2304.14767`, clean `S121` Probe B `-6.69 pp`); queue **`Q129-Arm3-B`** (`Qwen2.5-1.5B` Base $\leftrightarrow$ Instruct Plato's Key open post-training question: $D_{\mathrm{skew}}^{\mathrm{tan}}$ / $\eta_{\mathrm{NN}}$ predicting `5%` vs `22–38%` crossover + oblique $P_{\mathrm{obl}} = R_k L_k^\top$ vs orthogonal Procrustes $sR$); queue Stage-2 `Zoology/MQAR` vs `MAD` Memorization tie-breaker.
2. **Systems/Architecture (`SiliKernels`/`Silqing`/`HoloSphere`/`SOP-13`):** Port `everystate` TLA+ + broken mutations; port Ampere `sm_86` lock-free last-arriver reduction, `L1::no_allocate.L2::256B` hints, wave interleaving, cuBLASLt `5%` hysteresis, and fixed-regex static SASS auditor; use `MAD` state-optimal `10%` attention + `HazyResearch/zoology` `main` benchmark + `intelligence-per-watt` (`IPJ`/`IPW`) on HF cards.
