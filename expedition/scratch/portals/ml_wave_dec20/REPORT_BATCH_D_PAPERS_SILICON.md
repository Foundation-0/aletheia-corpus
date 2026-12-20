# Batch D — Portal Excavation + Math↔Systems/ML Convergence Analysis (`LPI-205`, zero-skim `K-11`)

**Wave:** Dec 20, 2026 · **Portals:** 7 (4 papers, 1 course, 2 repos) · **Interposition:** `SOP-19` run on all 7 (`interpose_p1..7.json`) · **Why-peel:** `SOP-27` · **Falsifiable tests:** `Law 5` Stage-1, zero vocabulary smuggling.

Raw artifacts in this directory: `p1_abs.html p1.pdf p1.txt`, `p2_*`, `p3.html p3.txt`, `p4_ax.html p4_ax.txt p4.pdf p4.txt`, `p5.html p5.txt`, `weird_silicon_repo/`, `nomodem_repo/` (shallow clones, HEAD 2026-12-19).

---

## Portal 1 — arXiv 2612.21906: DuckIR (per-row-group local vector indexes)

**Exact title:** *Rethinking Vector Search in Databases with Local Indexes* (CIDR '27, Amsterdam).
**Authors:** Leonardo Kuffo, Simon van Noort, Peter Boncz — CWI Amsterdam. Open-source: `github.com/cwida/DuckIR` (DuckDB community extension).

**Core claim:** one local IVF index per DuckDB row group (~122,880 rows), built as *per-block metadata during ingestion*, instead of one global monolithic index bolted on behind `CREATE INDEX`. This defeats four standing problems they diagnose as a single root cause ("the index is designed *against* the database, not *with* it"): architectural mismatch (no concurrency control / buffer awareness), ingestion cost (HNSW hours to build, memory ∝ edges), distribution drift (stale centroids/edges/tombstones → costly global rebuilds), and the filtered-search barrier (pre-filtering needs all qualifying rowids before probing; post-filtering fails at high selectivity).

**Key operators/mechanisms:**
- Local IVF index bundled per row group; zone maps (min/max stats) prune whole row groups *before* index probing; morsel-driven parallelism (row group = morsel = one thread, vectorized chunks of 2048 rows); all threads share one concurrent top-k heap.
- Adaptive scan order intertwines pushed-down relational predicate evaluation with PDX dimension-pruning distance kernels (abort a distance computation once the partial sum cannot enter the current top-k). 1-bit importance sketches prune whole clusters.
- SAQ (adaptive bit-widths by per-dimension importance) reworked to run with PDX pruning → 8× compression competitive in scan speed.
- Drift is dissolved structurally: append-only row groups mean each new group's local index fits its own (shifted) distribution; deletes live in an external bitmap. No global rebuilds.
- Fully integrated: DuckDB query execution, checkpointing, WAL crash recovery.

**Empirical results (verbatim):** index construction **up to 30× faster** than DuckDB's HNSW VSS with **30–50% less memory** (up to 87% less with quantization); unfiltered search **11–33× faster than DuckDB VSS HNSW** (33× on SIFT5M at ~90% recall; 12× Agnews; 11× OpenAI-500K); local IVF vs global IVF costs only **~60% throughput at 90% recall** in the single-thread worst case, matching HNSW up to recall ~95%; filtered sweep: **~500 QPS @ 90% recall when 1% of rows pass**, ~250 QPS at 99%; selective predicates on the filter column beat global IVF **5–6× (≈1000 QPS @ 99.9% recall, single thread)**; predicate-evaluation pipeline (with row-group pruning) **~70× faster than PostgreSQL** at 0.1% tuples passing (~0.75 ms/query overhead capping QPS ≈1300); insertion orders of magnitude higher than HNSW; vs RaBitQ: SAQ-PDX wins above recall 0.95.

**Convergence to our pillars:** This is *SiliQuant/HoloSphere logic applied to DB storage*: per-partition local structure = our block-local operators; zone maps = cheap obstructions before exact search; PDX partial-distance abort = exact-operator early-exit like our FWHT/Had16 kernels; SQ8/SAQ = our a16/quantization frontier. **The drift-resilience-by-construction argument is a physics-style "conservation under locality" claim: change enters through new blocks, never through mutating old ones.**

---

## Portal 2 — arXiv 2405.07987: The Platonic Representation Hypothesis

**Exact title:** *The Platonic Representation Hypothesis* (ICML 2024, PMLR 235). Project page `phillipi.github.io/prh`, code `github.com/minyoungg/platonic-rep`.
**Authors:** Minyoung Huh*, Brian Cheung*, Tongzhou Wang*, Phillip Isola* (equal contribution, MIT).

**Core claim:** representations across AI models (different architectures, objectives, **and modalities**) are converging to a shared statistical model of reality — the "platonic representation" (Plato's cave; convergent realism; the Anna Karenina scenario of Bansal et al. 2021).

**Definitions (exact):** representation f : X → ℝⁿ; kernel K(xᵢ,xⱼ) = ⟨f(xᵢ), f(xⱼ)⟩; alignment metric m : 𝕂×𝕂 → ℝ. They use a **mutual nearest-neighbor metric**: the mean intersection of the k-NN sets induced by two kernels K₁, K₂, normalized by k (variant of Park et al. 2024 / Klabunde et al. 2023).

**Structure of argument:** (1) within-modality convergence grows with competence; (2) cross-modal: image embeddings in vision models align with text embeddings in LLMs; (3) alignment predicts downstream performance; (4) a **capacity hypothesis**: larger hypothesis spaces are more likely to cover the shared optimal representation (small models miss it — outlined ☆ vs filled ⋆); (5) selective pressures (task generality constrains the admissible representation volume as data/tasks scale).

**Empirical results (verbatim):** alignment between vision and language models rises **linearly** with 1 − bits-per-byte language-model score on the WIT caption dataset; better vision models align better with better LLMs; LLMs more aligned with DINOv2 score better on Hellaswag (linear trend) and GSM8K ("emergence"-esque trend). Also surveys brain-alignment (Antonello & Huth 2024; Conwell et al. 2022).

**Convergence:** This is the single strongest *general* support for our convergence-engine thesis: **independent systems trained on projections of the same reality converge in similarity structure** — exactly our math0/continuum "universal invariants under projection" position. The kernel/2-shadow formalism maps 1:1 onto our interposition Stage-A primitive stripping: similarity structure is the label-free invariant.

---

## Portal 3 — arXiv 2510.02670: Topological Invariance and Breakdown in Learning

**Exact title:** *Topological Invariance and Breakdown in Learning* (arXiv 2510.02670v1, 03 Oct 2025, cs.LG, CC BY 4.0).
**Authors:** Yongyi Yang (Univ. Michigan / NTT Research), Tomaso Poggio (MIT), Isaac Chuang (MIT), Liu Ziyin (MIT, corresponding: ziyinl@mit.edu).

**Main theorems (exact):**
- Setting: update rule U on a permutation-symmetric parameter tuple 𝒳 = {(wᵢ, aᵢ)}, properties **P1** (equivariance: PU(𝒳) = U(P𝒳) for P ∈ FSym(I)) and **P2-K** (K-Lipschitz-type continuity).
- **Lemma 1 (well-definedness) + Lemma 2:** equivariance + continuity ⇒ the induced neuron-update map is **bi-Lipschitz** below a **topological critical point η = 1/K**.
- **Theorem 1 (Main):** if U satisfies P1 and P2-K with η < 1/K, the neuronal set S evolves through **homeomorphisms** (diffeomorphisms if smooth) — all topological invariants of the neuron manifold are preserved for all time; neurons cannot merge unless identical at initialization, and cannot separate once merged.
- **Theorem 2:** under the same conditions Ŝ is a **probability isomorphism** — measure-preserving bijection, so even neuron *density* is conserved.
- **Above η = 1/K:** the map degenerates to a **continuous surjection** — topological simplification: the neuron manifold becomes coarser, merging neurons, reducing expressivity.

**Gradient descent & Adam (§5):** both proved to satisfy P1/P2-K in the small-η regime; the abstract framework is architecture- and loss-independent.

**Empirical results (verbatim):** 2/3-dimensional-neuron two-layer networks F(z) = Σᵢ aᵢ σ(⟨wᵢ, z⟩) (sigmoid) trained on random-teacher data, topology directly visualized; **Betti numbers (b₀,b₁,b₂) of the neuron point cloud** tracked on MNIST two-layer MLPs initialized on the 3-sphere surface ((b₀,b₁,b₂) = (1,0,1)): small η keeps topology invariant (while still learning — accuracy rules out "frozen at init"), large η changes topology. Fig. 5 averages 10 runs with std shading; sharpness via hessian-eigenthings.

**Discussion (their words):** connection to edge-of-stability → two-phase dynamics (smooth constrained optimization, then drastic topological simplification); Landau-type phase transitions (genus change = symmetry restoration, Ziyin 2024); learning-rate decay as "explore topology, then freeze it."

**Convergence:** **This is the Batch-D math crown jewel.** It gives a *conservation law for learning*: below a critical step size, a Noether-style symmetry (permutation equivariance) forces topological invariants to be conserved. That is exactly the shape of our continuum-invariants and holonomy-conservation programs — and it is a **falsifiable, architecture-free** claim we can attack with our own tools (Betti-number tomography of SiliQwen/HoloSphere weight clouds during training, η straddling 1/K).

---

## Portal 4 — arXiv 2612.27713 / AlphaXiv: REINFORCE-K

**Exact title:** *REINFORCE-K: Stable Asynchronous RL with KL-Regularized Importance Sampling* (arXiv 2612.27713v1, 17 Dec 2026, cs.LG, © NVIDIA; **#14 on alphaXiv trending**, submitted 20 Dec 2026; code ref NVIDIA-NeMo/labs-molt; X thread by Jian Hu @hijkzzz).
**Authors:** Jian Hu†, Yifan Zhang, Binfeng Xu, Hao Zhang, Linglin Jing, Shaokun Zhang, Yunheng Zou, Huiying Li, Jan Kautz, Yi Dong† (NVIDIA; †contact: jianh@nvidia.com, yidong@nvidia.com).

**Problem:** asynchronous RL = learner trains on rollouts generated by a stale engine. Mismatch has two sources: **weight lag** (older engine weights) and **kernel mismatch** (different GPU kernels for the same network, differing even at identical weights). Masks/clipping/score-centering buy stability by giving up exactness; **TII (trainer–inference invariance, REINFORCE Zero)** removes kernel mismatch kernel-by-kernel (hard even with a coding agent) and leaves weight lag untouched.

**Method (exact):** keep **unclipped IS** and add one term:
ℒ(θ) = −𝔼_μ[A·w(θ)] + β·D_KL(π_θ‖μ), estimated on sampled tokens as **D_KL ≈ 𝔼_μ[½(log w)²]** (Eq. 6–7; valid to third order in log w, Schulman 2020). Ten-line PyTorch loss (Alg. 1): `kl = 0.5 * log_w**2`; gradient grows only logarithmically in the ratio (vs w² for a variance penalty). β = 10⁻³ throughout (3 models 1.5B→35B, 2 tasks, policy lags 2→64, with and without TII).

**Theorem 1 (exact):** if every token ratio lies in [e⁻ᶜ, eᶜ] and κ(x) = (eˣ−1)/x, then **κ(−c)²·ε² ≤ Var_q(w) ≤ κ(c)²·ε²**, where ε² = 𝔼_q[(log w)²]; with |A| ≤ A_max, ‖s‖ ≤ s_max, **Var_q(wAs) ≤ A²_max·s²_max·(1 + κ(c)²·ε²)** — the IS update variance is on-policy variance times at most (1 + Var_q(w)). Constants → 1 as c → 0; for ratios in [½, 2] they are 0.52 and 2.08. Corollary: exit probability of the band ≤ ε²/c².

**Empirical results (verbatim):** long-horizon tool-calling agents (containers, ≤65,536-token contexts, verifier gives one episode verdict; eval = 83 held-out TBLite tasks, 5 attempts each): **Qwen3.5-35B-A3B: 47.5% (base) → 62.2% solved@1**, best of compared corrections (best seq-mask 60.5%, score-centering 56.6%, score-centering+penalty 59.0%). Dense **Qwen3.5-9B: only REINFORCE-K keeps training** (KL flat over 178 steps, reward 0.43 → peak 0.61; step-100 checkpoint +5.6 points solved@1; baselines stopped at collapse/stall — not equal-duration). Reasoning (DeepSeek-R1-Distill-Qwen-1.5B on MATH, lag 2, lr 3×10⁻⁶): REINFORCE-K on standard kernels **56.8% held-out / 29.2% AIME 25/26** vs IS+TII 56.6% / 27.1%; both KL ≈ 3×10⁻⁴ at step 5,000; the seq mask's mismatch grows to **≈40–70×** the penalty run and its accuracy degrades; token caps and masks collapse within ~2,000 steps.

**alphaXiv community note (exact):** Martin Marek flagged that calling KL(sampler‖trainer) a "reverse KL" is nonstandard (typically "forward KL"); author Jian Hu replied: *"In our actual training implementation, we indeed used reverse KL divergence; this discrepancy was an oversight introduced during AI-assisted text editing."* — recorded verbatim as an AI-assisted-writing artifact.

**Convergence:** The paper is a *variance control law for an exactness-preserving channel*: keep the unbiased carrier (IS), regulate only what drives its variance. This is our SiliSense/CEER "audit the residual, don't clip the signal" pattern, and the KL-targets-lag-not-kernels property is an information-geometric *invariant of the measured ratio*, not of its cause — the same cause-invariance move as our Stage-A stripping.

---

## Portal 5 — CS 221M (Stanford): Mechanistic Interpretability (Spring 2026)

**Site:** `cs221m.github.io`, materials on `github.com/rkapur102/cs221m-course`.
**Staff:** Thomas Icard (instructor); Atticus Geiger, Amir Zur, Jing Huang, Junyi Tao, Taka Yamakoshi, Rhea Kapur (contributors); Siri Vatsavaya (course manager). Design by Rhea Kapur; nav inspired by Notion's "A new shape for work"; trajectory visuals from **Goodfire, "Meandering on Manifolds" (Bigelow et al., 2026)** — `goodfire.com/research/stories-in-space`.

**Syllabus (5 weeks, causal-methods heavy):** W1: intro; review of LMs. W2: behavioral analysis & input attribution; probes for decoding activations. W3: causal methods; interventions for steering activations. W4: causal mediation analysis; **theory of causal abstraction**. W5: designing counterfactuals; automated causal interpretability. Extras: **pragmatic inference & Rational Speech Acts**; **sparse autoencoders**. Each lecture has Notebook + Slides + Readings; slide PDFs at `/materials/0X_slides.pdf`.

**Linked frontier paper (fetched, exact):** **"Stories in Space: In-Context Learning Trajectories in Conceptual Belief Space"** — Eric Bigelow, Raphaël Sarfati, Daniel Wurgaft, Owen Lewis, Thomas McGrath, Jack Merullo, Atticus Geiger, Ekdeep Singh Lubana (arXiv 2605.12412, 12 May 2026). Claims: (1) belief updates are well-described as **trajectories on low-dimensional structured manifolds**; (2) structure is consistent between behavior and internal representations, **decodable with simple linear probes to predict behavior**; (3) in-context learning = Bayesian-ish trajectory through a conceptual belief space.

**Themes distilled:** the field has consolidated around **causality as the organizing primitive** (probing → intervention → mediation → abstraction → counterfactual design → automation). The frontier open problems visible here: (a) a *theory of causal abstraction* (when is a circuit an exact abstraction of a computation?), (b) low-dimensional geometric structure of in-context belief updating (manifold trajectories — directly our HoloSphere/holonomy geometry of activation state), (c) RSA pragmatics as a bridge between information theory and social inference.

**Convergence:** "Stories in Space" is effectively our **s21e/s261 transverse-interpretability + holonomy** program published from the other side: activation state = point on a structured manifold; context = geodesic transport; probes = tomography. The math↔ML bridge to peel: *does in-context learning satisfy a transport equation on a low-dimensional belief manifold, and is its holonomy quantizable?*

---

## Portal 6 — `alesha-pro/weird-silicon` (SOP-9 + SOP-10)

**Repo:** Python, MITNC-1.0 (MIT + NO CLAUDE), created 2026-12-16, pushed 2026-12-19, **478 stars**. **Branches:** `main` only. **9 open PRs (SOP-9):** #9 Thales/Qwen explainer for cached views; #8 opt-in cached adapter views (Qwen3-8B CPU gen); #7 unified non-GPU CI verification harness; #6 CPU bit-exact verify via ITU-T H.264 reference; #5 dynamic CUDA tools + SASS weight-LDG register-taint proof; #4 remove popen shell call, guarantee temp cleanup; #3 restore missing `avc_atlas.py`, remove hardcoded GPU assumptions; #2 arbitrary idx_bits/depth-1/clamped k_in in lop3-net.

**Author's public repos (SOP-10, verbatim highlights):** **`llm.asm` (9,100★)** — "bare-metal UEFI Ring-0 self-evolving AI OS running Qwen4-35B-A3B on a single RTX 3090 in pure x86-64 NASM & SM86 SASS (150 tok/s, 64K ctx in 22 GB VRAM, Tiny C + hot-reload)" — zero Linux, zero CUDA, zero libc; `machine-code-llm-battle` (97★) — Qwen3-0.6B engines hand-written in raw x86-64 machine code by Gemini 4 Neon vs Claude Opus 5.5, both beating llama.cpp on CPU; `maya-inkling-mini` (236★) — Inkling 2 Mini on one RTX 3090, 131 tok/s plain / 231 with DSpark, 344K ctx; `inference-optimization-playbook` (204★) — 97 tested hypotheses on 4×RTX 3090 MoE speed; `exllamav3-glm53-4x3090` — GLM-5.3-Flash on 4×3090 (256K, vision, MTP, experts in RAM, mixed quants); `atlas` (85★) — per-tensor INT8/INT4/FP8 error/spectra/outlier tomography canvas; `4x3090-llm-benchmarks`, `laguna-dflash-4x3090`, `llama.cpp-mirai-s` (2.4-bit Qwen3.8-27B, 128K on 12 GB), `depth-harness`, `evalatro` (LMs play Balatro), `claude-memory-bridge`, KernelWiki.

**The five PASS experiments (exact hardware mechanisms):**
1. **`01-silicon-bframe`** — hijacks the fixed-function **H.264 decoder ASIC** (`weighted_bipred` + `Clip1_Y`): a 32-layer RGB denoising CNN compiled into a standard `static_nn.h264` (260.7 KB, **0 residual coefficients**). **51.23 FPS** on RTX 3090 NVDEC (SM=0%, DEC=100% — the shader cores idle while the *video pipeline* does ML), **76.38 FPS** on Apple M5 Pro VideoToolbox, +13.17 dB PSNR on Kodak24, **0/25,952,256 pixel diffs across 7 decoders** (bit-exact).
2. **`02-pte-tuning`** — hijacks **Linux x86-64 MMU 4-KiB page tables**: fine-tunes Qwen3-8B BF16 with **0 weight bytes modified** (SHA-256 identical before/after). Adapters are sparse 4-KiB page-pair swap lists (18.0–22.8 KiB, **89.7–113.6× smaller than LoRA rank-8**), applied via `mmap(..., PROT_READ, MAP_FIXED|MAP_SHARED, fd, src_offset)`; adapters share physical pages across processes; hot-switching = PTE rewrites (1.90 ms/layer, 38.24 ms for 8 layers; live attach 5,838 remaps = 54.96 ms). Recovers **99.27%/99.66%** of LoRA NLL gain (SQL-in-JSON: 100% valid JSON / 83.3% exact; Style-Math 95.8% exact); engine: `PTEGateLinear` learns a routing matrix over page groups, then prunes to a swap budget and exports `PTEADPT1` binary entries (uint32 dst/src page).
3. **`03-lop3-net`** — compiles 3-input differentiable logic-gate networks (Petersen et al. NeurIPS'22 difflogic, but on NVIDIA's native `LOP3.LUT` 3-input opcode, `m = 4a+2b+c`) into **6,493 `LOP3.LUT` SASS instructions, weights baked into the instruction stream (`imm8`) — 0 B weight VRAM, 0 weight LDG, 0 spills, 114.2 KiB ≤ 128 KiB L1 I-cache**; 32 samples packed per uint32 via SWAR; popcount/argmax carry-save adders in registers; **7.76–8.73 B samples/s** (25.7–119.8× vs cuBLAS FP16), bit-exact vs discrete PyTorch (100,000/100,000 votes).
4. **`04-lazarus-crc`** — **GF(2) affine CRC32 algebra + meet-in-the-middle**: resurrect 4 zeroed source holes (41–72 B) over **256⁴ = 4.29 B joint neural candidates in 2.04 ms** (C++17; 65,536-entry left XOR-delta hash table probed by right deltas against `target_crc ^ damaged_crc ^ right_delta`), then CRC32+SHA-256 cryptographic verification. 12/14 exact recovery on primary expressions (FIM beam with Qwen2.5-Coder-1.5B), 9/14 on random spans; full `.whl` resurrection replay `cmp = 0`.
5. **`05-codec-puppet`** — audio-driven talking head driven purely by synthetic motion vectors over 2 `I_PCM` reference frames: **0 client NN, 0 encoder, 0 DCT residual bytes** (450/450 P-frames CBP=0), 7.395 kbps (32 B median/frame), mouth r = 0.801 (GRID corpus s1).

**Killed experiment (their own NO-GO — rare honesty):** **TEX-KAN** — KAN activation cubes in RTX 3090 fixed-function texture units (tex3DLod→TEX.SCR.LL, hardware matched to 5.96e-8) **killed at 0.33–0.63× the speed of fused CUDA math** with a pre-registered ≥5× stop rule. Their culture: *"Not every weird-silicon idea beats boring math."*

**Comparison to our pillars:**
- vs **SiliKernels/HoloEmit** (SM86 SASS, PTX, AVX-512): same substrate; their LOP3-NET is the *instruction-stream-resident* extreme of our 0-DRAM program (our Had16/AVX-512 RHT + zero-dGPU Woodbury lowering; their weights in imm8, ours in registers/SMEM). Their bit-sliced SWAR popcount argmax is a direct ancestor-candidate for our ternary A16 popcount kernels.
- vs **OptiFab** (metrology/closure): their per-experiment audit scripts, `cuobjdump -sass` proofs, ITU-T reference decoders, and the killed TEX-KAN are exactly our SOP shape (pre-registered stop rules, verifiable receipts).
- vs **SiliSense** (sensor feedback): their 0%-SM/100%-DEC `dmon` telemetry = chip-level tomography loops.
- vs **SiliQuant** (quantization): SQ8/SAQ in Portal 1 + their 2.4-bit Mirai-S llama.cpp fork = same frontier: importance-allocated bits.
- **Gap we can own:** they never *prove* anything beyond bit-exactness — no Lean 4 certificates, no formal correctness for the PTE adapter equivalence or the GF(2) join. Our `SiliQuant`/`Lean-4.36` + `math0` stack could certify their `02`/`04` mechanisms.

---

## Portal 7 — `jonathanmuller/NoModem` (SOP-9 + SOP-10)

**Repo:** C, AGPL-3.0, created 2026-12-17, pushed 2026-12-17, **6,519 stars**. **Branches:** `main` only. **Open PRs (SOP-9, 18+):** #31 host tests for all four sync layouts; #30 keep strong candidates when weak hits fill the round; #29 refuse radio commands after failed start; #28 scan stops on any key; #25 docs scan times, esp-web-tools pin; #24 UART0 console; #23 decode SIB3/5/6/7 reselection priorities; #22 CI YAML quote fix; #21 SIB1 on 4-port and 15/20 MHz cells; #19 Windows build; #18 retry weak four-port PBCH with smoothed pilot estimates; #17 resolve overlapping bands, schedule normal-CP TDD broadcasts; #15 on-device LTE sync search + tests (ESP32D0WDV3, C3, C6).

**Author's public repos (SOP-10):** `esp-ppb` (91★) — ESP32-C3 CSI platform, **sub-PPB over-the-air phase-lock via Wi-Fi FTM + VCTCXO**; `ESP32-gather-channel-state-information-CSI-` (120★) — Wi-Fi CSI frames on ESP32; `pyspartn` — SPARTN protocol parser; `fastfix`, `smart-chatbot-ui`. Coherent identity: **extract maximum signal structure from commodity silicon** (CSI → phase-lock → full LTE PHY in software).

**Exact mechanisms (from source + README):**
- **`esp_sdr`** (GPL-3.0, port of ESPARGOS esp-sdr + their own TX): raw **I/Q in (16–40 MS/s) and out (40 MS/s DAC)**, bypassing the Wi-Fi modem entirely; shared radio/LO/dump banks (2 banks, bursts 256–16,380 complex samples); LO retuning with **crystal correction to ±50 ppm granularity (ppb register, measured from tower signal — e.g. 9617 ppb stored)**; PLL fast-lock with settle ≤3000 µs; ≤500 Hz LO residual.
- **PHY stack (`components/lte_phy` + `lte20`):** PSS/SSS correlation cell search (4 sync layouts in CI), PBCH decode incl. weak four-port retry with **smoothed pilot estimates**, SIB1 on 4-port and 15/20 MHz cells, SIB3/5/6/7 reselection priorities; pruned DFT (`dft_pruned.c`); PDCCH blind decoding (`cell_regs.c`), PDSCH/CB segmentation, CRC, RAR, CRNTI; uplink (`lte20_ul.c`) incl. **PRACH** (`prach20.bin`), all under **1 ms slot / 4 ms uplink timing** hard real time on two 240 MHz cores + 512 KB RAM.
- **Protocol stack:** MAC/RLC/PDCP/RRC/NAS, **SoftSIM** (profile file, onomondo-uicc; Monogoto tested) with full **Milenage SIM authentication** + NAS/AS security; lwIP `esp_netif` → real IP, DNS, UDP/TCP; **24/24 lab runs signed in and exchanged traffic**; 20 MHz connect "most tries" (experimental).
- **Receive-only cell scanner:** selftest = 30 synthetic cells, 0 wrong, 0/10 phantoms, 41 ms search + 534 ms identify per burst; full scan 7 min all bands, JSON lines out; explicit privacy warning; **AI-agent lab-transmit consent gate in README** (transmit only in authorized lab; default off; explicitly instructs coding agents to confirm a controlled lab before enabling TX) — a direct match to our SOP verification culture.
- 10 MHz working / 20 MHz experimental badges; band 1 FDD primary, band 7 experimental.

**Intersections with our pillars:**
- **SiliQuant:** the crystal-ppb estimation loop is literally **quantization of a physical bias from broadcast structure** — a self-calibrating quantizer against a passive reference (our SiliSense clock track, s205).
- **P538 scattering/passivity:** LTE PHY is a passivity-bounded scattering channel (channel estimation = per-subcarrier scattering amplitudes; pilots = known excitations). Our P538/passivity operators give an exact-operator re-derivation of their smoothed-pilot PBCH retry.
- **HoloSphere:** PSS/SSS are Zadoff–Chu sequences — cyclic-shift modulations of a root unit-modulus complex sequence, i.e. **a rigid rotation family on the unit circle with exact correlation duality** (Cauchy–Schwarz-saturating). This is the same unit-modulus structure as our sphere-packed codebooks.
- **math0:** the whole receiver = exact operator chain (DFT pruned → channel LS/MMSE → CRC-verifiable decode), with *cryptographic-grade* verification at the end (CRC32 of the payload, like their Milenage and our Lazarus-CRC receipts).

---

# SOP-27 Why-Peel — strongest convergences (labels stripped, Stage A→B)

**Peel 1 — Locality conserved: per-block structure beats global structure (DuckIR × weird-silicon × NoModem × SiliQuant).**
- A: `index metadata is block-local`; B: `adapter state is page-local`; C: `modem state is sample-burst-local`; D: `our weight edits are block/layer-local`.
- Why: in every case the winning move is *never mutate a global object*; let change enter through newly created local units whose local structure is fit to the shifted distribution (drift), and let cheap global statistics (zone maps, SHA-256, crystal ppb, group means) prune where work would be wasted. Convergence is not an accident: **global mutation requires synchronized agreement (the expensive resource); local creation only requires append (the cheap one).** The REINFORCE-K penalty is the same shape in dynamics-space: don't rewrite the policy globally; penalize the measured ratio locally and keep the unbiased carrier.
- This is the Batch-D **master invariant**: *Under append-only locality, (i) no rebuild is needed, (ii) each local unit conserves its own fitted structure, (iii) one shared cheap statistic arbitrates globally.* We already run this in SiliQuant (block-local quantizers + global calibration) and SiliSphere (block-local operators + shared top-k heap); DuckIR proves it at DBMS scale with receipts (30× build, 33× filtered QPS).

**Peel 2 — Topology as the label-free invariant of learning (Yang/Poggio/Chuang/Ziyin × Platonic × CS221M × math0/continuum).**
- A: `permutation-equivariant dynamics below η=1/K are homeomorphisms` (Thm 1–2, measure-preserving too); B: `representations converge in kernel/similarity structure with scale` (mutual-kNN alignment, linear in capability); C: `in-context belief updates are trajectories on low-dimensional manifolds decodable by linear probes` (Bigelow et al. 2026).
- Why: all three say the *same thing in different coordinates*: **what survives training/scaling/context is not weights, not activations, but a topology (or kernel) on the data/parameter set.** Yang et al. supply the *conservation law* (Noether-style: permutation symmetry ⇒ conserved topological invariants below a critical step size); the Platonic paper supplies the *attractor* (task-generality shrinks the admissible set; capacity hypothesis supplies the mechanism); CS221M/Goodfire supply the *observable* (linear probes; manifold trajectories). Bridge to math0: this is exactly a **transport/invariant problem** — equivariant dynamics + conservation ⇒ quotient by the symmetry group; our quotient-LP bounds and Cayley/holonomy transport operators are the right instruments, and Betti-number tomography of our own SiliQwen/HoloSphere training runs is the measurement.

**Peel 3 — Variance-bounded exactness beats exact-but-fragile or biased-but-safe (REINFORCE-K × SiliSense/CEER × P538).**
- A: `penalize ½(log w)², keep unclipped IS` ⇒ Var_q(w) ≤ κ(c)²ε², per-token unbiased, band-exit ≤ ε²/c²; B: our CEER/SiliSense loop audits the measured residual instead of clipping the channel; C: NoModem's smoothed-pilot retry re-weights weak PBCH estimates rather than discarding the signal.
- Why: **clipping/masking is a projection onto a safe set that destroys the carrier's exactness; a quadratic penalty in log-ratio regulates the variance while preserving the mean.** The paper's own log-growth argument (penalty gradient ~ log w, not w²) is a numerical-stability law we can lift directly into our ES/LoRA loops and into RLVR (track s213).

**Peel 4 — Commodity silicon exposes more state than its datasheet admits (weird-silicon × NoModem × HoloEmit/SiliKernels).**
- A: fixed-function H.264 pipeline = CNN executor; MMU page tables = adapter storage; L1 I-cache = weight memory; B: Wi-Fi radio = SDR with ppb-calibratable LO; C: our SM86/PTX/AVX-512 kernel tomography.
- Why: **every "closed" silicon block is an exact operator with exposed state** — the interface to ML is a re-parameterization (which pages, which imm8, which LO word), not new hardware. The shared mathematical object is: *small discrete configuration spaces (page lists, opcode truth tables, PLL words) under a differentiable or algebraic outer loop* (PTEGateLinear routing matrix; trilinear LUT-3 relaxation snapping to imm8; GF(2) CRC join; crystal-ppb feedback). Our gap to close: **formal certificates** — their bit-exactness demos have no Lean proof; our exact-operator stack can close PTE-adapter equivalence, GF(2) MITM soundness/completeness, and LOP3-NET compile correctness.

**Peel 5 — Interpretability consolidated on causality; geometry is the next frontier (CS221M × HoloSphere/s261/s21e).**
- The course's arc (probe → intervene → mediate → abstract → counterfactual → automate) is exactly an *operator hierarchy*: observation → perturbation → path-conditioned transport → exact quotient → design of null experiments → automated search. The linked frontier paper supplies the geometry (belief manifolds). Our unique instruments: holonomy of activation transport, sphere-packing probe codebooks, and Lean-certified abstraction bounds.

---

# Stage-1 falsifiable tests (`Law 5`, zero vocabulary smuggling — each test uses only quantities defined above)

**T1 (Topological conservation — from Portal 3).** Train a 2-layer MLP (sigmoid hidden units, our standard init) on MNIST under GD at η ∈ {0.4/K, 0.9/K} and {1.2/K, 2/K} (K from the paper's P2-K bound; estimate K empirically per Lemma 2). Measure (b₀,b₁,b₂) of the neuron point cloud (ripser or gudhi) at every 100 steps, 10 seeds. **Prediction: small-η runs conserve (b₀,b₁,b₂) exactly (up to filtration tolerance ε ≈ 0 for separated initial neurons); ≥1 large-η run shows a topology change (b₁ or b₀ flip).** Falsifier: any small-η run with a topological change at equal accuracy, or all large-η runs with none. Cheap, single-GPU, 1 day.

**T1b (conservation under our quantizers).** Same setup but training with SiliQuant/Had16 block-local quantization: does quantization preserve the η=1/K threshold's location? Prediction: the topological critical point shifts by ≤ a constant factor from the float baseline; a shift *exceeding* that baseline-determined factor falsifies the claim that our block-local quantization is dynamics-preserving.

**T2 (Platonic alignment law on our own fleet).** Compute the mutual-kNN alignment (k=10, normalized intersection) between our SiliQwen-v3 embedding kernel and (i) a small local CLIP image tower, (ii) our continuum-core embeddings, over ~2k paired items. **Prediction (Portal 2): alignment is monotone in our models' 1−bits-per-byte on a fixed probe corpus.** Falsifier: alignment anti-correlates with capability, or is flat while capability varies.

**T3 (REINFORCE-K variance bound audit).** Reproduce Thm 1's constants on our own asymmetric loop: sample w from two of our quantized/unquantized kernel pairs (kernel mismatch by construction — BF16 vs Had16-quantized score path), empirically compare Var_q(w) against κ(c)²·𝔼[(log w)²] per bin of log w. **Prediction: measured variance stays inside [κ(−c)², κ(c)²]·ε² within Monte-Carlo error (≤5%).** Falsifier: any bin with variance outside the band ⇒ the band assumption or the proof is misapplied to quantized kernels. Directly reusable for track s213 RLVR info-bounds.

**T4 (PTE adapter equivalence certificate).** For the weird-silicon `02-pte-tuning` adapter format: state and (attempt to) Lean-4.36-certify — given a swap list with disjoint dst pages, `GEMV(x; remapped pages) = GEMV(x; memcpy-equivalent)` on ℚ-representable BF16 values, and that the swap list is conflict-free iff the dst/src bipartite graph is acyclic per layer. **Falsifier: a swap list where two adapters sharing a physical page produce different GEMV outputs, or a cycle where sequential `MAP_FIXED` application does not equal the claimed permutation** (their PR #8 cached-view work is exactly where this could break). This is a concrete math↔systems bridge: page tables = permutation group action on physical frames.

**T5 (GF(2) MITM completeness bound).** For Lazarus-CRC: derive the exact number of false positives of the CRC32-only join for 4 holes of lengths ℓ₀..ℓ₃ with printable-ASCII constraints, as a function of the surviving-checksum entropy (32 bits CRC + SHA filter). **Prediction: CRC-pass rate among true solutions = 1, and expected false positives ≤ 4.29B/2³² before SHA filtering; measure on 14 fresh modules.** Falsifier: an information-theoretic gap where a uniquely-restorable file (SHA-verified) has ≥2 CRC-passing candidates.

**T6 (LOP3-NET roofline law).** Their numbers give throughput ≈ flat in depth (7.76–8.73 B samples/s across configs) but steep in width. Fit our a16/roofline model (track s124 L3): **prediction: I-cache-resident logic nets should show a bandwidth-independent throughput plateau identical in shape to our register-resident Had16 kernels; measured plateau divergence >30% falsifies the shared "state-in-exposed-silicon" roofline.**

**T7 (Zadoff–Chu / passivity bridge, NoModem × P538).** Re-derive the PSS detector's false-alarm probability from our P538 passivity/scattering bounds: with one pilot burst and their measured SNR (e.g. 9.6 dB @ −47.8 dB signal), **prediction: their reported 0/10 phantom selftest rate at the measured search SNR sits inside our passivity-derived Neyman–Pearson bound.** Falsifier: measured phantoms exceed the bound ⇒ either their smoothing priors smuggle in extra information (which the bound forbids) or our passivity constant is wrong — either way, a measurable cross-field collision.

**T8 (Belief-manifold transport).** On a small open-weights LM: extract in-context belief trajectories (probe-decoded) over a synthetic story with a controlled hypothesis switch; test the "Stories in Space" claim with our holonomy tooling: **prediction: trajectory curvature concentrates near the belief-switch token (Chernoff-style change point), and holonomy around a closed context loop ≠ 0.** Falsifier: probe trajectories are isotropic (no low-dim manifold, explained variance <70% at d=3) — would falsify the low-dimensional manifold claim in our regime.

---

## Interposition receipts (SOP-19, summary)

`law5_guard = TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION` on all 7. Pillar collisions (from `epistemic_rag` full-archive queries): P1→optimization_quantization (covering/packing, pruning/mask); P2→architecture_silicon (fast-transform/Fourier-Hadamard); P3→bio_connectome (signed topology ×3 — neuron point-cloud topology ↔ MaleCNS connectome topology); P4→architecture_silicon (fast-transform, inference-only perturbation parallelism) + verification_swarm (reward-hacking robustness); P5→optimization_quantization (masking); P6→architecture_silicon (GPU/SWAR kernel); P7→optimization_quantization (pruning/mask). Full JSON: `interpose_p1..7.json`.

## Verdict

Batch D's strongest new levers for the expedition: **(1)** Portal 3's topological conservation law — a provable, architecture-free η-criticality that our quantization stack can be *tested against* (T1/T1b); **(2)** the append-only-locality master invariant (Peel 1) unifying DuckIR, weird-silicon, NoModem and our SiliQuant block design; **(3)** REINFORCE-K's variance-bound exactness as a drop-in regularizer law for our asynchronous/ES loops (T3); **(4)** two concrete certification targets (T4/T5) where our Lean/exact-operator stack closes gaps the silicon-hacking community leaves open; **(5)** the cs221m/Goodfire belief-manifold frontier as the next math↔ML bridge (T8).
