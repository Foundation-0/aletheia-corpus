# LPI446 — NVIDIA 4-Org Bare-Operator Portal Map
`VIBE-SCOUT-LPI446` · Orgs: `NVlabs`, `NVIDIA`, `nvidia-bionemo`, `nvidia-nemo` · Mode: STRICTLY CPU-ONLY, GitHub STRICTLY READ-ONLY
Law 5 enforced: all operators below are stated as bare mathematical/systems primitives — zero domain vocabulary smuggling.

## Section 0 — Lossless Coverage Receipt

| Org | `public_repos` (API) | Fetched (full pagination, per_page=100) | Active (pushed ≥ 2025-01-01) | Archived | Forks |
|---|---|---|---|---|---|
| NVlabs | 549 | 549 | 278 | 4 | 15 |
| NVIDIA | 873 | 873 | 657 | 137 | 80 |
| nvidia-bionemo | 30 | 30 | 30 | 0 | 0 |
| nvidia-nemo | 34 | 34 | 34 | 4 | 0 |
| **Total** | **1486** | **1486** | **999** | **145** | **95** |

Zero truncation: fetched counts equal org `public_repos` exactly for all four orgs (SOP-9/LPI-346 satisfied).
Note: `nvidia-nemo` repos now report `full_name` as `NVIDIA-NeMo/*` (org renamed server-side; the `nvidia-nemo` endpoint still resolves all 34).

**Tier split:** Tier A = **25** (NVlabs 6, NVIDIA 9, nvidia-bionemo 6, nvidia-nemo 4) · Tier B = **58** · Tier C = **1403** (1486 = 25 + 58 + 1403).

**SOP-19 interposer summary** (`LPI446_INTERPOSE.json`, domain-stripped digest, Law-5 guard: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`):
- Pillars hit: **5/7**. Scores: `architecture_silicon` = **11** (fast_transform_fourier_hadamard ×3, recurrent_loop_state_transport, hardware_memory_sparsity, inference_only_perturbation_parallelism, matrix_sort_hardware_crossover); `optimization_quantization` = **5** (convex_covering_packing, discrete_sign_pruning_mask); `verification_swarm` = **4** (eval_governance_efficiency, reward_hacking_robustness_stability); `bio_connectome` = 1 (weak: evolutionary_population_plasticity); `physical_engineering` = 1 (weak: kinematic_morphology_control); `pure_math_formal` = **0** (honest negative: QLDPC/CSS/homology primitives did not match the math0 primitive patterns); `historical_heritage` = 0.
- RAG archive available; 8 hits surfaced: `Foundation-0/ramanujan`, `Foundation-0/cave-expedition`, Track S122 (Portal x/π Spherical Multipoles × Simplicity Bias in Attention), Track S84 (K16 higher-order mesh), Track S57 (Pure-Init Lean 4.36 kernel-checked certificates), Track S259 (transverse defect tomography), Track S112 (natural systems stage-B), Track S149 (cave-expedition historical theorems).
- Top archive nodes matched per pillar: architecture_silicon → Track S164 (FWHT_256/Monarch-3 HoloSphere-V5), Track S156b, Track S126 (HoloEmit Lean 4.36 PTX), Track S189 (SiliSphere); optimization_quantization → Track S77 (Mellin-GLU × WSP-Gym × siliquant), Track S67 (BlockH4/H8 CEER), Track S31 (Aletheia v2.2), Track S175d (LoRA-ES).

## Section 1 — Org-by-Org High-Signal Maps

### Tier A — NVlabs (6)

| Repo | License | Last push | Stars | Bare operator (stripped) | Corpus pillar |
|---|---|---|---|---|---|
| [NVlabs/kda](https://github.com/NVlabs/kda) | Apache-2.0 | 2026-12-24 | 1996 | zero-order evolutionary search over GPU kernel programs with isolated judge (accuracy gate + speedup measure); CuTe DSL/CUDA C++/Triton/TileLang/TIRx task contracts | P2 kernels + P5 search/verification |
| [NVlabs/GatedDeltaNet-2](https://github.com/NVlabs/GatedDeltaNet-2) | NOASSERTION (custom) | 2026-10-11 | 390 | recurrent state transport S_t = (I − k(b⊙k)ᵀ) D S_{t−1} + k(w⊙v)ᵀ, rank-one erase/write with channel-wise gates; chunkwise WY fast-weight algorithm | P2 SSM/linear attention |
| [NVlabs/Fast-dLLM](https://github.com/NVlabs/Fast-dLLM) | Apache-2.0 | 2026-05-30 | 1129 | KV-cache reuse + parallel (non-autoregressive) decoding for discrete diffusion; scaffold speculative decoding; test-time compute scaling | P2 decode/speculative |
| [NVlabs/COAT](https://github.com/NVlabs/COAT) | Apache-2.0 | 2025-08-09 | 269 | FP8 block quantization of optimizer states + activations; dynamic range expansion; per-block fake/real quantize CUDA+Triton kernels | P1 quantization |
| [NVlabs/qerl](https://github.com/NVlabs/qerl) | Apache-2.0 | 2026-11-16 | 534 | NVFP4 block-scaled quantization + LoRA inside RL rollout; quantization noise as entropy-increasing exploration term; W4A4/W8A8 parity recipes | P1 quant × P5 RL |
| [NVlabs/RocketKV](https://github.com/NVlabs/RocketKV) | NOASSERTION (custom) | 2025-08-07 | 57 | two-stage KV eviction (importance scoring) + top-k sparse attention via head/sequence dimensionality reduction | P2 KV-graph transport |

### Tier A — NVIDIA (9)

| Repo | License | Last push | Stars | Bare operator (stripped) | Corpus pillar |
|---|---|---|---|---|---|
| [NVIDIA/TransformerEngine](https://github.com/NVIDIA/TransformerEngine) | Apache-2.0 | 2026-12-28 | 3646 | FP8/MXFP8/NVFP4 block scaling with amax history tracking; **RHT (random Hadamard) NVFP4 cast** fused in CuTeDSL backward (PR #4213); FP8 block scaling in PyTorch | P1 rotation/quant + P2 CuTeDSL |
| [NVIDIA/Model-Optimizer](https://github.com/NVIDIA/Model-Optimizer) | Apache-2.0 | 2026-12-31 | 5898 | PTQ/QAD quantization search (IQ2_XXS 2-bit), NVFP4 down-projections, auto mixed-precision KV cache, EAGLE-3 speculative draft training | P1 quant + P2 speculative |
| [NVIDIA/cutlass](https://github.com/NVIDIA/cutlass) | NOASSERTION (NVIDIA CUTLASS License) | 2026-12-30 | 10885 | tile/layout algebra for tensor-core GEMM; block-scaled NVFP4/MXFP4/MXFP6/MXFP8; FP4 scaled MMA with 2:4 structured sparsity; CuTe DSL | P2 kernels |
| [NVIDIA/cuda-tile](https://github.com/NVIDIA/cuda-tile) | NOASSERTION (custom) | 2026-12-02 | 1073 | MLIR tile IR with formal semantics + bytecode verification; **requested IEEE rounding-mode ops (rint/trunc) on ftoi (issue #36)**; FP4 `mmaf_scaled` lowering | P2 kernels + P5 formal semantics |
| [NVIDIA/kvpress](https://github.com/NVIDIA/kvpress) | Apache-2.0 | 2026-12-09 | 1290 | 40+ KV-eviction scoring presses incl. **key re-rotation press** (orthogonal transform of cache keys); decode-phase periodic compression | P2 KV transport/rotation |
| [NVIDIA/physicsnemo](https://github.com/NVIDIA/physicsnemo) | Apache-2.0 | 2026-12-31 | 4564 | **spherical Fourier neural operator on S²** (SFNO tests + weather recipes); Fourier-spectral functionals; PDE surrogation | P4 spherical operators |
| [NVIDIA/cudaq-qec](https://github.com/NVIDIA/cudaq-qec) | Apache-2.0 repo; **closed-source `libcudaq-qec-nv-qldpc-decoder.so` (NVIDIA Software License)** | 2026-12-30 | 125 | CSS codes from parity-check matrices (`dem_from_css_matrices`); **BP+OSD / MinLLR / relay-BP QLDPC decoding benchmarks**; sliding-window + task-graph decoders; tensor-network decoder | P4 QLDPC/homology |
| [NVIDIA/Ising-Decoding](https://github.com/NVIDIA/Ising-Decoding) | Apache-2.0 | 2026-12-29 | 126 | learned pre-decoder over space-time syndromes; **homological equivalence modules for surface AND color codes**; PyMatching/Chromobius global decode | P4 QLDPC/homology |
| [NVIDIA/cuEquivariance](https://github.com/NVIDIA/cuEquivariance) | null in API; README states Apache-2.0 | 2026-12-30 | 462 | SO(3) irrep decompositions, spherical-harmonics descriptors, rotation descriptors, segmented tensor products; triangle attention kernels | P3 SE(3)/SO(3) geometry |

### Tier A — nvidia-bionemo (6)

| Repo | License | Last push | Stars | Bare operator (stripped) | Corpus pillar |
|---|---|---|---|---|---|
| [NVIDIA-BioNeMo/avgflow](https://github.com/NVIDIA-BioNeMo/avgflow) | NOASSERTION (custom) | 2026-01-08 | 20 | **SO(3)-averaged flow matching**: probability flow computed analytically over all rotations of the data; reflow+distillation to 1-step | P3 SO(3)/chirality |
| [NVIDIA-BioNeMo/proteina](https://github.com/NVIDIA-BioNeMo/proteina) | NOASSERTION (custom) | 2025-07-24 | 287 | flow matching in R³ for backbone generation; hierarchical fold-class conditioning; triangular attention | P3 SE(3) flow |
| [NVIDIA-BioNeMo/Proteina-Complexa](https://github.com/NVIDIA-BioNeMo/Proteina-Complexa) | NOASSERTION (custom) | 2026-11-11 | 476 | generative prior + inference-time (test-time) optimization for binder design; partial-diffusion (SDEdit) seeding | P3 flow + P5 test-time compute |
| [NVIDIA-BioNeMo/genmol](https://github.com/NVIDIA-BioNeMo/genmol) | none detected | 2026-01-14 | 225 | masked discrete diffusion over string representations with fragment remasking; context guidance | P3 molecular generation |
| [NVIDIA-BioNeMo/nvSubquadratic](https://github.com/NVIDIA-BioNeMo/nvSubquadratic) | Apache-2.0 | 2026-12-01 | 31 | input-dependent long convolutions + FFT causal convolutions as O(N log N) substitutes for O(N²) attention (HyenaND) | P2 SSM/linear operators |
| [NVIDIA-BioNeMo/JEPA-DNA](https://github.com/NVIDIA-BioNeMo/JEPA-DNA) | Apache-2.0 | 2026-07-22 | 39 | generative pretraining + joint-embedding predictive objective over long DNA sequences | P3 long-context genomics |

### Tier A — nvidia-nemo (4)

| Repo | License | Last push | Stars | Bare operator (stripped) | Corpus pillar |
|---|---|---|---|---|---|
| [NVIDIA-NeMo/RL](https://github.com/NVIDIA-NeMo/RL) | Apache-2.0 | 2026-12-31 | 2226 | GRPO with verifiable rewards at 816B scale; **NVFP4 W4A4 vs BF16 per-token GRPO curves**; MXFP8 async generation; open **zero-KL fidelity bug under MXFP8** (issue #5955); REINFORCE-K loss (PR #5963) | P5 RL + P1 quant fidelity |
| [NVIDIA-NeMo/labs-molt](https://github.com/NVIDIA-NeMo/labs-molt) | Apache-2.0 | 2026-12-30 | 1456 | agentic RL in ~9.2K LOC; unclipped importance sampling + single reverse-KL penalty stabilizing async RL; 1T-class MoE scaling | P5 RL |
| [NVIDIA-NeMo/ProRL-Agent-Server](https://github.com/NVIDIA-NeMo/ProRL-Agent-Server) | Apache-2.0 | 2026-12-22 | 898 | harness-as-environment rollout serving; rollout staging + runtime pooling; GRPO scale per prompt group | P5 RL infra |
| [NVIDIA-NeMo/Gym](https://github.com/NVIDIA-NeMo/Gym) | Apache-2.0 | 2026-12-31 | 1470 | run agents on tasks, score every attempt, optimize agent or train model from scores (successor of deprecated NeMo-Skills incl. Lean4 proofs) | P5 verification/eval loops |

### Tier B — Watchlist (58 repos)

| Repo | License | Last push | Stars |
|---|---|---|---|
| [NVIDIA/auto-ontology](https://github.com/NVIDIA/auto-ontology) | Apache-2.0 | 2026-12-31 | 21203 |
| [NVIDIA-BioNeMo/BioNeMo-Inference-Runtime](https://github.com/NVIDIA-BioNeMo/BioNeMo-Inference-Runtime) | Apache-2.0 | 2026-12-31 | 96 |
| [NVIDIA-BioNeMo/bionemo-recipes](https://github.com/NVIDIA-BioNeMo/bionemo-recipes) | none | 2026-12-21 | 889 |
| [NVIDIA-BioNeMo/BioReason-Pro-2](https://github.com/NVIDIA-BioNeMo/BioReason-Pro-2) | MIT | 2026-12-07 | 44 |
| [NVIDIA-BioNeMo/boltz-cp](https://github.com/NVIDIA-BioNeMo/boltz-cp) | NOASSERTION | 2026-09-29 | 64 |
| [NVIDIA-BioNeMo/CodonFM](https://github.com/NVIDIA-BioNeMo/CodonFM) | Apache-2.0 | 2026-12-11 | 132 |
| [NVIDIA-BioNeMo/cuik-molmaker](https://github.com/NVIDIA-BioNeMo/cuik-molmaker) | none | 2026-11-14 | 38 |
| [NVIDIA-BioNeMo/dualbind](https://github.com/NVIDIA-BioNeMo/dualbind) | NOASSERTION | 2025-10-21 | 29 |
| [NVIDIA-BioNeMo/fold-cp-ops](https://github.com/NVIDIA-BioNeMo/fold-cp-ops) | MIT | 2026-09-29 | 3 |
| [NVIDIA-BioNeMo/KERMT](https://github.com/NVIDIA-BioNeMo/KERMT) | Apache-2.0 | 2026-12-11 | 112 |
| [NVIDIA-BioNeMo/la-proteina](https://github.com/NVIDIA-BioNeMo/la-proteina) | none | 2025-09-23 | 324 |
| [NVIDIA-BioNeMo/nvMolKit](https://github.com/NVIDIA-BioNeMo/nvMolKit) | none | 2026-12-22 | 289 |
| [NVIDIA-BioNeMo/ReaSyn](https://github.com/NVIDIA-BioNeMo/ReaSyn) | Apache-2.0 | 2026-12-16 | 122 |
| [NVIDIA-BioNeMo/RNAPro](https://github.com/NVIDIA-BioNeMo/RNAPro) | Apache-2.0 | 2026-06-05 | 106 |
| [NVIDIA-BioNeMo/SynClaw](https://github.com/NVIDIA-BioNeMo/SynClaw) | Apache-2.0 | 2026-12-11 | 16 |
| [NVIDIA/cudaq-algorithms](https://github.com/NVIDIA/cudaq-algorithms) | Apache-2.0 | 2026-11-20 | 19 |
| [NVIDIA/cuda-quantum](https://github.com/NVIDIA/cuda-quantum) | Apache-2.0 | 2026-12-31 | 1242 |
| [NVIDIA/cudnn-frontend](https://github.com/NVIDIA/cudnn-frontend) | Apache-2.0 | 2026-12-31 | 1039 |
| [NVIDIA/cuPhoton](https://github.com/NVIDIA/cuPhoton) | Apache-2.0 | 2026-12-30 | 39 |
| [NVIDIA/cuQuantum](https://github.com/NVIDIA/cuQuantum) | BSD-3-Clause | 2026-12-14 | 516 |
| [NVIDIA/cutile-python](https://github.com/NVIDIA/cutile-python) | NOASSERTION | 2026-12-29 | 2189 |
| [NVIDIA/garak](https://github.com/NVIDIA/garak) | Apache-2.0 | 2026-12-30 | 13807 |
| [NVIDIA/Ising](https://github.com/NVIDIA/Ising) | Apache-2.0 | 2026-12-02 | 101 |
| [NVIDIA/Megatron-LM](https://github.com/NVIDIA/Megatron-LM) | NOASSERTION | 2026-12-31 | 18943 |
| [NVIDIA-NeMo/Automodel](https://github.com/NVIDIA-NeMo/Automodel) | Apache-2.0 | 2026-12-31 | 1197 |
| [NVIDIA-NeMo/Curator](https://github.com/NVIDIA-NeMo/Curator) | Apache-2.0 | 2026-12-31 | 1981 |
| [NVIDIA-NeMo/DataDesigner](https://github.com/NVIDIA-NeMo/DataDesigner) | Apache-2.0 | 2026-12-28 | 2492 |
| [NVIDIA-NeMo/DFM](https://github.com/NVIDIA-NeMo/DFM) | Apache-2.0 | 2026-05-20 | 56 |
| [NVIDIA-NeMo/Emerging-Optimizers](https://github.com/NVIDIA-NeMo/Emerging-Optimizers) | Apache-2.0 | 2026-12-30 | 301 |
| [NVIDIA-NeMo/Evaluator](https://github.com/NVIDIA-NeMo/Evaluator) | Apache-2.0 | 2026-12-28 | 373 |
| [NVIDIA-NeMo/Megatron-Bridge](https://github.com/NVIDIA-NeMo/Megatron-Bridge) | Apache-2.0 | 2026-12-29 | 1032 |
| [NVIDIA-NeMo/nemo-compass](https://github.com/NVIDIA-NeMo/nemo-compass) | Apache-2.0 | 2026-12-18 | 49 |
| [NVIDIA-NeMo/Nemotron](https://github.com/NVIDIA-NeMo/Nemotron) | Apache-2.0 | 2026-12-22 | 2920 |
| [NVIDIA/NeMo-Relay](https://github.com/NVIDIA/NeMo-Relay) | Apache-2.0 | 2026-12-31 | 303 |
| [NVIDIA-NeMo/Skills](https://github.com/NVIDIA-NeMo/Skills) | Apache-2.0 | 2026-12-04 | 1079 |
| [NVIDIA-NeMo/Switchyard](https://github.com/NVIDIA-NeMo/Switchyard) | Apache-2.0 | 2026-12-29 | 3963 |
| [NVIDIA-NeMo/UserSim](https://github.com/NVIDIA-NeMo/UserSim) | Apache-2.0 | 2026-12-25 | 65 |
| [NVIDIA/nvmath-python](https://github.com/NVIDIA/nvmath-python) | Apache-2.0 | 2026-12-09 | 606 |
| [NVIDIA/RULER](https://github.com/NVIDIA/RULER) | Apache-2.0 | 2026-11-03 | 1664 |
| [NVIDIA/SOL-ExecBench](https://github.com/NVIDIA/SOL-ExecBench) | Apache-2.0 | 2026-12-16 | 362 |
| [NVIDIA/Star-Attention](https://github.com/NVIDIA/Star-Attention) | Apache-2.0 | 2025-06-25 | 390 |
| [NVIDIA/tilus](https://github.com/NVIDIA/tilus) | Apache-2.0 | 2026-11-10 | 505 |
| [NVIDIA/warp](https://github.com/NVIDIA/warp) | Apache-2.0 | 2026-12-31 | 9004 |
| [NVlabs/ACE-RTL](https://github.com/NVlabs/ACE-RTL) | NOASSERTION | 2026-09-20 | 97 |
| [NVlabs/cuFuzz](https://github.com/NVlabs/cuFuzz) | Apache-2.0 | 2026-09-14 | 67 |
| [NVlabs/cutile-rs](https://github.com/NVlabs/cutile-rs) | Apache-2.0 | 2026-10-08 | 1045 |
| [NVlabs/DoRA](https://github.com/NVlabs/DoRA) | NOASSERTION | 2026-03-24 | 1010 |
| [NVlabs/EoRA](https://github.com/NVlabs/EoRA) | NOASSERTION | 2026-04-21 | 49 |
| [NVlabs/FVEval](https://github.com/NVlabs/FVEval) | NOASSERTION | 2025-04-03 | 48 |
| [NVlabs/GatedDeltaNet](https://github.com/NVlabs/GatedDeltaNet) | NOASSERTION | 2026-03-13 | 717 |
| [NVlabs/HySpecPro](https://github.com/NVlabs/HySpecPro) | NOASSERTION | 2026-08-13 | 4 |
| [NVlabs/Jet-Nemotron](https://github.com/NVlabs/Jet-Nemotron) | none | 2025-11-30 | 735 |
| [NVlabs/KernelBlaster](https://github.com/NVlabs/KernelBlaster) | Apache-2.0 | 2026-03-14 | 69 |
| [NVlabs/Long-RL](https://github.com/NVlabs/Long-RL) | Apache-2.0 | 2025-09-24 | 731 |
| [NVlabs/MambaVision](https://github.com/NVlabs/MambaVision) | NOASSERTION | 2026-03-11 | 2261 |
| [NVlabs/queen](https://github.com/NVlabs/queen) | NOASSERTION | 2026-02-11 | 189 |
| [NVlabs/sionna](https://github.com/NVlabs/sionna) | NOASSERTION | 2026-12-17 | 1780 |
| [NVlabs/ToolOrchestra](https://github.com/NVlabs/ToolOrchestra) | Apache-2.0 | 2026-03-25 | 779 |

Tier B highlights: NVlabs MambaVision/GatedDeltaNet (linear-attention family), EoRA (eigenspace low-rank compression), queen (quantized Gaussian encoding), KernelBlaster/cuFuzz/FVEval/ACE-RTL (kernel search, CUDA fuzzing, formal-verification eval, RTL agents); NVIDIA cudnn-frontend/cutile-python/tilus/cuQuantum/cuda-quantum/cudaq-algorithms/Star-Attention/RULER/warp/cuPhoton/Ising/SOL-ExecBench/Megatron-LM; bionemo KERMT/CodonFM/la-proteina/dualbind/nvMolKit/boltz-cp/fold-cp-ops/ReaSyn/RNAPro; NeMo Skills (**DEPRECATED → Gym**), Megatron-Bridge/Automodel/Nemotron/DataDesigner/Switchyard/Evaluator/Curator/DFM.

## Section 2 — Deep Raw-T^0 Structural Dossiers (Top 18)

### 2.1 NVlabs/kda — zero-order kernel search with judge gate
- **Mechanics (verbatim from README):** "KDA uses coding agents to optimize CUDA kernels for real workloads. Each task defines the operator, workloads, baseline and accuracy targets. Agents optimize kernels in parallel on shared GPUs. An isolated judge checks each submission and measures its speedup over the baseline." Tasks support CUDA C++, CuTe DSL, Triton, TileLang, TIRx. Engine workflows: `engine/workflows/engine_to_kernel` (bottleneck → kernel task) and `kernel_to_engine` (validate in serving engine).
- **Results:** won Muse Spark Open Kernel serving track at **4.42× stock SGLang** on 8× H200; TIRx kernel for Kimi Delta Attention forward **2.96× vs FlashKDA** on B300; MLSys FlashInfer contest 1st in MoE.
- **Open PRs (SOP-9):** #36 snap_analyze read-error handling; #35 keydiff rank coverage reporting; #32 masktest paired standard error (was population sd); #30 diffbench lost-logprob payload flagged nothing; #26 KCoral MoE prewarm GPU release.
- **Open issues (bottlenecks):** **#38 "A custom task whose judge asks for a Lean proof of memory safety"** (2026-12-31) — formal-verification judge request, direct P5 braid; #16 CuTe `kda-cake-cute` warps overwrite TMEM columns 0–15 before `mma_4b` reads them (waiting on wrong barrier `MB_FIN` vs `MB_OFIN`); #6 wishlist: batched 128×128 SPD inverse with two epilogue products (Video Delta rule VDN-H3).
- **Law-5 boundary:** convergence holds at the *search/verification loop* level (zero-order perturbation + isolated judge + accuracy contract). It stops at kernel *math*: no rotation/quantization theorem content.

### 2.2 NVlabs/GatedDeltaNet-2 — decoupled rank-one state transport
- **Mechanics (verbatim):** "Linear attention compresses an unbounded KV cache into a fixed-size recurrent state… S_t = (I − k_t (b_t ⊙ k_t)ᵀ) D_t S_{t−1} + k_t (w_t ⊙ v_t)ᵀ". Channel-wise erase gate b_t ∈ [0,1]^{d_k} acts on the key axis; write gate w_t on the value axis; channel-wise decay D_t = Diag(α_t). "Strict Generalization — recovers KDA when both gates collapse to the same scalar, and Gated DeltaNet when the decay also collapses." Fast-weight **WY chunkwise algorithm** with gate-aware backward, fused in Triton. NeurIPS 2026; beats Mamba-2/GDN/KDA/Mamba-3 at 1.3B/100B tokens; strongest on interference-heavy multi-key needle-in-a-haystack (RULER).
- **Open issues:** #7 PyTorch reference code release pending; #5 global batch size reproduction question.
- **Law-5 boundary:** the update is a rank-one (delta-rule) state edit — structurally a sparse/structured linear recurrence. Convergence with our sparse-Cayley/state-transport pillar is at the *operator class* level (fixed-size state, O(1) edit per token); it stops before any orthogonality/symplecticity claims — the gates are learned scalars, not orthogonal factors.

### 2.3 NVlabs/qerl — quantization noise as RL exploration term
- **Mechanics (verbatim):** "combining **NVFP4 quantization** with Low-Rank Adaptation (LoRA), accelerating rollout phase of RL while reducing memory overhead… **quantization noise increases policy entropy, enhancing exploration**… Adaptive Quantization Noise (AQN) mechanism, which dynamically adjusts noise during training." RL for **32B LLM on a single H100 80GB**; >1.5× rollout speedup; beats 16-bit LoRA and QLoRA; matches full-parameter FT on GSM8K (90.8%) / MATH 500 (77.4%) at 7B. Vendored `llm-compressor` recipes include **W4A4 FP4, W8A8 FP8, W4A16, 2:4 sparse W4A16**. Multi-GPU NVFP4 training merged 2026-11-15.
- **Open issues:** #23 zero reward/loss for vanilla bf16 LoRA fine-tuning (2026-11-16).
- **Law-5 boundary:** strong P1×P5 collision (block-scaled FP4 + entropy regularizer). Stops at: no proof that the entropy increase is *beneficial in general* — it is an empirical finding; our corpus theorems on quantization-noise/entropy would be the exact-theorem layer.

### 2.4 NVIDIA/TransformerEngine — FP4 block scaling + random Hadamard cast
- **Mechanics:** FP8/MXFP8/**NVFP4** training on Hopper/Ada/Blackwell/Rubin; manages "scaling factors, amax histories, and quantization metadata". v2.18 adds **FP8 block scaling in PyTorch** + CUDA Graph for THD attention; v2.19 adds hybrid quantization + MXFP8 EP communication.
- **Open PRs:** **#4213 "Fuse the FC2 wgrad operand's RHT NVFP4 cast into the CuTeDSL dSReLU backward"** — RHT = random Hadamard transform applied before NVFP4 cast (outlier suppression via orthogonal rotation); #4208 64-bit row offsets in NVFP4 amax kernels; #4210 phase-sharded MXFP8 weights.
- **Open issues:** **#4207 int32 pointer offset overflow in NVFP4 `compute_rowwise_amax_kernel`/`compute_columnwise_amax_kernel`**; #4204 unbounded causal-mask cache GPU growth; #4193 FP8 blockwise-scaling doc ambiguity.
- **Law-5 boundary:** this is the single clearest P1 Hadamard-rotation convergence in the whole sweep (RHT before low-bit cast). Stops at: RHT is applied as a fused cast, not analyzed for orthogonality error accumulation across layers.

### 2.5 NVIDIA/cudaq-qec — GPU QLDPC decoding stack
- **Mechanics (from tree/assets):** `assets/docs/nv_qldpc_decoder_pipeline.png`, **`nv_qldpc_tcbp_jobs_tradeoff`**, **`relaybp_latency_percentiles.png` (relay-BP)**, **`benchmarks/qec/nv_qldpc_minllr_osd/` (MinLLR + OSD sweep with run_sweep.py/plot_sweep.py)**; commits: **`dem_from_css_matrices` includes state prep and data readout faults**, task-graph parallel-window predecoders, correlated pymatching in sliding-window/task-graph windows; PR #1032 tensor-network decoder.
- **License flag (clean-room):** repo is Apache-2.0 but **`libcudaq-qec-nv-qldpc-decoder.so` is closed source under the NVIDIA Software License** — do not reverse-engineer; treat benchmarks/pipeline as the public surface only.
- **Open issues:** #1027 decoding server silent input loss under overload; #1014 `enqueue_syndromes` drops a shot without error; #1021 `simplify_pcm` strided-weight misread.
- **Law-5 boundary:** direct P4 convergence (CSS from parity-check matrices, BP+OSD, relay-BP, QLDPC). Stops at: the core NV QLDPC decoder is closed-source — our independent BP+OSD/MinLLR implementation would be clean-room, benchmarked against their published latency/quality curves only.

### 2.6 NVIDIA/Ising-Decoding — homological equivalence for surface + color codes
- **Mechanics (from tree):** `code/qec/surface_code/homological_equivalence.py` (+ `_torch`), `code/qec/color_code/homological_equivalence.py` (+ `_torch`); tests `test_homological_equivalence.py`, `test_w2_verify.py`, `test_color_code_eval_ff_delta_s2_modes.py`. Architecture: NN pre-decoder consumes detector syndromes across space and time, predicts corrections reducing syndrome density; global decoder = PyMatching (surface) / Chromobius (color, Torch+cuStabilizer).
- **Open issue:** **#109 "Released surface-code checkpoints lose their improvement in orientations O2 and O3"** — orientation-dependent learned decoder behavior (rotation-sensitivity of the learned pre-decoder).
- **Law-5 boundary:** homological-equivalence checking of chains is pure math (P4/math0). Stops at: the learned pre-decoder itself is a neural net; only the equivalence verifier is symbolic.

### 2.7 NVIDIA-BioNeMo/avgflow — SO(3)-averaged flow matching
- **Mechanics (verbatim):** "SO(3)-Averaged Flow: A novel flow-matching objective that **analytically computes the probability flow from noise to all rotations of the data**. When the 'correctness' of samples is rotational invariant (such as conformer generation), SO(3)-Averaged Flow improves training efficiency by eliminating the need for rotational data augmentation." + reflow/distillation to **1-step generation**; JAX DiT with pairwise biased attention (`avgflow/flow_matcher/minimal_avg_flow.py`, `nn/modules/pair_bias_attn.py`).
- **Law-5 boundary:** analytically marginalizing a flow over the rotation group is exactly the kind of group-averaged operator our SO(d)-vs-O(d) chirality corpus studies. Stops at: molecules are treated as rotation-invariant objects — **chirality (enantiomer discrimination) is explicitly out of scope**, which is precisely where our SO(3)-vs-O(3) distinction bites (see Strike 5).

### 2.8 NVIDIA/cuEquivariance — SO(3) irrep machinery
- **Mechanics (from tree):** `group_theory/descriptors/rotations.py`, `spherical_harmonics_.py`, `representations/irrep_so3.py`, `equivariant_tensor_product.py`, `reduced_tensor_product.py`, `segmented_polynomials/segmented_tensor_product.py`, `triangle/_triangle_attention.py`. Segmented polynomials built from segmented tensor products with optimized CUDA kernels; PyTorch + JAX frontends; agent skills for group theory/descriptors.
- **Open issues:** #319 **NaN rotation gradients in `RepArray.transform` at identity**; #286 SphericalHarmonics fails for 2nd-order derivatives; #265 naive backend incompatible with torch.compile; #244 shared-memory overflow on Blackwell.
- **Law-5 boundary:** exact SO(3) representation theory (irreps, Clebsch-Gordan via spherical harmonics) — pure-math convergence. Stops at: gradients/derivatives of the rotation action are buggy at identity (issue #319) — an opening for exact-arithmetic verification.

### 2.9 NVIDIA/physicsnemo — SFNO on S²
- **Mechanics (verified in tree):** `test/models/sfno/test_sfno.py` + CPU/CUDA reference outputs (`sfno_cpu_output.pth`, `sfno_cuda_output.pth`); `examples/weather/unified_recipe/conf/model/sfno.yaml` + `tiny_sfno.yaml`; `docs/api/models/fnos.rst`; `docs/api/nn/functionals/fourier_spectral.rst`.
- **Law-5 boundary:** spherical Fourier neural operator = spectral convolution on S² — direct P4 spherical-operator convergence with exact CPU/CUDA reference data for verification. Stops at: weather/PDE application layer; no chirality or Hopf-fibration content.

### 2.10 NVIDIA-NeMo/RL — GRPO at scale with quantization-fidelity bugs
- **Mechanics:** GRPO post-training at 816B scale (Muse Spark, 44× GB200); docs include **`nvfp4-pertoken-bf16-vs-w4a4-900steps.png`** (NVFP4 W4A4 vs BF16 per-token GRPO curves); MXFP8 asynchronous generation support; context compaction; open PR #5963 opt-in **REINFORCE-K loss** for GRPO.
- **Open issues (bottlenecks):** **#5955 "MXFP8 zero-KL nightly test fails on Rubin (VR200): generation and training log-probs differ"** — quantization-induced log-prob divergence breaks the zero-KL invariant; #5941 `attn_implementation=te` with CP>1 silently attends only to the local CP shard.
- **Law-5 boundary:** RL + quantization fidelity collision (P5×P1). Stops at: the zero-KL failure is an engineering bug report; no theory of log-prob perturbation bounds under MXFP8 dequantization exists in the repo.

### 2.11 NVIDIA/kvpress — key re-rotation press
- **Mechanics (from tree):** 40+ compression presses including **`key_rerotation_press.py`** (re-rotates cache keys — an orthogonal transform of the key vectors), KNorm/CriticalKV/ExpectedAttention/KVZip/SnapKV/PyramidKV presses; `DecodingPress` wrapper for periodic decode-phase compression. arXiv 2510.00636.
- **Open PRs/issues:** #358 QuillPress (query-induced readout leverage); #365 evaluate presses together with a **quantized KV cache**; #355 presses rebuilding attention use `1/sqrt(head_dim)` where the module has its own scale (Gemma 3 27b); #348 question starts at wrong position when a re-rotating press is wrapped.
- **Law-5 boundary:** re-rotation of keys is an exact orthogonal map — if applied consistently to queries it preserves attention logits exactly; the open issues show the engineering is not yet exactness-aware. Convergence with our KV-graph-transport/rotation corpus is direct; stops at lack of formal exactness proofs.

### 2.12 NVIDIA/cutlass + cuda-tile — tile algebra and FP4 MMA
- **cutlass 4.9.1:** block-scaled types **NVFP4, OCP MXFP4, MXFP6, MXFP8**; FP4 MMA with **2:4 structured sparsity**; CuTe DSL (Python-native layouts/tensors/hardware atoms); streamed blockscaled A/B input packing for sub-byte dtypes; FMHA. Open issues #4174 `mbarrier_wait` hardcodes `.cta` scope → cross-CTA data races; #4173 intra-warp race on TMA stores.
- **cuda-tile:** MLIR dialect with **formal specification** and bytecode verification. Open issue **#36 requests rounding ops (rint/trunc) or IEEE rounding modes on ftoi** — an exact-rounding gap; #27 FP4 `mmaf_scaled` spills 9–20× when K loop has runtime trip count; #31 flash-attention spills regressed in 13.4/13.5.
- **Law-5 boundary:** layout algebra + scaled MMA is the P2 kernel substrate our SiliKernels corpus targets. Stops at: no quantization mathematics — these are data-movement/tensor-core libraries.

### 2.13 NVIDIA-BioNeMo/nvSubquadratic — HyenaND long convolutions
- **Mechanics (verbatim):** "subquadratic alternatives to quadratic attention… **Native Multi-Dimensional Subquadratic Operators via Input Dependent Long Convolutions** (HyenaND, arXiv 2607.19378)… Hyena operators provide subquadratic alternatives to attention, achieving **O(N) or O(N log N)** complexity compared to the O(N²) scaling of traditional attention." Kernels: B2B CausalConv1d (striped Hyena), FFT CausalConv1d (up to 8K–16M kernel sizes), fused FFT Conv2d (fp32/fp16/bf16, single launch).
- **Law-5 boundary:** input-dependent long convolution = a linear recurrent operator with data-dependent coefficients — the same operator class as linear-attention/SSM state transports. Stops at: convolutional (translation-invariant kernel) structure, not gated recurrence.

### 2.14 NVIDIA-BioNeMo/proteina + Proteina-Complexa — R³ flow matching + test-time optimization
- **proteina (ICLR 2025 Oral):** flow-based protein backbone generator in R³ (`proteinfoundation/flow_matching/r3n_fm.py`), hierarchical fold-class conditioning, up to 800 residues, LoRA fine-tuning, classifier-free guidance/autoguidance; vendored OpenFold triangular attention.
- **Proteina-Complexa (ICLR 2026 Oral):** unifies conditional generation + hallucination via a generative prior plus **inference-time optimization (test-time compute)**; Teddymer synthetic binder-target dataset; open PRs #73 antibody conditioning, #55 partial-diffusion (SDEdit) seeding.
- **Law-5 boundary:** Euclidean flow matching + test-time optimization loops. Stops at: no equivariant (SE(3)) constraint in the backbone generator itself — the geometry is handled by the structure predictor, not by the flow.

### 2.15 NVlabs/Fast-dLLM — KV cache + parallel decoding for diffusion LMs
- **Mechanics:** v1 training-free **KV cache + parallel decoding**; v2 block diffusion + hierarchical caching; dVLM block-size annealing + **speculative decoding**; dDrive section-aware block diffusion + scaffold speculative decoding + test-time scaling (200+ TPS on one H100, up to 12× over AR baseline with SGLang). Open PR #51 torch-compile-able RoPE; issues #81 no speedup on short generations, #62 reproducibility of training recipe.
- **Law-5 boundary:** KV-cache reuse + speculative/parallel decode is P2 decode-structure convergence. Stops at: diffusion-specific caching heuristics, no compression theorems.

### 2.16 NVlabs/COAT — FP8 optimizer-state/activation compression
- **Mechanics:** FP8 quantization of **optimizer states and activations** with dynamic range expansion; 1.54× memory reduction, 1.43× training speedup (ICLR 2025). Tree proves kernels: `coat/optimizer/kernels/csrc_*/nvcc_qoptim.cu`, `coat/activation/real_quantization/_quantize_perblock*.py`, Triton fake-quantization. Issue #19: Triton kernels fail on shapes not divisible by 16/32/64.
- **Law-5 boundary:** block-wise low-bit packing of optimizer moments — P1 packing/quantization convergence. Stops at: AdamW-specific; no rotation/Hadamard content.

### 2.17 NVlabs/RocketKV — two-stage KV compression
- **Mechanics (verbatim):** stage 1 SnapKV coarse-grain permanent eviction; stage 2 **hybrid sparse attention** with top-k, "K-tensor is compressed along the sequence dimension first… then selectively fetched along the head dimension". Up to 400× compression, 3.7× speedup, 32.6% peak-memory reduction (A100, ICML 2025). Open issue #4/PR #5: gpt-fast **drops the final prompt token** from prefill attention and the compressed KV cache (updated 2026-12-21).
- **Law-5 boundary:** head/sequence dimensionality reduction of the attention score matrix = low-rank approximation of the KV Gram structure. Stops at: importance heuristics, no spectral guarantees.

### 2.18 NVIDIA-NeMo/Gym + labs-molt + ProRL-Agent-Server — agent scoring → training loops
- **Gym:** "run agents on tasks, **score every attempt**, and use the results to optimize the agent or train the model"; successor of deprecated NeMo-Skills (Lean4 proofs, code-execution sandbox, ioI/icpc/ccc/scicode benchmarks moved here); PR #7908 drops non-permissively licensed npm packages (license hygiene).
- **labs-molt:** ~9.2K LOC agentic RL path; **REINFORCE-K**: unclipped importance sampling + one reverse-KL penalty to the rollout policy keeps asynchronous RL stable, no mask, no reference model.
- **ProRL-Agent-Server ("Polar"):** harness-as-environment; rollout staging + runtime pooling; rollout-as-a-service.
- **Law-5 boundary:** verifiable-reward RL loops with importance-sampling correction — P5 convergence with our RL/verifier corpus. Stops at: infrastructure; no new algorithmic theorem content.

## Section 3 — Top 10 Ranked Highest-EV Convergence Strikes (with falsifiable Stage-1 kill gates)

### Strike 1 — NVFP4 + random Hadamard rotation stack (P1)
- **NVIDIA repos:** `NVIDIA/TransformerEngine` (PR #4213 RHT NVFP4 cast; issue #4207 amax int32 overflow), `NVlabs/qerl` (NVFP4+LoRA RL), `NVIDIA/Model-Optimizer` (NVFP4 down-projections, AutoQuant KV).
- **Corpus braid:** `Moissanite-Labs/siliquant` / `weft` BlockH4/H8 Hadamard-rotation quantization (interposer archive: Track S67 BlockH4 CEER, Track S77 siliquant lattice quantization, Track S175d LoRA-ES).
- **Bare-operator transfer:** per-block scaling + orthogonal (Hadamard) pre-rotation to suppress outliers, Stage A (NVIDIA fused RHT cast) → Stage B (our verified rotation/quantization pipeline).
- **Stage-1 kill gate (gpt-6.3-astra — ML/quant):** train 7B on GSM8K/MATH500 with NVFP4 W4A4 ± RHT at iso-accuracy vs BF16; **kill if RHT fails to recover >0.5% accuracy vs unrotated NVFP4, or if per-block amax overflow (TE issue #4207 pattern) appears at scale >2^31 rows**. Success criterion: W4A4+RHT parity within noise of W8A8.
- **Upstream opportunity:** contribute an exact amax-offset fix + RHT ablation study upstream (read-only for now).

### Strike 2 — Delta-rule rank-one state transport (P2)
- **NVIDIA repos:** `NVlabs/GatedDeltaNet-2` (explicit update equation), `NVlabs/kda` (Kimi Delta Attention TIRx kernel, issue #6 VDN-H3 SPD-inverse wishlist).
- **Corpus braid:** `Moissanite-Labs/holosphere` / `silikernels` recurrent state transport + sparse Cayley transport (interposer: architecture_silicon score 11, Track S164 FWHT/Monarch).
- **Bare-operator transfer:** S_t = (I − k(b⊙k)ᵀ) D S_{t−1} + k(w⊙v)ᵀ as a structured rank-one state edit; Stage A (NVIDIA learned gates) → Stage B (our O(1)-depth sparse matching/Cayley factors).
- **Stage-1 kill gate (gpt-6.3-astra — kernels/SSM):** implement the GDN-2 update with our sparse structured factors on CPU; **kill if the factorized update cannot match the dense Triton WY-chunkwise result to float32 tolerance on random inputs, or if long-context RULER multi-key retrieval degrades >2%**. Success: O(1)-depth factorized state transport at parity.
- **Upstream opportunity:** share factorized-update kernel design with NVlabs (read-only).

### Strike 3 — GPU QLDPC decoding: BP+OSD / MinLLR / relay-BP (P4)
- **NVIDIA repos:** `NVIDIA/cudaq-qec` (MinLLR+OSD benchmark suite, relay-BP latency percentiles, `dem_from_css_matrices`, task-graph/sliding-window decoders; **closed-source core decoder — clean-room only**).
- **Corpus braid:** `Foundation-0/math0` QLDPC / `qlp-bounds` (interposer honest negative: pure_math_formal scored 0 because QLDPC primitives were not in the math0 pattern set — this strike *extends* the corpus).
- **Bare-operator transfer:** CSS codes from parity-check matrices + BP+OSD/MinLLR decoding on GPU task graphs; Stage A (NVIDIA pipelines + closed decoder) → Stage B (our independent QLDPC bounds/decoders).
- **Stage-1 kill gate (claude-opus-5-6 — pure math/QLDPC):** implement BP+OSD + MinLLR on a small QLDPC code (e.g., [[144,12,12]]-class) in pure CPU Python; **kill if our logical error rate vs DEM deviates >10% from NVIDIA's published cudaq-qec benchmark curves at matched noise, or if our qlp-bounds predict a crossover the GPU decoder contradicts**. Success: independent decoder reproduces published threshold behavior.
- **Upstream opportunity:** publish clean-room BP+OSD GPU reference implementation; do NOT touch the closed-source lib.

### Strike 4 — Homological equivalence verification for surface + color codes (P4)
- **NVIDIA repos:** `NVIDIA/Ising-Decoding` (`homological_equivalence.py` for surface AND color codes, `test_w2_verify.py`), `NVIDIA/cudaq-qec` (CSS/DEM machinery).
- **Corpus braid:** `Foundation-0/math0` homological algebra / chain-complex verification; Track S57 Pure-Init Lean 4.36 kernel-checked certificates (RAG hit).
- **Bare-operator transfer:** homological equivalence of error chains (surface/color codes) as a verifiable invariant; Stage A (NVIDIA torch equivalence checkers) → Stage B (our Lean-verified homological certificates).
- **Stage-1 kill gate (claude-opus-5-6 — pure math):** formalize the surface-code homological equivalence check in Lean 4; **kill if the checker cannot verify NVIDIA's `test_w2_verify.py` cases within reasonable compile time, or if color-code (Chromobius) equivalences resist the same encoding**. Success: kernel-checked equivalence certificates for both code families.
- **Upstream opportunity:** offer Lean-verified equivalence tests to Ising-Decoding (read-only).

### Strike 5 — SO(3)-averaged flow vs chirality (P3)
- **NVIDIA repos:** `NVIDIA-BioNeMo/avgflow` (SO(3)-averaged flow matching, analytic marginalization over all rotations), `NVIDIA/cuEquivariance` (SO(3) irreps/spherical harmonics; issue #319 NaN rotation gradients at identity).
- **Corpus braid:** our $SO(d)$-vs-$O(d)$ chirality invariants + `NVIDIA/cuEquivariance` spherical-harmonics descriptors (interposer RAG: Track S122 Portal x/π Spherical Multipoles × Simplicity Bias in Attention).
- **Bare-operator transfer:** group-averaged flow over SO(3) vs O(3); Stage A (NVIDIA SO(3)-averaged conformer generation, chirality-out-of-scope) → Stage B (our chirality-sensitive invariants).
- **Stage-1 kill gate (claude-opus-5-6 — bio-geometry):** train/evaluate an SO(3)-averaged flow on a chiral molecule pair (enantiomers); **kill if SO(3) averaging destroys enantiomer discrimination (expected — SO(3) preserves but does not distinguish chirality; O(3) averaging would destroy it), i.e., if the averaged flow cannot separate enantiomers at better than chance**. Success: a chirality-aware variant (e.g., O(3)-with-parity-channel or SO(3)×Z2) that separates enantiomers while keeping rotation invariance.
- **Upstream opportunity:** propose chirality-channel extension to avgflow (read-only).

### Strike 6 — SO(3) equivariant kernels with exact rotation algebra (P3)
- **NVIDIA repos:** `NVIDIA/cuEquivariance` (irrep_so3, spherical_harmonics_, rotations descriptors, triangle attention; issues #319/#286/#265).
- **Corpus braid:** our S²/S³/Hopf/spinor geometry + spherical operators pillar.
- **Bare-operator transfer:** segmented tensor products over SO(3) irreps with spherical-harmonic descriptors; Stage A (NVIDIA CUDA kernels, buggy rotation gradients) → Stage B (our exact rotation algebra).
- **Stage-1 kill gate (claude-opus-5-6 — pure math/bio-geometry):** implement the SO(3) irrep tensor product with exact Clebsch-Gordan coefficients in exact arithmetic (CPU); **kill if equivariance error exceeds 1e-12 under random rotations, or if the identity-rotation gradient NaN (issue #319) recurs in our exact implementation**. Success: exact-arithmetic equivariant layer verified against cuEquivariance outputs.
- **Upstream opportunity:** report the identity-rotation gradient NaN with a minimal reproducer (read-only).

### Strike 7 — Spherical Fourier neural operator on S² (P4)
- **NVIDIA repos:** `NVIDIA/physicsnemo` (SFNO tests with CPU/CUDA reference outputs, weather unified recipe).
- **Corpus braid:** our spherical operators / `continuum` pillar (spherical Fourier methods).
- **Bare-operator transfer:** spectral convolution on S² with band-limited spherical harmonics; Stage A (NVIDIA SFNO weather surrogation) → Stage B (our spherical operator theory).
- **Stage-1 kill gate (claude-opus-5-6 — physics):** reproduce SFNO CPU/CUDA reference outputs from `test/models/sfno/data/*.pth` in our own implementation; **kill if our spherical-harmonic spectral convolution deviates >1e-6 from the reference on band-limited test fields, or if aliasing appears above the band limit**. Success: independently verified SFNO spectral operator.
- **Upstream opportunity:** contribute additional S² test fields/aliases to physicsnemo (read-only).

### Strike 8 — Quantization-fidelity in RL: MXFP8 zero-KL failure (P5×P1)
- **NVIDIA repos:** `NVIDIA-NeMo/RL` (issue #5955 MXFP8 zero-KL nightly failure on Rubin — generation vs training log-probs differ; PR #5963 REINFORCE-K; NVFP4 W4A4 GRPO curves), `NVlabs/qerl` (quantization noise → policy entropy).
- **Corpus braid:** our RL + quantization corpus (siliquant/weft × verifier loops; interposer verification_swarm score 4).
- **Bare-operator transfer:** log-prob perturbation under low-bit dequantization breaking the zero-KL invariant of on-policy RL; Stage A (NVIDIA bug report) → Stage B (our perturbation bounds).
- **Stage-1 kill gate (gpt-6.3-astra — RL/quant):** model MXFP8 dequantization as a bounded perturbation of log-probs in a small GRPO run; **kill if our perturbation bound cannot predict the observed generation/training log-prob divergence (issue #5955) within a factor of 2, or if REINFORCE-K (PR #5963) fails to restore zero-KL under MXFP8**. Success: theoretical bound that explains when quantized rollouts stay on-policy.
- **Upstream opportunity:** share the bound + reproducer for issue #5955 (read-only).

### Strike 9 — KV-cache re-rotation and sparse transport (P2)
- **NVIDIA repos:** `NVIDIA/kvpress` (`key_rerotation_press`, quantized-KV-cache issue #365, scale-factor issue #355), `NVlabs/RocketKV` (two-stage compression, final-token-drop issue #4), `NVIDIA/Model-Optimizer` (AutoQuant KV).
- **Corpus braid:** our KV-graph-transport / long-context structured graph layers pillar.
- **Bare-operator transfer:** orthogonal re-rotation of cache keys preserving attention logits exactly + top-k sparse approximation via head/sequence reduction; Stage A (NVIDIA presses) → Stage B (our transport theory).
- **Stage-1 kill gate (gpt-6.3-astra — kernels/inference):** implement key re-rotation with matched query rotation and verify logit preservation exactly; **kill if re-rotated attention logits deviate >1e-5 from unrotated (they should be exactly preserved), or if the final-prompt-token drop (RocketKV issue #4) corrupts compression at small budgets**. Success: exactness-aware KV compression pipeline.
- **Upstream opportunity:** propose exactness tests + final-token fix upstream (read-only).

### Strike 10 — Zero-order kernel search with formal judge (P2×P5)
- **NVIDIA repos:** `NVlabs/kda` (agent+j isolated judge, issue #38 Lean-proof-of-memory-safety judge request, issue #16 CuTe TMEM race), `NVIDIA/cuda-tile` (formal IR semantics, rounding-mode request #36).
- **Corpus braid:** our evolutionary code/math search + verification swarm (interposer verification_swarm score 4; RAG: Track S57 Pure-Init Lean kernel-checked certificates).
- **Bare-operator transfer:** zero-order perturbation search over programs with an isolated correctness judge; Stage A (NVIDIA KDA kernel search) → Stage B (our verified-construction search loops).
- **Stage-1 kill gate (mistral-5-0-flash / vibe-swarm — search/verification infra):** run our search loop on a KDA-style kernel task where the judge requires a Lean-checked memory-safety proof (issue #38 pattern); **kill if the Lean judge cannot be integrated into the candidate-acceptance loop within the stage budget, or if searched kernels fail the formal contract while passing the empirical accuracy gate**. Success: formally gated kernel search pipeline.
- **Upstream opportunity:** propose the Lean-judge task template to NVlabs/kda (read-only).

## Section 4 — Law-5 Vocabulary-Trap & Exclusion Summary

**Tier C = 1403 repos**, categorized:
- **OS kernel trees & driver packages (~120):** `NVIDIA/linux`, `NVIDIA/nova`, `NVIDIA/grace-kernel`, `NVIDIA/tegra-kernel-cache`, `NVIDIA/open-gpu-kernel-modules`, `yum-packaging-*`, `nvtool-kernel-driver`, `mods-kernel-driver`, `clink-kernel-driver`, `tegra-*` — vocabulary trap: "kernel" means OS kernel, NOT GPU compute kernels. **Rejected: zero P2 convergence.**
- **Agent-skills marketing repos (~40):** `NVIDIA/skills`, `NVIDIA/SkillSpector` (security scanner), `nim-skills`, `dgx-spark-skills`, `Broadcast-Skills`, `nurec-skills`, `digital-health-skills`, `newton-skills` — vocabulary trap: "skills" = agent capability packs, not our Skills/P5 corpus. **Rejected.**
- **Security scanners:** `NVIDIA/garak` (LLM vulnerability scanner, 13.8k★) — trap: "scanning/verification" vocabulary without structural convergence. **Rejected.**
- **"Graph reasoning" marketing:** `NVIDIA/auto-ontology` (21.2k★, "graph-based reasoning layers") — trap: deterministic query generation over ontologies, no bare-operator convergence with our graph-layer pillar. **Rejected (kept in Tier B only for watchlist).**
- **Linux/driver/samples/SDK wrappers, workbench examples, Kaggle plugins, NGC packaging, docs repos:** bulk of Tier C. **Rejected: wrappers/demos.**
- **Robotics/VLA/model-asset hubs (Alpamayo family, Cosmos, GR00T, SomA, Gaussian splatting):** active but application-layer; no bare-operator intersection with our 7 pillars beyond generic diffusion/RL. **Tier C** (watchlist only if a specific operator surfaces).
- **Deprecated:** `NVIDIA-NeMo/Skills` — **DEPRECATED, being archived; code-execution sandbox and Lean4 proofs moved to `NVIDIA-NeMo/Gym`**. Moved from Tier A to Tier B; the mission's "NeMo-Skills" example is superseded by Gym. **Trap audited and rejected as a Tier A convergence.**

**License/clean-room flags (Tier A):**
- Custom/unidentified (NOASSERTION or null): `NVlabs/GatedDeltaNet-2`, `NVlabs/RocketKV`, `NVIDIA/cutlass` (NVIDIA CUTLASS License), `NVIDIA/cuda-tile`, `NVIDIA-BioNeMo/avgflow`, `proteina`, `Proteina-Complexa`, `genmol` (null), `cuEquivariance` (null in API; README states Apache-2.0).
- **Closed-source component:** `NVIDIA/cudaq-qec` ships `libcudaq-qec-nv-qldpc-decoder.so` under the NVIDIA Software License — clean-room discipline: benchmarks and pipeline assets only; no reverse engineering.
- All other Tier A repos are Apache-2.0 (permissive).

**Honest Law-5 negatives:** the SOP-19 interposer gave `pure_math_formal` score 0 — the QLDPC/CSS/homology primitives present in cudaq-qec/Ising-Decoding did not match the math0 corpus pattern set; Strikes 3–4 explicitly extend the corpus rather than assume prior coverage. `bio_connectome` (1) and `physical_engineering` (1) hits are weak primitive coincidences, not structural convergences.
