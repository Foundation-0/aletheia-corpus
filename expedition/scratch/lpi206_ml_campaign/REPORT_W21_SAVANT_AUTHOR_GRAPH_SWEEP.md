# W21 Savant Author-Graph Sweep (retroactive SOP-10)

`subq-savant-1.4-free` · 2026-12-21 · 1,292 public repos across 32 logins (28 roster entries, one covering 3 logins, plus 2 derived contributor owners) · 34 already excavated, 136 name-only, 1,122 newly discovered · 31 repos deep-inspected under `savant_author_sweep/` (`fermionresearch/llama.cpp` fetch timed out)

## 1 · Author summary (public / excavated / name-only / new / top new gem)

| owner | pub | exc | name | new | top new gem |
|---|---:|---:|---:|---:|---|
| jesdga95 | 13 | 1 | 2 | 10 | quecto-harness |
| magnitudedev | 13 | 1 | 3 | 9 | browser-agent |
| meta-models | 6 | 1 | 0 | 5 | muse-code-sdk |
| RitOnchain | 12 | 1 | 0 | 11 | opentick |
| ErstinAn | 17 | 3 | 3 | 11 | dynamical-sequence-length |
| fermionresearch | 10 | 1 | 3 | 6 | qwenlinux |
| ai4s-research | 7 | 1 | 1 | 5 | open-science |
| gke-labs | 37 | 1 | 2 | 34 | kube-agents |
| fredzzp | 0 | 0 | 0 | 0 | none (enumeration error) |
| hustvl | 138 | 3 | 5 | 130 | LightningDiT |
| tohoku-nlp | 13 | 0 | 0 | 13 | nanochat-jp |
| KellerJordan | 72 | 1 | 8 | 63 | cifar10-airbench |
| lxe | 301 | 2 | 27 | 272 | dsx |
| kongtou20070406 | 31 | 1 | 9 | 21 | FERN-350M-Chat |
| jaycewalzer1 | 21 | 1 | 0 | 20 | ChessConceptDiscovery |
| Cranot | 54 | 1 | 3 | 50 | grouped-simd-hashtable |
| alesha-pro | 55 | 2 | 12 | 41 | machine-code-llm-battle |
| maximus-powers | 41 | 1 | 5 | 35 | jambda-calc |
| riverai-org | 6 | 1 | 0 | 5 | river-pilot |
| jonathanmuller | 6 | 1 | 0 | 5 | esp-ppb |
| Sudhendra | 73 | 0 | 6 | 67 | infer-climb |
| deepfates | 90 | 1 | 8 | 81 | hnsw |
| yuj1r0 | 15 | 0 | 9 | 6 | NLRG |
| pml777 | 2 | 1 | 0 | 1 | collatz-cycle-bound-lean |
| aviv-stack | 2 | 1 | 1 | 0 | none (0 new) |
| Goldbach-Proofs | 11 | 0 | 0 | 11 | leck |
| d3lefts | 8 | 0 | 4 | 4 | nightfall-erdos36-lean |
| theslyprofessor | 120 | 0 | 5 | 115 | c57c-bloch-lb-v3 |
| ThomasPrellberg | 7 | 0 | 1 | 6 | no-three-in-line-wavefront-certificate |
| 1337isnot1337 | 54 | 7 | 14 | 33 | riemann-hypothesis-solved |
| anerli | 52 | 0 | 5 | 47 | openai-afc |
| thrgreenwald | 5 | 0 | 0 | 5 | easy-rag |

## 2 · Top 15 newly discovered gems (ranked; SOP-9: README, source, SHA, license, branches, open PRs)

| # | repo | lic | pin | br/PR | exact operator | transfer |
|--:|---|---|---|---|---|---|
| 1 | [lxe/dsx](https://github.com/lxe/dsx) | MIT | `d0b5fa5a4b54` | 14 br / 11 PR (#36 to #49) | T16 fractional-rate trellis (KA + 0.5 bpw), 3-instruction codebook decode, expert tiering over GPU/RAM/file, DSpark draft, Engram row prefetch | siliquant trellis; weft placement; holosphere memory |
| 2 | [hustvl/LightningDiT](https://github.com/hustvl/LightningDiT) | MIT | `f315f25b6aaa` | 0 br / 1 PR (#90) | VA-VAE aligns latents to DINOv2 feature geometry; DiT with 2D RoPE, RMSNorm, SwiGLU, adaLN; FID 1.35 at 256px, 21.8x faster | Paper 3 v2 image; holosphere DiT block |
| 3 | [Goldbach-Proofs/leck](https://github.com/Goldbach-Proofs/leck) | Apache-2.0 | `982eb1684c2c` | 2 br / 2 PR (#24, #23) | Independent Lean 4 kernel in Rust, incremental replay, shared immutable imports, parallel workers, reclaiming reductions; 0.60 s median verdict, 6.85 to 49.14 s vs 56.28 to 318.35 s Lean, 1.91 to 3.17 vs 11.90 to 28.92 GiB PSS | aletheia second kernel; math0; CS-26/28 |
| 4 | [lxe/q4x](https://github.com/lxe/q4x) | MIT | `607d18b0060d` | 1 br (`exp/gsq-rco-quant`) / 0 PR | EXL3 5.2 bpw, zero-VRAM 41 GB n-gram table with async prefetch, calibrated top-16 MoE at top-8 scale, 512K INT8 or 1M NVFP4 KV, MTP plus suffix burst edit, dp4a/MMA/IMMA | siliquant EXL3; weft routing; silikernels GEMV |
| 5 | [hustvl/MobileI2V](https://github.com/hustvl/MobileI2V) | Apache-2.0 | `0063740743d0` | 4 br (coreml, distillation, docs, pages) / 0 PR | 0.27B flow image-to-video distilled from a larger teacher, Euler latent sampler, SVDQuant and CoreML conversion, neural-engine attention; 5.55x smaller than SVD-XT, 199x on A100, 2.24 s mobile | Paper 3 v2 video; silikernels ANE |
| 6 | [1337isnot1337/riemann-hypothesis-solved](https://github.com/1337isnot1337/riemann-hypothesis-solved) | none | `6193bb5ef618` | 0 br / 0 PR | Lean 4.33.1 archive of Alpoge's RH and Dirichlet GRH announcement: companion automorphic theory, local Bessel uniqueness, Jacobi diagonal bounds, Krull dimension; statement replay only, full build unverified | math0 port (obstructed: unverified, no license) |
| 7 | [lxe/volta](https://github.com/lxe/volta) | MIT | `1e738e2f61bd` | 1 br (`codex/volta-throughput-20261024`) / 0 PR | Batched serving on 8x V100 sm_70: IQ2/IQ1 grid codebooks with an 8 KB nibble table in L1, cb3/cb2 expert bits, FP4 KV near 0.9 KB/token, DSpark draft, head-parallel | silikernels SM70; siliquant IQ codebooks |
| 8 | [hustvl/Moebius](https://github.com/hustvl/Moebius) | HUSTVL 1.0 | `aa1438078b4a` | 1 br (`gh-pages`) / 3 PR (#8, #7, #1) | 0.22B inpainting; GLSA/GLCA gated linear attention injected post hoc into diffusers U-Net blocks; multi-granularity latent distillation from PixelHacker; 26 ms/step, 15x faster | Paper 3 v2 image; holosphere GLA |
| 9 | [Goldbach-Proofs/binary-goldbach-chowla](https://github.com/Goldbach-Proofs/binary-goldbach-chowla) | Apache-2.0 | `ed8973cdab53` | 2 br (academic-discoverability, clarify-grh) / 0 PR | Lean 4 binary Corradi-Katai: reflected Liouville and Mobius sums o(N) for all targets, O(N/sqrt(log N)) pre-threshold, Dirichlet GRH progression errors; 1.17 MB and 1.28 MB modules, CI verified, Zenodo v1.0.0 | math0 |
| 10 | [fermionresearch/qwenlinux](https://github.com/fermionresearch/qwenlinux) | Apache-2.0 per description | `1d2b757217d4` | 0 br / 0 PR | RV32IMA plus 10 MB RAM compiled into Qwen3.5-0.8B weights without training; memory image in 640 MiB Gated DeltaNet state; 287,990,241 forwards to boot Linux 6.1.14; CUDA 21,654 tok/s on L4 | holosphere compiled-in weights; architecture silicon |
| 11 | [hustvl/DiffusionVL](https://github.com/hustvl/DiffusionVL) | Apache-2.0 | `fa0c1390c849` | 0 br / 0 PR | Translates any AR VLM into a block-diffusion VLM with under 5% of the data (738K vs 16.5M), reuses KV caches across denoising blocks for 2.0x speedup; built on Qwen2.5-VL, LLaDA-V, BD3LMs, SDAR | Paper 2 block diffusion (text/code); Paper 3 v2 multimodal |
| 12 | [1337isnot1337/catalan-constant](https://github.com/1337isnot1337/catalan-constant) | Apache-2.0 | `0ad3803caec6` | 0 br / 0 PR | Irrationality exponent mu(G) <= 528.23288 via a (58,9,3,5,3) determinant, degree-130 asymmetric quadrature, exact Bernstein weight exponent 52.184351, Lean residual certificate | math0 |
| 13 | [d3lefts/nightfall-erdos36-lean](https://github.com/d3lefts/nightfall-erdos36-lean) | Apache-2.0 | `d7f31b908f2f` | 0 br / 0 PR | C_1b <= 13224609343046821613071484119988683/34723485241451659765797694201659392 < 0.380854895500517157; 6,848 cells from a 54,784-cell profile, 107 block pairs, 128-bit radix, 13,695 signed overlaps, Lean 4.36.0 | math0 |
| 14 | [theslyprofessor/c57c-bloch-lb-v3](https://github.com/theslyprofessor/c57c-bloch-lb-v3) | MIT | `a050af7ac253` | 0 br / 0 PR | Univalent Bloch lower bound C_57c >= 123/200 = 0.6150; Autonne-Takagi 1-vector dual, centered Taylor enclosure, exact 2D Caratheodory 1/2/3-cut optimizer, zero-float streaming verifier at 2^50, 6,572 leaves, 146,196 arcs, 8/8 planted errors rejected, 24.8 MiB RSS | math0 |
| 15 | [KellerJordan/cifar10-airbench](https://github.com/KellerJordan/cifar10-airbench) | MIT | `4c1b6d1e3889` | 0 br / 0 PR | 94.01% CIFAR-10 in 2.59 s and 96.00% in 27.3 s on one A100; whitening convolution, bias-free blocks, low-momentum batch statistics, alternating-epoch flips, Muon with quintic Newton-Schulz orthogonalization | weft Muon study; Paper 2 optimizer |

Registered as Portals 740 to 754 in `cartography/frontier_portals.md` (existing IDs preserved; no em dashes added).

## 3 · SOP-19 Turn-0 interposition

- 15 operators interposed (9 ML/systems in `interpose_ml_gems.json`, 6 math in `interpose_math_gems.json`); every receipt carries the Law-5 guard `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`, so none is a verified transfer.
- ML/systems: 16 pillar hits over 63 slots. Strongest: `ml01` dsx 3/7 (`convex_covering_packing`, `discrete_sign_pruning_mask`, `hardware_memory_sparsity`, `eval_governance_efficiency`), `ml03` volta 3/7, `ml08` DiffusionVL 3/7 (`hardware_memory_sparsity`, `zeroth_order_evolution_perturbation`, `eval_governance_efficiency`); `ml02` q4x 2/7 (`fast_transform_fourier_hadamard`, `recurrent_loop_state_transport`); `ml09` airbench 2/7 (`fast_transform_fourier_hadamard`, `ellipsoid_affine_whitening`).
- Math/formal: 8 pillar hits over 42 slots; all six match `formal_lean_certificate`; `math05` adds `asymptotic_mirage_mutation_gate`; `math06` adds `asymptotic_complexity_constructivity` and `recurrent_loop_state_transport`.
- Exact obstructions: `ml05` LightningDiT is 0/7 with no primitive above threshold (nearest archive nodes are tokenizer-looping bridge and wall-breaker continuum, so VA-VAE alignment is genuinely new to the archive); `ml04` qwenlinux and `ml08` DiffusionVL return `REJECTED_LEXICAL_SMUGGLE` on their top RAG hits (for example `Moissanite-Labs/exo-os`), so recall there is not evidence; `ml06` MobileI2V only hits `kinematic_morphology_control` and `ml07` Moebius only `inference_only_perturbation_parallelism`.

## 4 · Top 5 immediate actions

1. `siliquant` x `dsx`/`q4x`: reproduce T16 fractional trellis decode (KA + 0.5 bpw, 3-instruction codebook, infinity-norm bound) and the EXL3 5.2 bpw path against our codebook; triage dsx's 11 open PRs as the review queue.
2. Paper 3 v2 image/video: match LightningDiT's VA-VAE alignment objective and MobileI2V's distilled flow plus CoreML attention, with Moebius post-hoc GLSA injection as the third arm.
3. `aletheia` x `leck`: wire the independent Rust Lean kernel as a second kernel behind CS-26/CS-28 and benchmark it on math0 exports (0.60 s median verdict, about 10x lower peak PSS).
4. `holosphere` x `qwenlinux`: reproduce the compiled RV32IMA-in-weights executor on the Gated DeltaNet stack; it is the only inspected artifact that runs a full OS inside recurrent state with no training.
5. `math0` intake: open ports for `riemann-hypothesis-solved` (obstruction: full build unverified, no license) plus exact certificates `catalan-constant` 528.23288, `nightfall-erdos36-lean` 0.380854895500517157 and `c57c-bloch-lb-v3` 0.6150.
