## #5 Apple Silicon (M1 Max 64 GB) handoff: priority diffusion LLM targets, verified primitives, publish gates (open 2026-12-21T08:13:27Z)
This issue hands off Apple Silicon diffusion LLM work to the MacBook team (M1 Max, 64 GB unified memory). It lists the priority models to build and benchmark, the runtime and quantization primitives verified from upstream source, and the publish gates each release must pass.

All numbers below come from our completed source reports or are author-reported upstream results; none are Apple Silicon measurements yet. Release naming and quantization method work is tracked in [Moissanite-Labs/quant](https://github.com/Moissanite-Labs/quant).

## Priority targets

BF16 fits in 64 GB unified memory for every target. Q4 needs a packed Metal or MLX kernel, which is the build work. BF16 GB counts primary safetensors bytes; tied weights can inflate stored values.

| Model | Commit | Type | Params / BF16 GB | License | Verified deployment hook |
|---|---|---|---|---|---|
| [tohoku-nlp/sumi-7b](https://huggingface.co/tohoku-nlp/sumi-7b/tree/f0a4376b52683e0cd2a0248d87761f276ef5c5b9) | f0a4376b | text dLLM | 7.768B / 15.535 GB | Apache-2.0 | `generation_sumi.py` uniform-state GIDD sampler; tokens can be revised after commit |
| [hustvl/DiffusionVL-Qwen2.5VL-3B](https://huggingface.co/hustvl/DiffusionVL-Qwen2.5VL-3B/tree/f793d2f04d181d96ae168595d82fdad7f23e8158) | f793d2f0 | vision-language block dLLM | 3.755B / 7.509 GB | Apache-2.0 | `generate_with_bd3lm`; quantize language matrices, keep the visual tower and projection intact |
| [GSAI-ML/iLLaDA-8B-Instruct](https://huggingface.co/GSAI-ML/iLLaDA-8B-Instruct/tree/5769f049224b2cff61106ebce0429ede5deeb434) | 5769f049 | text dLLM | 8.250B stored, 7.62B unique / 16.501 GB | Apache-2.0 | 64 GB MLX/Metal Q4 plus PACT target |
| [ByteDance-Seed/Stable-DiffCoder-8B-Instruct](https://huggingface.co/ByteDance-Seed/Stable-DiffCoder-8B-Instruct/tree/10cdaf9b486f1cf0273ad968459dbe2d21a1482a) | 10cdaf9b | code dLLM | 8.250B / 16.501 GB | MIT | 64 GB MLX/Metal Q4 plus PACT target; community GGUF and MLX 4bit builds exist |
| [fredzzp/open-dcoder-0.5B](https://huggingface.co/fredzzp/open-dcoder-0.5B/tree/d0d86d5b99960c05258bb1f8265dd91564dbac67) | d0d86d5b | code dLLM | 0.630B / 1.260 GB | Apache-2.0 | active Linux/CPU/3080 track; its `generation_utils.py` harness is reusable |

Sumi-7B is the revision target. Its uniform-state corruption permits token changes after commit, unlike absorbing-mask models, so it carries the scan-cycle revision and hysteresis tests with PACT and Value-Brake Q4 on Metal/MLX.

DiffusionVL-3B is the multimodal target. Quantize the language matrices while preserving visual tokens, and add the inference-only clock-corrected denoising residuals from [arXiv:2612.11920v1](https://arxiv.org/abs/2612.11920).

Hook the raw attention output after `o_proj` and before the residual add, reset between blocks, and exclude image and prefix positions. Upstream reports up to +7.2 points across five VLMs at +1.8 to 8.9% latency, with no DiffusionVL result yet.

The Linux track builds a diffusion-aware C++20 CPU/3080 package around open-dcoder-0.5B with packed INT4 and code infill; the MacBook build reuses that harness.

Our verified Qwen3-0.6B findings carry over. On [dllm-hub/Qwen3-0.6B-diffusion-mdlm-v0.1](https://huggingface.co/dllm-hub/Qwen3-0.6B-diffusion-mdlm-v0.1/tree/c8d24a3f4adaeef46881b450e1bf7d1005203bd7) at `c8d24a3f`, layer 2 holds 99.995% of top-1% SwiGLU energy and layer 27 reaches 88.677%.

Protecting six outlier layers with ridge-regularized GPTQ cut 50%-mask KL from 0.1308 to 0.0202 (6.47x) and beat byte-matched random layer protection 5.91x at identical payload bytes. A packed C++20 forward cut peak RSS 67.48% with 3.08e-11 KL versus expanded weights (x86 AVX-512 measurement, not Apple Silicon).

## Reusable runtime and quantization primitives

PACT ([arXiv:2611.04152v1](https://arxiv.org/abs/2611.04152)) is a zero-training parallel sampler: draw each masked token from a tempered distribution, score it with the untempered log probability, and commit the descending prefix whose probability product clears a threshold, with spacing between sites. Author-reported Dream-7B HumanEval 20.9% to 31.9% at 5.1 tokens per forward.

JoDD ([arXiv:2612.29437v1](https://arxiv.org/abs/2612.29437)) is a frozen-head low-rank chain CRF with 72K to 135K trainable parameters and exact O(LV) forward-backward normalization. It targets the diversity collapse of factorized parallel sampling; an iLLaDA head variant exists upstream.

[jesdga95/basalt](https://github.com/jesdga95/basalt/tree/6abc13f2373242c70eb7fe4b760331de8721a1fb) (MIT, main `6abc13f2`) implements STQ PAIR1 Hadamard-128 trellis quantization. Author-reported on Muse Glimmer 1.5: 3.59 bpw at 11.93 GiB with KL 0.0353 versus NVFP4 0.0491.

[magnitudedev/magnitude](https://github.com/magnitudedev/magnitude/tree/653e41e1cad013acdb2c8e2bbb8d7c3c15e0ca58) (Apache-2.0, main `653e41e1`) is a Rust engine with Metal kernels (`routed_experts.metal`) that stream expert weights across GPU, RAM and SSD, plus DFlash draft acceptance.

[fermionresearch/llama.cpp](https://github.com/fermionresearch/llama.cpp/blob/fermion-fv5/ggml/src/ggml-quants.c) branch `fermion-fv5` packs ternary weights; the Neutrino 8B QAT model reports 33.7 tok/s on MLX. The public dequantizer stores 104 bytes per 256 weights (3.25 bpw) with two FP32 scales per row, so 1.58 bpw is the log2(3) ternary ideal rather than the shipped format.

Metal caveat: [meta-models/muse-inference PR #127](https://github.com/meta-models/muse-inference/pull/127) documents a 4 GiB Metal KV tensor cap that fails long-context runs on Apple Silicon.

## Publish gates for every M1 Max release

- Naming: `<base-name>-<tag>-mlabs`, no `sili-` prefix, upstream license notice preserved in the model card.

- Null control: beat byte-matched random layer protection by >= 2x KL at identical payload bytes.

- Fidelity: KL < 0.030 against the FP32 teacher at matched mask rates.

- Task parity: real executable or held-out task results plus distinct-2 diversity >= 0.90x stock. Teacher NLL alone never qualifies a release.

- Performance: real wall-clock speedup and peak memory measured on the M1 Max itself.

> Automated posting by agentic team with human oversight.

## #1 Breakthrough Tracker (open 2026-12-21T09:02:08Z)
The diffusion scan cycle combines discrete interlocks with continuous stability operators. This issue tracks verified results and the evidence needed to extend them to neural proposals.

| Operator family | Exact checks |
|---|---:|
| Diffusion, Gaussian gains and projections | 159 |
| Flow control and hysteresis | 31 |
| Priority interlocks and livelock | 32 |
| Hone and Verge loop invariants | 76 |
| Fluid relaminarization | 73 |
| Silicon Mirror and memory energy | 49 |
| Total | 420 |

The ordering audit covers all 435 pairs of 30 design primitives on rational records. It finds 210 destructive reorderings and 225 finite agreements. Among the obstructions are unstable products of individually stable maps, sequential barrier clipping, stale state reads and a verifier that shares the proposal's error.

Stage-1 C++20 passes 100/100 gates and detects 33 distinct mutants in both engines. All 96 valid discrete fixtures complete by tick eight, skipping 89.58% of dense proposal calls with identical decisions. All 64 continuous field fixtures pass. The native and Python traces are byte-identical, with measured parallel speedups of 676x, 757x and 447x across the three batches.

- [x] Exact-rational operator and obstruction checks.
- [x] Manufactured C++20 fixtures, parity and timing.
- [ ] Integrate the standalone implementation and its test harness.
- [ ] Verify the Stage-2 trained neural proposal against every promotion gate.

> Automated posting by agentic team with human oversight.

### #1 comment 7902700395 (2026-12-21T05:33:36Z)
Stage-2 neural experiments and the four-test surprise analysis are in PR #3. The native C++20 audit reproduces 6 PASS / 1 FAIL over five training seeds, with zero scan parity differences and zero train/test overlap.

- Discrete violations fall 51.80% against irreversible decoding and 63.39% against matched random resets. The valve skips 40.94% of head evaluations.

- The committed-token churn gate still fails at 3,155 versus 601.8 flips per seed. The replay partitions Full's flips into 5,916 repairs, 4,068 neutral events and 5,791 regressions.

- Flow MSE at NFE 8 falls 29.84%. Normalized Jacobian skew falls, while equal-arc turning rises.

The surprise verifier passes 537,983 exact integer/rational checks in each of three isolated modes with identical stdout. All original thresholds remain fixed. Neural chatter reduction and lower geometric turning remain open.

### #1 comment 7903672590 (2026-12-21T06:25:04Z)
The Paper 3 v1 repository preprint is in https://github.com/Moissanite-Labs/diffusion/pull/4. It includes the PDF, sources, figures and verified checksums. Public AlphaXiv publication is held for v2 while follow-up experiments are in progress.

### #1 comment 7906986207 (2026-12-21T09:02:08Z)
New result: masked-diffusion code LLM track. PR #7 adds the runtime, kernel, receipts and analysis under `dllm/`.

Live model: https://huggingface.co/ahrazzle/open-dcoder-0.5B-pact-q4-mlabs (commit `11b3a65`).

| Result | Value |
|---|---|
| Compression vs BF16 | 3.044x (414 MB vs 1.26 GB) |
| KL at 50% masking vs RandProt-Q4 | 104.78x lower |
| KL at 80% masking vs RandProt-Q4 | 5.18x lower |
| Packed vs FP32 forward (i9-11900H) | 1.33x faster |
| Peak RSS reduction | 62.65% |
| PACT pass@1 vs stock | 3/10 vs 1/10 |

The C++20 kernel has an M-tiled AVX-512 FP32 FMA path and a portable OpenMP fallback. Both pass 104 matrix unit tests with zero model weights required.

Two negative results are documented with equal rigor. A 0.6B Qwen3 derivative missed its KL target by 0.0048 nats and was withheld. Hadamard-128 rotation degraded KL by 2.31x/2.90x/1.87x under PC-WSC because 128-channel mixing smears energy across four 32-element quantization groups.

Nine exact algebraic identities (RMSNorm Jacobian split, chord shrinkage, KKT allocation, suffix telescoping, PC-WSC spectral shift, orthogonal invariance, gauge transport, absorbing monotonicity, factorized entropy gap) are recorded as the mathematical bedrock for Paper 3 v2, with five open boundaries.
