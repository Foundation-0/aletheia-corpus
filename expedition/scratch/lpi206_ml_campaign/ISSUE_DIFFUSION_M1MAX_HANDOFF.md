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
