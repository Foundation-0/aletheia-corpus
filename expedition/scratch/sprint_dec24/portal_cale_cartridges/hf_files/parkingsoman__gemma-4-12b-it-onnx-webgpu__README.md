---
license: apache-2.0
license_link: https://ai.google.dev/gemma/docs/gemma_4_license
base_model:
- google/gemma-4-12B-it
pipeline_tag: image-text-to-text
library_name: onnxruntime
tags:
- onnx
- webgpu
- gemma4
- gemma
- in-browser
---

# Gemma 4 12B IT — ONNX for WebGPU in the browser (low memory, streamed layers)

This is the model package behind [Axiya](https://axiya.io). Axiya turns scanned PDFs into accessible HTML. The model runs inside Chrome, on the user's own GPU. No document leaves the computer.

The weights are Google's Gemma 4 12B IT QAT Q4_0 weights, repacked for ONNX Runtime Web. Nothing was retrained or re-quantized. The graphs are split so the browser streams the decoder one layer group at a time, which keeps GPU memory near 7 GB.

## What you need to run it

| Need | Detail |
|---|---|
| Runtime | A patched ONNX Runtime Web build (WebGPU, JSPI). It adds the `SplitMaskedSoftmax` op and batch-invariant kernels. The patch is `reference/onnxruntime-webgpu.patch` in the Axiya source. Stock `onnxruntime-web` cannot run the fused decoder. |
| Browser | Chrome on a computer, with WebGPU and `shader-f16` |
| Memory | 16 GB of RAM total. The GPU peak is about 7 GB. |

The file layout and loader logic are app-specific. This is not a Transformers.js or ORT GenAI package.

## Files

| Files | What |
|---|---|
| `decoder.hc30.stream.json`, `decoder.hc30_*.onnx` | Decoder split into 30 streamed layer groups |
| `decoder.onnx`, `decoder.onnx_data*` | Full decoder graph and its 4-bit weight shards |
| `decoder.hb.onnx`, `decoder.hb.onnx_data`, `lmhead.json` | Hybrid LM head |
| `decoder.h0.onnx`, `drafter.onnx`, `drafter.onnx_data`, `drafter.json` | MTP speculative-decoding drafter (Gemma 4 assistant) |
| `vision.onnx`, `vision.onnx_data` | Vision embedder |
| `tokenizer.json`, `tokenizer_config.json`, `chat_template.jinja`, `config.json`, `generation_config.json`, `processor_config.json` | From `google/gemma-4-12B-it` |

Axiya checks every file by SHA-256 before use.

## Sources

| Input | Source | Revision / sha256 |
|---|---|---|
| Main weights | `google/gemma-4-12B-it-qat-q4_0-gguf`, `gemma-4-12b-it-qat-q4_0.gguf` | `29d097773436b69ff9feafd636ab4cf873786537` / `93567e57a8fe10b23569b9d9ec38cd005deedf71e29477c421a4b83f418a538b` |
| Vision weights | same repo, `mmproj-gemma-4-12b-it-qat-q4_0.gguf` | `cb018338a7538a9814d994bfe54644c71eb7ed54e31eae2f721e45fd3c260da7` |
| Drafter weights | `google/gemma-4-12B-it-qat-q4_0-unquantized-assistant` | `18934064dd4c5c6cc3621f6381e7d377fc8cb7bd` |
| Tokenizer, chat template, configs | `google/gemma-4-12B-it` | `707f0a3b8a3c7ad586ed01e27eafbad8a27dd0f7` |
| Graph structure | Our own export with [mobius](https://github.com/onnxruntime/mobius) (MIT) and [Olive](https://github.com/microsoft/Olive) (MIT). Published separately as [`parkingsoman/gemma-4-12b-it-onnx`](https://huggingface.co/parkingsoman/gemma-4-12b-it-onnx). | — |

## License

Apache 2.0, the license of Gemma 4. See the [Gemma 4 license](https://ai.google.dev/gemma/docs/gemma_4_license). The graph rewrites are ours and are released under the same license.
