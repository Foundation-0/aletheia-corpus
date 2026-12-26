---
license: apache-2.0
license_link: https://ai.google.dev/gemma/docs/gemma_4_license
base_model:
- google/gemma-4-12B-it
pipeline_tag: any-to-any
library_name: onnxruntime-genai
tags:
- onnx
- gemma4
- gemma
- mobius
- olive
---

# Gemma 4 12B IT — ONNX (mobius export, 4-bit), Apache 2.0

An ONNX export of [google/gemma-4-12B-it](https://huggingface.co/google/gemma-4-12B-it), made only with MIT-licensed tools. It uses the same recipe and file layout as [`justinchuby/gemma-4-12b-onnx`](https://huggingface.co/justinchuby/gemma-4-12b-onnx) `Q4_K_M/default`. That repo states no license. This one is Apache 2.0, so you can build on it freely.

## How it matches the reference export

| Graph | Compared with `justinchuby/gemma-4-12b-onnx` `Q4_K_M/default` at `52a1c4f` |
|---|---|
| `embedding/model.onnx` | byte-identical |
| `vision_encoder/model.onnx` | byte-identical |
| `audio_encoder/model.onnx` | byte-identical |
| `decoder/model.onnx` | same nodes, attributes, inputs, outputs and weight layout. Only 44 inline `layer_scalar` values differ: the reference was exported from the base model `google/gemma-4-12B`, this one from the instruction-tuned `google/gemma-4-12B-it`. |

The weight files (`model.onnx.data`) hold this repo's own 4-bit weights, quantized from `google/gemma-4-12B-it`.

## How it was made

| Step | Tool | Version |
|---|---|---|
| Build the ONNX graphs from the HF checkpoint (`--dtype f16`) | [onnxruntime/mobius](https://github.com/onnxruntime/mobius) (MIT) | PR #338 head `1c2dc4d51278c66850778eeb7e221eef8a544e04` |
| 4-bit weight-only quantization of the decoder (`MatMulNBits`, bits 4, block 32, asymmetric k-quant) | [microsoft/Olive](https://github.com/microsoft/Olive) `OnnxKQuantQuantization` (MIT) | 0.13.0 |
| Source weights | `google/gemma-4-12B-it` | `5926caa4ec0cac5cbfadaf4077420520de1d5205` |

The script is [`mobius_export.py`](mobius_export.py). It lists the setup commands and pins every dependency to its 2026-06-09 version.

`genai_config.json` was written by mobius (`--runtime ort-genai`). Its `model.type` was set to `gemma4`, the value in the reference package. We have not tested this package with onnxruntime-genai ourselves. `tokenizer.json`, `tokenizer_config.json` and `chat_template.jinja` come from `google/gemma-4-12B-it`.

## Files

```
Q4_K_M/default/
  decoder/model.onnx, model.onnx.data           text decoder, 4-bit MatMulNBits
  embedding/model.onnx, model.onnx.data         token embedding + image/audio feature merge
  vision_encoder/model.onnx, model.onnx.data    encoder-free vision embedder
  audio_encoder/model.onnx, model.onnx.data     encoder-free audio embedder
  genai_config.json, tokenizer.json, tokenizer_config.json, chat_template.jinja
```

## Who made this

Published by the [Axiya](https://axiya.io) project. Axiya's in-browser model, [`parkingsoman/gemma-4-12b-it-onnx-webgpu`](https://huggingface.co/parkingsoman/gemma-4-12b-it-onnx-webgpu), is built from these graphs.

## License

Apache 2.0, the license of Gemma 4. See the [Gemma 4 license](https://ai.google.dev/gemma/docs/gemma_4_license).
