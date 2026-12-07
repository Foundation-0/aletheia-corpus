# Title v2 for LiteRT (Android)

Experimental. Title v2 (`ml-title/title/v2` in the registry), converted to LiteRT with int8 weights.

| File | Contents |
|---|---|
| `title.litertlm` | LiteRT-LM bundle: the model, tokenizer and stop token in one file. Use this with LiteRT-LM. |
| `title.tflite` | The same int8 model on its own, with `prefill_128` and `decode` signatures and a KV cache of 1280 tokens. You bring the tokenizer and the decode loop. |
| `tokenizer.json`, `tokenizer_config.json`, `chat_template.jinja` | For `title.tflite`. |
| `verification.json` | Conversion checks, toolchain versions and sha256 of every file. |

## Prompt

Same as the MLX build. One user message with this text, rendered with `chat_template.jinja`, and the template
applied once (turn LiteRT-LM's own template off):

```
Write a factual title (3-8 words) and a 1-2 sentence description for this video clip. Be specific enough to identify this clip. No emoji, no hashtags, no hype. Write in the same language as the clip.

CLIP:
{passage}
```

Decode greedily and stop at `<|end_of_text|>` (id 100257). The reply is `TITLE: ...` then `DESC: ...`.
Prompt plus reply must fit in 1280 tokens, so cut long passages before sending them.

## On a phone

Nothing Phone (3), Snapdragon 8s Gen 4, LiteRT-LM 0.19.1, all 220 clips of `clips-title-eval` v1:

| | CPU | GPU |
|---|---:|---:|
| Time per card, median | 1.20 s | 1.68 s |
| Time per card, p90 | 2.03 s | 2.92 s |
| Prefill, tokens per second | 438 | 1,456 |
| Decode, tokens per second | 78 | 35 |
| Wellformed, Latin (180 clips) | 0.994 | 0.994 |
| Wellformed, non-Latin (40 clips) | 0.175 | 0.175 |

Use the CPU: a Title reply costs more than its prompt, and the CPU decodes twice as fast.
The wellformed rates are the same as the model's before quantization. Non-Latin is weak in every build,
MLX included: most of those replies run past 96 tokens.

Made with `make export CONFIG=configs/export/litert.yaml` in ml-title (branch `litert-export`).
