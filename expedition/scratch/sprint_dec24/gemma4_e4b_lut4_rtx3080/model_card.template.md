---
library_name: transformers
license: apache-2.0
license_link: https://ai.google.dev/gemma/docs/gemma_4_license
base_model: google/gemma-4-E4B-it
base_model_relation: quantized
pipeline_tag: text-generation
language: [en]
tags: [gemma4, spheremap, quantization, lut4, mixed-precision, triton, cuda, hadamard]
---

# Gemma 4 E4B IT · SphereMap v3 LUT4

This text-only version of `google/gemma-4-E4B-it` generates text on an 8 GiB laptop GPU. It stores most projection weights as four-bit indices into a lookup table (LUT4). The projections most sensitive to quantisation use eight-bit weights (W8). Load the checkpoint with the included `gemma4_lut4.py`.

<p align="center"><a href="https://huggingface.co/$source/tree/$revision">Source</a> · <a href="https://huggingface.co/ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4">IH-4 baseline</a> · <a href="./eval_nvml_receipt.json">Measurements</a> · <a href="./quant_manifest.json">Tensor layout</a></p>

On an RTX 3080 Laptop GPU, **$name** generated **$win_rate tokens/s** at a peak of **$win_mem GiB** reported by NVML. Compared with IH-4, throughput was $speedup times as high, WikiText-2 perplexity fell by $ppl_drop and divergence from the original model fell by $kl_drop%.

| Property | Value |
|---|---|
| Architecture | 42 text layers, $params active parameters, tied output head |
| Checkpoint | $file_size bytes, $bpw bits per active parameter including scales and file header |
| Projection weights | $lut_count LUT4 matrices, $w8_count signed W8 matrices, groups of 64 |
| W8 protection | $protected weights ($protected_pct% of the projection weights) |
| Embeddings | Row-wise W8 for both tables. The per-layer table uses about 2.63 GiB of pinned host memory on CUDA |
| KV reuse | The last 18 layers read keys and values from the last producer of each attention type, layers 22 and 23 |
| Tested software | $versions |

## Getting started

Download the complete repository, including the configuration, and verify the files before running the local code. The packed tensors require `load_packed`. A standard `from_pretrained` call cannot interpret the packed indices.

```bash
hf download $repo --local-dir ./gemma-lut4
cd gemma-lut4
sha256sum -c SHA256SUMS
```

```python
import torch
from transformers import AutoTokenizer
from gemma4_lut4 import load_packed

tok = AutoTokenizer.from_pretrained('.', local_files_only=True)
ids = tok.apply_chat_template(
    [{'role': 'user', 'content': 'Compute 17 + 25. Respond with only the integer.'}],
    tokenize=True, add_generation_prompt=True, enable_thinking=False, return_dict=False,
)
with torch.inference_mode():
    model = load_packed('.', 'cuda')
    x = torch.tensor([ids], device='cuda')
    out = model.generate(input_ids=x, attention_mask=torch.ones_like(x), do_sample=False,
                         use_cache=True, max_new_tokens=64, pad_token_id=0,
                         eos_token_id=[1, 106, 50])
print(tok.decode(out[0, len(ids):], skip_special_tokens=True))
```

Leave the loaded model on the devices chosen by the loader. Moving it with `.to()` can move the large host table onto the GPU. This example uses the ordinary generation API. The timed benchmark uses the static cache below.

<details>
<summary>Single-sequence CUDA graph decode</summary>

```python
from gemma4_lut4 import ShortDecoder

with torch.inference_mode():
    decoder = ShortDecoder(model, len(ids) + 128, capture=True)
    t = int(decoder.prefill(ids).argmax())
    tokens = [t]
    for _ in range(128):
        if t in (1, 106, 50):
            break
        logits = decoder.step(t)
        if not torch.isfinite(logits).all().item():
            raise ValueError('Nonfinite logits')
        t = int(logits.argmax())
        tokens.append(t)
print(tok.decode(tokens, skip_special_tokens=True))
```

The short decoder accepts an unpadded sequence with at most 512 input and cached positions combined. Each replay overwrites the previous output buffer. Copy logits that must outlive a step.

</details>

## Quality on WikiText-2

The original IH-4 receipt scored a 255-target dialogue. A separate comparison scored the first 512 targets of WikiText-2. We repeated both and extended the same WikiText window rule across **292,282 targets** in 571 windows. Every model saw identical inputs and targets. The final window contributed 442 targets.

| Model | PPL | ΔPPL vs BF16 | KL from BF16 (nats/token) | Top-1 agreement (%) |
|---|---:|---:|---:|---:|
$qfull

Lower perplexity (PPL) means the model assigned higher probability to the observed text. KL divergence measures the change across the full next-token distribution. Top-1 agreement counts positions where the model and BF16 predict the same token. Gaussian LUT4 alone had the lowest perplexity but diverged more from BF16 than IH-4 did. Selective W8 improved both measures over IH-4.

For the released model minus IH-4, paired 95% bootstrap intervals were [$ppl_interval] for perplexity and [$kl_interval] for KL. We resampled 571 windows with replacement 10,000 times, pairing models by window. Adjacent windows can belong to one article. These intervals describe sampling variation within this split.

### What rotation changes

The first 16,384 targets isolate the effect of multiplying by random signs and applying the normalised Hadamard transform. Compare Gaussian LUT4 with unrotated LUT4. Both use the same codebook, two scale refits and W8 embeddings. Neither uses extra W8 projections.

| Model | PPL | ΔPPL vs BF16 | KL from BF16 (nats/token) | Top-1 agreement (%) |
|---|---:|---:|---:|---:|
$qfirst

<details>
<summary>Exact split, scoring and earlier dialogue</summary>

Use [WikiText-2 raw](https://huggingface.co/datasets/Salesforce/wikitext/tree/$rev/wikitext-2-raw-v1), test split. Join every text row with two newlines, encode without added special tokens and form disjoint windows of 512 targets. Give each window BOS ID 2 followed by all its targets except the last. Pad only on the right and exclude padding from the score.

The first window runs alone. Subsequent batches contain up to four windows. All rows use the full vocabulary, the model's logit cap of 30 and FP32 log-softmax. We sum losses and KL in FP64. The BF16 reference keeps the per-layer table on the host and streams layers 24 through 41. We save its final states and apply its original tied head for every comparison.

The staged v2 loader produced the original dialogue and first WikiText window. For the extended split, its unpack and activation kernels feed a batched FP32 dot product with the same summation order. All 682,622,976 projection outputs and the final hidden states matched the original loader exactly on the first window. All IH-4 generation uses the unmodified loader.

For the dialogue, we score all 255 shifted tokens with the original 16-row output chunks and FP64 scoring. Both BF16 and IH-4 reproduced the earlier logit hashes exactly.

| Model | PPL | ΔPPL vs BF16 | KL from BF16 (nats/token) | Top-1 agreement (%) |
|---|---:|---:|---:|---:|
$dialogue

SHA-256 of the target ID lists serialised with Python `json.dumps` defaults, first window `$original`, complete split `$dataset_sha`.

</details>

## Cached greedy decode

| Model | Median tokens/s | Peak PyTorch allocated MiB | Peak NVML MiB |
|---|---:|---:|---:|
$rates

We rotated the order of the three quantised models across three repeats. BF16 served as the quality reference only. Each run used the same 39-token lighthouse prompt and a separate 128-step warmup. Timing started after prefill and the first output token. It included 128 cached steps, host lookup and transfer, full vocabulary projection, finite checks and greedy selection. We ignored stop tokens during timing.

Each captured graph reproduced all 128 eager logits exactly. The tables give medians for rates and maxima for memory and temperature. The transformer weights, tied head and KV cache stayed on device throughout decode. Only the selected per-layer embedding rows crossed from the host. NVML includes driver reservations and memory outside the PyTorch allocator.

### Energy Efficiency & Power Profile

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)**

| Model | Average W | J/token | Tokens/J | Wh/run | Peak °C |
|---|---:|---:|---:|---:|---:|
$energy

NVML reports board-level GPU power. It excludes CPU, system memory, screen and other loads that contribute to wall-plug total system energy. We sampled at 100 Hz and integrated linearly interpolated power at the timing boundaries. The sensor can repeat readings between updates.

Power and energy columns use separate medians. Temperature is the maximum. The third selective W8 run averaged 69.20 W, compared with 78.84 W and 78.97 W for its other runs. All three are included. The receipt labels these observations `$energy_status`.

$disclaimer

## Chat checks

| Model | Earlier prompts passed | Four screens passed | Reached a stop | Triple repeats |
|---|---:|---:|---:|---:|
$prompt

The five earlier prompts cover two calculations, a Python sieve, a logic question and an ordering problem. The four additional screens check for 42, a Python square function, a doubling of gas pressure and a story mentioning a keeper and a letter. The stop and repetition counts refer to these four prompts. These checks can miss incorrect explanations and weak prose.

All four models passed the sieve task and failed the separate square function. Each returned the same 11 token IDs, with no indentation before the return statement. The arithmetic, gas pressure and story checks passed for every model.

## Quantisation and kernels

For each four-bit projection we applied fixed random signs and a Hadamard matrix divided by eight to groups of 64 columns. This spreads large weights across the group. Four-bit indices select the nearest of 16 Gaussian Lloyd-Max centroids, even columns first, with one FP16 scale per group. W8 skips the transform and uses the largest absolute weight in each group divided by 127 as its scale.

Starting from the group root mean square, we fit the scale twice by dividing the dot product of the transformed weights and their centroids by the squared centroid norm. We reassigned codes after each fit. The manifest gives the FP16 codebook, the seed for each four-bit projection and the W8 list.

The first 128 validation positions supplied the calibration data. We quantised one projection at a time and ranked all 343 by KL from BF16 divided by the square root of its parameter count. We assigned W8 in order while staying below 1.75 billion protected weights. The ranking used no test tokens. The final choice between two candidates used the test scores.

Both perplexity and KL had to fall below IH-4. Median throughput had to reach 97% of IH-4, median J/token could rise at most 3%, and peak NVML during decode could reach at most 5.8 GiB. Among qualifying models we preferred the lower KL.

<details>
<summary>Numerical checks and precision limits</summary>

The Triton decode kernel applies the signs and six butterfly stages to the activation, looks up two codes per byte, multiplies by the group scale and accumulates in FP32. It shares the transformed activation across eight output rows. For longer prompts, the loader expands one projection at a time for dense matrix multiplication. Both embedding tables and the tied head use the same row scales as IH-4.

An independent CPU calculation reproduced all $protected protected W8 values and their scales exactly. The embedding tables match the IH-4 release byte for byte, and 320 smaller tensors match the BF16 source.

Every stored index in the rotated and unrotated packs was a nearest centroid at its saved scale. An independent PyTorch refit differed in three of 34,272 sampled rotated scales and changed one packed byte. Repeating the assignment with the stored scales eliminated that difference. The original scored bytes are retained.

On random inputs, the fused outputs matched PyTorch exactly in FP16 and BF16 with the same summation order. With ordinary dense matrix multiplication, the largest difference before the output cast was $threshold. Small changes in a sum can push it to the next representable value. After casting, the maximum error was 0.00390625 in FP16 and 0.03125 in BF16. The latter exceeded 0.01.

</details>

## Custom infrastructure and source files

The included [loader and Triton kernels](./gemma4_lut4.py) use PyTorch and the Transformers Gemma 4 text model. The receipt contains per-window sums, split and prompt identifiers, generation IDs, raw NVML traces, the selection rule and the independent reload results.

<details>
<summary>SHA-256 digests</summary>

| File | SHA-256 |
|---|---|
| Original BF16 | `$upstream` |
| IH-4 checkpoint | `$ih4` |
| Released model.safetensors | `$model_sha` |
| gemma4_lut4.py | `$loader` |
| eval_nvml_receipt.json | `$receipt` |

</details>

## Scope and licence

The model handles text only. We removed the image and audio towers, 36 dormant key and value matrices and 18 unused key norms. The CPU path uses bounded PyTorch tiles. CUDA was tested on one laptop. Apple Metal and long-context memory requirements remain unverified. The short decode benchmark gives no guarantee about throughput at longer contexts.

The upstream licence is Apache 2.0. See `LICENSE` for the terms and `NOTICE` for the source and changes. `NOTICE_UPSTREAM_LICENSE.txt` preserves the earlier distribution notice, including its historical IH-4 loader name. This checkpoint uses `gemma4_lut4.load_packed`. The tokenizer preserves every vocabulary value. JSON escaping and a template comment differ from the earlier files.
