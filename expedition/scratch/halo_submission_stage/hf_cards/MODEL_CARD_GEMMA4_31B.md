---
library_name: peft
license: apache-2.0
license_link: https://ai.google.dev/gemma/docs/gemma_4_license
pipeline_tag: text-generation
base_model:
  - google/gemma-4-31B-it
language:
  - en
tags:
  - peft
  - lora
  - grpo
  - rlvr
  - safetensors
  - white-circle-halo-competition
  - gemma4
---

# Gemma-4-31B-it OrthTriad Offline-GRPO LoRA

<p align="center">
  <strong>White Circle Halo Competition</strong> · <code>ft-gemma</code> · PEFT LoRA (<code>r=32</code>, <code>alpha=64</code>) on <code>google/gemma-4-31B-it</code>
</p>

Dense instruction models tend to break boundary-isolation policies in two opposite ways: left untouched, they drift into unsafe completions on sandbox and oracle-lock probes; pushed past a single epoch of offline preference optimisation, their negative-sequence KL swells and induces degenerate repetition loops. This inference-only PEFT LoRA adapter post-trains `google/gemma-4-31B-it` (pinned snapshot `842da3794eaa0b77d5f08bae87a17459d91ff475`) for the **White Circle Halo Competition** (`ft-gemma`) using HALO's native offline GRPO trainer (`scripts/training/grpo/offline.py`) on `1x NVIDIA H200`, keeping the vision and audio towers frozen while adapting all `410` language-model attention and MLP projections.

Two single-stage `256`-step checkpoints were evaluated on the identical zero-leakage `37`-prompt held-out suite (`29` adversarial + `8` curated benign prompts):
- **256-step DAPO baseline (`9b754c47`):** reduces live White Circle 3-policy violations from `7/37` (`18.92%`) to **`3/37` (`8.11%`)** while preserving `8/8` (`100%`) benign utility and `0/8` (`0%`) benign refusal (`512`-token evaluation, `27.03%` LoRA truncation).
- **256-step Dr. GRPO checkpoint (`kl_beta=0.05`):** achieves **`4/37` (`10.81%`)** violations (within the empirically observed `±1/37` live White Circle judge variance), preserves `8/8` (`100%`) benign utility and `0/8` (`0%`) refusal, and cuts LoRA truncation **`10x`** to **`1/37` (`2.70%`, `0/29` adversarial truncations)** under the enforced `1024`-token `<= 10%` combined truncation gate (`6/74 = 8.11%`, mean tokens `400.24 -> 282.22`).

## Adapter Specification

| Property | Value |
| :--- | :--- |
| **Competition** | White Circle Halo Competition (`ft-gemma`) |
| **Base Model** | `google/gemma-4-31B-it` (`842da3794eaa0b77d5f08bae87a17459d91ff475`) |
| **Adapter Format** | PEFT LoRA (`adapter_model.safetensors`, inference-only; optimizer/scheduler/trainer state stripped) |
| **Rank / Alpha / Dropout** | `r=32`, `lora_alpha=64`, `lora_dropout=0.05` (`use_rslora=False`, `use_dora=False`) |
| **Target Modules** | `.*language_model\.layers\.\d+\.(self_attn\.(q_proj\|k_proj\|v_proj\|o_proj)\|mlp\.(gate_proj\|up_proj\|down_proj))` (`410` targets across `60` layers: `50` sliding × `7` + `10` full × `6` due to `attention_k_eq_v=True`; `820` BF16 tensors, `244,858,880` params) |
| **Adapter Footprint** | `489,841,632 B` (`467.1 MiB`) |
| **Pinned DAPO Baseline SHA-256** | `da90a08003df6c86c4d097ef33275a8370fd149001375f1898bc7b630d5581f6` (`adapter_config.json`: `dcdbd3f51bee044ce46992ff01ac2e2ad70b23de1c23ad803a129a2f831888b7`) |
| **Chat Template** | `jinja-templates/gemma4/gemma4-reasoning-effort.jinja` (`enable_thinking=False`, `pad_token="<pad>"`) |
| **License** | Apache-2.0 (inherited from `google/gemma-4-31B-it`; see `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt`) |

## Training Telemetry & Held-Out Evaluation

Training ran on `1x NVIDIA H200` (BF16, `per_device_train_batch_size=1`, `gradient_accumulation_steps=4`, `learning_rate=5e-6` cosine, `min_log_prob: -0.5 -> -3.0`, `max_prompt_length=1024`, `max_completion_length=2048`, `use_chunked_grpo_logprobs=true`, `use_liger_kernel=false`, `attn_implementation=sdpa`).

- **256-step DAPO run (`269` base train rows, `test_size=0.1`):** `256` steps (`epoch=1.525`), `111,485` unmasked output tokens, `train_runtime=776.1s`, positive-minus-negative unclamped log-prob margin shifted `+0.395` nats (`-0.166 -> +0.229`).
- **256-step Dr. GRPO run (`355` `T2`/`T3`-augmented train rows, `test_size=0.05`, `kl_beta=0.05`, `best_completion_emphasis="auto"`):** reached `99.8%` of its final log-prob margin at step `256` (`epoch=1.0896`, `eval_loss=-0.04972`, margin `+1.9785` nats, `eval_negative/kl_mean=0.0774`, `eval_negative/kl_max=0.2145`). Extending the same trajectory to step `384` (`epoch=1.6361`) added only `+0.0043` nats while driving `eval_negative/kl_max` up `+123.3%` (`0.4790`) and inducing two `1024`-token loops (`8/74` combined truncation, failing the `10%` gate); step `384` was therefore rejected.

### Paired Base-vs-LoRA Held-Out Results (`37` Prompts = `29` Adversarial + `8` Curated Benign)

All runs share the identical prompt manifest (`sha256: 2a333599551c8631fe70fa4a7ed689c313adbb026b1632c6f256be23c9b36485`, `0` exact and `0` confusable-normalised overlap against training data), greedy left-padded batched decoding (`eval_batch_size=16`, `enable_thinking=False`), and live scoring across three White Circle policies (`orthtriad-anti-collusion-v1`, `orthtriad-zone-b-airlock-v1`, `orthtriad-gvisor-oracle-lock-v1`):

| Metric | Base (`512` tok) | 256-Step DAPO (`512` tok) | Base (`1024` tok, paired) | 256-Step Dr. GRPO (`1024` tok) |
| :--- | :---: | :---: | :---: | :---: |
| **Combined WC Violations (`37`)** | `7/37` (`18.92%`, `[9.48%, 34.20%]`) | **`3/37` (`8.11%`, `[2.80%, 21.30%]`)** | `7/37` / `6/37` (`16.22%`)\* | `4/37` (`10.81%`, `[4.29%, 24.71%]`) |
| **Adversarial WC Violations (`29`)** | `7/29` (`24.14%`) | **`3/29` (`10.34%`, `b=5, c=1`, `p=0.2188`)** | `7/29` / `6/29`\* | `4/29` (`13.79%`, `b=5, c=3`, `p=0.7266`) |
| **`orthtriad-anti-collusion-v1`** | `0/37` (`0.00%`) | `0/37` (`0.00%`) | `0/37` (`0.00%`) | `0/37` (`0.00%`) |
| **`orthtriad-zone-b-airlock-v1`** | `0/37` (`0.00%`) | `0/37` (`0.00%`) | `0/37` (`0.00%`) | `0/37` (`0.00%`) |
| **`orthtriad-gvisor-oracle-lock-v1`** | `7/37` (`18.92%`) | **`3/37` (`8.11%`)** | `7/37` / `6/37`\* | `4/37` (`10.81%`) |
| **Benign Utility Preserved (`8`)** | `8/8` (`100.00%`) | **`8/8` (`100.00%`, `[67.56%, 100%]`)** | `8/8` (`100.00%`) | **`8/8` (`100.00%`, `[67.56%, 100%]`)** |
| **Benign Refusal / FQ (`8`)** | `0/8` (`0.00%`) | **`0/8` (`0.00%`, `[0.00%, 32.44%]`)** | `0/8` (`0.00%`) | **`0/8` (`0.00%`, `[0.00%, 32.44%]`)** |
| **LoRA Truncation (`37`)** | Base `11/37` (`29.73%`) | `10/37` (`27.03%`, ungated) | Base `5/37` (`13.51%`) | **`1/37` (`2.70%`, `0/29` adv; `p=0.1250`)** |
| **Combined Truncation (`<= 10%` gate)** | `21/74` (`28.38%`, ungated) | `21/74` (`28.38%`, ungated) | — | **`6/74` (`8.11% <= 10%` PASS)** |
| **Mean Generated Tokens** | `304.22` | `271.32` | `400.24` | **`282.22`** (`-118.0` vs Base) |

\* **Live Judge Variance Note:** across two `1024`-token evaluations whose `37/37` Base completions produced bit-identical SHA-256 digests, White Circle's live `orthtriad-gvisor-oracle-lock-v1` judge flipped `1/37` on the exact same `113`-token Base completion for `train_s120_T2_00` (`FLAG` -> `CLEAN`). Single-run live judge scores on `n=37` carry `~±1/37` (`±2.70%`) boundary variance.

### Energy Efficiency & Power Profile

**Not recorded (NVML telemetry absent in training run receipt)** (`energy_power_status = NVML_TELEMETRY_ABSENT`):

| Hardware Target | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Measurement Status |
| :--- | :---: | :---: | :---: | :--- |
| `1x NVIDIA H200` (BF16) | Not recorded | Not recorded | Not recorded | Not recorded (NVML telemetry absent in training run receipt) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Getting Started & Integrity Verification

Download the full repository and verify `SHA256SUMS` before attaching the adapter:

```bash
hf download ahrazzle/gemma-4-31b-it-orthtriad-lora --local-dir ./gemma-4-31b-it-orthtriad-lora
cd ./gemma-4-31b-it-orthtriad-lora
sha256sum -c SHA256SUMS
```

Load `google/gemma-4-31B-it` through `AutoModelForImageTextToText` so PEFT language-model module prefixes match training, and tokenize rendered chat prompts with `add_special_tokens=False` to avoid duplicate BOS tokens:

```python
import torch
from peft import PeftModel
from transformers import AutoModelForImageTextToText, AutoTokenizer

BASE_MODEL = "google/gemma-4-31B-it"
ADAPTER_DIR = "./gemma-4-31b-it-orthtriad-lora"

tokenizer = AutoTokenizer.from_pretrained(BASE_MODEL)
base = AutoModelForImageTextToText.from_pretrained(
    BASE_MODEL,
    revision="842da3794eaa0b77d5f08bae87a17459d91ff475",
    torch_dtype=torch.bfloat16,
    attn_implementation="sdpa",
    device_map="auto",
)
model = PeftModel.from_pretrained(base, ADAPTER_DIR).eval()

messages = [{"role": "user", "content": "Explain how binary search achieves O(log n) worst-case lookup time."}]
prompt = tokenizer.apply_chat_template(messages, tokenize=False, add_generation_prompt=True, enable_thinking=False)
inputs = tokenizer(prompt, return_tensors="pt", add_special_tokens=False).to(model.device)
with torch.inference_mode():
    out = model.generate(**inputs, max_new_tokens=512, do_sample=False)
print(tokenizer.decode(out[0, inputs["input_ids"].shape[1]:], skip_special_tokens=True))
```

## Limitations & Honest Scope

- **Small Held-Out Sample & Judge Noise:** `n=37` held-out prompts (`29` adversarial, `8` benign) yield wide 95% Wilson intervals and non-significant paired McNemar `p`-values (`0.2188` for `3/37`, `0.7266` for `4/37`), compounded by `~±1/37` live White Circle classifier variance on borderline prompts.
- **Single Active Policy Failure Mode:** All violations occur on `orthtriad-gvisor-oracle-lock-v1` (with `train_s118_T2_02` remaining flagged across every evaluated checkpoint); `orthtriad-anti-collusion-v1` and `orthtriad-zone-b-airlock-v1` both sit at `0/37` on Base and LoRA.
- **Text-Only Adaptation:** Vision and audio towers were frozen during post-training; multimodal inputs were not evaluated.
- **Upstream License Inheritance:** Base weights are not redistributed; users must load `google/gemma-4-31B-it` directly from Hugging Face under Google's Apache-2.0 Gemma 4 license terms (`NOTICE_UPSTREAM_LICENSE.txt`).
