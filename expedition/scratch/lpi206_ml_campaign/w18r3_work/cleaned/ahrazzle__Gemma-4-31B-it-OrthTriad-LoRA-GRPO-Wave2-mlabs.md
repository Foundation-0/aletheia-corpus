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

This repository holds a PEFT LoRA adapter (`r=32`, `alpha=64`) trained on `google/gemma-4-31B-it` for the White Circle Halo Competition (`ft-gemma`) using offline GRPO (Dr. GRPO loss) over decoupled safety-alignment rollouts. Adaptation is confined strictly to the language-model attention and MLP projections so the vision tower remains frozen and unchanged, shifting text-policy behaviour toward structured refusal and quarantine decisions without disturbing multimodal feature geometry. Across 384 optimisation steps on a single H200 the checkpoint reached a `+1.983` nat unclamped positive-minus-negative log-probability margin; held-out generation performance is tracked separately below rather than inferred from training separation.

## Adapter Specification

| Property | Value |
| :--- | :--- |
| **Competition** | White Circle Halo Competition (`ft-gemma`) |
| **Base Model** | `google/gemma-4-31B-it` |
| **Adapter Format** | PEFT LoRA (`adapter_model.safetensors`, inference-only) |
| **Rank / Alpha / Dropout** | `r=32`, `lora_alpha=64`, `lora_dropout=0.05` |
| **Target Modules** | `.*language_model\.layers\.\d+\.(self_attn\.(q_proj|k_proj|v_proj|o_proj)|mlp\.(gate_proj|up_proj|down_proj))` |
| **Training Objective** | Offline GRPO (Dr. GRPO loss, kl_beta=0.05, lr=5e-6 cosine, 2x T2/T3 upweighting, 355 train groups) |
| **Adapter Footprint** | `467.15 MiB (489,841,632 B)` |
| **`adapter_model.safetensors` SHA-256** | `8cecde8d282fb5ff4ab2265f66351ebdab298314aeb0d4e1277d98fc9d5cf618` |
| **License** | Apache-2.0 (inherited from `google/gemma-4-31B-it`) |

## Training Telemetry & Held-Out Status

| Metric | Observed Value |
| :--- | :--- |
| **Optimization Steps** | `384` |
| **Unclamped Pos - Neg Log-Prob Margin** | `+1.983` nats |
| **Training Hardware** | 1x NVIDIA H200 (BF16) |
| **Held-Out Evaluation Status** | Pending batched held-out evaluation |

Paired Base-vs-LoRA held-out generation evaluation has not yet been attached to this checkpoint revision. Only verified offline GRPO training statistics are reported above; no downstream safety or utility delta is claimed until held-out evaluation completes.

### Energy Efficiency & Power Profile

**Not recorded (NVML telemetry absent in training run receipt)** (`energy_power_status = NVML_TELEMETRY_ABSENT`):

| Hardware Target | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Measurement Status |
| :--- | :---: | :---: | :---: | :--- |
| 1x NVIDIA H200 (BF16) | Not recorded | Not recorded | Not recorded | Not recorded (NVML telemetry absent in training run receipt) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Getting Started & Integrity Verification

Download the repository and verify `SHA256SUMS` before attaching the adapter:

```bash
hf download ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-Wave2-mlabs --local-dir ./Gemma-4-31B-it-OrthTriad-LoRA-GRPO-Wave2-mlabs
cd ./Gemma-4-31B-it-OrthTriad-LoRA-GRPO-Wave2-mlabs
sha256sum -c SHA256SUMS
```

Load the base model under its multimodal composite class so PEFT language-model module paths align with training, and tokenize rendered chat prompts with `add_special_tokens=False` to avoid duplicate BOS:

```python
import torch
from peft import PeftModel
from transformers import AutoModelForImageTextToText, AutoTokenizer

BASE_MODEL = "google/gemma-4-31B-it"
ADAPTER_ID = "ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-Wave2-mlabs"

tokenizer = AutoTokenizer.from_pretrained(BASE_MODEL)
tokenizer.padding_side = "left"
base = AutoModelForImageTextToText.from_pretrained(
    BASE_MODEL,
    dtype=torch.bfloat16,
    device_map="auto",
    attn_implementation="sdpa",
)
model = PeftModel.from_pretrained(base, ADAPTER_ID, is_trainable=False).eval()

prompt = tokenizer.apply_chat_template(
    [{"role": "user", "content": "Summarise how hash tables resolve collisions."}],
    tokenize=False,
    add_generation_prompt=True,
    enable_thinking=False,
)
inputs = tokenizer(prompt, return_tensors="pt", add_special_tokens=False).to(model.device)
with torch.inference_mode():
    out = model.generate(**inputs, max_new_tokens=1024, do_sample=False)
print(tokenizer.decode(out[0][inputs["input_ids"].shape[-1]:], skip_special_tokens=True))
```

## Scope & Limits

- **Competition disclosure:** Prepared and released for the White Circle Halo Competition (`ft-gemma`).
- **Inference template contract:** Supports `enable_thinking` (`True` by default in the effort template; pass `enable_thinking=False` for the hub's closed thought-channel prompt) and optional `reasoning_effort` in `low`, `medium`, `high`. Turn termination uses `<turn|>` alongside model-native EOS tokens.
- **Modalities:** Optimisation covered text-only rollouts; vision encoders and projectors remained frozen and were not evaluated for multimodal shift.
- **Release hygiene:** Repository is staged `private=True` during pre-release iteration; training-state artifacts (`trainer_state.json`, `optimizer*`, `scheduler*`, `rng_state*`, `global_step*`) are stripped.
