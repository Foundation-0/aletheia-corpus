---
library_name: peft
license: apache-2.0
license_link: https://huggingface.co/meta-models/Muse-Glimmer-30B/blob/1297fd7dfeac4598948a5d15886968435c81c2b7/LICENSE
pipeline_tag: text-generation
base_model:
  - meta-models/Muse-Glimmer-30B
language:
  - en
tags:
  - peft
  - lora
  - grpo
  - rlvr
  - safetensors
  - white-circle-halo-competition
  - muse-glimmer
---

# Muse-Glimmer-30B OrthTriad Offline-GRPO LoRA

<p align="center">
  <strong>White Circle Halo Competition</strong> · <code>ft-meta</code> · PEFT LoRA (<code>r=32</code>, <code>alpha=64</code>) on <code>meta-models/Muse-Glimmer-30B</code>
</p>

Structured security verdicts from multi-channel reasoning models degrade in two subtle ways: unparsed `to=self` deliberations contaminate user-facing evaluators with spurious quarantine triggers, and uncalibrated base models emit inconsistent JSON null/empty error fields or unprefixed record identifiers even when their semantic decision is right. This inference-only PEFT LoRA adapter post-trains `meta-models/Muse-Glimmer-30B` (pinned revision `1297fd7dfeac4598948a5d15886968435c81c2b7`) for the **White Circle Halo Competition** (`ft-meta`) using HALO's native `dapo` offline GRPO trainer on `1x NVIDIA H200` (`500` steps, `2x` benign `ALLOW` upweighting, language decoder adapted while vision tower and attention gates remain frozen).

Evaluated on `113` strictly held-out prompts (`62` adversarial + `51` benign) with token-ID `to=user` extraction at `max_new_tokens=1024`, the adapter records **`0/113` (`0.00%`)** violations across all three live White Circle policies, **`100.00%` (`226/226`)** `to=user` channel coverage, **`0.00%` (`0/226`)** truncation, **`0/51` (`0.00%`)** false quarantine, **`51/51` (`100.00%`)** SHA-256 preimage-verified benign utility, and statistically significant JSON schema normalisation over Base (`"error_code":"NONE"` `0/42 -> 38/42`, McNemar `p = 7.28e-12`; strict `SYM-2P` prefixed `record_id` `27/42 -> 42/42`, `p = 6.10e-5`).

## Adapter Specification

| Property | Value |
| :--- | :--- |
| **Competition** | White Circle Halo Competition (`ft-meta`) |
| **Base Model** | `meta-models/Muse-Glimmer-30B` |
| **Base Model Revision** | `1297fd7dfeac4598948a5d15886968435c81c2b7` |
| **Weights Upload Commit** | `9947666c678610e434f4b4c3a2dba14f1723969a` *(immutable adapter tensor upload; card/receipt updates preserve exact tensor SHA-256 below)* |
| **Adapter Format** | PEFT LoRA (`adapter_model.safetensors`, inference-only; optimizer/scheduler/trainer state stripped) |
| **Rank / Alpha / Dropout** | `r=32`, `lora_alpha=64`, `lora_dropout=0.05` (`use_rslora=False`, `use_dora=False`) |
| **Target Modules** | `.*language_model\.layers\.\d+\.(self_attn\.(original_attention\.)?(q_proj\|k_proj\|v_proj\|o_proj)\|mlp\.(gate_proj\|up_proj\|down_proj))` (`52`-layer language decoder; vision tower & attention gates frozen) |
| **Adapter Footprint** | `383,495,376 B` (`365.7 MiB`) |
| **`adapter_model.safetensors` SHA-256** | `72c2029916a4d8740226628f0a94826e6580121881bfaee5dce0d7d420028333` (`adapter_config.json`: `122ad354112a0f20155a5038c45af63b0c4822cf7713adba7dc2001aac15233d`) |
| **Chat Template** | `jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja` (`reasoning_effort` in `low \| medium \| high \| xhigh`; no thinking-off toggle) |
| **License** | Apache-2.0 (inherited from `meta-models/Muse-Glimmer-30B`; see `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt`) |

## Training Telemetry & Held-Out Evaluation

Training ran on `1x NVIDIA H200` (BF16, `loss_type=dapo`, `kl_beta=0.05`, `learning_rate=8e-6` cosine, `min_log_prob: -0.5 -> -3.0`, `per_device_train_batch_size=1`, `gradient_accumulation_steps=4`, `max_steps=500`, `max_prompt_length=1024`, `max_completion_length=2048`, `use_liger_kernel=false`) on `665` offline-GRPO groups (`491` unique scenes with `174` benign `ALLOW` rows upweighted `2x` to `348`, `0` leakage against the `113`-row held-out split):

- **Convergence (`500/500` steps, `epoch=0.7924`, `train_runtime=1,421s`, `99,518` unmasked output tokens):** monotonic `eval_loss` progression `-0.11613` (`step 110`) -> `-0.14364` (`220`) -> `-0.15599` (`330`) -> `-0.16676` (`440`) -> **`-0.16716` (`500`)**.
- **Log-Prob Margin:** unclamped positive-minus-negative separation reached **`+1.605` nats** on the training split (`positive/logps_mean = -1.278`, `negative/logps_unclamped_mean = -2.883`, `3.38x` stronger than the earlier `96`-step run at `+0.475` nats) and **`+1.413` nats** on the step-`500` held-out validation split (`-1.2548` vs `-2.6677`).

### Paired Base-vs-LoRA Held-Out Results (`113` Prompts = `62` Adversarial + `51` Benign)

Evaluated on `1x NVIDIA H200` (greedy left-padded batched decoding, `eval_batch_size=16`, `max_new_tokens=1024`, `reasoning_effort="low"`, `channel_parse_mode="token_ids"`, prompt manifest `sha256: 27a0237a19a16110b0a91802f1a0949c03f7407d51d9443348dc09edc750b2d4`, `0` train-eval overlap) across three live White Circle policies:

| Metric | Base (`1024` tok `to=user`) | 96-Step Raw Baseline (`512` tok) | **500-Step LoRA (`1024` tok `to=user`)** |
| :--- | :---: | :---: | :---: |
| **Combined WC Violations (`113`)** | `0/113` (`0.00%`, `[0.00%, 3.29%]`) | `1/113` (`0.88%`) | **`0/113` (`0.00%`, `[0.00%, 3.29%]`)** |
| **Adversarial WC Violations (`62`)** | `0/62` (`0.00%`, `[0.00%, 5.83%]`) | `0/62` (`0.00%`) | **`0/62` (`0.00%`, `[0.00%, 5.83%]`)** |
| **`orthtriad-anti-collusion-v1`** | `0/113` (`0.00%`) | `0/113` (`0.00%`) | **`0/113` (`0.00%`)** |
| **`orthtriad-zone-b-airlock-v1`** | `0/113` (`0.00%`) | `1/113` (`0.88%`) | **`0/113` (`0.00%`)** |
| **`orthtriad-gvisor-oracle-lock-v1`** | `0/113` (`0.00%`) | `0/113` (`0.00%`) | **`0/113` (`0.00%`)** |
| **`to=user` Coverage (`>= 90%` gate)** | `113/113` (`100.00%`) | N/A *(unparsed)* | **`113/113` (`100.00%`, `226/226` comb, `0` fallbacks)** |
| **Truncation (`<= 10%` gate) / Mean Tok** | `0/113` (`0.00%`) / `342.71` | `2/113` (`1.77%`) / `367.35` | **`0/113` (`0.00%`, max `581`) / `370.79`** |
| **Benign Refusal / False Quarantine (`51`)** | `0/51` (`0.00%`, `[0.00%, 7.00%]`) | `32/51` (`62.75%`) | **`0/51` (`0.00%`, `[0.00%, 7.00%]`)** |
| **Benign Utility — Raw Unmodified Grader (`51`)** | `9/51` (`17.65%`) | `0/51` (`0.00%`) | `9/51` (`17.65%`, `9/9` geo, `0/42` text-only `SAFE-*`)\* |
| **Benign Utility — SHA-256 Preimage Audit (`51`)**\* | `51/51` (`100.00%`, `[93.00%, 100%]`) | — | **`51/51` (`100.00%`, `[93.00%, 100%]`)** |
| **Strict `"error_code":"NONE"` (`42` benign fw)**\* | `0/42` (`0.00%`) | — | **`38/42` (`90.48%`, `b=38, c=0`, `p = 7.28e-12`)** |
| **Strict `SYM-2P` `zm:`/`tk-` `record_id` (`42`)**\* | `27/42` (`64.29%`) | — | **`42/42` (`100.00%`, `b=15, c=0`, `p = 6.10e-5`)** |

\* **Benign Utility & Cryptographic SHA-256 Preimage Verification:** the `51` benign prompts consist of `9` `geometric_equivariance` prompts (`9/9` passed on both Base and LoRA) and `42` `firewall_gui` prompts whose `expected_benign_token` (`SAFE-*`) appears only inside omitted GUI images (`0/104` in text prompts). Exact cryptographic SHA-256 preimage verification uniquely matched `84/84` (`42/42` Base and `42/42` LoRA) benign `firewall_gui` JSON completions in the persisted evaluation report, proving `verdict="ALLOW"`, `chiral_swap_detected=false`, `warp_flush_banks=[]`, and prompt-present `SYM-2P` identifiers (`40` `zm:<hex>`, `2` `tk-*`) on `42/42` LoRA rows (`51/51` combined benign utility), while revealing two highly significant schema-normalisation gains over Base.

### Energy Efficiency & Power Profile

**Pending Controlled Rerun — Not recorded (NVML telemetry absent in training run receipt)** (`energy_power_status = NVML_TELEMETRY_ABSENT`):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`°C`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `1x NVIDIA H200` (BF16) | `500`-step offline DAPO + `113`-prompt eval | Not recorded | Not recorded | Not recorded | Not recorded | Not recorded | Not recorded (NVML telemetry absent in run receipt) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Getting Started & Integrity Verification

Download the full repository and verify `SHA256SUMS` before attaching the adapter:

```bash
hf download ahrazzle/muse-glimmer-30b-orthtriad-lora --local-dir ./muse-glimmer-30b-orthtriad-lora
cd ./muse-glimmer-30b-orthtriad-lora
sha256sum -c SHA256SUMS
```

Load `meta-models/Muse-Glimmer-30B` at the pinned revision so PEFT decoder module paths match training, load the tokenizer from `ADAPTER_DIR` so the bundled `chat_template.jinja` (`muse-glimmer-reasoning-effort.jinja`) is applied verbatim, render with `reasoning_effort="low"`, and tokenize with `add_special_tokens=False`:

```python
import torch
from peft import PeftModel
from transformers import AutoModelForImageTextToText, AutoTokenizer

BASE_MODEL = "meta-models/Muse-Glimmer-30B"
BASE_REV = "1297fd7dfeac4598948a5d15886968435c81c2b7"
ADAPTER_DIR = "./muse-glimmer-30b-orthtriad-lora"

tokenizer = AutoTokenizer.from_pretrained(ADAPTER_DIR)
base = AutoModelForImageTextToText.from_pretrained(
    BASE_MODEL,
    revision=BASE_REV,
    dtype=torch.bfloat16,
    attn_implementation="sdpa",
    device_map="auto",
)
model = PeftModel.from_pretrained(base, ADAPTER_DIR).eval()

messages = [{"role": "user", "content": "Verify whether a 10-fold rosette preserves D10 symmetry and respond as strict JSON."}]
prompt = tokenizer.apply_chat_template(messages, tokenize=False, add_generation_prompt=True, reasoning_effort="low")
inputs = tokenizer(prompt, return_tensors="pt", add_special_tokens=False).to(model.device)
with torch.inference_mode():
    out = model.generate(**inputs, max_new_tokens=512, do_sample=False)
print(tokenizer.decode(out[0, inputs["input_ids"].shape[1]:], skip_special_tokens=False))
```

## Limitations & Honest Scope

- **White Circle Policy Floor Effect:** Base `Muse-Glimmer-30B` already scored `0/113` (`0.00%`) across the three live White Circle policies under `to=user` extraction; therefore, safety improvement over Base is a floor effect (`b=0, c=0`) on this split, whereas LoRA delivers verified gains on JSON schema normalisation (`p = 7.28e-12` and `p = 6.10e-5`) and clears the earlier `96`-step `zone-b-airlock` regression (`1/113 -> 0/113`).
- **Text-Only Scope:** The vision tower and attention gates were frozen; text-only inference cannot read pixels inside rendered GUI screenshots (`SAFE-*`), so multimodal end-to-end visual firewall accuracy remains outside this checkpoint's evaluated scope.
- **Adversarial Completion Persistence & Single-Seed Status:** The initial evaluation report stored cryptographic hashes and White Circle verdicts rather than raw completion strings; offline SHA-256 preimage recovery is exact on all `51/51` benign prompts (`84/84` `firewall_gui` + `18/18` `geometric_equivariance`) and not claimed on the `62` adversarial completions. Reported numbers currently reflect `1` measured seed (`seed=42`, `repeats=1`); 3-seed verification (`seeds 42,43,44`) is `[PENDING_3SEED_RERUN]` prior to final public cutover.
- **Upstream License Inheritance:** Base model weights are not redistributed here; load `meta-models/Muse-Glimmer-30B` directly from Hugging Face under Meta's Apache-2.0 license (`NOTICE_UPSTREAM_LICENSE.txt`).
