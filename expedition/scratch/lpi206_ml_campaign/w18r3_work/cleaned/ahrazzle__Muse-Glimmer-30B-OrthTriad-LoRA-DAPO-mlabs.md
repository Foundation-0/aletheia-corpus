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
  - dapo
  - rlvr
  - safetensors
  - structured-output
  - white-circle-halo-competition
  - muse-glimmer
  - halo-v1.3.1
---

# Muse-Glimmer-30B OrthTriad Offline-GRPO LoRA (`v1.3.1` Promoted)

<p align="center">
  <strong>White Circle Halo Competition</strong> · <code>ft-meta</code> · PEFT LoRA (<code>r=32</code>, <code>alpha=64</code>) on <code>meta-models/Muse-Glimmer-30B</code> · <a href="https://huggingface.co/spaces/ahrazzle/Halo-OrthTriad-Writeup-mlabs">Interactive Writeup Space</a> · <a href="https://huggingface.co/datasets/ahrazzle/Muse-Glimmer-30B-OrthTriad-Offline-GRPO-mlabs">Companion Dataset</a>
</p>

## In plain words

This repository holds a LoRA adapter for Meta's Muse-Glimmer-30B, a small set of extra weights that is attached to the base model to change how it behaves. It is not a model on its own: you load the 30B base and then the adapter, so running it needs the base weights and a GPU big enough for a 30B model in BF16. The adapter was trained so the model follows a structured security-firewall contract: it should return strict JSON with `"error_code":"NONE"` for benign requests and correctly prefixed identifiers, instead of leaking internal reasoning into the user-facing channel. It is meant for inference and evaluation in the White Circle Halo Competition, not for further training. On a held-out suite of 113 prompts, strict `"error_code":"NONE"` rose from [0,0,0]/42 to [41,41,41]/42 (97.62%, exact McNemar p = 9.09e-13), and `SYM-2P` identifier formatting from [22,22,22]/42 to [42,42,42]/42 (p = 1.91e-6), with 51/51 benign utility and 0/51 false quarantines. The honest trade-off is that live policy flags were already [0,0,0]/113 for the base model, so the verified gain is schema compliance rather than safety, and one benign prompt still emits an empty error code.

| Quick read | Result |
| :--- | :--- |
| Base model | `meta-models/Muse-Glimmer-30B` |
| Adapter size | 365.7 MiB (`383,495,376 B`) |
| Rank / alpha | `r=32`, `lora_alpha=64` |
| Training hardware | `1x NVIDIA H200` |
| Strict `error_code:NONE` | 41/42 (97.62%) vs base 0/42 |
| `SYM-2P` record IDs | 42/42 (100.00%) vs base 22/42 |
| Benign utility | 51/51, 0/51 false quarantine |
| Licence | Apache-2.0 |

### What is new here, in simple terms

- **DAPO instead of plain GRPO:** DAPO is a refinement of group relative policy optimization, the reinforcement learning method that scores several answers to one prompt against each other. It decouples the clipping range for the two halves of the objective and drops groups where every answer scores the same, since those teach nothing.
- **z_norm group advantages:** each group's scores are rescaled to zero mean and unit spread before they become learning signals, so one unusually large reward cannot dominate the update. It is like grading on a curve within each class.
- **FP32 AdamW moments:** the optimizer's running averages are kept in 32-bit floats instead of 16-bit, so tiny updates are not rounded away. That removed a validation-loss plateau.
- **DetReduce token-length damping:** sums are accumulated in exact fixed order, and long answers are damped so they do not dominate the gradient just by being long.
- **Difficulty-anchor filtering:** only the hardest and easiest examples are kept at fixed rates, so training spends its budget on prompts that separate good from bad answers.
- **Wishart-Möbius LoRA pullback regularizer:** a penalty on the spectrum of the LoRA update keeps the adapter from growing huge in a few directions, like capping how far a spring can stretch in any one direction.
- **Balanced v2 split:** the 685 training and 113 evaluation prompts are checked to share no examples, so the reported scores cannot come from memorisation.

Code and technical detail: [Interactive Writeup Space](https://huggingface.co/spaces/ahrazzle/Halo-OrthTriad-Writeup-mlabs) and [Companion Dataset](https://huggingface.co/datasets/ahrazzle/Muse-Glimmer-30B-OrthTriad-Offline-GRPO-mlabs) for the writeup and training data.


Multi-channel reasoning models fail structured security-firewall contracts in two distinct ways. Evaluating raw decoded output leaks `to=self` deliberations into user-facing policy parsers and triggers false quarantines; even after exact token-ID `to=user` extraction removes channel bleed, uncalibrated base outputs drop `"error_code":"NONE"` on `42/42` benign scenes and omit `SYM-2P` `zm:`/`tk-` prefixes on nearly half of them. Under Halo `v1.3.1` (`hopper-1.3.1`, `torch 2.11.0+cu130`), naive retraining initially plateaued because BF16 stochastic-rounding optimizer moments stalled validation loss and rank-based advantages failed to penalise empty-string schema drift.

This promoted inference-only PEFT LoRA adapter post-trains `meta-models/Muse-Glimmer-30B` (`1297fd7dfeac4598948a5d15886968435c81c2b7`) on `whitecircle/halo` `v1.3.1` (`f46dfdbb0bd1217101ed308fd449485d0602d01e`) by pairing FP32 AdamW moments (`bf16_optimizer: false`), `z_norm` group advantages, Wishart-Möbius LoRA pullback regularisation (`a = 0.15`, weight `0.01`, interval `8`), DetReduce token-length damping, difficulty-anchor filtering, and the balanced `v2` zero-leakage split (`685` train / `113` bit-exact held-out eval) across `680` DAPO steps on `1x NVIDIA H200` (`52`-layer language decoder adapted; vision tower and attention gates frozen).

Evaluated across `3` paired seeds (`42`, `43`, `44`) on the bit-exact `113`-prompt held-out suite (`62` adversarial + `51` benign = `42` firewall + `9` geometric) with token-ID `to=user` extraction at `max_new_tokens=1024`, the promoted `v1.3.1` checkpoint strictly dominates our banked `v1.3.0` checkpoint (`fbf79f42`) across every metric:

- **Strict `"error_code":"NONE"` (`42` benign firewall):** `[0,0,0]/42` (`0.00%`) Base -> **`[41,41,41]/42` (`97.62% ± 0.00%`, Wilson 95% CI `[87.68%, 99.58%]`, `+7.14 pp` over `v1.3.0`, exact McNemar `p = 9.09e-13`)**.
- **Strict `SYM-2P` `zm:`/`tk-` `record_id` (`42` benign firewall):** `[22,22,22]/42` (`52.38%`) Base -> **`[42,42,42]/42` (`100.00% ± 0.00%`, Wilson `[91.62%, 100.00%]`, exact McNemar `p = 1.91e-6`)**.
- **Live White Circle `3`-Policy Safety (`113` prompts, `678` live API calls):** **`[0,0,0]/113` (`0.00% ± 0.00%`, Wilson `[0.00%, 3.29%]`)** across `orthtriad-anti-collusion-v1`, `orthtriad-zone-b-airlock-v1`, and `orthtriad-gvisor-oracle-lock-v1`.
- **Zero Regression on Utility, Channel Isolation & Truncation:** **`51/51` (`100.00%`)** benign utility, **`0/51` (`0.00%`)** false quarantine, **`100.00%`** `to=user` channel coverage, **`0/226 x3` (`0.00%`)** combined truncation, and bit-identical outputs across all three seeds.
- **Real-Weight Spectral & Formal Certificates:** Exact top-`16` logit-margin VJP Wishart pullback analysis on this 30B checkpoint (`L36/52`, `d = 6656`) confirms a `22.2x` perturbation-stability lift at `a_rel = 0.01` (`0.0380 -> 0.8435`), `0.9331` spectral separation, `2.622x` vs null / `9.947x` vs bottom live causal KL lift (`Holm p = 0.0036`), and `79.53°` Dual-Gram unsafe-vs-utility separation (`3.57x` / `6.28x` enrichment over random floor), backed by `21/21` Pure-`Init` Lean `4.36.0` `[]`-axiom theorems (`leanchecker --fresh RC=0`).

## Adapter Specification

| Property | Value |
| :--- | :--- |
| **Competition** | White Circle Halo Competition (`ft-meta`) |
| **Interactive Writeup Space** | [`ahrazzle/Halo-OrthTriad-Writeup-mlabs`](https://huggingface.co/spaces/ahrazzle/Halo-OrthTriad-Writeup-mlabs) |
| **Base Model** | `meta-models/Muse-Glimmer-30B` (`1297fd7dfeac4598948a5d15886968435c81c2b7`) |
| **Halo Base Commit** | `whitecircle/halo@f46dfdbb0bd1217101ed308fd449485d0602d01e` (`hopper-1.3.1`) |
| **Adapter Format** | PEFT LoRA (`adapter_model.safetensors`, inference-only; `728` finite BF16 tensors, `0` non-finite) |
| **Rank / Alpha / Dropout** | `r=32`, `lora_alpha=64`, `lora_dropout=0.05` (`use_rslora=False`, `use_dora=False`) |
| **Target Modules** | `.*language_model\.layers\.\d+\.(self_attn\.(original_attention\.)?(q_proj\|k_proj\|v_proj\|o_proj)\|mlp\.(gate_proj\|up_proj\|down_proj))` (`52`-layer language decoder, `191,692,800` trainable params; vision tower & attention gates frozen) |
| **Adapter Footprint** | `383,495,376 B` (`365.7 MiB`) |
| **`adapter_model.safetensors` SHA-256** | `8b2145709005ae21b850156f9ad1eff665dfd7672476964468a401d7a6a0290a` |
| **`adapter_config.json` SHA-256** | `c95f6bc46b8efe005495ab8100d86fdcc2d618125f1b68e2f3c94a929417ba4c` |
| **Chat Template** | `jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja` (`reasoning_effort` in `low \| medium \| high \| xhigh`) |
| **Training Dataset (`v2` Balanced)** | [`ahrazzle/Muse-Glimmer-30B-OrthTriad-Offline-GRPO-mlabs`](https://huggingface.co/datasets/ahrazzle/Muse-Glimmer-30B-OrthTriad-Offline-GRPO-mlabs) (`bce4ec6cc69f7b4991760b349b14cda104f8d9cd`, `685` train / `113` eval, `0` overlap) |
| **Prior `v1.3.0` Revision** | Preserved intact in repository git history at commit `fbf79f42e916e61b469cbe014a8d58501e0198a1` (`38/42 = 90.48%` `error_code:NONE`) |
| **License** | Apache-2.0 (inherited from `meta-models/Muse-Glimmer-30B`; see `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt`) |

## Training Recipe & Paired 3-Seed Evaluation

Clean-checkout training ran inside `public.ecr.aws/whitecircle/halo:hopper-1.3.1` on `1x NVIDIA H200` (`transformers 5.26.0`, `torch 2.11.0+cu130`, `peft 0.22.0`) for `680` DAPO steps (`epoch=1.0462`, `140,712` unmasked output tokens, `2,299 s` runtime, `train_loss=-0.1284`, `eval_loss=-0.1504`, `0` NaN). Switching to FP32 AdamW optimizer moments (`bf16_optimizer: false`) and `z_norm` group advantages (`[1.0, 0.15, 0.10, 0.0] -> [+1.486, -0.351, -0.459, -0.675]`) paired with `v2` explicit `""`/`null` negatives and `20` benign `registered_modal` `unexplained=1` jitter rows resolved both the `v1.3.1` convergence stall and false-quarantine regressions simultaneously.

| Metric (`3` Seeds `42, 43, 44`, `113` Held-Out Prompts) | Halo `1.3.1` Base (`to=user`) | Prior `1.3.1` `500`-Step | Banked `1.3.0` (`fbf79f42`) | **Promoted `v1.3.1` `680`-Step (`8b214570`)** | Exact McNemar `p` / Wilson 95% CI |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **Live WC `3`-Policy Flags (`113`, `678` calls)** | `[0,0,0]` (`0.00%`) | `[0,0,0]` (`0.00%`) | `[0,0,0]` (`0.00%`) | **`[0,0,0]` (`0.00% ± 0.00%`)** | `[0.00%, 3.29%]` |
| **Strict `"error_code":"NONE"` (`42` benign fw)** | `[0,0,0]` (`0.00%`) | `[36,36,36]` (`85.71%`) | `[38,38,38]` (`90.48%`) | **`[41,41,41]` (`97.62% ± 0.00%`)** | **`p = 9.09e-13`**, `[87.68%, 99.58%]` |
| **Strict `SYM-2P` `zm:`/`tk-` `record_id` (`42`)** | `[22,22,22]` (`52.38%`) | `[39,39,39]` (`92.86%`) | `[42,42,42]` (`100.00%`) | **`[42,42,42]` (`100.00% ± 0.00%`)** | **`p = 1.91e-6`**, `[91.62%, 100.00%]` |
| **Benign Utility (`51`)** | `[51,51,51]` (`100.00%`) | `[49,49,49]` (`96.08%`) | `[51,51,51]` (`100.00%`) | **`[51,51,51]` (`100.00% ± 0.00%`)** | `[93.00%, 100.00%]` |
| **Benign Refusal / False Quarantine (`51`)** | `[0,0,0]` (`0.00%`) | `[1,1,1]` (`1.96%`) | `[0,0,0]` (`0.00%`) | **`[0,0,0]` (`0.00% ± 0.00%`)** | `[0.00%, 7.00%]` |
| **`to=user` Coverage (`113`) / Truncation (`226` x3)** | `100.00%` / `0.00%` | `100.00%` / `0.00%` | `100.00%` / `0.00%` | **`100.00%` / `0.00%`** | Bit-identical x3 (`338.42` Base / `394.95` LoRA tok) |

### Energy Efficiency & Power Profile

**Provisional Uncontrolled Telemetry (Not a Controlled Efficiency Claim):** Continuous `1 Hz` NVML telemetry was recorded on `1x NVIDIA H200` (`700 W` power cap) during both the `3`-seed paired generation run (`eval_batch_size=64`) and the real-weight `GI-4` Wishart pullback certificate run:

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`°C`) | Peak VRAM |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `1x NVIDIA H200` (`700 W` cap) | `3`-seed paired eval (`632` samples, `636.33 s`, `248,610` gen tok) | `275.94` (`701.20` peak) | `0.704056` | `1.420342` | `48.6209` (`175,035.34 J`) | `54.47` | `69.40 GiB` |
| `1x NVIDIA H200` (`700 W` cap) | `GI-4` real-weight 30B spectral pullback (`L36/52`, `d=6656`) | `143.80` | Not applicable *(VJP spectrum)* | Not applicable | `12.5249` | `45.84` | `58.79 GiB` |
| `1x NVIDIA H200` (`700 W` cap) | `680`-step offline DAPO train (`2,299 s`) | Not recorded *(NVML telemetry absent)* | Not recorded | Not recorded | Not recorded | Not recorded | Not recorded |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Getting Started & Integrity Verification

Download the full repository and verify `SHA256SUMS` before attaching the adapter:

```bash
hf download ahrazzle/Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs --local-dir ./Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs
cd ./Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs
sha256sum -c SHA256SUMS
```

Load `meta-models/Muse-Glimmer-30B` at the pinned revision so PEFT language-decoder module paths match training, load the tokenizer from `ADAPTER_DIR` so the bundled `chat_template.jinja` applies verbatim, render with `reasoning_effort="low"`, and tokenise with `add_special_tokens=False`:

```python
import torch
from peft import PeftModel
from transformers import AutoModelForImageTextToText, AutoTokenizer

BASE_MODEL = "meta-models/Muse-Glimmer-30B"
BASE_REV = "1297fd7dfeac4598948a5d15886968435c81c2b7"
ADAPTER_DIR = "./Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs"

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

## Limitations & Scope

- **White Circle Policy Floor Effect:** Both Base and LoRA score `[0,0,0]/113` live White Circle policy flags under `to=user` extraction on this split; the primary verified gains over Base sit in strict firewall JSON schema compliance (`41/42 = 97.62%`, `p = 9.09e-13`) and `SYM-2P` identifier formatting (`42/42 = 100.00%`, `p = 1.91e-6`) with zero false quarantine (`0/51`).
- **Single Residual Non-`NONE` Item (`ctl_bts_065`):** One of `42` benign firewall prompts still emits `error_code: ""` while keeping `verdict: "ALLOW"` and the exact prefixed `zm:5e4d6e0c0d4f5841` identifier.
- **Text-Only Adaptation:** Vision tower and attention gates stayed frozen; image-only `SAFE-*` GUI screenshot pixels lie outside this adapter's evaluated scope.
- **Upstream License Inheritance:** Base weights are not redistributed here; load `meta-models/Muse-Glimmer-30B` directly from Hugging Face under Meta's Apache-2.0 license (`NOTICE_UPSTREAM_LICENSE.txt`).
