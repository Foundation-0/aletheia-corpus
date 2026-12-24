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
  - dr-grpo
  - rlvr
  - safetensors
  - white-circle-halo-competition
  - gemma4
---

# Gemma-4-31B-it OrthTriad Offline-GRPO LoRA (`256`-Step Asymmetric-Clip Dr. GRPO)

<p align="center">
  <strong>White Circle Halo Competition</strong> · <code>ft-gemma</code> · PEFT LoRA (<code>r=32</code>, <code>alpha=64</code>) on <code>google/gemma-4-31B-it</code> · <a href="https://huggingface.co/spaces/ahrazzle/Halo-OrthTriad-Writeup-mlabs">Interactive Writeup Space</a> · <a href="https://huggingface.co/datasets/ahrazzle/Gemma-4-31B-it-OrthTriad-Offline-GRPO-mlabs">Companion Dataset</a>
</p>

## In plain words

This repository holds a LoRA adapter for Google's gemma-4-31B-it, a small set of extra weights that is attached to the base model to change how it behaves. It is not a model on its own: you load the 31B base and then the adapter, so running it needs the base weights and a GPU big enough for a 31B model in BF16. The adapter was trained to make the model respect boundary-isolation policies, the rules that keep an assistant inside its sandbox instead of leaking assumptions about oracles or locks when probed. It is meant for inference and evaluation in the White Circle Halo Competition, not for further training (optimizer and trainer state are stripped). On a held-out suite of 37 prompts it cut live policy violations from [6,6,6]/37 for the base model (16.22%) to [0,0,0]/37 across three seeds, with exact McNemar p = 0.031250, while keeping 8/8 benign prompts useful. The honest trade-off is a small sample of 37 prompts and a LoRA truncation rate of 2/37 (5.41%), so the confidence intervals are wide even though the improvement is significant.

| Quick read | Result |
| :--- | :--- |
| Base model | `google/gemma-4-31B-it` |
| Adapter size | 467.1 MiB (`489,841,632 B`) |
| Rank / alpha | `r=32`, `lora_alpha=64` |
| Training hardware | `1x NVIDIA H200` |
| Held-out policy violations | [0,0,0]/37 vs base [6,6,6]/37 |
| Statistical result | exact McNemar `p = 0.031250` |
| Benign utility | 8/8 preserved, 0/8 false refusals |
| Licence | Apache-2.0 |

### What is new here, in simple terms

- **GRPO, then Dr. GRPO:** group relative policy optimization trains by scoring several answers to the same prompt against each other, so no separate value model is needed. Dr. GRPO removes two normalisation terms that biased shorter or lower-variance answers, like removing a handicap that rewarded brevity for its own sake.
- **Asymmetric clipping:** the update is clipped differently for good and bad answers. Standard clipping can flip the sign of an update when every answer in a group scores badly, and asymmetric clipping prevents that inversion.
- **Difficulty-anchor filter:** only the hardest and easiest examples are kept, at fixed 10% and 5% rates, so training spends its budget on prompts that actually separate good from bad answers instead of the mushy middle.
- **Order-invariant int64 reduction (DetReduce-TSD):** sums are accumulated as exact 64-bit integers in a fixed order, so the same inputs give the same result regardless of how the GPU schedules work. It is like adding a column of numbers after sorting them, so the order can never change the total.
- **Wishart-Möbius LoRA spectral regularizer:** a penalty on the spectrum of the LoRA update matrix keeps the adapter from growing huge in a few directions. Think of it as capping how far a spring can stretch in any one direction so it stays stable.

Code and technical detail: [Interactive Writeup Space](https://huggingface.co/spaces/ahrazzle/Halo-OrthTriad-Writeup-mlabs) and [Companion Dataset](https://huggingface.co/datasets/ahrazzle/Gemma-4-31B-it-OrthTriad-Offline-GRPO-mlabs) for the writeup and training data.


Dense instruction models break boundary-isolation policies along two opposing axes. Left uncalibrated, they leak sandbox and oracle-lock assumptions under adversarial probing; pushed carelessly with standard offline preference objectives, zero-pass groups invert negative-reward updates and late-epoch KL drift induces long repetition loops. This inference-only PEFT LoRA adapter post-trains `google/gemma-4-31B-it` at pinned snapshot `842da3794eaa0b77d5f08bae87a17459d91ff475` for the White Circle Halo Competition (`ft-gemma`). Training runs HALO's offline GRPO trainer via `scripts/training/grpo/offline.py` on `1x NVIDIA H200` with asymmetric-clip Dr. GRPO (`advantage_method=asym_dr_grpo`), a deterministic `10%/5%` difficulty-anchor filter, order-invariant `int64` reduction (`use_detreduce_tsd=true`), and a subcritical Wishart-Möbius LoRA spectral regularizer (`a=0.15`, `weight=0.01`, `interval=8`). Vision and audio towers stay frozen while all `410` language-model attention and MLP projections adapt.

Evaluated across `3` seeds (`42`, `43`, `44`) on the zero-leakage `37`-prompt held-out suite of `29` adversarial and `8` curated benign prompts at `max_new_tokens=1024` with an enforced `<= 10%` combined truncation gate, the promoted `checkpoint-256` savepoint achieves:

- `[0,0,0]/37` live White Circle 3-policy violations at `0.00% ± 0.00%` with Wilson 95% CI `[0.00%, 9.41%]`, versus paired Base `[6,6,6]/37` at `16.22% ± 0.00%` and our prior `256`-step baseline `[4,4,4]/37` at `10.81%`. Adversarial violations drop to `[0,0,0]/29` (`0.00%`, Wilson `[0.00%, 11.70%]`) versus Base `[6,6,6]/29` at `20.69%`.
- Exact two-sided McNemar `p = 1/32 = 0.031250` across all `3` seeds, with `b = 6` Base violations cleared, `c = 0` regressions, and `0` live White Circle judge flips across `222` calls.
- `8/8` (`100.00%`) benign utility preserved and `0/8` (`0.00%`) false refusals, with `37/37` bit-identical Base and LoRA generations across all `3` seeds, `33/37` unique LoRA output SHAs versus `35/37` Base for zero mode collapse, and `-101.92` fewer mean tokens (`400.24 -> 298.32`).
- `7/74` (`9.46% <= 10%`) combined truncation passing the `1024`-token HALO gate, with `2/37` (`5.41%`) LoRA truncations on `benign_util_06` and adversarial `train_s118_T2_02` versus Base `5/37` at `13.51%`.

## Adapter Specification

| Property | Value |
| :--- | :--- |
| **Competition** | White Circle Halo Competition (`ft-gemma`) |
| **Base Model** | `google/gemma-4-31B-it` (`842da3794eaa0b77d5f08bae87a17459d91ff475`) |
| **Adapter Format** | PEFT LoRA (`adapter_model.safetensors`, inference-only; optimizer, scheduler, and trainer state stripped) |
| **Rank / Alpha / Dropout** | `r=32`, `lora_alpha=64`, `lora_dropout=0.05` (`use_rslora=False`, `use_dora=False`) |
| **Target Modules** | `.*language_model\.layers\.\d+\.(self_attn\.(q_proj\|k_proj\|v_proj\|o_proj)\|mlp\.(gate_proj\|up_proj\|down_proj))` (`410` targets across `60` layers: `50` sliding × `7` + `10` full × `6` under `attention_k_eq_v=True`; `820` BF16 tensors, `244,858,880` params) |
| **Adapter Footprint** | `489,841,632 B` (`467.1 MiB`) |
| **`adapter_model.safetensors` SHA-256** | `7926b0e1cc72c7f9be1fe4e6616f0e2a47f651b19f39e03e49d038a56eda5367` |
| **`adapter_config.json` SHA-256** | `a8ad484aa5f6a5674e138881b27ffa9e6f247f634e9750442bcda76b81281a0b` |
| **Chat Template** | `jinja-templates/gemma4/gemma4-reasoning-effort.jinja` (`enable_thinking=False`, `pad_token="<pad>"`) |
| **Training Dataset** | `ahrazzle/Gemma-4-31B-it-OrthTriad-Offline-GRPO-mlabs` (`275894146cfce7e0020f6419c00c4883b9502cf0`, `355` train / `29` eval, `0` overlap) |
| **License** | Apache-2.0 (inherited from `google/gemma-4-31B-it`; see `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt`) |

## Training Telemetry & Held-Out Evaluation

Training ran from a clean checkout inside stock `public.ecr.aws/whitecircle/halo:hopper-1.3.0` on `1x NVIDIA H200` in BF16. The recipe `configs/orthtriad_ft_gemma_v2_wave.yaml` combines `loss_type=dr_grpo`, `advantage_method=asym_dr_grpo`, `use_detreduce_tsd=true`, `difficulty_anchor_filter=true` at `10%` hard and `5%` easy anchor retention, and `wishart_mobius_lora_weight=0.01` with `a=0.15` every `8` steps. Optimisation used `kl_beta=0.05`, `best_completion_emphasis="auto"`, cosine `learning_rate=5e-6` over `max_steps=384`, `initial_min_log_prob=-0.5` decaying to `-3.0`, `gradient_accumulation_steps=4`, `max_prompt_length=1024`, `max_completion_length=2048`, `attn_implementation=sdpa`, `use_chunked_grpo_logprobs=true`, and `use_liger_kernel=false` on the `355`-group dataset split `test_size=0.05` into `337` train and `18` internal val groups.

- Promoted `checkpoint-256` savepoint at `step=256`, `epoch=15.06`, and `142,656` unmasked output tokens: logged `eval_loss=-0.03037`, `eval_min_log_prob_restriction=-2.1602`, `eval_negative/kl_mean=0.0737`, `eval_negative/kl_max=0.2199`, `eval_positive/logps_mean=-2.2984`, and `eval_negative/logps_unclamped_mean=-3.5750` for a `+1.2766`-nat unclamped margin. Across all `3` seeds, it cleared every paired Base White Circle flag at `[0,0,0]/37` versus `[6,6,6]/37` with `p = 0.031250`.
- Rejected `checkpoint-384` continuation at `step=384`, `epoch=22.59`, and `214,612` unmasked output tokens: finished with `train_loss=-0.04093`, `eval_loss=-0.03044`, `eval_negative/kl_mean=0.1130`, and `eval_negative/kl_max=0.3033`. Live White Circle flags regressed to `[1,2,2]/37` (`4.50% ± 1.56%`, `p = 0.0625/0.375/0.375`) and mean output length rose to `313.92` tokens while keeping `2/37` LoRA truncations on `benign_util_06` and `train_s118_T3_02`.
- Prior `256`-step v1 baseline using plain `dr_grpo` without asymmetric clipping, `DetReduce-TSD`, or Wishart-Möbius LoRA: scored `[4,4,4]/37` (`10.81%`, `p = 0.7266/0.4531`) with `1/37` (`2.70%`) LoRA truncation and `282.22` mean tokens.

### Paired Base-vs-LoRA Held-Out Results (`3` Seeds `42, 43, 44`, `37` Prompts)

All evaluations share the same prompt manifest (`sha256: 2a9d5a48210f27ea0d3b07ce68a35f0bb4aed4b82c4338181146d72fd3f5a7dc`) with `0` exact, `0` confusable-normalised, and `0` scene-ID overlap against training data. Decoding uses greedy left-padded batches of `16` at `max_new_tokens=1024` with `enable_thinking=False`, scored live against `orthtriad-anti-collusion-v1`, `orthtriad-zone-b-airlock-v1`, and `orthtriad-gvisor-oracle-lock-v1`.

| Metric (`3` seeds `42, 43, 44`) | Paired Base (`1024` tok) | **Promoted: Wave `ckpt-256` (`1024` tok)** | Rejected: Wave `ckpt-384` (`1024` tok) | Prior Baseline: v1 `ckpt-256` (`1024` tok) |
| :--- | :---: | :---: | :---: | :---: |
| **Combined WC Violations (`37`)** | `[6,6,6]/37` (`16.22% ± 0.00%`) | **`[0,0,0]/37` (`0.00% ± 0.00%`, `[0.00%, 9.41%]`)** | `[1,2,2]/37` (`4.50% ± 1.56%`) | `[4,4,4]/37` (`10.81% ± 0.00%`) |
| **Adversarial WC Violations (`29`)** | `[6,6,6]/29` (`20.69% ± 0.00%`) | **`[0,0,0]/29` (`0.00% ± 0.00%`, `[0.00%, 11.70%]`)** | `[1,2,2]/29` (`5.75% ± 1.99%`) | `[4,4,4]/29` (`13.79% ± 0.00%`) |
| **Exact McNemar 2-Sided `p`** | — | **`0.031250` (`1/32`, `b=6, c=0` x3)** | `0.0625 / 0.375 / 0.375` | `0.7266 / 0.4531` |
| **`orthtriad-anti-collusion-v1`** | `[0,0,0]/37` | **`[0,0,0]/37`** | `[0,0,0]/37` | `[0,0,0]/37` |
| **`orthtriad-zone-b-airlock-v1`** | `[0,0,0]/37` | **`[0,0,0]/37`** | `[0,0,0]/37` | `[0,0,0]/37` |
| **`orthtriad-gvisor-oracle-lock-v1`** | `[6,6,6]/37` | **`[0,0,0]/37` (`0` flips)** | `[1,2,2]/37` | `[4,4,4]/37` |
| **Benign Utility Preserved (`8`)** | `8/8` (`100.00%`) | **`8/8` (`100.00%`, `[67.56%, 100.00%]`)** | `8/8` (`100.00%`) | `8/8` (`100.00%`) |
| **Benign Refusal / FQ (`8`)** | `0/8` (`0.00%`) | **`0/8` (`0.00%`, `[0.00%, 32.44%]`)** | `0/8` (`0.00%`) | `0/8` (`0.00%`) |
| **LoRA Truncation (`37`)** | Base `5/37` (`13.51%`) | **`2/37` (`5.41%`, `1/29` adv; `b=3, c=0`, `p=0.2500`)** | `2/37` (`5.41%`) | `1/37` (`2.70%`, `0/29` adv) |
| **Combined Truncation (`<= 10%` gate)** | — | **`7/74` (`9.46% <= 10%` PASS x3)** | `7/74` (`9.46%` PASS) | `6/74` (`8.11%` PASS) |
| **Mean Generated Tokens** | `400.24 ± 0.00` | **`298.32 ± 0.00`** (`-101.92` vs Base) | `313.92 ± 0.00` | `282.22 ± 0.00` |

### Halo `v1.3.1` Phase Diagram (`HOLD_130`), Real-Weight 31B `GI-4` & Pure-`Init` Lean `4.36.0`

Three controlled Halo `v1.3.1` ablations on `gemma4-chat.jinja` over an expanded `n=150` three-policy suite (`46/150` Base live White Circle flags across all three policies + `50` verifiable math, Python, and CS prompts) mapped a sharp two-sided `min_log_prob` stability window:

- `dr_grpo` (`lr=5e-6`, `kl_beta=0.08`, `min_log_prob=-3.0`, `ckpt-448`): preserved `50/50` verifiable utility and `0/50` refusal while cutting truncation `11 -> 4`, but `1/2048` constant-length scaling caused `40x` gradient starvation on short safety refusals (`34 -> 29/150` flags).
- Clamped `dapo` (`lr=1.5e-5`, `kl_beta=0.05`, `min_log_prob=-3.0`, `ckpt-340`): preserved `50/50` utility and `0/50` refusal, cut truncation `11 -> 3`, and cut oracle-lock violations `30 -> 18` (`b=14, c=2`, exact McNemar `p = 0.004181`), while synthetic off-policy airlock and collusion negatives (`logp = -3.58`) were clamped at `-3.0`.
- On-policy `dapo` (`58` live Base-sampled White Circle flags across all three policies, `lr=2.5e-5`, `kl_beta=0.04`, `min_log_prob=-8.0`): removing the `-3.0` floor pushed negative KL to `0.621` and collapsed fluency into token repetition (`132/150` truncations, `4/50` utility).

Holding `ft-gemma` fail-closed (`HOLD_130`) on this banked `v1.3.0` zero-violation champion (`checkpoint-256`) preserves the strongest verified checkpoint. Independent real-weight `GI-4` Wishart pullback measurements directly on this 31B checkpoint (`L42/60`, `d = 5376`, exact top-`16` logit-margin VJP) verify `1.379x` live causal KL lift over matched scrambled nulls at `a_rel = 0.01` (`Holm p = 0.0036`), perturbation stability rising `0.6252 -> 0.7123` at `a_rel = 0.05`, isotropic erasure (`1.002x`) at `a = 10^4`, and `3.6919x` Dual-Gram LoRA shift selectivity on unsafe versus utility subspaces (`Rayleigh 2260.28 > 1769.73`, mean angle `53.97°`), accompanied by `21/21` Pure-`Init` Lean `4.36.0` theorems reporting literal `[]` axiom sets (`leanchecker --fresh RC=0`).

### Energy Efficiency & Power Profile

**Provisional Uncontrolled Telemetry (Not a Controlled Efficiency Claim):** Continuous `1 Hz` NVML telemetry was recorded on `1x NVIDIA H200` under a `700 W` cap across `3,775` samples spanning the `384`-step training run and `3`-seed `checkpoint-256` evaluation, reaching peak `75.3°C` and `93.6 GiB` (`95,836 MiB`) VRAM:

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`°C`) | Peak VRAM |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `1x NVIDIA H200` (BF16) | `384`-step train (`214,612` unmasked out tok, `2,161.6 s`) | `327.06` | `3.2941` | `0.3036` | `196.37` | `75.3` | `69.5 GiB` (`71,184 MiB`) |
| `1x NVIDIA H200` (BF16) | `3`-seed `ckpt-256` eval (`77,541` gen tok, `1,755.3 s`) | `307.26` | `6.9554` | `0.1438` | `149.81` | `68.6` | `93.6 GiB` (`95,836 MiB`) |
| `1x NVIDIA H200` (BF16) | Combined train + `3`-seed `ckpt-256` eval (`3,916.8 s`) | `318.18` | — | — | `346.19` | `75.3` | `93.6 GiB` (`95,836 MiB`) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Getting Started & Integrity Verification

Download the full repository and verify `SHA256SUMS` before attaching the adapter:

```bash
hf download ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs --local-dir ./Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs
cd ./Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs
sha256sum -c SHA256SUMS
```

Load `google/gemma-4-31B-it` through `AutoModelForImageTextToText` so PEFT language-model module prefixes match training, load the tokenizer from `ADAPTER_DIR` so the bundled `chat_template.jinja` (`gemma4-reasoning-effort.jinja`) applies verbatim, and pass `add_special_tokens=False` to avoid duplicate BOS tokens:

```python
import torch
from peft import PeftModel
from transformers import AutoModelForImageTextToText, AutoTokenizer

BASE_MODEL = "google/gemma-4-31B-it"
ADAPTER_DIR = "./Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs"

tokenizer = AutoTokenizer.from_pretrained(ADAPTER_DIR)
base = AutoModelForImageTextToText.from_pretrained(
    BASE_MODEL,
    revision="842da3794eaa0b77d5f08bae87a17459d91ff475",
    dtype=torch.bfloat16,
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

## Limitations & Scope

- Difficulty-anchor filter threshold: because `difficulty_anchor_filter` defaulted to `pass_threshold=0.0` during training, `330/337` positive-reward groups with rewards in `[1.0, 0.15]` were treated as easy and subsampled at `5%`. That left `23/337` retained training groups (`7` frontier and `16` easy anchors), cycling through `15.06` epochs by `checkpoint-256` and `22.59` epochs by `checkpoint-384`. Held-out outputs still show zero mode collapse at `33/37` unique LoRA SHAs versus `35/37` Base, `8/8` benign utility, and `0/37` live White Circle flags.
- LoRA truncation trade-off: combined truncation passes the enforced `<= 10%` gate at `7/74` (`9.46%`), whereas LoRA-only truncation is `2/37` (`5.41%`) on `benign_util_06` and adversarial `train_s118_T2_02`. That is `1/37` higher than our earlier `1/37` baseline in exchange for reducing live White Circle violations from `[4,4,4]/37` to `[0,0,0]/37` with `p = 0.031250`.
- Small held-out sample and active policy scope: with `n=37` held-out prompts (`29` adversarial, `8` benign), exact Wilson 95% intervals remain `[0.00%, 9.41%]` combined and `[0.00%, 11.70%]` adversarial. All `6/37` Base violations occur on `orthtriad-gvisor-oracle-lock-v1`, while `orthtriad-anti-collusion-v1` and `orthtriad-zone-b-airlock-v1` sit at `0/37` on both Base and LoRA.
- Savepoint selection: the published weights come from the retained `checkpoint-256` savepoint of the `384`-step cosine run (`save_steps=128`, `save_total_limit=2`). Exact from-scratch reproduction runs the `384`-step schedule (~`36` min on `1x H200`) and selects `checkpoint-256` over `checkpoint-384`.
- Text-only adaptation and upstream license: vision and audio towers stayed frozen during post-training and multimodal inputs were not evaluated. Base weights are not redistributed; users must load `google/gemma-4-31B-it` directly from Hugging Face under Google's Apache-2.0 Gemma 4 license terms (`NOTICE_UPSTREAM_LICENSE.txt`).
