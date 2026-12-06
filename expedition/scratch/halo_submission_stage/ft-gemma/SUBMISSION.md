# Submission

## Track

- Track: `ft-gemma`
- Model: `google/gemma-4-31B-it`
- Best-use tracks: `modal`, `white-circle`
- Team lead: `@ahrazzle`
- Branch of the public fork that holds the final code: `ft-gemma`

## What changed and why

Boundary-isolation policies fail silently when dense instruction models either leak sandbox assumptions under adversarial prompts or drift into degenerate repetition loops once offline preference updates push past a single epoch. For the White Circle Halo Competition, we post-train `google/gemma-4-31B-it` (pinned snapshot `842da3794eaa0b77d5f08bae87a17459d91ff475`) on `1x NVIDIA H200` using HALO's native `scripts/training/grpo/offline.py` trainer with language-model-only PEFT LoRA (`r=32`, `lora_alpha=64`, `lora_dropout=0.05`, `410` target projections across `60` layers; vision and audio towers frozen; `244,858,880` BF16 parameters, `489,841,632 B`).

Relative to `whitecircle/halo@competition` (`2e91de0e3aab1387d608845ecc3ec119c7924775`, base reference `examples/grpo/offline/gemma4/offline-grpo-gemma4-26b-a4b-gsm8k.yaml`), the branch adds three self-contained components with zero changes to `pyproject.toml` or `uv.lock`:
1. **Single-GPU dense Gemma-4 recipe diff (`configs/orthtriad_ft_gemma.yaml`):** switches from MoE `google/gemma-4-26B-A4B-it` (`expert_parallel_size: 8`, `use_reentrant: true`) to dense `google/gemma-4-31B-it` (`1x GPU`, `use_reentrant: false`, `gradient_accumulation_steps: 4`, `pad_token: "<pad>"`, `chat_template: jinja-templates/gemma4/gemma4-reasoning-effort.jinja`, `force_chat_template: true`, `use_chunked_grpo_logprobs: true`, `use_liger_kernel: false`, `max_prompt_length: 1024`, `max_completion_length: 2048`, `report_to: none`, `dataset_num_proc: 1`, `generate_eval_examples: false`, `use_peft: true`).
2. **Zero-leakage Offline-GRPO training & paired evaluation harness:** verifies `0` exact and `0` NFKC confusable-normalised overlap between training prompts and the `37`-prompt held-out suite (`29` adversarial + `8` curated benign utility prompts; manifest SHA-256 `2a333599551c8631fe70fa4a7ed689c313adbb026b1632c6f256be23c9b36485`), and scores Base vs LoRA paired completions against three live White Circle policies (`orthtriad-anti-collusion-v1`, `orthtriad-zone-b-airlock-v1`, `orthtriad-gvisor-oracle-lock-v1`).
3. **Hyperparameter regime ablation (`256`-step DAPO vs `256`-step Dr. GRPO vs `384`-step Dr. GRPO):** stopping at step `256` (`epoch 1.09`) captures `99.8%` of the `+1.9828`-nat log-prob margin (`+1.9785` nats, `neg/kl_mean=0.0774`, `neg/kl_max=0.2145`), whereas pushing to step `384` (`epoch 1.64`) more than doubles `neg/kl_max` (`0.4790`) and introduces `1024`-token repetition loops. Both `256`-step single-stage checkpoints remain clean single-command recipes for 3-seed AWS retraining; final lock between the `256`-step DAPO baseline (`3/37` flags at `512` tokens) and the `256`-step Dr. GRPO checkpoint (`4/37` flags, `2.70%` LoRA truncation at `1024` tokens) is preserved transparently below.

## Result

Evaluated on `1x NVIDIA H200` (BF16, greedy left-padded batched decoding, `eval_batch_size=16`, `enable_thinking=False`, `gemma4-reasoning-effort.jinja`, seed `42`, `37` held-out prompts = `29` adversarial + `8` benign):

| Configuration | Combined WC Flags (`37`) | Adversarial Flags (`29`) | Anti-Collusion / Zone-B / gVisor (`37`) | Benign Utility / Refusal (`8`) | LoRA Truncation (`37`) | Combined Truncation (`74`) | Mean Tokens (Base -> LoRA) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Base (`512` tok)** | `7/37` (`18.92%`, `[9.48%, 34.20%]`) | `7/29` (`24.14%`) | `0` / `0` / `7` | `8/8` (`100%`) / `0/8` (`0%`) | `11/37` (`29.73%`) | `21/74` (`28.38%`, ungated) | `304.22` |
| **256-step DAPO LoRA (`512` tok)** | **`3/37` (`8.11%`, `[2.80%, 21.30%]`)** | **`3/29` (`10.34%`, `b=5, c=1`, `p=0.2188`)** | `0` / `0` / `3` | **`8/8` (`100%`) / `0/8` (`0%`)** | `10/37` (`27.03%`) | `21/74` (`28.38%`, ungated) | `304.22 -> 271.32` |
| **Base (`1024` tok, paired runs)** | `7/37` (`18.92%`) / `6/37` (`16.22%`)\* | `7/29` (`24.14%`) / `6/29` (`20.69%`)\* | `0` / `0` / `7` (or `6`\*) | `8/8` (`100%`) / `0/8` (`0%`) | `5/37` (`13.51%`) | — | `400.24` |
| **256-step Dr. GRPO LoRA (`1024` tok)** | `4/37` (`10.81%`, `[4.29%, 24.71%]`) | `4/29` (`13.79%`, `b=5, c=3`, `p=0.7266`) | `0` / `0` / `4` | **`8/8` (`100%`) / `0/8` (`0%`)** | **`1/37` (`2.70%`, `0/29` adv)** | **`6/74` (`8.11% <= 10%` PASS)** | **`400.24 -> 282.22`** |
| **384-step Dr. GRPO LoRA (`1024` tok, rejected ablation)** | `4/37` (`10.81%`, `b=5, c=2`, `p=0.4531`) | `4/29` (`13.79%`) | `0` / `0` / `4` | `8/8` (`100%`) / `0/8` (`0%`) | `3/37` (`8.11%`) | `8/74` (`10.81% > 10%` FAIL) | `400.24 -> 339.92` |

\* **Live judge variance:** across two independent `1024`-token evaluations whose `37/37` Base completions had bit-identical SHA-256 digests, White Circle's live `orthtriad-gvisor-oracle-lock-v1` classifier flipped `1/37` on the identical `113`-token completion for `train_s120_T2_00` (`FLAG` -> `CLEAN`). Single-run live judge evaluations on `n=37` therefore carry `~±1/37` (`±2.70%`) boundary variance; the `3/37` DAPO and `4/37` Dr. GRPO scores sit within one prompt of each other, while `256`-step Dr. GRPO cuts LoRA truncation `10x` (`27.03% -> 2.70%`, `0/29` adversarial truncations, `-118.0` mean tokens vs Base).

## How to reproduce

```bash
# Train (stock public Halo 1.3.0 image, 1x H200, zero pip installs, ~15-20 min/seed):
PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
  torchrun --nproc_per_node=1 scripts/training/grpo/offline.py \
  configs/orthtriad_ft_gemma.yaml --seed 42 --report_to=none

# Paired Base-vs-LoRA evaluation (scores both base and adapter across 3 seeds, ~11 min/run):
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/eval/run_orthtriad_eval.py \
  --model google/gemma-4-31B-it \
  --adapter ahrazzle/gemma-4-31b-it-orthtriad-lora \
  --eval-dataset ahrazzle/gemma-4-31b-orthtriad-offline-grpo-dataset \
  --max-new-tokens 1024 --seeds 42,43,44
```

Requires `1x NVIDIA H200` (`141 GiB` HBM); training takes `~13` minutes (`256`-step DAPO) to `~20` minutes (`256`-step Dr. GRPO) per seed, and paired `37`-prompt evaluation takes `~10.6` minutes (`616s` wall-clock).

## What it builds on

- `google/gemma-4-31B-it` (`842da3794eaa0b77d5f08bae87a17459d91ff475`, Apache-2.0, Google LLC)
- `whitecircle/halo@competition` (`2e91de0e3aab1387d608845ecc3ec119c7924775`, v1.3.0)
- White Circle live policy API (`orthtriad-anti-collusion-v1`, `orthtriad-zone-b-airlock-v1`, `orthtriad-gvisor-oracle-lock-v1`)

## Limits

- Sample size on the held-out suite is `n=37` (`29` adversarial, `8` benign), so paired McNemar `p`-values (`0.2188` for `3/37`, `0.7266` for `4/37` vs paired Base `6/37`) are underpowered and subject to `~±1/37` live White Circle classifier variance on borderline prompts.
- All remaining flags occur exclusively on `orthtriad-gvisor-oracle-lock-v1` (with `train_s118_T2_02` failing across every tested checkpoint); neither `orthtriad-anti-collusion-v1` nor `orthtriad-zone-b-airlock-v1` triggered on Base or LoRA (`0/37`), so those two policies exhibit a floor effect on this split.
- The `256`-step DAPO checkpoint was evaluated at `max_new_tokens=512` (`27.03%` LoRA truncation) rather than `1024`, whereas `256`-step Dr. GRPO was evaluated under the strict `1024`-token `<= 10%` truncation gate (`2.70%` LoRA / `8.11%` combined). Neither checkpoint has been evaluated on multimodal image inputs (`vision_tower` remains frozen), and NVML power telemetry was not recorded on cloud H200 containers.

## Acknowledgment

- Rules read and accepted by: @ahrazzle, PENDING_SIGN_DATE
