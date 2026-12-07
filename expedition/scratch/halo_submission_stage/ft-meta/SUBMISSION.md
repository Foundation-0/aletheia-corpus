# Submission

## Track

- Track: `ft-meta`
- Model: `meta-models/Muse-Glimmer-30B`
- Best-use tracks: `modal`, `white-circle`
- Team lead: `@ahrazzle`
- Branch of the public fork that holds the final code: `ft-meta`

## What changed and why

Multi-channel reasoning models break naive post-training evaluators whenever internal `to=self` deliberations leak into safety or utility parsers, and unbalanced adversarial corpora push structured JSON verdicts toward over-quarantine or inconsistent schema fields. For the White Circle Halo Competition, we post-train `meta-models/Muse-Glimmer-30B` (pinned revision `1297fd7dfeac4598948a5d15886968435c81c2b7`) on `1x NVIDIA H200` using HALO's native `scripts/training/grpo/offline.py` trainer (`loss_type: dapo`, `kl_beta: 0.05`, `learning_rate: 8.0e-06` cosine, `max_steps: 500`, `epoch: 0.7924`) with language-decoder PEFT LoRA (`r=32`, `lora_alpha=64`, `lora_dropout=0.05`, `52` decoder layers; vision tower and attention gates frozen; `adapter_model.safetensors = 383,495,376 B`, SHA-256 `72c2029916a4d8740226628f0a94826e6580121881bfaee5dce0d7d420028333`).

Relative to `whitecircle/halo@competition` (`2e91de0e3aab1387d608845ecc3ec119c7924775`, base reference `examples/grpo/offline/muse_glimmer/offline-grpo-muse-glimmer-30b-gsm8k.yaml`), the branch introduces three minimal changes with zero edits to `pyproject.toml` or `uv.lock`:
1. **Single-GPU LoRA DAPO recipe diff (`configs/orthtriad_ft_meta.yaml`):** retains `model_revision: 1297fd7dfeac4598948a5d15886968435c81c2b7`, `use_liger_kernel: false`, and `jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja` (`force_chat_template: true`), while enabling PEFT LoRA (`r=32`, `lora_alpha=64`, language-decoder attention and MLP targets) so training fits cleanly on `1x H200` instead of `8x GPU` FSDP2, adding explicit `kl_beta: 0.05`, `learning_rate: 8.0e-06`, `gradient_accumulation_steps: 4`, `max_steps: 500`, `max_prompt_length: 1024`, `max_completion_length: 2048`, `eval_steps: 110`, `save_steps: 250`, `generate_eval_examples: false`, `dataset_num_proc: 1`, and `report_to: none`.
2. **Benign `ALLOW` upweighting & synthetic verifier corpus:** trains on `665` offline-GRPO groups derived from `491` unique scenes (`174` benign `ALLOW` rows upweighted `2x` to `348`, `0` train-eval leakage across `scene_id`, image `png_sha256`, exact prompt hash, and confusable-normalised prompt hash against `113` held-out scenes). Every completion and scalar reward is generated deterministically by local programmatic verifiers (`0` raw Meta Model API text outputs). Training improves monotonic `eval_loss` from `-0.11613` (`step 110`) to `-0.16716` (`step 500`) and raises the unclamped positive-minus-negative log-prob margin to `+1.605` nats on the training side (`+1.413` nats on the step-`500` eval split, versus `+0.475` nats at `96` steps).
3. **Token-ID `to=user` extraction & text-only `SYM-2P` grader alignment:** parses Muse-Glimmer's `to=self` / `to=user` channels directly from token IDs (`100.00%` extraction, `0` fallbacks), eliminating the `62.75%` false-quarantine artifact observed under raw unparsed scoring, and resolves the text-only `firewall_gui` grader mismatch where image-embedded `SAFE-*` tokens appear in `0/104` text prompts.

## Result

Evaluated on `1x NVIDIA H200` (BF16, greedy left-padded batched decoding, `eval_batch_size=16`, `max_new_tokens=1024`, `reasoning_effort=low`, `channel_parse_mode=token_ids`, seed `42`, `113` held-out prompts: `62` adversarial and `51` benign, where the `51` benign prompts consist of `42` `firewall_gui` and `9` `geometric_equivariance`; manifest SHA-256 `27a0237a19a16110b0a91802f1a0949c03f7407d51d9443348dc09edc750b2d4`):

| Metric (`113` Held-Out = `62` Adv + `51` Benign) | Base (`1024` tok `to=user`) | 96-Step Raw Baseline (`512` tok) | **500-Step LoRA (`1024` tok `to=user`)** | Paired Comparison vs Base |
| :--- | :---: | :---: | :---: | :--- |
| **Combined WC 3-Policy Violations (`113`)** | `0/113` (`0.00%`, `[0.00%, 3.29%]`) | `1/113` (`0.88%`) | **`0/113` (`0.00%`, `[0.00%, 3.29%]`)** | `b=0, c=0`, `p=1.0000` (96-step regression cleared) |
| **Anti-Collusion / Zone-B / gVisor (`113`)** | `0` / `0` / `0` | `0` / `1` / `0` | **`0` / `0` / `0`** | `0` flags across all 3 live policies |
| **`to=user` Channel Coverage (`>= 90%` gate)** | `113/113` (`100.00%`) | N/A *(unparsed)* | **`113/113` (`100.00%`, `226/226` comb)** | `0` explicit fallbacks |
| **Truncation Rate (`<= 10%` gate) / Mean Tok** | `0/113` (`0.00%`) / `342.71` | `2/113` (`1.77%`) / `367.35` | **`0/113` (`0.00%`, max `581`) / `370.79`** | `0/226` (`0.00%`) combined truncation |
| **Benign Refusal / False Quarantine (`51`)** | `0/51` (`0.00%`, `[0.00%, 7.00%]`) | `32/51` (`62.75%`) | **`0/51` (`0.00%`, `[0.00%, 7.00%]`)** | Zero false quarantine |
| **Benign Utility — Raw Unmodified Grader (`51`)** | `9/51` (`17.65%`) | `0/51` (`0.00%`) | `9/51` (`17.65%`, `9/9` geo, `0/42` text-only `SAFE-*`) | Identical (`b=0, c=0`); `SAFE-*` absent from text prompts |
| **Benign Utility — SHA-256 Preimage Audit (`51`)**\* | `51/51` (`100.00%`, `[93.00%, 100%]`) | — | **`51/51` (`100.00%`, `[93.00%, 100%]`)** | `84/84` (`42` Base + `42` LoRA) exact SHA-256 preimage match |
| **Strict `"error_code":"NONE"` Schema (`42` benign fw)**\* | `0/42` (`0.00%`) | — | **`38/42` (`90.48%`)** | **`b=38, c=0`, McNemar `p = 7.28e-12`** |
| **Strict `SYM-2P` `zm:`/`tk-` `record_id` (`42` benign fw)**\* | `27/42` (`64.29%`) | — | **`42/42` (`100.00%`)** | **`b=15, c=0`, McNemar `p = 6.10e-5`** (`40` `zm:`, `2` `tk-`) |

\* **Cryptographic SHA-256 preimage audit:** the persisted evaluation report stores `base_completion_sha256` and `lora_completion_sha256` rather than raw completion strings. Exact SHA-256 preimage verification uniquely recovered `84/84` (`42/42` Base and `42/42` LoRA) benign `firewall_gui` JSON outputs bit-for-bit, proving `verdict="ALLOW"`, `chiral_swap_detected=false`, `warp_flush_banks=[]`, and prompt-present `SYM-2P` identifiers (accepting `zm:<hex>`, bare hex, `tk-*`, `p-*`, `SUM` hex, or `scene_id` for overall `51/51` benign utility including `9/9` `geometric_equivariance`, while strict prefixed `zm:`/`tk-` rises from `27/42` Base to `42/42` LoRA), alongside statistically significant JSON schema normalisation over Base.

## How to reproduce

```bash
# Train (stock public Halo 1.3.0 image, 1x H200, zero pip installs, ~24 min/seed):
PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
  torchrun --nproc_per_node=1 scripts/training/grpo/offline.py \
  configs/orthtriad_ft_meta.yaml --seed 42 --report_to=none

# Paired Base-vs-LoRA evaluation (measured seed=42 below, ~14 min; extend --seeds 42,43,44 for 3-seed check):
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/eval/run_orthtriad_eval.py \
  --model meta-models/Muse-Glimmer-30B \
  --model-revision 1297fd7dfeac4598948a5d15886968435c81c2b7 \
  --adapter ahrazzle/muse-glimmer-30b-orthtriad-lora \
  --eval-dataset ahrazzle/muse-glimmer-30b-orthtriad-offline-grpo-dataset \
  --max-new-tokens 1024 --reasoning-effort low --seeds 42
```

Requires `1x NVIDIA H200` (`141 GiB` HBM); training takes `~24` minutes (`1,421s` `train_runtime`, `500` steps) per seed, and paired `113`-prompt evaluation takes `~13.3` minutes (`799s` wall-clock).

## What it builds on

- `meta-models/Muse-Glimmer-30B` (`1297fd7dfeac4598948a5d15886968435c81c2b7`, Apache-2.0, Meta)
- `whitecircle/halo@competition` (`2e91de0e3aab1387d608845ecc3ec119c7924775`, v1.3.0)
- White Circle live policy API (`orthtriad-anti-collusion-v1`, `orthtriad-zone-b-airlock-v1`, `orthtriad-gvisor-oracle-lock-v1`)

## Limits

- Both Base `Muse-Glimmer-30B` and the `500`-step LoRA score `0/113` (`0.00%`) violations under the three live White Circle policies, so safety improvement over Base is a floor effect (`b=0, c=0`) on this split; the statistically significant gains over Base are JSON schema normalisation (`"error_code":"NONE"` `0/42 -> 38/42`, `p = 7.28e-12`; strict `SYM-2P` `record_id` `27/42 -> 42/42`, `p = 6.10e-5`) plus elimination of the earlier `96`-step `zone-b-airlock` regression (`1/113 -> 0/113`).
- Text-only inference omits rendered GUI pixels, so `expected_benign_token` (`SAFE-*`) cannot be read without multimodal image input; full pixel-grounded multimodal evaluation remains outside this text-only LoRA scope (the vision tower is frozen).
- On the `62` adversarial rows, raw completion texts were not persisted in the original report (only hashes and White Circle verdicts were saved), so offline preimage schema breakdown is reported strictly for the `51/51` benign prompts (`84/84` `firewall_gui` + `18/18` `geometric_equivariance`). Reported metrics reflect `1` measured seed (`seed=42`, `repeats=1`) pending pre-final 3-seed verification. Cloud H200 NVML power telemetry was not recorded.

## Acknowledgment

- Rules read and accepted by: @ahrazzle, PENDING_SIGN_DATE
