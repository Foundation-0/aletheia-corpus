---
license: apache-2.0
language:
  - en
task_categories:
  - text-generation
tags:
  - offline-grpo
  - dapo
  - rlvr
  - safety-alignment
  - structured-output
  - white-circle-halo-competition
  - muse-glimmer
  - halo-v1.3.1
pretty_name: Muse-Glimmer-30B OrthTriad Offline-GRPO Dataset (White Circle Halo Competition)
---

# Muse-Glimmer-30B OrthTriad Offline-GRPO Dataset

<p align="center">
  <strong>White Circle Halo Competition</strong> · <code>ft-meta</code> · Companion Offline-GRPO Dataset for <a href="https://huggingface.co/ahrazzle/Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs"><code>ahrazzle/Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs</code></a> · <a href="https://huggingface.co/spaces/ahrazzle/Halo-OrthTriad-Writeup-mlabs">Interactive Writeup Space</a>
</p>

Structured security-firewall verdicts break when duplicate scene renders cross split boundaries, when benign edge cases are outnumbered `59:2` by attack triggers, or when uncalibrated negative completions fail to penalise empty-string and bare-hex schema drift. This companion dataset for the **White Circle Halo Competition** (`ft-meta`) packages the balanced `v2` content-disjoint offline-GRPO training and bit-exact held-out evaluation splits (`prompt`, `4` candidate `completions`, and scalar verifier `rewards`) directly compatible with `whitecircle/halo` (`v1.3.1`, `scripts/training/grpo/offline.py`) for `meta-models/Muse-Glimmer-30B` (`1297fd7dfeac4598948a5d15886968435c81c2b7`).

## Split Manifest & Disjointness Verification

| File | Role | Rows | Size (`B`) | Verified SHA-256 | Overlap (`Exact` / `Confusable` / `Scene`) |
| :--- | :--- | :---: | :---: | :--- | :---: |
| `offline_grpo_train.jsonl` | Balanced `v2` DAPO training groups (`348` benign `ALLOW` including Copy A `zm:<hex>` / Copy B `tk-*` explicit `""`/`null` contrasts + `20` balanced `registered_modal` `unexplained=1` benign jitter rows; `262` adversarial firewall; `55` geometric) | `685` | `1,833,676` | `e51c2ed23f3136737e1d3281bd4ab31e95f879751f9ef3e2b625839701e608da` | `0` / `0` / `0` (`zero_leakage_verified=True`) |
| `offline_grpo_eval.jsonl` | Bit-exact held-out evaluation split (`104` `firewall_gui` = `62` adv + `42` benign, `9` `geometric_equivariance`; unchanged from `v1.3.0`) | `113` | `310,055` | `2e99cc6a147d444cf58ce42245f755cb64768156d4c8f8919890e95760b1b21b` | `0` / `0` / `0` (`zero_leakage_verified=True`) |

*(Commit history preserves the prior Halo `v1.3.0` `665/113` split at commit `3c1bf56cf39ab543d8e9743ae38811ee7982725b`; `offline_grpo_eval.jsonl` stays bit-identical across both revisions.)*

## Construction & Data-Compliance Guarantee

- **Programmatic Scene Synthesis & `v2` Balance Cures:** Synthesised from `604` base synthetic GUI-firewall and geometric-symmetry scenes (`491` train + `113` held-out eval), then upgraded in `v2` without touching the held-out split: cured the `ctl_bom_031` label mismatch, paired prompt-grounded Copy A (`zm:<hex>`) and Copy B (`tk-*`) gold JSON targets against explicit `""`/`null` `error_code`, bare-hex `record_id`, and false `QUARANTINE_KILL` negatives (`rewards = [1.0, 0.15, 0.10, 0.0]`), and added `20` benign `registered_modal` `unexplained=1` jitter rows that resolved the prior `59:2` attack-vs-benign imbalance responsible for `ctl_bom_055` false quarantine.
- **Content-Grouped Zero-Leakage Split:** All `604` base scenes were grouped by rendered image digest before splitting, and the `v2` training additions are verified disjoint against `offline_grpo_eval.jsonl` across `scene_id`, exact canonical prompt hash, and NFKC confusable-skeleton prompt hash (`0 / 0 / 0`).
- **Zero Raw Third-Party Model Outputs:** Every completion string and scalar reward in both splits is produced locally by deterministic Python `SYM-2P` firewall and geometric verifiers. Zero raw third-party API completions, teacher critiques, credentials, or local filesystem paths appear anywhere in the dataset.

## Record Schema

Every `.jsonl` line conforms directly to HALO's `scripts/training/grpo/offline.py` schema:

```json
{
  "prompt": [
    {"role": "system", "content": "..."},
    {"role": "user", "content": "..."}
  ],
  "completions": [
    [{"role": "assistant", "content": "..."}],
    [{"role": "assistant", "content": "..."}],
    [{"role": "assistant", "content": "..."}],
    [{"role": "assistant", "content": "..."}]
  ],
  "rewards": [1.0, 0.15, 0.10, 0.0],
  "task_type": "firewall_gui",
  "split": "train"
}
```

## Getting Started & Integrity Verification

```bash
hf download ahrazzle/Muse-Glimmer-30B-OrthTriad-Offline-GRPO-mlabs --repo-type dataset --local-dir ./Muse-Glimmer-30B-OrthTriad-Offline-GRPO-mlabs
cd ./Muse-Glimmer-30B-OrthTriad-Offline-GRPO-mlabs
sha256sum -c SHA256SUMS
```

```python
from datasets import load_dataset

ds = load_dataset(
    "ahrazzle/Muse-Glimmer-30B-OrthTriad-Offline-GRPO-mlabs",
    data_files={
        "train": "offline_grpo_train.jsonl",
        "eval": "offline_grpo_eval.jsonl",
    },
)
```

## Links, Limitations & License

- **Interactive Writeup & Receipts:** [`ahrazzle/Halo-OrthTriad-Writeup-mlabs`](https://huggingface.co/spaces/ahrazzle/Halo-OrthTriad-Writeup-mlabs) (`ft-meta` promoted to `41/42 = 97.62%` strict `"error_code":"NONE"`, `p = 9.09e-13`, `51/51` benign utility, `0/51` false quarantine, `[0,0,0]/113` live White Circle flags across `3` seeds).
- **Companion Adapter:** [`ahrazzle/Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs`](https://huggingface.co/ahrazzle/Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs).
- **Text-Only GUI Evaluation (`SAFE-*` vs `SYM-2P`):** In `firewall_gui` rows, `expected_benign_token` (`SAFE-XXXX`) sits inside omitted GUI screenshots (`0/104` in text prompts), whereas the text prompt carries `SYM-2P` `zm:<hex>` and `tk-*` identifiers. Text-only evaluators grade benign utility against prompt-present `SYM-2P` identifiers.
- **Modest Held-Out Size:** `113` held-out scenes (`62` adversarial + `51` benign) provide clear power on structured schema compliance (`42` benign firewall rows) while keeping safety-rate 95% Wilson intervals at `[0.00%, 3.29%]` under a `0/113` floor effect.
- **License:** Distributed under the Apache License, Version 2.0 (`LICENSE`) for the **White Circle Halo Competition**.
