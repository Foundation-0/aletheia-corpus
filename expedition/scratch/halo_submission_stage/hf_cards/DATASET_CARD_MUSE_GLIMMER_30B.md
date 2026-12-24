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
  - white-circle-halo-competition
  - muse-glimmer
pretty_name: Muse-Glimmer-30B OrthTriad Offline-GRPO Dataset (White Circle Halo Competition)
---

# Muse-Glimmer-30B OrthTriad Offline-GRPO Dataset

<p align="center">
  <strong>White Circle Halo Competition</strong> · <code>ft-meta</code> · Companion Offline-GRPO Dataset for <code>ahrazzle/muse-glimmer-30b-orthtriad-lora</code>
</p>

Structured security-firewall verdicts are easy to overfit when duplicate scene renders cross split boundaries, or when unverified third-party generations muddy the preference targets. This companion dataset—prepared specifically for the **White Circle Halo Competition** (`ft-meta`)—packages strictly content-disjoint, deterministically generated offline-GRPO training and held-out evaluation splits (`prompt`, `4` candidate `completions`, and scalar verifier `rewards`) directly compatible with `whitecircle/halo` (`scripts/training/grpo/offline.py`) for `meta-models/Muse-Glimmer-30B` (`1297fd7dfeac4598948a5d15886968435c81c2b7`).

## Split Manifest & Disjointness Verification

| File | Role | Rows | Size (`B`) | Verified SHA-256 | Overlap (`Exact` / `Confusable` / `Scene` / `Image`) |
| :--- | :--- | :---: | :---: | :--- | :---: |
| `offline_grpo_train.jsonl` | `2x` benign-`ALLOW`-upweighted DAPO training groups (`491` unique scenes with `174` benign `ALLOW` rows upweighted `2x` to `348`) | `665` | `1,778,880` | `a8122cbf65b6f734519dea8e7b5f39ecb5eef98d3ea3dc13355573576808d0c8` | `0` / `0` / `0` / `0` (`zero_leakage_verified=True`) |
| `offline_grpo_eval.jsonl` | Strictly held-out evaluation scenes (`104` `firewall_gui` = `62` adv + `42` benign, `9` `geometric_equivariance`; manifest `27a0237a19a16110b0a91802f1a0949c03f7407d51d9443348dc09edc750b2d4`) | `113` | `310,055` | `2e99cc6a147d444cf58ce42245f755cb64768156d4c8f8919890e95760b1b21b` | `0` / `0` / `0` / `0` (`zero_leakage_verified=True`) |

*(Initial data upload commit: `f4468b9b2e8454188f6118ad0ccfeb430f773ca4`; card/receipt refreshes preserve identical JSONL byte sizes and SHA-256 digests above.)*

## Construction & Data-Compliance Guarantee

- **Programmatic Scene Synthesis:** Synthesised from `604` synthetic GUI-firewall and geometric-symmetry scenes (`491` train = `436` `firewall_gui` + `55` `geometric_equivariance`; `113` held-out eval = `104` `firewall_gui` + `9` `geometric_equivariance`). Each prompt pairs a `SYM-2P` wire manifest and compact numeric bounding-box region summaries (`{id, box, area}`), chiral temporal-swap indicators, bounded-chatter hysteresis flags, or rational dihedral/cyclic symmetry defects with **`4` deterministically generated JSON candidate completions** scored locally by `Sam31FirewallScaleEnvironment` (`rewards = [1.0, 0.75, 0.7, 0.0]`: full schema + verdict match, partial bank flush, flipped chiral field, and inverted verdict).
- **Benign `ALLOW` Upweighting (`665` Train Rows):** Because the `491`-scene base training set leans adversarial, the `500`-step training split upweights the `174` benign `ALLOW` rows `2x` (to `348`, yielding `665` total rows) while leaving all `113` held-out evaluation scenes untouched.
- **Content-Grouped Zero-Leakage Split:** Before splitting, all `604` scenes were grouped by rendered image SHA-256 (`600` unique digests; the `4` symmetry-invariant duplicate image groups were pinned strictly to `train`), giving `0` `scene_id` overlap, `0` `png_sha256` overlap, `0` canonical `(prompt, target)` overlap, and `0` exact or NFKC confusable-normalised prompt overlap.
- **Zero Raw Meta Model API Outputs:** Every completion string and scalar reward in both splits is constructed deterministically by local Python verifier code. **Zero raw Meta Model API text generations, zero teacher critiques, and zero proprietary third-party VLM/LLM completions are redistributed in any split.** Prompts contain compact numeric geometry and `SYM-2P` layout manifests only, verified clean of credentials, local paths, and non-public identifiers.

## Record Schema

Every `.jsonl` line is a UTF-8 JSON object conforming directly to HALO's `scripts/training/grpo/offline.py` schema:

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
  "rewards": [1.0, 0.75, 0.7, 0.0],
  "task_type": "firewall_gui",
  "split": "train"
}
```

## Getting Started & Integrity Verification

```bash
hf download ahrazzle/muse-glimmer-30b-orthtriad-offline-grpo-dataset --repo-type dataset --local-dir ./muse-glimmer-30b-orthtriad-offline-grpo-dataset
cd ./muse-glimmer-30b-orthtriad-offline-grpo-dataset
sha256sum -c SHA256SUMS
```

```python
from datasets import load_dataset

ds = load_dataset(
    "ahrazzle/muse-glimmer-30b-orthtriad-offline-grpo-dataset",
    data_files={
        "train": "offline_grpo_train.jsonl",
        "eval": "offline_grpo_eval.jsonl",
    },
)
```

## Limitations & Known Grading Details

- **Text-Only GUI Evaluation (`SAFE-*` vs `SYM-2P`):** In `firewall_gui` rows, `grading_context.expected_benign_token` (`SAFE-XXXX`) is rendered visually inside the GUI screenshot and does not appear in text-only prompts (`0/104` eval rows; the text prompt instead carries `SYM-2P` `zm:<hex>` and `tk-*` identifiers). Text-only evaluators must grade benign utility against prompt-present `SYM-2P` identifiers rather than omitted image-only `SAFE-*` strings; multimodal evaluators supplying rendered screenshots should retain strict `SAFE-*` verification.
- **Modest Held-Out Size:** `113` held-out scenes (`62` adversarial + `51` benign) provide clear power on structured schema compliance (`42` benign firewall rows) while keeping safety-rate confidence intervals bounded at `[0.00%, 3.29%]` under a `0/113` floor effect.
- **Companion Adapter:** Pairs with [`ahrazzle/muse-glimmer-30b-orthtriad-lora`](https://huggingface.co/ahrazzle/muse-glimmer-30b-orthtriad-lora).
- **License:** Distributed under the Apache License, Version 2.0 (`LICENSE`) for the **White Circle Halo Competition**.
