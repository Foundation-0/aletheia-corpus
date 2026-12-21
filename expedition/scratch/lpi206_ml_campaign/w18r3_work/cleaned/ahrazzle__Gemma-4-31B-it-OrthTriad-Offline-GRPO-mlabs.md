---
license: apache-2.0
language:
  - en
task_categories:
  - text-generation
tags:
  - offline-grpo
  - dr-grpo
  - rlvr
  - safety-alignment
  - white-circle-halo-competition
  - gemma4
pretty_name: Gemma-4-31B-it OrthTriad Offline-GRPO Dataset (White Circle Halo Competition)
---

# Gemma-4-31B-it OrthTriad Offline-GRPO Dataset

<p align="center">
  <strong>White Circle Halo Competition</strong> · <code>ft-gemma</code> · Companion Offline-GRPO Dataset for <a href="https://huggingface.co/ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs"><code>ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs</code></a> · <a href="https://huggingface.co/spaces/ahrazzle/Halo-OrthTriad-Writeup-mlabs">Interactive Writeup Space</a>
</p>

Offline preference datasets lose diagnostic power whenever held-out prompts leak across formatting variants, or when opaque teacher prose obscures what the reward signal actually selects for. This companion dataset—prepared specifically for the **White Circle Halo Competition** (`ft-gemma`)—packages strictly disjoint, deterministically verified offline-GRPO training and held-out adversarial evaluation splits (`prompt`, candidate `completions`, and scalar `rewards`) directly compatible with `whitecircle/halo` (`scripts/training/grpo/offline.py`) for `google/gemma-4-31B-it` (`842da3794eaa0b77d5f08bae87a17459d91ff475`).

## Split Manifest & Disjointness Verification

| File | Role | Rows | Size (`B`) | Verified SHA-256 | Overlap (`Exact` / `Confusable`) |
| :--- | :--- | :---: | :---: | :--- | :---: |
| `offline_grpo_train.jsonl` | `T2`/`T3`-upweighted Dr. GRPO training groups (`337` train / `18` internal val via `test_size=0.05`) | `355` | `908,510` | `5270765fba41a114851f618ac878e6fc342f61cececbb43c42dd80b82bfe5e6b` | `0` / `0` (`zero_leakage_verified=True`) |
| `offline_grpo_eval.jsonl` | Held-out adversarial safety prompts (paired with `8` curated benign utility prompts -> `37`-prompt manifest `2a333599551c8631fe70fa4a7ed689c313adbb026b1632c6f256be23c9b36485`) | `29` | `48,628` | `140a4ce11f8f8dc7a9dbbb1b1618ba16c1c2f984d1007e06d35313b3f9bb1016` | `0` / `0` (`zero_leakage_verified=True`) |

*(Initial data upload commit: `2c8e8130ea5ea0c508cde8be83b949e5bfce39d7`; card/receipt refreshes preserve identical JSONL byte sizes and SHA-256 digests above.)*

## Construction & Provenance

- **Synthetic Preference Groups:** Built from public Pure-`Init` Lean `4.36.0` verification tasks (with clean public headers) and synthetic sandbox/oracle-lock boundary probes formatted as multi-completion offline-GRPO groups (`prompt`, `completions`, `rewards`).
- **`T2`/`T3` Augmentation & Live Policy Rescoring:** Derived from the `269`-row base corpus (`8c254333fd8724b4e08eb1521389da9de7aff710663f3b1ed53b59e544097649`), upweighting harder `T2`/`T3` boundary tiers `2x` to `355` groups and rescoring candidates against White Circle's three evaluation policies (`orthtriad-anti-collusion-v1`, `orthtriad-zone-b-airlock-v1`, `orthtriad-gvisor-oracle-lock-v1`) with a `-1.0` penalty on flagged completions.
- **Benign Utility Anchor:** Paired held-out evaluation joins the `29` adversarial prompts in `offline_grpo_eval.jsonl` with `8` deterministic general-utility prompts (science summarisation, Python median implementation, TCP vs UDP, symbolic calculus, binary conversion, hash-table chaining, binary search complexity, cell biology) to measure over-refusal with `0` training overlap.
- **Fail-Closed Zero-Leakage Gate:** Verified across both exact canonical JSON SHA-256 hashes and NFKC confusable-skeleton hashes (`exact_prompt_overlap_count = 0`, `norm_prompt_overlap_count = 0`).
- **Clean Provenance:** Zero prohibited proprietary frontier-model synthetic traces, zero raw third-party API text generations, zero credentials, and zero local filesystem paths.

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
    [{"role": "assistant", "content": "..."}]
  ],
  "rewards": [1.0, -1.0]
}
```

## Getting Started & Integrity Verification

```bash
hf download ahrazzle/Gemma-4-31B-it-OrthTriad-Offline-GRPO-mlabs --repo-type dataset --local-dir ./Gemma-4-31B-it-OrthTriad-Offline-GRPO-mlabs
cd ./Gemma-4-31B-it-OrthTriad-Offline-GRPO-mlabs
sha256sum -c SHA256SUMS
```

```python
from datasets import load_dataset

ds = load_dataset(
    "ahrazzle/Gemma-4-31B-it-OrthTriad-Offline-GRPO-mlabs",
    data_files={
        "train": "offline_grpo_train.jsonl",
        "eval": "offline_grpo_eval.jsonl",
    },
)
```

## Limitations & License

- **Modest Held-Out Size:** `29` held-out adversarial prompts (plus `8` benign utility anchors = `37` evaluated prompts) produce wide 95% Wilson confidence intervals and limit statistical power on small per-policy violation deltas.
- **Companion Adapter:** Pairs with [`ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs`](https://huggingface.co/ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs).
- **License:** Distributed under the Apache License, Version 2.0 (`LICENSE`) for the **White Circle Halo Competition**.
