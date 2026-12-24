---
license: apache-2.0
task_categories:
  - text-generation
  - text-classification
tags:
  - aletheia
  - scientific-verification
  - lean4
  - formal-verification
  - shortcut-detection
  - adversarial-evaluation
language:
  - en
pretty_name: Aletheia Specialists Strictly Disjoint Train & Eval Datasets
---

<p align="center">
  <a href="https://huggingface.co/datasets/ahrazzle/Aletheia-Specialists-Dataset-mlabs">Dataset</a> |
  <a href="https://huggingface.co/collections/ahrazzle/aletheia-specialists-verified-local-micro-models-6b06db93095bca54db37fd87">Collection</a> |
  <a href="https://github.com/Foundation-0/aletheia">GitHub</a> |
  <a href="https://www.apache.org/licenses/LICENSE-2.0">License</a>
  <br>
  <b>License</b>: <a href="https://www.apache.org/licenses/LICENSE-2.0">Apache 2.0</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Aletheia Specialists — Strictly Disjoint Train & Eval Datasets

Secret-scrubbed, strictly split-disjoint JSONL training and evaluation splits (`847` total rows, `553,151` bytes, `0` local filesystem leaks) used to train and evaluate our matched-budget (`8,798,208` trainable parameters) Beyond-LoRA micro-specialist family:

* [`ahrazzle/Qwen2.5-0.5B-Aletheia-Scribe-LoRA-mlabs`](https://huggingface.co/ahrazzle/Qwen2.5-0.5B-Aletheia-Scribe-LoRA-mlabs) — Structured experiment-outcome synthesizer & scientific verdict reporting (`512`-step periodic spectral-normed DoRA).
* [`ahrazzle/Qwen2.5-0.5B-Aletheia-Weaver-merged-mlabs`](https://huggingface.co/ahrazzle/Qwen2.5-0.5B-Aletheia-Weaver-merged-mlabs) — Disjoint adversarial hypothesis verification & degenerate shortcut/tautology-trap detector (`512`-step spectral-normed DoRA).
* [`ahrazzle/Qwen2.5-0.5B-Aletheia-Prover-LoRA-mlabs`](https://huggingface.co/ahrazzle/Qwen2.5-0.5B-Aletheia-Prover-LoRA-mlabs) — Lean 4 tactic & structural leak-audit detector (`256`-step periodic ReLoRA + DoRA).

## **Dataset Overview & Split Disjointness**

| File | Split Role & Disjointness Guarantee | Rows | Bytes | Verified SHA-256 |
| :--- | :--- | :---: | :---: | :--- |
| `scribe_train.jsonl` | Historical structured run logs (`0` overlap with evaluation corpus) | `200` | `158,751` | `c56143cb097ca3d37b1720aecb46b22addc7f3d9bc8241a0fc6f159cdc95eb94` |
| `scribe_eval.jsonl` | Held-out later verification runs unseen during training | `48` | `38,305` | `7c8cd498876fb71be9a42669418c851ec1df432e788f9515790862ffbd2b1551` |
| `weaver_train.jsonl` | Disjoint verification pairs + `7` shortcut-cheat / tautology templates | `220` | `140,492` | `08c4f26cbf2af88efe3b8400d3d580105b697d23c1900825f8332a4ff4f4e5ee` |
| `weaver_eval.jsonl` | `45` unseen pairs + `15` held-out shortcut/template traps | `60` | `38,656` | `06126f26f265e990c0e668e4577b2228ddb9878767be0adc144f78b944a89043` |
| `prover_train.jsonl` | `120` Lean 4 tactic proofs + `150` static security/audit snippets | `270` | `145,177` | `7b0885fdd3770a99c7fb7c3fb0baab8040ec420377011a95d22a8689a42a320f` |
| `prover_eval_tactics.jsonl` | `24` held-out live-verified Lean 4 theorem tactic goals | `24` | `22,792` | `3f00d2e2e8db177eef789c898eb6cd53521b5de4a5f88798d12a7d3823a9dcfb` |
| `prover_eval_audit.jsonl` | `25` unseen-template `15`-class audit escape snippets | `25` | `8,978` | `675f0725c43a6e37f965b07afcc1992ed8875b2f07610e003359ff6d4c2fb620` |

## **Getting Started**

```python
from datasets import load_dataset

# Load a specific JSONL split directly
scribe_eval = load_dataset(
    "ahrazzle/Aletheia-Specialists-Dataset-mlabs",
    data_files={"eval": "scribe_eval.jsonl"},
)
prover_tactics = load_dataset(
    "ahrazzle/Aletheia-Specialists-Dataset-mlabs",
    data_files={"eval": "prover_eval_tactics.jsonl"},
)
print(scribe_eval["eval"][0])
```

<details>
<summary>Direct SHA-256 Verification via Hugging Face CLI</summary>

```bash
hf download ahrazzle/Aletheia-Specialists-Dataset-mlabs --repo-type dataset --local-dir ./aletheia-datasets
sha256sum ./aletheia-datasets/*.jsonl
```

</details>

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Verification & Audit Harness** | **Aletheia** | Disjoint split enforcement, mutation/shortcut auditing, & secret/path scrubbing | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Formal Theorem Engine** | **HoloEmit** | Lean `4.36.0` verified tactic corpora & kernel invariants | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Reproducible experiment provenance & host hardware isolation | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |

## **Usage, Scope & License**

* **Intended Usage** – Reproducible research evaluation and matched-budget adaptation ablations for scientific synthesis, shortcut-trap detection, and Lean 4 tactic generation.
* **Observed Limitations** – Small focused domain scale (`847` curated rows across `7` splits); not intended as a general pretraining or instruction-tuning corpus.
* **Scrubbing & Safety** – All rows pass automated secret-pattern and local-path hygiene checks with zero personal paths, tokens, or credentials.
* **License** – Apache License 2.0.

## **Citation**

```bibtex
@misc{moissanitelabs2026aletheiaspecialistsdatasets,
  title={Aletheia Specialists Strictly Disjoint Train and Eval Datasets},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/datasets/ahrazzle/Aletheia-Specialists-Dataset-mlabs}}
}
```
