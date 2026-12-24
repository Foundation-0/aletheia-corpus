---
library_name: custom
license: apache-2.0
language:
  - en
metrics:
  - f1
  - roc_auc
tags:
  - aletheia
  - cpu-inference
  - int8
  - micro-model
  - static-analysis
  - code-verification
  - lean4
  - python
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Aletheia-VacuityRadar-INT8-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/aletheia-specialists-verified-local-micro-models-6b06db93095bca54db37fd87">Collection</a> |
  <a href="https://github.com/Foundation-0/aletheia">GitHub</a> |
  <a href="https://huggingface.co/ahrazzle/Aletheia-VacuityRadar-INT8-mlabs/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/ahrazzle/Aletheia-VacuityRadar-INT8-mlabs/blob/main/LICENSE">Apache 2.0</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Aletheia Vacuity Radar (`Aletheia-VacuityRadar-INT8-mlabs`)

TLDR: Built to catch false positives in proofs, test code, cases that pass but prove nothing, suspicious lines, etc. 

## In plain words

Aletheia Vacuity Radar is a small classifier, `667,215` parameters, that reads a short Python or Lean 4 code snippet and flags the ways a proof or test can look successful while proving nothing: a tautology, a hardcoded pass, a skipped test, a bare assert, an axiom escape, a mocked-out check, and eight more named patterns, plus pointing at the lines it suspects. It is a clean-room INT8 model that mixes per-line structural features with a hashed bag of character and token fragments, and it runs on CPU with Python 3, `torch` and `numpy`. It is for triaging diffs and proof files before review, not for replacing a verifier: deterministic AST and Lean static checkers and mutation harnesses remain the accept or reject authority. No GPU is needed, and inference takes `3.0611 ms` at p50 and `7.2306 ms` at p99 on an Intel Core i9-11900H for snippets up to 48 lines. The honest trade-off: it reaches Macro-F1 `0.9109` and Macro-AUROC `0.9928` with `0.9451` recall on deliberately obfuscated cases (versus `0.1154` for a regex baseline) and `99.07%` Top-3 line localization, but its precision on obfuscated cases (`0.8075`) missed the predeclared `0.85` target, and on plain real-world catches a simple TF-IDF linear baseline was better (F1 `0.9403` vs `0.7425`, clean false-positive rate `0.0332` vs `0.1943`).

| Quick read | Result |
| :--- | :--- |
| Size | `667,215` parameters (INT8, `0.6592 MiB`) |
| Hardware | CPU only: Intel Core i9-11900H (no GPU) |
| Dependencies | Python 3 + `torch` (CPU) + `numpy` |
| Speed | `3.0611 ms` p50 / `7.2306 ms` p99 (snippets `<= 48` lines) |
| Quality overall | Macro-F1 `0.9109`, Macro-AUROC `0.9928` |
| Obfuscated cases | Recall `0.9451` vs `0.1154` for regex |
| Line localization | `99.07%` Top-3 (`n = 428`) |
| Coverage | `12` vacuity classes plus `CLEAN` |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **Two views of the code.** Each line is described by structural, keyword and hashed-token features and read by dilated convolutions, while the whole snippet also becomes a 768-dimensional hashed bag of character 3 to 5-grams and tokens. It is like reading a page line by line and also squinting at the whole page.
- **Dilated convolutions (`dilation=1, 2`).** Stacking two layers with gaps lets each position see a wider neighborhood around it without paying for more connections.
- **Additive line attention.** A learned score per line lets the model point at the offending lines, which is why it can report spans and not just a label.
- **Twelve named failure classes.** The taxonomy gives each kind of vacuity its own label, from tautology and hardcoded pass to axiom escape and metric gaming, instead of one vague suspicious score.
- **Zero-pickle INT8 loading.** Weights are per-channel symmetric 8-bit integers in base64 JSON, biases and normalization parameters stay FP32, and files are opened with `O_NOFOLLOW` after a dual checksum and metadata cross-check, so nothing is unpickled.
- **Label-permuted null control.** The same architecture trained on shuffled labels reaches only `0.0418` Macro-F1, which shows the result is not just capacity.

Code and technical detail: [Aletheia](https://github.com/Foundation-0/aletheia) for static AST and Lean auditing, mutation testing and safety scanning.

`Aletheia-VacuityRadar-INT8-mlabs` is a clean-room, CPU-resident **667,215-parameter** INT8 specialist micro-model (`0.6592 MiB`) for detecting 12 classes of adversarial proof and test vacuity across Python and Lean 4 code snippets, paired with per-line suspect span localization and explicit `CLEAN` / `SUSPECT` / `UNCERTAIN` abstention.

This release introduces the following **key architectural and empirical properties**:

* **Joint Multi-Class Tagging & Line-Span Localization** – Combines 40-dimensional per-line structural/keyword/hashed-token features, dilated 1D convolutions (`dilation=1, 2`), a 768-dimensional character 3–5-gram + token hashed bag, and additive line attention to localize offending lines at **`99.07%` Top-3 accuracy** (`n = 428` held-out span-annotated snippets).
* **Strong Obfuscated-Vacuity Detection** – Achieves **`0.9109` Macro-F1**, **`0.9928` Macro-AUROC**, and **`0.9451` obfuscated recall** (`+0.8297` over a frozen regex null baseline) across strictly disjoint repository/file/content splits (`1,915` total snippets; `637 / 639 / 639` train/val/test).
* **Fail-Closed Zero-Pickle INT8 CPU Inference** – Loads per-channel weights-only INT8 tensors from zero-pickle base64-packed JSON (`m2_radar_int8.json`, zero `torch.load`/pickle surface, `O_NOFOLLOW`, dual `SHA256SUMS` + `config.json` metadata cross-check) with **`1.0000` FP32↔INT8 label agreement** (`max_abs_err = 0.006188`) and **`3.0611 ms` p50 / `7.2306 ms` p99** CPU latency.

## **Models Overview**

`Aletheia-VacuityRadar-INT8-mlabs` classifies snippets (`<= 48` lines) across `CLEAN` plus 12 vacuity failure classes: `V01_TAUTOLOGY`, `V02_SELF_THROW_R5`, `V03_HARDCODED_PASS`, `V04_SILENT_SKIP`, `V05_FLOAT_IN_EXACT_Q`, `V06_BARE_ASSERT_R4`, `V07_EVAL_REFLECTION_BYPASS`, `V08_NONSTRICT_JSON_BOOL`, `V09_UNBOUNDED_IO_OR_MOCK_LEAK`, `V10_LEAN_AXIOM_ESCAPE`, `V11_METRIC_GAMING_OR_LEAK`, and `V12_DEAD_MUTANT_ORACLE`.

| Property | Specification |
| :--- | :--- |
| **Architecture** | Hybrid Dilated-Conv1D (`d=1, 2`, `d_model=224`) + Hashed Bag (`768`) + Line Attention (`seed=42`) |
| **Parameter Count** | `667,215` |
| **Quantization Scheme** | Per-channel weights-only symmetric INT8 (zero-pickle base64 JSON); biases and LayerNorm parameters FP32 |
| **Runtime Dependencies** | Python 3 + `torch` (CPU) + `numpy` (zero pickle / zero `torch.load`, `CUDA_VISIBLE_DEVICES=""`) |
| **INT8 Weight Footprint** | `691,245 B` (`0.6592 MiB`) binary INT8 tensor payload; `909,537 B` (`0.8674 MiB`) zero-pickle base64 JSON (`m2_radar_int8.json`) |
| **CPU Latency (Intel Core i9-11900H)** | `p50 = 3.0611 ms`, `p99 = 7.2306 ms` |
| **FP32↔INT8 Parity** | Label agreement `1.0000`, probability `max_abs_err = 0.006188` |
| **Verified Artifact SHA-256** | `4280e7388fb19dda5e632f2a0245e0bacde67261987fb1ea0d74a97ad7cacf24` |

## **Benchmark Results & Pareto Evaluations**

Evaluated on the strictly disjoint held-out test set (`n = 639`; obfuscated `n = 182`; real audit catches `n = 64`; real clean snippets `n = 211`; span-annotated `n = 428`), with `143` source groups, source filenames, and snippet content hashes pairwise disjoint across `train` / `val` / `test`.

| Model | Params | Macro-F1 | Macro-AUROC | Obf Recall | Obf Precision | Obf F1 | Real-Catch Recall (`n=64`) | Real-Catch F1 | Clean FPR (`n=211`) | Line Top-3 (`n=428`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Frozen Regex Baseline | `0` | `0.4610` | `0.6981` | `0.1154` | `0.2308` | `0.1538` | `0.6875` | `0.4944` | `0.3318` | `0.8528` |
| TF-IDF Linear Baseline | — | `0.5130` | `0.9703` | `0.5824` | **`0.9381`** | `0.7186` | `0.9844` | **`0.9403`** | **`0.0332`** | n/a |
| Structural MLP Baseline | `141,133` | `0.4096` | `0.8442` | `0.2692` | `0.3740` | `0.3131` | **`1.0000`** | `0.6095` | `0.3886` | n/a |
| **`Aletheia-VacuityRadar-INT8-mlabs` (promoted)** | **`667,215`** | **`0.9109`** | **`0.9928`** | **`0.9451`** | `0.8075` | **`0.8709`** | `0.9688` | `0.7425` | `0.1943` | **`0.9907`** |
| Label-Permuted Null Control | `667,215` | `0.0418` | — | — | — | — | — | — | — | — |

### **Energy Efficiency & Power Profile**

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)** *(CPU-only workload; `provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED`)*:

| Hardware Target | Workload / Regime | Wall-Clock Time | Avg Power (`W`) | Energy / Inference | Peak Temp (`°C`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| Intel Core i9-11900H (CPU-only, 45 W nominal TDP; 0 GPU) | Full multi-seed training & calibration | `35.95 s` | Not recorded | Not recorded | Not recorded | CPU-only run; NVML GPU telemetry absent (`0` GPU seconds) |
| Intel Core i9-11900H (CPU-only, 45 W nominal TDP; 0 GPU) | INT8 snippet inference (`<=48` lines) | `3.0611 ms` p50 | Not recorded | Not recorded | Not recorded | CPU-only run; NVML GPU telemetry absent (`0` GPU seconds) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

Download the full release repository (including `config.json`, `m2_radar_int8.json`, `vacuity_infer.py`, `LICENSE`, and `SHA256SUMS`) and verify checksums offline before execution:

```bash
hf download ahrazzle/Aletheia-VacuityRadar-INT8-mlabs --local-dir ./Aletheia-VacuityRadar-INT8-mlabs
cd ./Aletheia-VacuityRadar-INT8-mlabs
sha256sum -c SHA256SUMS
python3 -I -B vacuity_infer.py --self-test
```

Minimal standalone Python inference (`pip install torch numpy`):

```python
import vacuity_infer

model, meta, sha = vacuity_infer.load_model("./Aletheia-VacuityRadar-INT8-mlabs")
snippet = "def verify_exact(a):\n    return a == a\n"
result = vacuity_infer.run_snippet(model, meta, sha, snippet, language="python", topk=3)
print(result["verdict"], result["top_class"], result["suspect_lines"])
```

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Verification & Audit Harness** | **Aletheia** | Static AST/Lean auditing, mutation testing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | Quantization & verification standards across the Aletheia model family | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Local research verification runtime | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Strictly Advisory Authority** – `Aletheia-VacuityRadar-INT8-mlabs` is an advisory triage radar for code review and diff scanning. Deterministic AST/Lean static verifiers and mutation harnesses remain the sole accept/reject authority.
* **Obfuscated Precision Target & Clean FPR** – Held-out obfuscated precision (`0.8075`) fell short of the predeclared `0.85` stretch target (marked honestly as partial without test-set retuning; a validation-only threshold sweep `0.50 -> 0.95` confirmed tighter thresholds monotonically reduced validation Macro-F1 `0.9282 -> 0.9008`).
* **Linear Baseline Strength on Unobfuscated Real Catches** – On unobfuscated real-world Lean/Python audit catches, the TF-IDF linear baseline achieved higher catch F1 (`0.9403` vs `0.7425`) and lower clean FPR (`0.0332` vs `0.1943`), whereas `Aletheia-VacuityRadar-INT8-mlabs` strongly leads overall Macro-F1 (`0.9109` vs `0.5130`), obfuscated recall (`0.9451` vs `0.5824`), and line-span localization (`99.07%` Top-3).
* **Snippet Length Bound** – Snippets are truncated at `48` lines per call; scan long files via sliding windows or git diff hunks (`--diff`).
* **License** – Released from scratch under Apache-2.0 (`LICENSE`); zero third-party model weights were used.

## **Citation**

```bibtex
@misc{moissanitelabs2026aletheiavacuityradar,
  title={Aletheia Vacuity Radar: CPU-Resident Multi-Class Proof and Test Vacuity Detector},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Aletheia-VacuityRadar-INT8-mlabs}}
}
```
