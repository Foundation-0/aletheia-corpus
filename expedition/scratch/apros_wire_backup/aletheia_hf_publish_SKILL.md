---
name: aletheia-hf-publish
description: >-
  Publish verified quantized, fine-tuned, or newly designed models and datasets
  to public Hugging Face under namespace ahrazzle/... following Aletheia SOP-13.
  Use whenever exporting, staging, auditing, or uploading any model checkpoint,
  quantized LLM (siliquant-hf-v1 or SphereMap), specialist micro-model, newly
  designed architecture, or companion dataset to Hugging Face Hub.
---

# Aletheia Hugging Face Publishing (`SOP-13`)

Standard repeatable runbook for publishing every verified quantized, fine-tuned, or newly designed model (and its strictly disjoint datasets) to public Hugging Face under **`ahrazzle/...`** — without rediscovering paths, CLI quirks, licenses, or pre-upload gates from scratch.

## 1. Ground-Truth Local Paths, Identity & CLI Quirks

- **HF Account & Public Namespace:** `ahrazzle` (`orgs=M-Labs`). Verify with `hf auth whoami`.
- **Canonical Staging Root (ALWAYS Outside `expedition/`):** **`$HOME/hf-releases/`**
  - Quantized exports: `$HOME/hf-releases/<ModelName>-<Recipe>-<bpw>/`
  - Specialists / custom families: `$HOME/hf-releases/<family>/<model-name>/`
  - **Hard Invariant:** `WEIGHTS=0` inside `$HOME/Projects/expedition/` (never place `.safetensors`, `.slqi`, `.slqw`, `.slhs`, `.slgb`, `.bin`, `.gguf`, or `.pt` inside `expedition/`).
- **Exact `hf` CLI Commands (Avoid `404` / `400` Pitfalls!):**
  - List published models: `hf models list --author ahrazzle --limit 50` *(do **NOT** run `hf repos list --namespace ahrazzle`, which returns HTTP `404`!)*
  - List published datasets: `hf datasets list --author ahrazzle --limit 50`
  - List collections: `hf collections list --owner ahrazzle --limit 20`
  - Inspect collection items: `hf collections info <slug> --format json`
  - Create collection: `hf collections create "<title>" --namespace ahrazzle --description "<=150 chars MAX>" --exists-ok --format json` *(HF API hard-rejects `--description > 150` chars!)*
- **Active Public Collections (`ahrazzle`):**
  - **SiliQuant Flagships:** `ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008` *(active flagship lineup: `Silqing` / `Silqing-2.0`, `SiliGemma` / `SiliGemma-3.0`, `SiliQwen` / `SiliQwen-3.0`, `SiliSphere` / `SiliSphere-2.0`)*
  - **Quantized LLMs:** `ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768`
  - **Local Specialists:** `ahrazzle/aletheia-specialists-verified-local-micro-models-6b06db93095bca54db37fd87`
  - **Frontier Geometric Architectures:** `ahrazzle/aletheia-frontier-architectures-geometric-models-6b0780934b8ce0469f85e9b2`

## 2. Mandatory Upstream License Inheritance (Fail-Closed)

Never relabel a restricted upstream base model as `apache-2.0`. Whenever `base_model:` is declared in `README.md` YAML frontmatter for a model, `NOTICE_UPSTREAM_LICENSE.txt` MUST be present and non-empty in the staging directory (enforced fail-closed by `publish_hf_artifact.sh`):

| Upstream Base Model | Required HF YAML Frontmatter |
| :--- | :--- |
| `HuggingFaceTB/SmolLM2-360M` | `license: apache-2.0` + `license_link: https://huggingface.co/HuggingFaceTB/SmolLM2-360M/blob/main/LICENSE` (+ `NOTICE_UPSTREAM_LICENSE.txt`) |
| `Qwen/Qwen2.5-0.5B` | `license: apache-2.0` + `license_link: https://huggingface.co/Qwen/Qwen2.5-0.5B/blob/main/LICENSE` (+ `NOTICE_UPSTREAM_LICENSE.txt`) |
| `Qwen/Qwen2.5-1.5B` | `license: apache-2.0` + `license_link: https://huggingface.co/Qwen/Qwen2.5-1.5B/blob/main/LICENSE` (+ `NOTICE_UPSTREAM_LICENSE.txt`) |
| `Qwen/Qwen2.5-1.5B-Instruct` | `license: apache-2.0` + `license_link: https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct/blob/main/LICENSE` (+ `NOTICE_UPSTREAM_LICENSE.txt`) |
| `Qwen/Qwen2.5-3B` | `license: other`, `license_name: qwen-research`, `license_link: https://huggingface.co/Qwen/Qwen2.5-3B/blob/main/LICENSE` (+ `NOTICE_UPSTREAM_LICENSE.txt`) |
| `google/gemma-4-E2B-it` | `license: apache-2.0` + `license_link: https://ai.google.dev/gemma/docs/gemma_4_license` (with `LICENSE` & `NOTICE_UPSTREAM_LICENSE.txt`) |
| `google/gemma-4-E4B-it` | `license: apache-2.0` + `license_link: https://ai.google.dev/gemma/docs/gemma_4_license` (with `LICENSE` & `NOTICE_UPSTREAM_LICENSE.txt`) |
| `thinkingmachines/Inkling-2-Mini` | `license: apache-2.0` + `license_link: https://huggingface.co/thinkingmachines/Inkling-2-Mini/blob/main/LICENSE` (+ `LICENSE` & `NOTICE_UPSTREAM_LICENSE.txt`) |
| From-scratch original architectures (`HoloSphere`) | `license: apache-2.0` (unless trained on non-Apache data) |

## 3. Canonical Research Model Card Template & Standard Telemetry Rules

All public Hugging Face `README.md` cards MUST follow [references/RESEARCH_MODEL_CARD_TEMPLATE.md](./references/RESEARCH_MODEL_CARD_TEMPLATE.md) (see [references/MODEL_CARD_TEMPLATES.md](./references/MODEL_CARD_TEMPLATES.md) for compact reference summaries):

1. **Google `gemma-4` Editorial Hierarchy + Full Research Depth:** Clean YAML frontmatter, centered link/badge bar, crisp overview bullets, specification & Pareto tables, Quickstart + collapsible `<details>` verification/kernel blocks, and honest scope/limitations. Keep every deep mathematical and systems detail (`A_16 Block-H4`, `Had.16.3`, SECDED, `0`-ULP reductions, `bos=2` grounding, `0 B`-KV loop $\hat{\rho}$, confidence intervals, SHA-256 digests).
2. **Zero Internal Expedition/Swarm Jargon (`0` Leaks Across All Text/JSON/MD/Scripts):** Strip all internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `Wave-*`, `Pass #*`, `Portal *`, `CLAIMS-RULING`, `#3xxx/#4xxx/#5xxx` board references, worker/CLI/vendor names, and internal `expedition/track-*` paths) from public HF `README.md`, JSON receipts, docs, and scripts so every artifact reads cleanly as self-contained scientific documentation.
3. **Mandatory Energy Efficiency & Power Profile (`SOP-13` + `CLAIMS-RULING F(c)` Alignment):**
   - Every flagship verification run MUST log live `100 Hz` NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `gpu_temp_c`, `throttle_mask`, `unknown_bits`) inside its machine-readable JSON receipt tagged `"energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED"`.
   - **Never fabricate values** for runs lacking NVML measurements — mark missing fields explicitly as `Not recorded (NVML telemetry absent)`.
   - **Public GitHub `README.md` / PR Bodies (`CLAIMS-RULING F(c)`):** Do NOT publish uncontrolled laptop `W`, `J/tok`, `tok/J`, or `Wh` columns as verified efficiency claims in public GitHub `README.md` files or PR bodies until a controlled thermal/power rerun exists.
   - **Public HF Model Cards (`SOP-13`):** Retain the mandatory **`### Energy Efficiency & Power Profile`** subsection strictly labeled **`Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)`** (or `Pending Controlled Rerun — see machine-readable receipt`) — never framed as verified controlled power efficiency in public headline tables — and **always include verbatim:** *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*
   - **Active Flagship Coverage:** Enforced across all flagship families (`Silqing` / `Silqing-2.0`, `SiliGemma` `E2B` & `E4B` `.slgb v4`, `SiliQwen` / `SiliQwen-3.0`, `SiliSphere` / `SiliSphere-2.0`).

## 4. Two Standard Staging Workflows

### 4.0 Mandatory Root `config.json` & `trackDownloads: true` Checklist (`silqing#4`)

Hugging Face Hub activates download tracking (`trackDownloads: true`) for `library_name: custom-cuda` and bare-metal binary repos **only** when a valid root `config.json` exists and is fetched, and Hub never backfills downloads from before `config.json` was added:

1. **Path A (`transformers` / `siliquant-hf-v1` via `export_siliquant_hf.py`):** `export_siliquant_hf.py` emits root `config.json` automatically. Verify it parses cleanly with non-empty `model_type` or `architectures` before generating checksums.
2. **Path B (`custom-cuda` bare-metal `.slqi` / `.slgb` / `.slqw` / `.slhs`):** Copy or derive a valid root `config.json` from the upstream base model (e.g., `thinkingmachines/Inkling-2-Mini`, `google/gemma-4-E2B-it`, `google/gemma-4-E4B-it` with `siligemma_format` / `siligemma_slgb_file` / `siligemma_requires_explicit_bos_token_id: 2`, `Qwen/Qwen2.5-1.5B-Instruct`, or from-scratch `HoloSphere` schema) **inside the staging directory BEFORE computing `SHA256SUMS` and `*_verification_receipt.json["file_sha256"]`**.
3. **Complete `SHA256SUMS` Coverage:** Ensure `SHA256SUMS` includes `config.json`, `README.md`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt` (when `base_model:` is declared), all weights/binaries (`.safetensors`, `.slqi`, `.slqw`, `.slhs`, `.slgb`), tokenizer files, scripts, and receipts (except an outer-seal receipt whose verified `file_sha256["SHA256SUMS"]` seals `SHA256SUMS`).
4. **README Fetch Discipline:** Ensure `README.md` Getting Started pulls the full repo (`hf download ahrazzle/<repo> --local-dir ./<repo>` or `snapshot_download`) or explicitly fetches `config.json` alongside binaries so user pulls increment Hub download counts.
5. **Post-Upload Verification:** Confirm live `/api/models/<repo>` (and `hf models info`) returns non-empty `config` + `"config.json"` in `siblings`, and confirm `https://huggingface.co/<repo>` reports `trackDownloads: true` with no `"Downloads are not tracked"` banner.

### Path A — Quantized LLMs (`siliquant-hf-v1` / `SphereMap` / Lattice Exports)
1. Export to `$HOME/hf-releases/<RepoName>/` with `$HOME/Projects/expedition/track-s74-siliquant-hf-publisher/export_siliquant_hf.py` (enforces upstream license inheritance, root `config.json`, `0` syndrome errors & `0.0` round-trip diff, bundles `modeling_siliquant.py`/`configuration_siliquant.py`/`siliquant_dequant.py`/`kernels/`, and signs `siliquant_verification_receipt.json`).
2. Format `README.md` strictly per [references/RESEARCH_MODEL_CARD_TEMPLATE.md](./references/RESEARCH_MODEL_CARD_TEMPLATE.md), update `SHA256SUMS` + `siliquant_verification_receipt.json["file_sha256"]` atomically (covering `config.json`), and verify integrity (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for any `transformers`/`safetensors`/`torch`/`huggingface_hub` CPU/GPU check — bare `/usr/bin/python3` lacks those packages; `python3 -B $HOME/hf-releases/<RepoName>/siliquant_dequant.py verify $HOME/hf-releases/<RepoName>` for stdlib receipt verification).
3. Publish with `scripts/publish_hf_artifact.sh` to the target collection.

### Path B — Bare-Metal Engines (`.slqi`/`.slgb`/`.slqw`/`.slhs`), Specialists, New Architectures, & Datasets
1. Stage weights/files cleanly under `$HOME/hf-releases/<family>/<artifact-name>/` (`config.json`, `generation_config.json`, tokenizer files, weights `model.safetensors` or `.slqi`/`.slgb`/`.slqw`/`.slhs`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt` when `base_model:` is declared, provenance JSON receipt such as `foundry_card.json` or `verification_receipt.json`, and `SHA256SUMS`).
2. Write `README.md` strictly per [references/RESEARCH_MODEL_CARD_TEMPLATE.md](./references/RESEARCH_MODEL_CARD_TEMPLATE.md):
   - Valid YAML frontmatter (`license`, `base_model` or `task_categories`, `library_name`, `pipeline_tag`, `tags`).
   - Verified held-out metrics, **Energy Efficiency & Power Profile** (`UNCONTROLLED_LAPTOP_NOT_CLAIMED` + verbatim disclaimer), exact checkpoint SHA-256, full-repo `hf download ahrazzle/<repo> --local-dir ...` quickstart, honest scope & failure-mode disclosures, and **Custom Infrastructure Stack & Source Repositories** linking only verified public (`isPrivate == false`) GitHub repositories.
3. Publish with `scripts/publish_hf_artifact.sh`.

## 5. One-Command Fail-Closed Publish Helper (`scripts/publish_hf_artifact.sh`)

Always publish via `$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh` — it runs all mandatory pre-upload gates (`hf auth whoami`, `$HOME/hf-releases/` staging-root check, `GATE_ROOT_CONFIG` strict root `config.json` + JSON schema check for `--type model`, `GATE_LICENSE` YAML frontmatter / `Qwen2.5-3B` / `gemma-4` / `NOTICE_UPSTREAM_LICENSE.txt` checks, `GATE_README_FETCH` full-repo or `config.json` download verification, `GATE_NO_PYCACHE` refusal, `GATE_LEAK_SCAN` secret & local-path scan excluding binary weight blobs `*.safetensors`/`*.slgb`/`*.slqi`/`*.slqw`/`*.slhs`, `GATE_INTERNAL_IDS` scan across all text/JSON/MD/scripts, `GATE_SHA256SUMS` + `GATE_SHA256SUMS_COMPLETE` coverage check, and optional `--sha256` verification), creates/updates the public repo, uploads, registers in the target collection, and runs `LIVE_CHECK` verifying `private=False`, Hub `config`, `config.json` sibling, and live `trackDownloads=True`:

```bash
$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh \
  --type model \
  --repo ahrazzle/<repo-name> \
  --dir $HOME/hf-releases/<path> \
  --message "Upload verified <model> (<key metric>, <license>)" \
  --sha256 <expected_safetensors_sha256> \
  --collection <collection_slug> \
  --note "Short collection summary note"
```

Flags:
- `--type model|dataset` (required)
- `--repo ahrazzle/<name>` (required; warn if not under `ahrazzle/`)
- `--dir $HOME/hf-releases/...` (required; refuses paths inside `expedition/`)
- `--message "..."` (required commit message)
- `--sha256 <64-hex>` (optional; verifies `model.safetensors` SHA-256 before upload)
- `--collection <slug>` & `--note "..."` (optional; adds item to HF collection with `--exists-ok`)
- `--dry-run` (runs all local verification gates without creating or uploading)
- `--allow-missing-root-config` (optional explicit override for `GATE_ROOT_CONFIG`; default is strictly required fail-closed)

## 6. Post-Upload Validation & Ledger Logging

After upload finishes:
1. Confirm live visibility (`private: False`), non-empty `config`, `"config.json"` in `siblings`, and `trackDownloads: true` via `hf models info ahrazzle/<name> --format json` and `https://huggingface.co/ahrazzle/<name>` (or `hf datasets info ahrazzle/<name>` for datasets).
2. Confirm `0` internal expedition/swarm IDs in the live Hub `README.md` and JSON receipts, complete `SHA256SUMS`, and synchronized receipt manifests.
3. Record the live Hugging Face URL, commit hash, artifact SHA-256, and collection slug in `EXPEDITION_LIVING_LEDGER.md` (and `verification/AUDIT_LOG.md` when paired with an audit) — never commit weight blobs into `expedition/` or `aletheia-corpus`.
