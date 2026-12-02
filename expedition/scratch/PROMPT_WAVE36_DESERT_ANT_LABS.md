# Task: Wave-36 Full Portal Excavation — Hugging Face `desert-ant-labs` (SOP-9, SOP-10, SOP-18, SOP-19)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. Do NOT download large binary model weights (metadata, READMEs, `config.json`, small JSON/Python/code files, and API queries only; no CAPTCHA bypass).

## 1. Symmetric Hugging Face Enumeration (`desert-ant-labs`, SOP-18)
Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `huggingface_hub.HfApi()` (or `hf` CLI / public HF REST API `https://huggingface.co/api/...`) to enumerate ALL public assets under `desert-ant-labs`:
- ALL **models** (`list_models(author="desert-ant-labs")`)
- ALL **datasets** (`list_datasets(author="desert-ant-labs")`)
- ALL **spaces** (`list_spaces(author="desert-ant-labs")`)
- ALL **collections** (`list_collections(owner="desert-ant-labs")`)
- Organization profile / bio / website / GitHub handle / team members (public only).
For EVERY model, dataset, and space found, fetch and inspect:
- `README.md` (model/dataset card), `config.json` (if present), file tree (`list_repo_tree` / `siblings` + byte sizes), license, base model, parameter count, architecture, quantization/runtime (GGUF/ONNX/MLX/SafeTensors/PyTorch), training method/data, eval metrics, and ALL outbound URLs.

## 2. Recursive Nested-Link Excavation & GitHub Portfolio (`SOP-9`, `SOP-10`, `SOP-18`)
- Follow ALL public outbound links (`depth 1 -> 2`, cycle-safe): website, GitHub org/repos, papers/arXiv/blogs, related HF orgs/authors.
- For any linked public GitHub repo (`isPrivate == false` verified via `gh api` or GitHub REST API): check license (`NO LICENSE` vs MIT/Apache-2.0/etc.), enumerate ALL non-`main` branches and open PRs vs `main` (`SOP-9`), and inspect core architecture/training/inference scripts.
- Save the complete cycle-safe link DAG to `scratch/WAVE36_DESERT_ANT_LABS_DAG.json`.

## 3. Turn-0 Domain-Stripped Interposition (`SOP-19`)
- Strip domain nouns from what `desert-ant-labs` actually builds into raw mathematical/systems primitives (e.g., task-specific distillation, small-model routing/classification/structured extraction, grammar/schema-constrained decoding, neuro-symbolic verifier gating, CPU-latency/RAM bounds) and run:
  `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "desert-ant-labs Specialized Micro-Models on Hugging Face" --text "<domain-stripped primitives extracted from actual HF cards & code>" --json`
- Save raw JSON output to `scratch/WAVE36_DESERT_ANT_LABS_INTERPOSE.json`.

## 4. Technical Report & Direct Transfer Blueprint to Coordinator Automation (`EXP-Q122`)
Write `scratch/WAVE36_DESERT_ANT_LABS_REPORT.md` (strictly zero raw `/home/` paths, Law-4 `N0/N1` honesty, Law-5 exact operator transfer vs structural obstruction):
1. Complete catalog table of `desert-ant-labs` models, datasets, spaces, collections, and GitHub repos (exact IDs, params, arch, size, license, task, reported benchmarks, verification caveats).
2. Exact engineering anatomy: how `desert-ant-labs` designs, trains/distills, quantizes, and deploys its micro-models (base models, synthetic/real data recipes, structured output / grammar / constrained decoding, latency/RAM footprint).
3. Direct transfer map to our **Formally-Enforced Coordinator Automation (`EXP-Q122`)** alongside `aletheia-prover` & `aletheia-hygiene-v1` (Tier-0 formal gates + Tier-1 existing specialists + Tier-2 `desert-ant-labs`-style coordinator micro-models): exact operator transfers, exact structural obstructions, license compatibility, and the #1 highest-leverage micro-model we should either reuse directly or train/distill first on our own `5,580+` board + `AUDIT_LOG.md` corpus.

## 5. Required Final Receipt (`<= 18 lines`)
Write `scratch/WAVE36_DESERT_ANT_LABS_RECEIPT.md` (`<= 18 lines`, terse, zero bloat) containing:
- Exact asset counts (`models`, `datasets`, `spaces`, `collections`, `github_repos`) + org mission & licenses.
- Concise catalog summary (top models/datasets: name, base/params, task, license, size).
- Direct applicability to our formally-enforced coordinator automation (`EXP-Q122`) + #1 recommended immediate action (reuse existing `desert-ant-labs` model vs train our own recipe).
- SHA-256 checksums of `WAVE36_DESERT_ANT_LABS_REPORT.md`, `WAVE36_DESERT_ANT_LABS_DAG.json`, and `WAVE36_DESERT_ANT_LABS_INTERPOSE.json`.
