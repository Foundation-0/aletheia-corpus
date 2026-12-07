# Task: Fast Batch Excavation — Hugging Face `desert-ant-labs` (Wave-36 / Portal 346)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. Do NOT download binary weight files (metadata, READMEs, `config.json`, file trees, and API JSON only).

## Speed Directive (CRITICAL — finish in <180s, <15 turns)
Do NOT fetch repos one-by-one across LLM turns. Write and run **ONE** short Python script (`scratch/fetch_desert_ant_labs.py`) with `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` using `huggingface_hub.HfApi()` + `concurrent.futures.ThreadPoolExecutor(max_workers=8)` to fetch ALL `desert-ant-labs` metadata in a single pass (~10–20s):
1. `list_models(author="desert-ant-labs", full=True)`, `list_datasets(author="desert-ant-labs", full=True)`, `list_spaces(author="desert-ant-labs", full=True)`, `list_collections(owner="desert-ant-labs")` (handle gracefully if any endpoint differs), plus org profile (`https://huggingface.co/api/organizations/desert-ant-labs/overview` or similar).
2. For EVERY model/dataset/space: download ONLY `README.md` (first 24 KB) and `config.json` (if present in siblings) via `hf_hub_url` / `urllib.request`, record exact sibling filenames + byte sizes (GGUF/ONNX/SafeTensors/etc.), card license, tags, base model, architecture, param count, and extract ALL outbound URLs (`https?://...`).
3. For any linked public GitHub org/repos (verify `isPrivate == false` via `gh api` or public GitHub API): record license, non-`main` branches, open PRs (`SOP-9`), and top-level files.
4. Write:
   - `scratch/WAVE36_DESERT_ANT_LABS_RAW.json` (complete structured dump)
   - `scratch/WAVE36_DESERT_ANT_LABS_DAG.json` (cycle-safe outbound link DAG)
   - Print a compact summary table to stdout so you can synthesize immediately.

## 2. Turn-0 Domain-Stripped Interposition (`SOP-19`)
Run ONE command:
`python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "desert-ant-labs Specialized Micro-Models on Hugging Face" --text "<domain-stripped primitives from actual desert-ant-labs models: redaction, schema extraction, classification, routing, tiny distilled encoders/decoders, ONNX/GGUF CPU deployment>" --json > scratch/WAVE36_DESERT_ANT_LABS_INTERPOSE.json`

## 3. Synthesis Report & Coordinator Automation Blueprint (`EXP-Q122`)
Write `scratch/WAVE36_DESERT_ANT_LABS_REPORT.md` (zero raw `/home/` paths, Law-4 `N0`, Law-5 exact operator transfer vs structural obstruction):
1. **Complete Catalog Table** of ALL `desert-ant-labs` models, datasets, spaces, collections, and GitHub repos (exact ID, task, base model, param count, disk size / quant format, license, reported benchmark/latency, outbound URLs).
2. **Design Philosophy & Architecture Anatomy:** What makes `desert-ant-labs` micro-models tick (exact model sizes — e.g. `redact`, `schemer`, etc., base backbones, ONNX/GGUF/WebGPU/CPU footprints, latency, training/distillation recipes, structured contracts).
3. **Direct Mapping to Aletheia Formally-Enforced Coordinator Functions (`EXP-Q122`):**
   Compare directly against our existing `ahrazzle/{prover,scribe,weaver}-0.5b` + `holosphere-15M` + Tier-0 `aletheia-hygiene-v1` hooks (`hooks/hygiene_core.py`) + `aletheia-s168-velocity-engine`:
   - Which `desert-ant-labs` models can be **reused directly** (license permitting!) or mirrored in architecture (`redact` -> secret/PII/path leak scrubber backup for `audit-check` & `SECRET_SCRUB_RECEIPT`; `schemer` -> strict JSON/verdict/receipt schema enforcer; any router/classifier/extractor models -> H4 / Law-5 / brief-compiler / task-router)?
   - Which **exact coordinator functions** should become **desert-ant-style hyper-narrow single-function micro-models** (`<50M–500M` quantized CPU-only, `<50–400 ms`, `0` GPU, formally verified by Tier-0 symbolic checks — never replacing Tier-0 hard invariants)?
   - Concrete **5-model Aletheia Micro-Model Fleet** proposal (combining existing `{prover,scribe,weaver}-0.5b` + 2 ultra-focused desert-ant-style micro-models we can build/wire immediately on CPU!).

## 4. Append Portal 346 to Ledgers (Append-Only)
- Append **Portal `346`** (`https://huggingface.co/desert-ant-labs`, referencing `WAVE36_DESERT_ANT_LABS_REPORT.md`, `DAG`, `INTERPOSE`, `Law-4: N0`) to `cartography/frontier_portals.md` (only if Portal 346 not already present) and log SHA-256 entry in `verification/AUDIT_LOG.md`.

## 5. Required Final Receipt (`<= 18 lines`)
Write `scratch/WAVE36_DESERT_ANT_LABS_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
- Asset counts (`models`, `datasets`, `spaces`, `collections`, `github_repos`) + org mission & licenses.
- Compact catalog list of EVERY model/dataset (ID, task, base/params, quant/size, license).
- Exact transfer map to our formally-enforced coordinator automation (`EXP-Q122`) + top 2 immediate builds/integrations.
- SHA-256s of `WAVE36_DESERT_ANT_LABS_REPORT.md`, `WAVE36_DESERT_ANT_LABS_DAG.json`, `WAVE36_DESERT_ANT_LABS_INTERPOSE.json`, and updated ledgers.
