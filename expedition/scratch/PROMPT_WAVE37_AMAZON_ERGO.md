# Task: Wave-37 Full Portal Excavation — Amazon Ergo (`Amazon-FMR/amazon-ergo` + `aws.amazon.com/products/ergo/`)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
**STRICT HARDWARE GUARD:** CPU-only, **ZERO large weight downloads** (metadata, `README.md`, `config.json`, `modeling_*.py` / custom Python architecture files, `tokenizer_config.json`, web/tech-report HTML/text, and GitHub repo metadata/code ONLY; zero CAPTCHA bypass). Zero raw `/home/` paths.

## Speed Directive (CRITICAL — finish in <240s, <=14 turns!)
Write and run **ONE** parallel Python fetch script (`scratch/fetch_amazon_ergo.py`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` using `huggingface_hub.HfApi()` + `urllib.request` + `concurrent.futures.ThreadPoolExecutor(max_workers=8)`:
1. Fetch HF collection `Amazon-FMR/amazon-ergo` (`https://huggingface.co/api/collections/Amazon-FMR/amazon-ergo` or `HfApi.get_collection`) AND enumerate ALL public assets under org `Amazon-FMR` (`list_models`, `list_datasets`, `list_spaces`, `list_collections` — `SOP-18`).
2. For EVERY model/dataset/space in `Amazon-FMR/amazon-ergo` (and notable siblings in `Amazon-FMR`): download ONLY small text/code files (`README.md` up to 48 KB, `config.json`, `generation_config.json`, `tokenizer_config.json`, `*.py` custom architecture files like `modeling_*.py` / `configuration_*.py`, `LICENSE*`) + record exact sibling filenames, parameter counts, tensor shards, and total byte sizes!
3. Fetch `https://aws.amazon.com/products/ergo/` (clean text extraction via stdlib `html.parser`) AND follow ALL public outbound links (`depth 1 -> 2`, cycle-safe: tech report / arXiv / blog / GitHub repos — verify `isPrivate == false`, license, non-`main` branches, open PRs `SOP-9`!).
4. Dump structured JSON to `scratch/WAVE37_AMAZON_ERGO_RAW.json` & cycle-safe link DAG to `scratch/WAVE37_AMAZON_ERGO_DAG.json`, printing a compact architecture & model-lineup summary to stdout!

## 2. Turn-0 Domain-Stripped Interposition (`SOP-19`) & `Bayt al-Ḥikma` Check (`SOP-16`)
Strip domain nouns from `Amazon-Ergo`'s actual discovered architectural innovations into raw mathematical/systems primitives and run:
`python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "Amazon-FMR Amazon Ergo Open-Weight Architecture" --text "<domain-stripped exact architectural primitives from config.json, modeling_*.py, and tech report>" --json > scratch/WAVE37_AMAZON_ERGO_INTERPOSE.json`

## 3. Deep Architectural Anatomy & Scale-Down / Quantization Transfer Report (`scratch/WAVE37_AMAZON_ERGO_REPORT.md`)
Write a rigorous, Law-4 (`N0` prior-art honest!) / Law-5 (exact mathematical operator transfer vs structural obstruction) report covering:
1. **Complete Model Lineup & Licensing Table:** Every model/dataset/repo in `Amazon-FMR/amazon-ergo` (total params, active params if MoE, context length, vocab size, license exact terms, weight format/size, reported benchmarks, exact HuggingFace commit SHAs).
2. **Exact Architectural Anatomy (from `config.json` + `modeling_*.py` + tech report — ZERO guessing!):**
   - Attention & Sequence Mixing (GQA/MLA/hybrid linear-attention/sliding-window/RoPE/YaRN/QK-norm/value-residual/etc.)
   - FFN / MoE Routing (num experts, top-k, shared experts, router aux-loss/bias balancing, fine-grained expert sizing, activation function, SwiGLU/ReLU²/etc.)
   - Normalization, Residual Geometry, Embeddings/Tying, Vocab Size, Multi-Token Prediction (MTP) / Speculative Heads, Training/Post-Training/RL/Distillation recipe, & Native Precision (FP8/BF16/NVFP4/MXFP4!).
3. **What Transfers Directly to OUR Hardware & Research Pillars (`Law 5` + `SOP-22` Forward Unlocks):**
   - **Pillar A (`EXP-Q121` / SiliQuant / `8 GiB` RTX 3080 Consumer-GPU Inference):** Exact analysis of whether ANY smaller Ergo variant (or distilled student / extreme `1.5–2 bpw` + hybrid hot-expert offload) fits `8 GiB` VRAM + `31 GiB` RAM, AND which Ergo architectural choices (e.g., KV compression, shared-expert routing, FP8/quant-friendly norms, vocab ratio) transfer directly to our SiliQuant / `Weft` / `SiliKernels` stack!
   - **Pillar B (`EXP-Q122` / `Track S254` Micro-Model Fleet `M1..M6` & `holosphere-15M`):** Which exact mathematical operators from `Amazon-Ergo` scale *down* cleanly into tiny `<1M–25M` CPU-resident micro-models (`aletheia-*`) vs where scale creates a real structural obstruction!
   - **Pillar C (Upstream / Verification Opportunities `SOP-23`):** Any verifiable config/modeling bugs, quantization anomalies, or open-source tooling hooks in `Amazon-FMR` repos (strictly respecting exact license terms!).

## 4. Append Portal 347 to Ledgers (Append-Only)
- Append **Portal `347`** (`Amazon-FMR/amazon-ergo` + `aws.amazon.com/products/ergo/`, `Law-4: N0`) to `cartography/frontier_portals.md` and timestamped SHA-256 entry `WAVE-37-AMAZON-ERGO` to `verification/AUDIT_LOG.md`.

## 5. Required Final Receipt (`<= 18 lines`)
Write `scratch/WAVE37_AMAZON_ERGO_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
- Exact lineup table (model IDs, total/active params, arch type, context, vocab, license, disk GB).
- Top 5 concrete architectural mechanisms verified directly from `config.json` / `modeling_*.py` / tech report.
- Top 3 direct transfers to our `EXP-Q121` (SiliQuant/RTX 3080) & `EXP-Q122` (micro-model fleet) + whether any Ergo model fits locally or is strictly architecture-study.
- SHA-256s of `WAVE37_AMAZON_ERGO_REPORT.md`, `DAG`, `INTERPOSE`, and updated ledgers.
