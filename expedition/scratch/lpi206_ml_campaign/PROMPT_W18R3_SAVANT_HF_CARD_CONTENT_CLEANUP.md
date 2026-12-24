# W18-R3 — Full Content-Body Cleanup of All 67 `ahrazzle/*` HF Cards + Consumer-Value/Compat Audit (`opencode/subq-savant-1.4-free`, `LPI-223`/`LPI-224`)

## Root Cause Being Fixed (`SOP-26`)
`W18-R2` cleanly moved all `67` Hugging Face repos (`62` models + `4` datasets + `1` space) to the simplified `...-mlabs` naming, **BUT** only rewrote repo slug references inside `README.md` — leaving the **card body prose, `# H1` headings, YAML `model_name`/tags, code snippets, and repo references full of stale `Sili*` / `sili-*` / `transverse-interp` prefixes**!

## Objective
Using your 4M context window, execute a **complete, thorough, fail-closed content-body sweep** across **ALL 67 `ahrazzle/*` Hugging Face repos** listed in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RENAME_EXECUTION_LOG_W18R2.json`:

1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST** (`SOP-24` mandatory for all external HF cards!) so every edited card preserves Raz's clear, direct, honest, hype-free technical prose (British spelling where appropriate, zero marketing fluff, zero invented benchmarks!).
2. **Fetch the live `README.md` (and file list / total repo weight size in GB!) of ALL 67 `ahrazzle/*` HF repos** via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` + `huggingface_hub.HfApi` (`HF_HUB_OFFLINE=0` for network HF API calls — NEVER use `/usr/bin/python3`).
3. **Rewrite & Clean EVERY Card Body (`67/67`)**:
   - Update `# H1` title and every body mention of the model/dataset/space name to match the **exact new `ahrazzle/<new-name>` repo ID**!
   - Strip ALL stale `SiliQuant` / `SiliGlimmer` / `SiliGemma` / `SiliQwen` / `SiliGoedel` / `SiliLoop` / `SiliStack` / `SiliKernels` / `SiliTrain` / `SiliSense` / `SiliTok` / `sili-*` / `transverse-interp` prefixes from headings, YAML tags (`tags:`), descriptions, badges, and install/usage snippets:
     - Replace `Moissanite-Labs/siliquant` $\to$ `Moissanite-Labs/quant`, `transverse-interp` $\to$ `interp`, `silikernels` $\to$ `kernels`, `silistack` $\to$ `stack`, `silitrain` $\to$ `train`, `sililoop` $\to$ `loop`, `siliglimmer` $\to$ `glimmer`, `siligemma` $\to$ `gemma`, `siliqwen` $\to$ `qwen`, `silisense` $\to$ `sense`, `silitok` $\to$ `tok`, `sili-vertical` $\to$ `vertical`, `silqing` $\to$ `qing`.
     - Replace prose brand phrases like `"SiliQuant-quantized"` / `"SiliQuant"` / `"SiliGlimmer"` with clean, pretense-free descriptive phrasing (e.g., `"Moissanite Labs"` / `"block-quantized"` / `"Muse Glimmer 1.5 (...)"` / exact method name like `BlockH4` / `SelectiveGDN` / `H_a shrinkage` without `Sili*` fluff!).
     - **CRITICAL:** Preserve **100%** of upstream licenses, upstream `base_model:` attribution, real verified benchmark/NVML metrics, and factual file/architecture details! **DO NOT** invent any numbers! **DO NOT** delete or modify any weight files or repo visibility!
     - **CRITICAL:** Ensure ZERO internal campaign IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `W18-*`, `AUDIT-*`) and ZERO `/home/` paths remain in ANY card!
     - Keep heritage `"Silicon Concordat"` untouched ONLY if it refers to the `siliconcordat` org (distinct from `sili-*` prefix).
   - **Push cleaned `README.md` to every HF repo where changes are needed** (commit message: `"Clean model card naming and Moissanite Labs repo links"`), handling rate limits gracefully with backoff if needed.
4. **Fail-Closed Residual Verification Gate (Post-Push Re-Fetch of ALL 67 Cards!):**
   - Re-download the live `README.md` of **all 67 repos** after pushing and run a regex check for `(?i)\bsili(?!con\s*cordat)` and `(?i)transverse-interp` and internal IDs (`\b(LPI|SOP|CS|EXP-Q|KG|AUDIT)-\d+|\bW1[0-9]-[A-Z]`) and `/home/`.
   - **Fix any stragglers** until unintended residual hits = **`0/67`**!
5. **Bonus — Full 67-Model Consumer-Value & Drop-In Compatibility Audit (`LPI-224`):**
   - Using the file list & total download size (GB) of all 62 models (especially **`Glimmer`**!), classify every model on `ahrazzle` into:
     - `DROP_IN_STANDARD` (runs in stock `transformers`/`vLLM`/`llama.cpp`/`MLX` with real size/VRAM reduction)
     - `CUSTOM_LOADER_WITH_GAIN` (custom format/code, genuine size/quality win)
     - `POINTLESS_CUSTOM_OR_OVERSIZED` (custom ingredients AND/OR huge download with no consumer VRAM/compatibility win — inspect the Glimmer upload in full detail: exact file list, total GB, format, why it sacrifices compat, and what drop-in target size/format would actually fit 16/24/32 GB cards!)
   - Save full audit to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/HF_67_CARD_CLEANUP_AND_VALUE_AUDIT_W18R3.md`.
6. **Systemic Fix (`SOP-26`) & Ledger Logging (`LPI-223`, `LPI-224`):**
   - Write a reusable fail-closed linter `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_hf_cards_clean.py` (`0` bare `assert`s) that checks all live `ahrazzle/*` cards (or a local staged `README.md`) for stale `sili*` / `transverse-interp` prefixes, internal IDs, and `/home/` paths.
   - Append **`LPI-223`** (HF card content cleanup + 7h free Savant blitz) and **`LPI-224`** (consumer-value & drop-in compatibility gate; Glimmer critique) to `cartography/PI_INBOX.jsonl` and `cartography/PI_IDEAS_LEDGER.md` + `KAIZEN_CHANGELOG.md`.

## Output Files
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/HF_67_CARD_CLEANUP_AND_VALUE_AUDIT_W18R3.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_hf_cards_clean.py`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18R3_HF_CARDS_CLEAN.md` — strictly **`<= 18 lines`**: cards inspected (`67/67`), cards updated, post-push residual `sili*`/`transverse-interp`/internal-ID count (`0`!), exact Glimmer repo size & format diagnosis, summary count of `DROP_IN_STANDARD` vs `CUSTOM_LOADER_WITH_GAIN` vs `POINTLESS_CUSTOM_OR_OVERSIZED`, and `verify_hf_cards_clean.py` verification status.
