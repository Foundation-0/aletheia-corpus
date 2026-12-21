# W18-HF-ROADMAP — 62-Model Download-Driver Forensics & Top-5 Drop-In Consumer HF Flagship Roadmap (`opencode/subq-savant-1.4-free`)

## Context (`LPI-224` — Consumer Value & Drop-In Compatibility Gate)
`W18-R3B` audited all 62 public models (`434.79 GB`) under `ahrazzle/...-mlabs` (`23,504` total downloads) and classified:
- `14` `DROP_IN_STANDARD` (`4.64 GB`)
- `46` `CUSTOM_LOADER_WITH_GAIN` (`360.66 GB`)
- `2` `POINTLESS_CUSTOM_OR_OVERSIZED` (`69.50 GB`: `Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs` and `Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs` 52.74 GB F16 file).

Raz wants every public Hugging Face release to deliver **genuine win-win consumer value**: people can download & run it cleanly with stock runtimes (`llama.cpp` / Ollama / LM Studio / vLLM / MLX / stock `transformers`), it actually fits consumer hardware (`8 GB` / `16 GB` / `24 GB` GPU or `16–32 GB` Apple Silicon), and it beats naive stock quantizations at matched byte size!

## Read-Only Analysis Plan (DO NOT Mutate HF Hub or Delete Anything!)
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/HF_67_CARD_CLEANUP_AND_VALUE_AUDIT_W18R3.md`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RENAME_EXECUTION_LOG_W18R2.json`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18GAP1_UNCAPTURED_AND_HF_BLUEPRINT.md`.
2. **Download-Driver Forensics (Exact Data, Zero Guessing!):**
   - Rank ALL 62 models by live downloads (`RENAME_EXECUTION_LOG_W18R2.json`) grouped by format (`GGUF`, `vLLM/GPTQ/AWQ/compressed-tensors`, `MLX`, `stock transformers/INT8/LoRA`, `custom loader`).
   - Show the exact download share and downloads-per-GB of `DROP_IN_STANDARD` vs `CUSTOM_LOADER_WITH_GAIN` vs `POINTLESS_CUSTOM_OR_OVERSIZED`!
3. **Deep Audit of the 46 `CUSTOM_LOADER_WITH_GAIN` Models:**
   - Split the 46 models cleanly into:
     - `KEEP_RESEARCH_BENCHMARK` (high downloads or flagship research checkpoint with documented measured win and realistic footprint),
     - `UPGRADE_TO_DROP_IN` (high-demand base model — e.g. Gemma-4, Gemma-3-27B, Qwen3.5, Devstral-Small-2-24B, Muse-Glimmer-1.5-30B — where packaging our verified Moissanite optimization inside stock GGUF/vLLM/MLX unlocks huge consumer adoption!),
     - `CANDIDATE_ARCHIVE_OR_CONSOLIDATE` (duplicate intermediate sweeps / `v1`/`v2`/ablation variants with near-zero downloads that clutter the profile — list cleanly for PI decision, do NOT mutate anything!).
4. **Top-5 Drop-In Consumer HF Flagship Roadmap:**
   - Rank the top 5 highest-ROI drop-in consumer builds we should produce next (including fixing/replacing BOTH flagged repos: `Muse-Glimmer-1.5-30B` AND `Gemma-3-27B-it` real ~15–17 GB quantized GGUF replacing that 52.74 GB F16 file!).
   - For each of the 5: exact stock runtime(s), exact consumer VRAM tier (`8/16/24 GB`), exact Moissanite-Labs optimization applied inside the standard format, exact falsifiable benchmark gate vs naive quantization at matched bytes, and exact compute/time cost.
5. **Formalize the Reusable HF Consumer-Value Release Gate Spec:**
   - Draft a crisp 10-rule pre-upload check (suitable for adding to `aletheia-hf-publish` / `verify_hf_cards_clean.py`) that fails closed if an upload claims `4.5bpw-GGUF` while shipping an F16 file, or requires custom BF16-expanding VRAM exceeding consumer targets without an explicit `[RESEARCH-ONLY]` tag.

## Outputs
1. Write full report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18_HF_CONSUMER_ROADMAP.md`.
2. Write strictly **`<= 18 lines`** receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_HF_ROADMAP.md`: exact download concentration stats (drop-in vs custom), split counts of the 46 custom models (`KEEP` / `UPGRADE` / `CONSOLIDATE`), Top-5 drop-in flagship roadmap (1 line each), and report path.
