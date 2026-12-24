# Task: SOP-12 Ledger Intake (`LPI-141`, `LPI-142`) & Local ML Repo Re-Entry Inventory

Fast, clean chore (`<=45s`). **STRICT `H4`: zero Claude.**

1. **SOP-12 Intake (`cartography/PI_INBOX.jsonl` & `cartography/PI_IDEAS_LEDGER.md`):**
   - Inspect the last 5 lines of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` and the latest `LPI-13*`/`LPI-14*` entries in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` to confirm exact schema and next IDs (`LPI-141`, `LPI-142` — or use the actual next free numbers if 141+ exist!).
   - Append two `ALIVE` entries to `PI_INBOX.jsonl` and add matching concise rows/sections to `PI_IDEAS_LEDGER.md` (do NOT overwrite existing rows!):
     * **`LPI-141` (`P710`)**: Google Research "Model Specializer" (`https://research.google/blog/beyond-the-bottleneck-rapid-ai-prototyping-with-model-specializer/` & `https://arxiv.org/html/2612.25603v2`) — ML research re-entry portal; full-paper excavation + SOP-19/SOP-27 + exact-operator braiding with our ML stack & math breakthroughs.
     * **`LPI-142` (`P711`)**: Thinking Machines Lab `inkling-2-mini-base` (`https://thinkingmachines.ai/news/inkling-2-mini-base/`) — open base model resource for interpretability, base-vs-post-trained diffing, quantization, and specialization experiments.
2. **Local ML Re-Entry Inventory (`<=30 lines`):**
   - Check local git repos under `[REDACTED_SECRET:unix_home_path]/Projects/` (especially `Moissanite-Labs` / `siliquant`, `transverse-interp`, `weft`, `holosphere`, `aletheia-gpu` venv, GPU model & VRAM via `nvidia-smi --query-gpu=name,memory.total,memory.free --format=csv,noheader`, and local HF cache `$HOME/.cache/huggingface/hub` summary — `du -sh` / repo names only, NO heavy reads!).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ML_REENTRY_INVENTORY.md` (`<=30 lines`) with:
     * Assigned `LPI-*` IDs confirmed in `PI_INBOX.jsonl` & `PI_IDEAS_LEDGER.md`,
     * Local GPU & VRAM/RAM snapshot + `aletheia-gpu` Python/PyTorch/transformers versions,
     * List of local ML repos + HEAD SHAs + clean/dirty status,
     * Cached local HF models (names & sizes only).
