# Brief: meta-phase1-hf-stage

Role: Hugging Face dataset release packager (SOP-13 + mandatory `apros` SOP-24) staging our Meta Wave-2 Phase-1 verified corpus (`4,709` verified records, including `619` `leanchecker --fresh` Lean `4.36.0` proofs covering `2,251` theorems & `756` literal `[]` zero-axiom theorems) for public release under `ahrazzle/...`.

## Context & Required Skills
- MUST read and follow:
  - `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md` (and `$HOME/.gemini/config/skills/aletheia-hf-publish/SKILL.md` if present)
  - `$HOME/.agents/skills/apros/SKILL.md` + `$HOME/.agents/skills/apros/references/source-examples.md` (`SOP-24` mandatory for `README.md` dataset card!)
  - Phase-1 receipts: `$HOME/Projects/expedition/scratch/LIVE_META_WAVE2_R7_HTTP_PHASE1_RECEIPT.md` and `LIVE_META_WAVE2_R8_PHASE2_VICTORY_RECEIPT.md`.

## Tasks
1. Locate all `13/13` verified Phase-1 output shards and inspect their exact schema, counts, provenance, and verification status (`3,191` Safety/Agentic, `899` STEM, `619` live `leanchecker --fresh` Lean `4.36.0` proofs / `2,251` theorems / `756` `[]` zero-axiom).
2. Stage a clean, public-ready release directory under:
   `$HOME/hf-releases/verified-reasoning-lean4-v1/` (keep ZERO large dataset files inside `$HOME/Projects/expedition/`!).
   - Export ONLY verified records (clearly separated splits: `safety_agentic.jsonl`, `stem_reasoning.jsonl`, `lean4_verified_proofs.jsonl`, plus exact per-record verification metadata: `lean_version`, `leanchecker_rc`, `axioms`, `theorem_count`, `zero_axiom_theorem_count`, `source_model`, `prompt_sha256`).
   - Strip ALL internal IDs (`Track *`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#6xxx`, `Meta Wave-2`, `R7`/`R8`, `[REDACTED_SECRET:unix_home_path]`, local temp paths, API keys, hostnames).
   - Include:
     - `README.md` with valid Hugging Face dataset YAML frontmatter (`license`, `task_categories`, `language`, `tags`, `configs`/`data_files`, `size_categories`) and **`apros`-voiced prose** (British spelling where natural, Raz's movement of thought, honest scope/limitations, exact counts, upstream generator attribution & compliance).
     - `LICENSE` (check exact upstream Meta API / model output license terms before selecting Apache-2.0 vs attribution notice — document honestly!).
     - `verification_receipt.json` (strict JSON, finite numbers, exact counts, reproducible verification commands, `leanchecker --fresh` version).
     - `SHA256SUMS` (sorted, verified via `sha256sum -c SHA256SUMS`).
3. Write a standalone reproducible integrity checker script (staged in `$HOME/Projects/expedition/scratch/verify_hf_dataset_stage.py`) and run `3x` under `python3 -I -B`, plus `audit-check --safety-scan` on `README.md`, `verification_receipt.json`, and scripts (zero host paths, zero internal IDs, zero secrets, `0` failed records, exact sum parity `3191 + 899 + 619 = 4709`).
4. Write a concise staging receipt to `$HOME/Projects/expedition/scratch/HF_META_PHASE1_STAGE_RECEIPT.md`.

## Constraints
- DO NOT run `hf upload` yet (stage + self-verify ONLY; blinded SOP-13 council runs before public HF upload!).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` if `pyarrow`/`datasets` is needed; keep `HF_HUB_OFFLINE=1 CUDA_VISIBLE_DEVICES=""` and stay well under `2 GiB` RAM.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with staging path, proposed HF repo ID, exact record/theorem counts, `SHA256SUMS` hash, receipt path) + `swarm_wait`.
