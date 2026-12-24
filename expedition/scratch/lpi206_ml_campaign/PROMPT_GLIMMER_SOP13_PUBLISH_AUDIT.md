# Muse Glimmer 1.5 — Full SOP-13 + `aletheia-hf-publish` + `apros` Publish Audit & Model Card Draft

**CRITICAL CONSTRAINTS (ZERO EXCEPTIONS):**
- **DO NOT make any Hugging Face repo public!** DO NOT create or upload to a public repo yet! Only inspect the private staging repo `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging` (commit `35b3c01f607615b1d1901783a6c9979adffbacc2`) and stage small non-weight JSON/text receipts + draft `README_PUBLISH_CANDIDATE.md` locally for PI sign-off.
- **WEIGHTS=0 locally:** DO NOT download `.safetensors` / weight shards! Only download tiny JSON/text/manifest/checksum/code files (`receipt.json`, `verification.json`, `layer_stats.json`, `cathedral_manifest.json`, `SHA256SUMS`, `config.json`, `README.md`, `load_cathedral.py`, etc.) and inspect remote file list + LFS SHA-256 metadata via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`huggingface_hub.HfApi`) or `hf` CLI.
- **MANDATORY SKILLS TO READ IN FULL BEFORE DRAFTING OR AUDITING:**
  1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
  2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and any `source-examples.md` / reference files in `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/`)

## Tasks
1. Read BOTH skill files (`aletheia-hf-publish/SKILL.md` and `apros/SKILL.md` + `source-examples.md`) in full.
2. Inspect the live private HF staging repo `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging` (rev `35b3c01f607615b1d1901783a6c9979adffbacc2`) AND the upstream repo `meta-models/Muse-Glimmer-1.5-30B` (for exact license, notice, usage policy, and upstream attribution requirements!).
3. Download ONLY non-weight metadata/receipt/code files from `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/glimmer_run4_receipts/` (verify total folder size < 5 MB, 0 `.safetensors` files!). Also dump the complete Run 4 HF Job log (`ahrazzle/6b281d19b24e6835cb5c750c`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/glimmer_run4_receipts/h200_run4_full.log`.
4. Run a **complete, strict `SOP-13` + `aletheia-hf-publish` pre-publish audit** checking EVERY single requirement:
   - Private status confirmed (`private == True` on staging repo right now)
   - Complete remote file inventory & total shard size (`~16.72 GB`, exact file count, every LFS blob SHA-256 matches `SHA256SUMS`!)
   - Exact live metrics verified directly from `receipt.json` & `verification.json`:
     - `312/312` wins vs `PC`, `SQ`, `searched SQ` (exact totals, means, % reductions, worst ratios)
     - `4.4927 bpw` (`25.27B @ 4b`, `4.25B @ 5b` layers `0,1,2,50,51`, `0.25B @ 16b` vision/norms)
     - Active dyadic gauge (`nonzero slots`, `active layers`, `nonzero projections`)
     - `reload_exact == true`, `16,384`-token BF16 forward KL (`0.05376765 nats`), `peak VRAM`
     - Exact paired 12-case OCR table (`bf16_exact`, `quant_exact`, `paired_identical`, `bf16_correct_retained`, `case0_exact_bf16`, `case0_exact_quant`)
     - Exact NVML telemetry fields (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `samples`, `sample_hz`, `gpu`, `driver`) + explicit `UNCONTROLLED_H200_NOT_CLAIMED` disclaimer!
   - Upstream license & required notices from `meta-models/Muse-Glimmer-1.5-30B` (verify exact license identifier, LICENSE/NOTICE files present in staging repo, any required attribution text!)
   - Zero-leak hygiene check across ALL staged text/JSON/code files: `0` internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `#45xx`), `0` `/home/` host paths, `0` secrets, `0` Meta `HOLD_PRIVATE_TOS` private strings!
   - Runnable cold-reload usage snippet verified against the actual loader code in `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging` and `Moissanite-Labs/siliglimmer#1`.
5. Draft the **publication-ready `apros`-compliant Hugging Face Model Card** at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/glimmer_run4_receipts/README_PUBLISH_CANDIDATE.md` (strictly following BOTH `aletheia-hf-publish/SKILL.md` YAML frontmatter/sections AND `apros/SKILL.md` voice — zero generic AI filler, honest scope, exact live numbers, exact runnable snippet, exact upstream license/notices, zero internal IDs!).
6. Also check whether any small file is missing from `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging` (e.g., upstream `LICENSE`/`NOTICE` or polished `README.md`) and list the exact 1-step publish command sequence that will run AFTER PI approves going public (to `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral`).
7. Write:
   - Full audit report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_GLIMMER_SOP13_PUBLISH_AUDIT.md`
   - Compact receipt (<=30 lines): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_GLIMMER_SOP13_AUDIT.md`
