# W12-B · Publish `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral` Publicly on Hugging Face (`SOP-13`, PI-Approved)

PI explicitly approved: **"go public on glimmer!"** (`2026-12-20`).

## Mandatory Pre-Read
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` in full.
2. Read `scratch/lpi206_ml_campaign/REPORT_GLIMMER_SOP13_PUBLISH_AUDIT.md` and `scratch/lpi206_ml_campaign/RECEIPT_GLIMMER_SOP13_AUDIT.md`.
3. Read `scratch/lpi206_ml_campaign/glimmer_run4_receipts/README_PUBLISH_CANDIDATE.md`.

## Environment Constraints
- **ALWAYS** use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (NEVER `/usr/bin/python3`) and `hf` CLI if needed.
- **ZERO local weight shard downloads** (`16.7 GB`)! Do ALL shard integrity checks via Hugging Face Hub API metadata (`blob_id` / `lfs.sha256` / `size`) and server-side repo move/rename (`api.move_repo` + `api.update_repo_visibility`), NEVER download `.safetensors` shards locally!
- **ZERO weights in `expedition/`** (`WEIGHTS=0`). Stage any tiny text files ONLY under `$HOME/hf-releases/siliglimmer-1.5-publish-text/` (e.g. `README.md`, `SHA256SUMS`).

## Exact Step-by-Step Execution
1. **Pre-Flight Checks on Private Staging (`ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging`):**
   - Confirm staging HEAD matches `35b3c01f607615b1d1901783a6c9979adffbacc2` (or inspect exact latest commit).
   - Check whether target public repo `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral` already exists (if not, clean `move_repo` path works directly!).
   - **Close Audit Open Item #1 (`tokenizer.json` provenance):** Query HF API metadata for `tokenizer.json` on BOTH `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging` AND upstream `muse-ai/glimmer-1.5` (or the exact upstream base repo recorded in `receipt.json` / `config.json`) and verify whether their `lfs.sha256` hashes match identically! Record exact hashes.
   - **Close Audit Open Item #2 (`README_PUBLISH_CANDIDATE.md` final polish & loader verification):**
     - Verify every code snippet / module import / repo link in `README_PUBLISH_CANDIDATE.md` matches the live `Moissanite-Labs/siliglimmer` (`7322bfae0b3b`) repo and references **`ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral`** (ZERO `-staging` strings!).
     - Verify ZERO internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `LPI-*`, `#45xx`, `W*-*` wave codes), ZERO `/home/` host paths, ZERO secrets, real H200 NVML metrics + explicit uncontrolled full-run telemetry disclaimer, Apache-2.0 + upstream license + usage policy + derivative notice.
     - If any `-staging` reference or loader typo exists, fix it cleanly in `$HOME/hf-releases/siliglimmer-1.5-publish-text/README.md` preserving the `apros` voice.
2. **Upload Approved `README.md` & Resync `SHA256SUMS` (Zero Local Shard Downloads):**
   - Upload `$HOME/hf-releases/siliglimmer-1.5-publish-text/README.md` as `README.md` to `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging`.
   - Query `api.list_repo_tree("ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging", recursive=True, expand=True)` to inspect EVERY file in the repo (excluding `SHA256SUMS` itself and `.gitattributes` if not in original `SHA256SUMS` — match the exact file set & formatting convention of the existing `SHA256SUMS`!).
   - For every LFS file, use its exact remote `lfs.sha256` (verified against original Run 4 H200 `SHA256SUMS` for all 17 shards + `tokenizer.json`!). For every non-LFS text file (tiny KB files), fetch bytes in-memory via `hf_hub_download` into `$HOME/hf-releases/siliglimmer-1.5-publish-text/verify_text/` (or HTTP GET via Hub API) and compute exact `hashlib.sha256`.
   - Write the resynced `SHA256SUMS` (sorted cleanly, exact two-space `<sha256>  <path>` format), verify 100% of original 17 shard hashes are UNCHANGED vs Run 4 receipt, and upload `SHA256SUMS` to staging!
   - Re-query repo tree and verify `100%` of listed files match `SHA256SUMS` (including newly uploaded `README.md`)!
3. **Publish Publicly (`ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral`):**
   - Server-side rename: `api.move_repo(from_id="ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging", to_id="ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral", repo_type="model")`.
   - Flip visibility to public: `api.update_repo_visibility(repo_id="ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral", private=False, repo_type="model")`.
   - Record the final public commit SHA!
4. **Live Anonymous Public Verification:**
   - Using an **unauthenticated** request (`urllib` / `curl` with ZERO HF token header!), verify **HTTP 200** on:
     - `https://huggingface.co/ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral`
     - `https://huggingface.co/ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral/raw/main/README.md`
     - `https://huggingface.co/ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral/raw/main/SHA256SUMS`
     - `https://huggingface.co/ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral/raw/main/config.json`
   - Scan the downloaded live public `README.md` and `SHA256SUMS` for `-staging`, `/home/`, internal IDs, or secrets (`0` hits!).
5. **Post Brief Public Link Update on `Moissanite-Labs/siliglimmer#1`:**
   - Run standalone `gh pr comment 1 --repo Moissanite-Labs/siliglimmer --body-file ...` with a crisp 4-line comment linking the live public Hugging Face release `https://huggingface.co/ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral` and its final public commit SHA + verified `SHA256SUMS` count.
6. **Receipt:**
   - Write `scratch/lpi206_ml_campaign/RECEIPT_W12B_GLIMMER_PUBLIC.md` (<=20 lines: live public URL, final commit SHA, visibility `private=False`, `tokenizer.json` upstream SHA match result, `SHA256SUMS` count & 100% match verification, anonymous HTTP 200 checks, leak scan = 0, `siliglimmer#1` comment URL).
