# W18-R2 — SubQ Savant Atomic Mass-Renaming Sweep (GitHub Moissanite-Labs + 67 Hugging Face Repos + 27 Local Remotes)

## Objective
Execute the PI-authorized (`LPI-218`) mass-renaming sweep cleanly in ONE pass from the verified dry-run manifest `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RENAME_MANIFEST_W18R1.json` (plus the 3 surgical refinements below!).

## Mandatory Refinements Before Executing
1. **Check for any missed `sil*` / `sili*` repo in `Moissanite-Labs` (`139` repos):**
   - Before starting, scan `_raw_gh_hf_inventory.json` for ANY `Moissanite-Labs` repo matching `(?i)^(sil|sili|transverse)` (specifically checking for `silinkling`, `siligoedel`, `silisphere`, `silimuse`, `silimistral`, `silinemotron`, etc. — remember `silqing` had only one `i`!). If any missed non-heritage (`!= siliconcordat*`) `sili*/sil*` repo exists with zero collision, include it cleanly in the rename pass and log it!
2. **Refine 2 HF target names before calling `move_repo`:**
   - `ahrazzle/aletheia-specialists-s95-datasets` -> **`ahrazzle/Aletheia-Specialists-Dataset-mlabs`** (removes internal track ID `S95` per `SOP-13`).
   - `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral` -> inspect its README/config quickly first to confirm exact parameter/quant tag (e.g. `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-mlabs` or with accurate quant tag if specified in its config; NEVER invent a tag not present in the repo!).
3. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`** before editing any public GitHub description or HF README card text!

## Step-by-Step Atomic Execution (Idempotent, Resumable, Zero Data Loss)
Write a clean, reusable Python script `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/execute_w18r2_mass_rename.py` (`0` bare `assert`s, explicit error handling, rate-limit backoff) and run it cleanly via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`:

### Step 1 — GitHub `Moissanite-Labs` Renames (13 repos + any missed `sil*` found in check #1)
- For each non-archived repo:
  `gh api -X PATCH repos/Moissanite-Labs/<old> -f name=<new>`
- For archived repos (`siliqwen -> qwen`, `silitok -> tok`):
  1. `gh api -X PATCH repos/Moissanite-Labs/<old> -F archived=false`
  2. `gh api -X PATCH repos/Moissanite-Labs/<old> -f name=<new>`
  3. `gh api -X PATCH repos/Moissanite-Labs/<new> -F archived=true`
- Update `Moissanite-Labs/interp` description cleanly via `gh api -X PATCH repos/Moissanite-Labs/interp -f description="..."` so it clearly reflects Moissanite Labs' general mechanistic & geometric interpretability repository (keeping `apros` direct/clean voice, zero hype).
- Verify EVERY renamed GitHub repo exists at `Moissanite-Labs/<new>` and open PRs are intact (`transverse-interp#36` now resolves cleanly at `Moissanite-Labs/interp#36`!).

### Step 2 — Update All Local Git Remotes (27 checkouts in manifest + `pr_stage_w18d_interp`)
- For every local checkout whose `origin` URL points to `Moissanite-Labs/<old>` (both `https://` and `git@` formats, with or without `.git`):
  - Run `git -C <path> remote set-url origin <updated_url>` preserving protocol (`https` vs `ssh`) and `.git` suffix.
  - Verify `git -C <path> remote get-url origin` matches the new repo name.

### Step 3 — Hugging Face `ahrazzle` Atomic `move_repo` Sweep (62 models + 4 datasets + 1 space = 67 repos)
- **CRITICAL SAFETY RULE:** STRICTLY use `HfApi().move_repo(from_id=old_id, to_id=new_id, repo_type=repo_type)`. **NEVER delete, recreate, or re-upload weights!**
- Loop idempotently across all 67 repos with `time.sleep(0.5)` between moves and exponential backoff retry on HTTP `429` / transient `5xx`.
- Record per-repo status (`MOVED` / `ALREADY_MOVED` / `ERROR`), pre-move downloads, and post-move `repo_info(new_id, repo_type=...).downloads` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RENAME_EXECUTION_LOG_W18R2.json`!
- Verify total downloads preserved (`~23,504`) and zero failed moves!

### Step 4 — Update HF README Cards & Cross-Links (Clean & Safe!)
- After all 67 moves succeed, run a clean automated pass over the moved HF repos' `README.md` files (using `HfApi.hf_hub_download` / `upload_file` with `commit_message="docs: update repo ID and Moissanite-Labs links after rename"`):
  - ONLY edit `README.md` if it actually contains an old `ahrazzle/<old_name>` ID or an old `github.com/Moissanite-Labs/<old_name>` URL (replace exact old URLs/IDs with the exact new URLs/IDs from our executed log — preserve YAML frontmatter strictly intact and NEVER corrupt markdown/tables or touch model weights!).
  - Respect rate limits (`sleep(0.4)` + retry on `429`), and record how many HF `README.md` cards were updated cleanly in `RENAME_EXECUTION_LOG_W18R2.json`!
  - Also check the 6 HF collections (`HfApi.list_collections(owner='ahrazzle')`) — confirm all moved items remain intact inside their collections (HF updates collection references automatically on `move_repo`; verify!).

### Step 5 — Update Local Campaign Ledgers (`LPI-218`)
- Update `LPI-218` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` to record completion counts, exact rename counts, and link to `RENAME_EXECUTION_LOG_W18R2.json`.
- Also note the `sili-* -> *` GitHub renames in `scratch/lpi206_ml_campaign/LXE_BATCH_2_3_4_MERGE_AND_POST_PLAN.md` (if it references `Moissanite-Labs/siliquant` etc., leave a clean pointer note without breaking anything).

## Required Output Files
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/execute_w18r2_mass_rename.py` (`0` bare `assert`s)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RENAME_EXECUTION_LOG_W18R2.json` (full per-repo audit log with pre/post downloads & verification)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18R2_MASS_RENAME_DONE.md` (strictly **`<= 18 lines`**: GitHub renamed count + archived re-archived check + `interp#36` verified, local remotes updated count, HF models/datasets/spaces moved count + errors count + post-move downloads preserved total, HF README cards updated count, collections intact check, and any failures/retries!)
