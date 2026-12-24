# W18-R1B — SubQ Savant Fast Collision-Free Rename Manifest (GitHub + Hugging Face)

## STRICT SCOPE & SPEED RULE (DO NOT READ WAVE 1–18 MATH RECEIPTS!)
`W18-R1` timed out ONLY because it scanned individual math receipts. **DO NOT scan math receipts** (`math0#299` already captured Waves 15–18!).
Your ONLY job is to produce the complete, 100% verified, collision-free **GitHub + Hugging Face rename manifest** in `< 4 minutes` so Phase 2 (`W18-R2`) can execute the entire mass renaming sweep cleanly in one atomic pass.

**DRY-RUN ONLY IN THIS PHASE:** DO NOT rename, move, create, delete, or push to any remote GitHub or Hugging Face repo yet!

## Exact Step-by-Step Sequence (Follow In Order — Write Files First!)
1. **Single fast discovery pass (`<= 20s` total):**
   - Enumerate **ALL** repos in `Moissanite-Labs` (`gh repo list Moissanite-Labs --limit 200 --json name,isPrivate,description,stargazerCount,url,defaultBranchRef,isArchived`) AND check `Foundation-0`, `siliconcordat`, `aska-physical`, `Proven-Commons`, `ahrazzle` for any repo whose name contains `sili` or `interp` (or belongs to the Moissanite Labs ML/quant/interp stack). Also check open PR counts per `Moissanite-Labs` repo (`gh api` or `gh pr list`).
   - Enumerate **ALL** Hugging Face repos under `ahrazzle` (models, datasets, spaces, collections!) using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `huggingface_hub.HfApi` (`list_models(author='ahrazzle', full=True)`, `list_datasets(author='ahrazzle', full=True)`, `list_spaces(author='ahrazzle', full=True)`, `list_collections(owner='ahrazzle')`) and verify auth via `HfApi().whoami()`. Save raw lists to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/_raw_gh_hf_inventory.json`.
   - Scan local git checkouts under `[REDACTED_SECRET:unix_home_path]/Projects` (depth 1–2) and `[REDACTED_SECRET:unix_home_path]/hf-releases` (depth 1–2) for `git remote get-url origin` matching any repo being renamed.
2. **Read the 2 HF skill docs briefly:**
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
   Confirm `HfApi.move_repo(from_id=..., to_id=..., repo_type=...)` preserves downloads, likes, git history, and permanent redirects.
3. **Apply PI Naming Rules (`LPI-218`) to EVERY Repo — Check Collisions Strictly:**
   - **GitHub (`Moissanite-Labs`):**
     - `transverse-interp` -> `interp` (single general interpretability hub; update description too).
     - Remove ALL `sili-` / `sili` prefixes cleanly: e.g., `silistack -> stack`, `silikernels -> kernels`, `siliquant -> quant`, `siligemma -> gemma`, `siliqwen -> qwen`, `siliinkling -> inkling`, `siliglimmer -> glimmer`, etc.
     - Check every OTHER repo in `Moissanite-Labs` for any fluff/redundant prefix or inconsistency; propose clean simplified names if warranted, or mark `"keep"` if already clean (`weft`, `exo`, etc.).
     - Verify **ZERO name collisions** inside `Moissanite-Labs` (both against existing repos and among proposed new names!).
     - Recommend **`0` or `1–2` max** new optimization repo(s) ONLY if genuinely needed (e.g., `train` for `modded-nanogpt`/`PrimeIntellect`/training optimization if `stack` doesn't fit cleanly) — never spam the org!
   - **Hugging Face (`ahrazzle/...` — models, datasets, spaces):**
     - Strip all fluff/pretense naming (`Sili*`, `Cathedral`, `Hyper*`, etc.).
     - Format EVERY model/dataset/space cleanly as:
       `ahrazzle/<OriginalUpstreamModelOrDatasetName>-<essential-technical-tags>-mlabs`
       (e.g., preserve exact base model name + quantization/precision/variant tag like `NVFP4`, `W4A16`, `W3A16`, `GGUF`, `LoRA`, `Calib`, etc., and ALWAYS end with `-mlabs` as the final suffix!).
     - For any non-Moissanite-Labs HF repo (if any exist under `ahrazzle`, e.g., historical Bayt al-Hikma dataset or non-ML corpus), flag clearly (`"scope_check": true`) so we don't blindly tack `-mlabs` onto an unrelated Foundation-0 heritage dataset without verifying!
     - Verify **ZERO name collisions** across ALL `ahrazzle/...` repos (within each `repo_type`) and sum total downloads preserved!
4. **IMMEDIATELY WRITE THE 3 OUTPUT FILES:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RENAME_MANIFEST_W18R1.json`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RENAME_BLUEPRINT_W18R1.md` (clean markdown tables of EVERY GitHub rename and EVERY HF `OLD -> NEW` rename with downloads, tags, and any `scope_check`/collision flags!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18R1_RENAME_MANIFEST.md` (strictly **`<= 18 lines`**: GitHub rename count & collisions, HF model/dataset/space rename counts & total downloads & collisions, any `scope_check` non-ML repos, new-repo recommendation, auth status!)
5. **ONLY AFTER writing all 3 files above**, append `LPI-218` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (if not already present) and add an `ALIVE` entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`.
