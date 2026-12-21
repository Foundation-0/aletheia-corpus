# W18-R1 — SubQ Savant Full-Inventory Audit & Collision-Free Rename Blueprint (GitHub + Hugging Face + Math0 Capture)

## CRITICAL SAFETY RULE — PHASE 1 IS STRICTLY DRY-RUN (NO REMOTE MUTATIONS YET!)
- **DO NOT** rename, move, create, delete, or push to ANY GitHub repo or Hugging Face repo in this phase!
- Your job in Phase 1 is to use your 4M context window to build the **100% complete, verified, zero-blind-spot inventory and exact `OLD -> NEW` rename manifest** so Phase 2 executes the entire mass-renaming sweep in ONE clean atomic pass with zero collisions, zero broken downloads/redirects, and zero missed repos!

## Skills & Rules to Read First
Read these three local skill files in full so the Phase 2 blueprint is 100% compliant:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Exact PI Naming Specification (`LPI-218`)
1. **GitHub Repos (`Moissanite-Labs` primary, plus check `Foundation-0`, `siliconcordat`, `aska-physical`, `Proven-Commons`, `ahrazzle` for any `sili-*` or interp repos):**
   - Rename `transverse-interp` -> `interp` (broadened as Moissanite Labs' single general interpretability hub).
   - Remove all `sili-` / `sili` prefixes cleanly across Moissanite Labs repos: e.g. `silistack` -> `stack`, `silikernels` -> `kernels`, `siliquant` -> `quant`, `siligemma` -> `gemma`, `siliqwen` -> `qwen`, `siliinkling` -> `inkling`, `siliglimmer` -> `glimmer`, etc.
   - Check EVERY single repo in `Moissanite-Labs` (and all other orgs) for:
     - exact current name, visibility (`isPrivate`), stars/forks, open PR count, default branch, description, GitHub Pages status,
     - exact proposed new name (and verify **ZERO collisions** across the org!),
     - all local git checkouts under `[REDACTED_SECRET:unix_home_path]/Projects` and `[REDACTED_SECRET:unix_home_path]/hf-releases` whose `origin` remote URL will need updating,
     - all cross-repo references (READMEs, HF model cards, scripts) pointing to old GitHub repo URLs.
   - **Optimization Repo Gap Check:** Based on ALL our uncaptured optimization work (e.g., `modded-nanogpt` / `PrimeIntellect` speedrun peels `W13-B`/`W13-D`, inference optimization, quantization, kernels, training/post-training), determine whether **0 new repos** (using existing `stack` / `quant` / `kernels` / `weft` / `interp`) or **1–2 minimal clean new repos** (e.g., `train` or `speedrun` or `opt`) are genuinely needed — NEVER spam the org!
2. **Hugging Face Repos (`ahrazzle/...` — models, datasets, spaces, collections):**
   - Use `$HOME/.venvs/aletheia-gpu/bin/python3` (`huggingface_hub.HfApi`) and/or `hf` CLI to enumerate **EVERY** repo under `ahrazzle` (models, datasets, spaces, collections) with:
     - exact current `repo_id`, type (`model`/`dataset`/`space`), `private` flag, `downloads` (total / 30d), `likes`,
     - exact original upstream base model name + essential technical tag(s) (quant format/bits, LoRA/checkpoint/variant — stripping fluff/pretense naming like `Sili*`, `Cathedral`, `Hyper*`, etc.),
     - exact proposed new `repo_id` ending in **`-mlabs`** (e.g., `ahrazzle/<OriginalModelName>-<essential-tags>-mlabs`),
     - **ZERO collisions** check,
     - confirm exact `HfApi.move_repo(from_id, to_id, repo_type=...)` behavior (preserves downloads, likes, git history, automatic redirect) and check `hf` CLI auth (`hf auth whoami`).
3. **Uncaptured Math Inventory for `Foundation-0/math0`:**
   - Scan `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/` (and recent `cartography/PI_IDEAS_LEDGER.md` / `EXPERIMENTATION_QUEUE.md`) for **ALL** verified math work from Waves 1–18 not yet in `Foundation-0/math0` (`main` or open PRs).
   - Specifically check what `W18-C` is packaging (`W16-C` + `W15-A3`), and list EVERY remaining uncaptured math item (including `W17-D` DAZE `12-19` mathematical audit & verifiers [excluding raw private peer screenshots/tarball], `W15-B3` Budnitz Schur-complement exact verification, and any others!).
4. **Log `LPI-218` (SOP-12):**
   - Append `LPI-218` cleanly to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` and add an `ALIVE` thread entry for `LPI-218` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (preserving existing format and SHA hygiene; do NOT overwrite unrelated lines).

## Required Output Files
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RENAME_MANIFEST_W18R1.json` — full machine-readable manifest with:
   - `github_renames`: list of `{org, old_name, new_name, is_private, open_prs, stars, local_clones, collision, notes}`
   - `github_new_repos_recommendation`: minimal list (`0` to `2` max) with justification
   - `hf_renames`: list of `{repo_type, old_id, new_id, private, downloads, likes, base_model, tags, collision, card_links_to_update}`
   - `uncaptured_math_for_math0`: list of exact uncaptured math items + file paths
   - `risks_and_checks`: any collisions, redirect caveats, or active-PR timing notes
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RENAME_BLUEPRINT_W18R1.md` — clean human-readable markdown tables of EVERY GitHub rename, EVERY HF rename (`OLD -> NEW`, downloads, tags), new-repo recommendation, and uncaptured math list.
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18R1_RENAME_MANIFEST.md` — strictly **`<= 18 lines`** compact summary: total GitHub renames (collisions count), total HF renames (models/datasets/spaces, total downloads preserved, collisions count), new-repo recommendation, uncaptured math items count, `hf` & `gh` auth status, and `LPI-218` ledger status!
