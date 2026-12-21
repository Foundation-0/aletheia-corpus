# W18-R4 — `Moissanite-Labs` GitHub Repo READMEs & Cross-Link Naming Cleanup (`opencode/subq-savant-1.4-free`)

## Context (`LPI-218` + `LPI-223`)
We recently simplified all `Moissanite-Labs` GitHub repo slugs (`siliquant -> quant`, `silitrain -> train`, `silikernels -> kernels`, `silistack -> stack`, `sililoop -> loop`, `silisense -> sense`, `silivertical -> vertical`, `siliglimmer -> glimmer`, `siligemma -> gemma`, `siliqing -> qing`, `transverse-interp -> interp`, archived `siliqwen -> qwen` & `silitok -> tok`) and moved all `67` Hugging Face repos under `ahrazzle/...-mlabs`.
The repo slugs were renamed, and `W18-R3B` is currently cleaning all `67` HF model/dataset card bodies. Now use your 4M context to perform a single clean, consistent sweep of the **GitHub `README.md` (and `docs/` landing pages where applicable) across all active non-archived `Moissanite-Labs` repos EXCEPT `interp`** (do NOT touch `Moissanite-Labs/interp` — a separate worker `W18-P5B` is rebuilding `interp` right now!).

## Ground Truth Mapping
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RENAME_EXECUTION_LOG_W18R2.json` first so you have the exact `old -> new` map for every GitHub repo AND every HF `ahrazzle/...-mlabs` repo!

## Mandatory Rules
1. **Load `apros` Skill (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before editing any public `README.md` prose so titles, taglines, and PR bodies match Raz's clean, direct, hype-free voice.
2. **Scope of Edits (Safe & Zero Breakage):**
   - Inspect all non-archived public repos in `Moissanite-Labs` (`gh repo list Moissanite-Labs --limit 100 --json name,isArchived,isPrivate,defaultBranchRef`), explicitly **SKIPPING `interp`** (owned by `W18-P5B`) and skipping archived repos (`qwen`, `tok`) and skipping `exo` (huge fork, irrelevant).
   - For each repo whose `README.md` (or `docs/` markdown/HTML) contains stale `Sili*` / `sili-*` / `transverse-interp` branding, old GitHub repo URLs (`Moissanite-Labs/sili*`, `Moissanite-Labs/transverse-interp`), or old pre-`-mlabs` `huggingface.co/ahrazzle/...` URLs:
     - Clone/checkout fresh `origin/main` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage_w18r4/<repo>` (NEVER `/tmp`!).
     - Create branch `docs/simplify-naming-and-links`.
     - Update `README.md` (and any top-level `docs/` references): replace stale `SiliQuant`/`SiliTrain`/`SiliKernels`/`SiliStack`/`SiliLoop`/`SiliSense`/`SiliVertical`/`SiliGlimmer`/`SiliGemma`/`SiliQing`/`SiliQwen`/`SiliTok`/`transverse-interp` display titles, brand phrasing, GitHub URLs, and Hugging Face model/dataset links with the clean simplified names and exact live `ahrazzle/...-mlabs` slugs from `RENAME_EXECUTION_LOG_W18R2.json`!
     - **DO NOT break Python/Rust/C++/CLI imports or code identifiers** if the package directory or entry point is still named `siliquant` / `silikernels` etc. — keep literal code commands/imports working (you can leave a factual note or keep the import/path accurate) while stripping brand fluff and fixing all broken/redirecting GitHub & HF links!
     - **ZERO internal IDs** (`W18-*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`), **ZERO `/home/` paths**, **ZERO secrets**, **WEIGHTS=0**.
     - Run any existing lightweight repo hygiene/README test if present in the repo (`pytest tests/test_repo_hygiene.py` etc.).
     - Commit with:
       `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
     - Push branch and open a clean PR on each updated repo (`gh pr create` — `SOP-11b` org repos are cleared for PRs!). Check if an open PR already exists on the same branch before creating duplicates.
3. **Verification Audit:**
   - Run a post-edit grep check across every modified `README.md` confirming ZERO stale pre-rename GitHub/HF URLs and ZERO residual fluff titles, while confirming every `https://huggingface.co/ahrazzle/...` link in the modified READMEs matches the live renamed slugs in `RENAME_EXECUTION_LOG_W18R2.json`.
   - Write a concise summary table to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18R4_REPO_READMES_CLEAN.md`.

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18R4_REPO_READMES.md` in strictly **`<= 18 lines`**: total repos audited, repos updated + every PR URL created, repos skipped (and why), residual stale-link count (`0`), hygiene check status, and report path.
