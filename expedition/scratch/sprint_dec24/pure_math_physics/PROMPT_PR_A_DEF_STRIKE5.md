You are a PR Packaging & Publication Worker (`rote_packaging` — Aletheia SOP-11b/14/24).
Task: Open a clean, folder-first public PR on `[REDACTED_SECRET:private_org_ref]` shipping the verified Dilation-Defect-Coercivity Unification & Obstructions module (standalone Lean 4.37.1 + dual R4 exact verifiers + monograph).

Source artifacts (DO NOT modify these originals):
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike5_carbon_unification/
    - DilationDefectCoercivityUnification.lean
    - verify_carbon_unification.py
    - verify_carbon_unification_independent.py
    - CARBON_UNIFICATION_AND_OBSTRUCTION_MONOGRAPH.md

MANDATORY HYGIENE & WRITING GATES (SOP-11b / SOP-24 `apros`):
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST and follow it strictly on ALL prose (README.md, monograph copy, PR title & PR body).
2. SCRUB ZERO-LEAK POLICY on EVERY staged file (`.lean`, `.py`, `.md`, PR body, commit message):
   - ZERO `[REDACTED_SECRET:unix_home_path]` or local user paths
   - ZERO internal IDs (`Strike 1..6`, `LPI-*`, `SOP-*`, `CS-*`, `K-06`, `EXP-Q*`, `Track S*`, `AUDIT-*`, `#8885`, `buckmaster-carbon`, `buckmaster_nye_strike5*`)
   - ZERO AI model/vendor/CLI names (`Gemini`, `Carbon`, `Neon`, `Claude`, `Opus`, `Codex`, `Astra`, `Mistral`, `Vibe`, `Anthropic`, `OpenAI`, `Google`)
   - ZERO em-dashes (`—`) or en-dashes (`–`) in prose; British spelling; unique URLs only; include the standard automated-posting blockquote from `apros/SKILL.md` at the top of the PR body.
   - IMPORTANT: Inspect `DilationDefectCoercivityUnification.lean`, `verify_carbon_unification.py`, `verify_carbon_unification_independent.py`, and `CARBON_UNIFICATION_AND_OBSTRUCTION_MONOGRAPH.md` with `rg -n` for ANY local path (`/home/`), internal ID (`Strike`, `LPI-`, `SOP-`, `K-06`, `Track S`, `#8885`), or model name! If a `.lean` comment contains a local path or internal ID, sanitize ONLY comments/strings while keeping every theorem identical, AND if `.lean` was modified AT ALL, re-run `[REDACTED_SECRET:unix_home_path]/.elan/bin/lean -o` + `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh` wrapped with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- ...` and verify `RC=0`! If `.py` scripts are copied, run them in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) from the staged directory and confirm byte-identical `RC=0`!
   - Also check `Foundation-0/f0#74` glossary honesty: never claim "human-verified PROVEN" or replay of the 1.36 TB H200 dataset; state clearly that all 63 theorems are standalone Lean 4.37.1 (`lean -o` + `leanchecker --fresh`) machine-checked bare-operator & rational-certificate theorems paired with dual exact Python verifiers.

EXACT EXECUTION STEPS:
1. Clone `[REDACTED_SECRET:private_org_ref]` cleanly into `/tmp/pr_stage_def_dilation_unif` (`gh repo clone [REDACTED_SECRET:private_org_ref] /tmp/pr_stage_def_dilation_unif -- --depth 1`), inspect top-level folder layout (follow existing folder conventions, e.g. `dilation-defect-coercivity/` or `lean/dilation-defect-coercivity/` — check existing PRs/dirs first via `ls` and `gh pr list --repo [REDACTED_SECRET:private_org_ref] --limit 5`).
2. Create branch `feat/dilation-defect-coercivity-unification` off `main`.
3. Stage clean files in the new folder:
   - `DilationDefectCoercivityUnification.lean`
   - `verify_dilation_unification.py` (clean public name for `verify_carbon_unification.py`, verify relative paths work standalone!)
   - `verify_dilation_unification_independent.py`
   - `MONOGRAPH.md` (sanitized copy of `CARBON_UNIFICATION_AND_OBSTRUCTION_MONOGRAPH.md`)
   - `README.md` (crisp, `apros`-verified overview with exact commands to compile & check)
   - `SHA256SUMS.txt` (for all staged files in the folder)
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `MONOGRAPH.md`, and `/tmp/pr_stage_def_dilation_unif/PR_BODY.md` — MUST return `0 errors, 0 warnings` on every single file!
5. Run final grep hygiene check across all staged files for `/home/`, `Strike`, `LPI-`, `SOP-`, `K-06`, `Gemini`, `Carbon`, `Neon`, `Opus`, `Astra`, `Codex`, `Mistral`, `Vibe` -> MUST be 0 hits!
6. Run `python3 -I -B` (and `-I -O -B`, `-I -B -W error`) on both staged Python verifiers -> MUST pass byte-identically! Confirm `DilationDefectCoercivityUnification.lean` SHA-256 matches verified copy (or re-verify via `--pool lean` guard if touched).
7. Commit cleanly (single commit, clean public message), push branch (`git push -u origin feat/dilation-defect-coercivity-unification`), open PR via `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head feat/dilation-defect-coercivity-unification --title "..." --body-file /tmp/pr_stage_def_dilation_unif/PR_BODY.md`.
8. Read back the live PR body via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json url,number,state,body` and run `verify_apros_gate.py --dupes --strict` on the live read-back body (`0/0` PASS).
9. Clean up `/tmp/pr_stage_def_dilation_unif` and write compact receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PR_A_DEF_DILATION_UNIF_RECEIPT.md`
   containing PR URL, PR number, commit SHA, staged folder path, file SHA-256s, verifier R4 parity verdict, and live `apros` `0/0` PASS output.
