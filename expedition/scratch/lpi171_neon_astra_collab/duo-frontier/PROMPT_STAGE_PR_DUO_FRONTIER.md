# Stage Public Org PR for Foundation-0/math0: Generic Many-Term abc, Mixed Fermat–Catalan & Polynomial/Möbius Expansion

You are staging a clean, verified PR branch for `Foundation-0/math0` (our own public org repo — PR-first per SOP-11b) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-frontier/`. DO NOT run `git push` or `gh pr create`; leave the verified committed branch ready in `/tmp/pr_math0_generic_abc` so the coordinator executes the standalone push & PR creation.

## Mandatory Prose Gate (SOP-24 / apros)
BEFORE writing `README.md` or `PR_BODY_DUO_FRONTIER.md`, you MUST read:
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` (if present)
Write ALL external prose (`README.md`, `PR_BODY_DUO_FRONTIER.md`, commit messages) in Raz's composed scientific voice: direct, dense causal connections, British spelling where natural, honest about boundaries/open cases, zero stock intros, zero AI filler.

## Strict Zero-Leak Rules & Apache-2.0 Attribution
ZERO occurrences in ANY committed file, Lean comment, Python script, `README.md`, commit message, or `PR_BODY_DUO_FRONTIER.md` of:
- `[REDACTED_SECRET:unix_home_path]` or any local user/home path
- Internal tracking IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `KG-*`, `duo-frontier`, `duo-symbol`, `Track 1`, `Track 2` internal labels if tied to swarm/dialogue, `N0`/`N1`/`N2`, `B1`–`B4`)
- Model, CLI, or vendor names (`Claude`, `Fable`, `Mistral`, `Vibe`, `Codex`, `Astra`, `Gemini`, `Neon`, `Hermes`, `Ergo`, `OpenAI`, `Anthropic`, `Co-Authored-By`)
- **Attribution:** Include `LICENSE` + `NOTICE` crediting `lsernau/abc-lean` (Apache-2.0) for the upstream `New.Vojta.Inequality.LogJacobianBound` and `New.Corollaries` infrastructure.

## Step-by-Step Execution (<= 300s)
1. Clone `https://github.com/Foundation-0/math0.git` (depth 1) into `/tmp/pr_math0_generic_abc` and create branch `feat/generic-many-term-abc-and-expansion`.
2. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-frontier/` (`verify_all.sh`, all 9 `.lean` files, `oracle_duo_frontier.py`, `LICENSE`, `NOTICE`) and copy all 9 verified `.lean` modules + `oracle_duo_frontier.py` (renamed cleanly to `verify_expansion_and_abc_oracle.py`, sanitized comments!) + `LICENSE` + `NOTICE` into `studies/generic-many-term-abc-and-expansion/`.
   - Sanitize any Lean/Python comments that mention `duo-frontier`, `LPI-171`, `Neon`, `Astra`, or `[REDACTED_SECRET:unix_home_path]` WITHOUT altering any Lean proof or mathematical definition!
   - Write a crisp `README.md` (`apros` voice) documenting the exact theorem inventory (all 9 modules, 72 theorems), the 4 Lean-verified negative controls and exact open boundaries (unrestricted Browkin–Brzeziński, Möbius Case 4, non-primitive mixed powers), Apache-2.0 attribution, and reproducible Lean `v4.36.0` + `leanchecker -v` + 3× R4 oracle commands.
3. **Fresh Clean-Room Verification inside `/tmp/pr_math0_generic_abc`:**
   - Compile ALL 9 `.lean` files with `lean -DwarningAsError=true` under pinned Lean `v4.36.0` (`LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"`, upstream `abc-lean` oleans from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/build/lib/lean` and its packages) into `/tmp/pr_duo_frontier_olean` (OUTSIDE the git repo!).
   - Run `leanchecker -v` on ALL 9 modules (all 9 must exit 0!).
   - Run `verify_expansion_and_abc_oracle.py` in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, identical output, exit 0).
   - Remove `/tmp/pr_duo_frontier_olean` before committing (zero `.olean` or `__pycache__` in repo!).
4. **Zero-Leak Scan & Clean Commit:**
   - Run `rg -n` across `studies/generic-many-term-abc-and-expansion/` AND `PR_BODY_DUO_FRONTIER.md` for `/home/|LPI-|SOP-|CS-|EXP-|Claude|Fable|Mistral|Vibe|Codex|Astra|Gemini|Neon|Hermes|Ergo|Co-Authored-By|duo-frontier|duo-symbol|\bsorry\b|\badmit\b|native_decide`. Must return **0 hits**!
   - Commit on `feat/generic-many-term-abc-and-expansion` with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
5. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-frontier/PR_BODY_DUO_FRONTIER.md` (`apros` voice, zero leaks).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-frontier/STAGE_DUO_FRONTIER_SUMMARY.md` (`<=20` lines: branch, commit SHA, 9/9 leanchecker + 3/3 R4 status, leak-scan=0, PR title).
