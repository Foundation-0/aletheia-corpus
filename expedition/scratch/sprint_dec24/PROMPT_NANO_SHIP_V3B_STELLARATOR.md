# Ship Stellarator Coil Tradeoff Study to [REDACTED_SECRET:private_org_ref]

You are a clean, meticulous release engineer (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
Before writing or editing ANY external prose (README, docs, or PR body), MUST read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.

## Source Deliverable
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3b_stellarator_coils/deliverable/`

## Exact Task (Single PR ONLY — Do Not Touch Other PRs)
1. **Check Existing PRs on `[REDACTED_SECRET:private_org_ref]` first:**
   - Run `gh pr list --repo [REDACTED_SECRET:private_org_ref] --state open --json number,title,headRefName` to confirm no stellarator coil PR is already open and see the exact subfolder convention used by recent merged/open studies (e.g. `studies/...` as in PR #37, #39, #40).
   - Clone `[REDACTED_SECRET:private_org_ref]` into `/tmp/ship_stellarator_def` (delete `/tmp/ship_stellarator_def` before finishing!).
2. **Stage Clean Study Folder in Branch `study/stellarator-coil-tradeoffs`:**
   - Copy the verified deliverable into the repo's canonical studies directory (matching PR #39 / #40 structure, e.g., `studies/stellarator-coil-tradeoffs/`).
   - **CRITICAL HYGIENE & EXTERNAL-READY NAMING:**
     - Strip/avoid ALL internal IDs in committed filenames, headings, prose, and PR body: NO `V3b`, `R1`, `R2`, `R4`, `Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Wave-*`, `Round-*`, NO `/home/` paths, NO em-dashes (U+2014).
     - Note: files in the source deliverable named `R2_*.md` / `r2_*.py` / `r2_*.json` / `r2_*.cpp` / `r2_*.csv` have internal round tags (`R2`/`r2`). Inspect imports/references in `run_all.py` and the scripts! If renaming `r2_*` -> `audit_*` / `METHODS.md` / `THEORY.md` / `AUDIT_FINDINGS.md` breaks imports, update the internal references cleanly OR verify all scripts pass cleanly after renaming. Keep `QUASR_LICENSE.txt` intact!
     - Ensure `README.md` and top-level prose accurately reflect the honest **PARTIAL** verdict (8 coils shorten winding paths 29-32% vs two 16-coil designs, but require 37-41% more conductor and 175 MN/m peak load; 12 coils reach 0.0721% edge error at 99 MN/m; 27,229 two-period 8-coil QUASR entries exist so novelty is N0; torsion bound requires subtracting Frenet normal turns; finite-radius QA does not follow from axis-only fitting).
   - Run local verification inside the staged study folder:
     - Check `python3 -I -B -m py_compile *.py` and `python3 -I -B -W error -m py_compile *.py`.
     - Run the study's verification / `run_all.py` (or fast verifier entrypoints matching repo CI workflow in `.github/workflows/`) under `python3 -I -B` and `python3 -I -O -B` to guarantee CI will pass on the first try!
     - Recompute `SHA256SUMS` cleanly inside the staged folder and verify `sha256sum -c SHA256SUMS` passes 100%.
3. **Mandatory `apros` Gate (`0/0`):**
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, any main `.md` reports you wrote/edited, and the PR body file `/tmp/pr_stellarator_body.md`. Fix until EVERY gate returns `0/0 PASS`.
   - Include the single footer line at the bottom of the PR body: `> Automated posting by agentic team with human oversight.`
   - Verify zero `/home/` paths, zero secrets, zero binaries/weights, zero internal IDs (`rg -n '/home/|V3b|SOP-|LPI-|EXP-|Track S' .` must be clean).
4. **Push Branch, Open PR, Wait for CI & Verify Live Read-Back:**
   - Push `study/stellarator-coil-tradeoffs` and open PR on `[REDACTED_SECRET:private_org_ref]`.
   - Read back the live PR body with `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body -q .body > /tmp/live_pr_body.md` and run `verify_apros_gate.py /tmp/live_pr_body.md --dupes --strict` (`0/0`).
   - Check CI status (`gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref] --watch` or bounded check loop; if any CI job fails, diagnose, fix, push, and re-verify green!).
5. **Cleanup & Receipt:**
   - Remove `/tmp/ship_stellarator_def` and temp files.
   - Write a compact (`<=25` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANO_SHIP_V3B_STELLARATOR_RECEIPT.md` with PR URL, commit SHA, CI status, checksum count, and live `apros` gate result.
