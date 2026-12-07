# Finalize math0#74 Merge + Push Foundation-0/ground0 to GitHub main

Work strictly as ONE agent. Do NOT invoke subagents. Use compact Python + `gh` scripts (not slow one-by-one shell loops!).

## Current Verified State
- ALREADY MERGED to `main` (and `preserve/ground0/*` tags started):
  1. `Foundation-0/continuum#30` (`schur-steklov-galois`, 230 thms) -> merged `d12fcf82f43f...`
  2. `Foundation-0/continuum#31` (`kahler-schur-ptkrein`, 266 thms) -> merged `43f4e0a8e83d...`
  3. `Foundation-0/formal-claims-audit#21` (`boltzmann-lumpability-metashield`, 212 thms) -> merged `6b1347dd7220...`
- REMAINING OPEN PR:
  4. `Foundation-0/math0#74` (`strassen-spectrum-dsi`, 292 decls) — 14/15 checks PASS; waiting on `Build and audit every result` (job 142512317979).
- Public repo `https://github.com/Foundation-0/ground0` (`isPrivate: false`) ALREADY exists; local staging repo ALREADY exists in `~/.cache/ground0-build/` with all 11 topic folders `01..11` + `.github`.

## Steps
1. **Finish `Foundation-0/math0#74`:**
   - Check `gh pr checks 74 -R Foundation-0/math0`. Poll cleanly via a single Python loop (`sleep 20` up to 8 min) until `Build and audit every result` finishes. If it fails, inspect its log and fix cleanly using `ahrazzle` GitHub noreply email (`git config user.email`).
   - Once green: explicitly authorized to `gh auth switch -u 43therean`, submit a factual approving review citing verified `lake build` + `VerifyAxioms` + green CI, and IMMEDIATELY `gh auth switch -u ahrazzle`.
   - Squash-merge `Foundation-0/math0#74` onto `main`, capture its exact 40-char merged `main` commit SHA and dual ISO-8601 UTC author/committer timestamps.
   - Verify all 4 merged commits (`continuum#30`, `continuum#31`, `math0#74`, `formal-claims-audit#21`) have:
     (a) annotated Git tag `preserve/ground0/<slug>` pushed to origin (`schur-steklov-galois`, `kahler-schur-ptkrein`, `strassen-spectrum-dsi`, `boltzmann-lumpability-metashield`),
     (b) `preservation-critical` label on their PRs / Breakthrough Tracker issues,
     (c) `PRESERVATION ANCHOR` commit comment on the merged `main` SHA linking to `https://github.com/Foundation-0/ground0`.
   - Write concise `<=14`-line receipt to `$HOME/Projects/expedition/scratch/EXT_SHIP_1000_RECEIPT.md`.

2. **Finalize & Push `https://github.com/Foundation-0/ground0`:**
   - Inspect `~/.cache/ground0-build/`. Update/verify all 4 newly merged 40-char `main` SHAs + `preserve/ground0/*` tags + dual UTC timestamps are present in the right topic folders (`03-*`, `04-*`, `05-*`, `09-*`), `INDEX.md`, `PROVENANCE_MANIFEST.json`, and `SHA256SUMS`.
   - Run `scripts/verify_ground0.py` under `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — must exit `0` with `0` warnings!
   - Run leak scan confirming: `0` private repos, `0` internal tracking IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `STRIKE-*`), `0` raw `/home/` paths, `0` secrets, and `ahrazzle` noreply git identity (NEVER personal email!).
   - Commit and push cleanly to `https://github.com/Foundation-0/ground0` `main` branch!
   - Check GitHub Actions CI on `Foundation-0/ground0` after push (fix if anything fails!).
   - Delete `~/.cache/ground0-ship/`, `~/.cache/ground0-work/`, and `~/.cache/ground0-build/` ONLY AFTER verifying remote `main` push succeeded!
   - Write concise `<=16`-line receipt to `$HOME/Projects/expedition/scratch/EXT_GROUND0_PUBLISH_RECEIPT.md` with repo URL, `main` commit SHA, total entries, total certified Lean theorems, CI status, and `SHA256SUMS` digest.
