# Final Push of Foundation-0/ground0 to GitHub main

Work strictly as ONE agent. Do NOT invoke subagents.

## Verified State Already Completed
All 4 new pure-Init Lean 4.36.0 packages (1,000 theorems total) are ALREADY squash-merged onto `main` with full 4-layer preservation anchors (`preserve/ground0/<slug>` tags, `preservation-critical` labels, commit comments) — see `$HOME/Projects/expedition/scratch/EXT_SHIP_1000_RECEIPT.md`:
1. `Foundation-0/continuum` — `schur-steklov-galois` (230 thms): `d12fcf82f43f3469941b46ed742c32fb6355cc4a` (`2026-12-01T09:10:31Z`, tag `preserve/ground0/schur-steklov-galois`)
2. `Foundation-0/continuum` — `kahler-schur-ptkrein` (266 thms): `43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd` (`2026-12-01T09:11:17Z`, tag `preserve/ground0/kahler-schur-ptkrein`)
3. `Foundation-0/math0` — `strassen-spectrum-dsi` (292 decls): `df559baf3167ea8a11d01676673445474a88f3d9` (`2026-12-01T09:43:29Z`, tag `preserve/ground0/strassen-spectrum-dsi`)
4. `Foundation-0/formal-claims-audit` — `boltzmann-lumpability-metashield` (212 thms): `6b1347dd72201e31c724f8684cba6c341bae793b` (`2026-12-01T09:10:36Z`, tag `preserve/ground0/boltzmann-lumpability-metashield`)

Public repo `https://github.com/Foundation-0/ground0` (`isPrivate: false`) ALREADY exists and local staging dir `$HOME/.cache/ground0-build/` ALREADY has all 11 topic folders `01..11` + `.github` + scripts!

## Steps (fast, clean, <=15 turns!)
1. Inspect `$HOME/.cache/ground0-build/` and ensure all 4 newly merged 40-char `main` SHAs + `preserve/ground0/*` tags + dual UTC timestamps above are properly recorded in the matching topic folders (`03-*`, `04-*`, `05-*`, `09-*`), root `INDEX.md`, `PROVENANCE_MANIFEST.json`, and `SHA256SUMS`.
2. Run `scripts/verify_ground0.py` under `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — must exit `0` with `0` warnings!
3. Run a full leak scan across the entire repo confirming: `0` private repos, `0` internal tracking IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `STRIKE-*`), `0` raw `/home/` paths, `0` secrets!
4. Confirm `git config user.name` and `git config user.email` use the `ahrazzle` GitHub noreply address (NEVER personal email!) and `gh auth status` is on `ahrazzle`.
5. Commit and push cleanly to `https://github.com/Foundation-0/ground0` `main` branch!
6. Wait up to 90s for GitHub Actions CI on `Foundation-0/ground0` to pass (fix & push if anything fails!).
7. After verifying remote `main` commit exists on GitHub, delete `$HOME/.cache/ground0-ship/`, `$HOME/.cache/ground0-work/`, and `$HOME/.cache/ground0-build/`.
8. Write a concise `<=16`-line receipt to `$HOME/Projects/expedition/scratch/EXT_GROUND0_PUBLISH_RECEIPT.md` with repo URL, `main` commit SHA, entry count, total certified Lean theorems, CI status, and `SHA256SUMS` digest.
