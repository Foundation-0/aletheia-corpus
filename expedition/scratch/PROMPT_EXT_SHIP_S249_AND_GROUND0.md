# Ship S249 (`pi-packing-covering-dichotomy`, 203 Unanimous-PASS Pure-Init Lean Theorems) to Foundation-0/continuum + Register in Foundation-0/ground0

Work strictly as ONE agent. Do NOT invoke subagents.

## Source Track (UNANIMOUS R2 PASS: vibe 0C/0H/0M/0L + muse 0C/0H/0M/1L, 133/133 mutate 100%, 0 audit-check findings)
- Local path: `$HOME/Projects/expedition/track-s249-pi-packing-covering-dichotomy/`
- Target public repo: `https://github.com/Foundation-0/continuum` (verify `isPrivate == false`!)
- Package slug: `pi-packing-covering-dichotomy` (under `packages/pi-packing-covering-dichotomy/` matching the exact structure of `packages/schur-steklov-galois/` and `packages/kahler-schur-ptkrein/` already on `Foundation-0/continuum` `main`!).

## Strict Hygiene & Publishing Steps
1. Clone `Foundation-0/continuum` into `$HOME/.cache/s249-ship/continuum` (using `ahrazzle` GitHub noreply git config: `38987266+ahrazzle@users.noreply.github.com` — NEVER personal email!).
2. Copy ONLY the clean public package files (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `PiDichotomy.lean`, `PiDichotomy/`, `VerifyAxioms.lean`, `verify_pi_dichotomy.py`, `test_pi_dichotomy_r5.py`, `README.md`, `LICENSE` if needed — ZERO `.lake/`, ZERO `__pycache__/`, ZERO internal `AUDIT-*`/`S249`/`EXP-Q*`/`STRIKE-*`/`KG-*`/`SOP-*`/`CS-*` strings, ZERO raw `/home/` paths, ZERO secrets!).
3. Run inside the cloned package:
   - `lake build` (`0` warnings, `0` errors) and `lake env lean VerifyAxioms.lean` (`203` declarations $\subseteq$ `[propext, Quot.sound]`).
   - `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_pi_dichotomy.py` and `test_pi_dichotomy_r5.py` (`0` warnings, `0` failures).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <pkg_dir> --safety-scan --include-host-hygiene` (`0` findings!).
   - Delete `.lake/` and `__pycache__/` before committing!
4. Add a 1-row entry in `Foundation-0/continuum` root `README.md` matching `schur-steklov-galois` and `kahler-schur-ptkrein`, push branch, open clean PR (zero internal IDs in PR title/body!).
5. Wait for GitHub Actions CI checks on the PR to turn green (poll cleanly in one Python script `sleep 15`). Once all checks pass:
   - Explicitly authorized: `gh auth switch -u 43therean`, submit factual approving review citing verified `lake build` + `VerifyAxioms` (203 decls) + green CI, and IMMEDIATELY `gh auth switch -u ahrazzle`.
   - Squash-merge the PR onto `main`, capture the exact 40-char merged `main` commit SHA and dual ISO-8601 UTC timestamps.
   - Apply the 4-layer preservation anchor on the merged `main` SHA: push annotated tag `preserve/ground0/pi-packing-covering-dichotomy`, add `preservation-critical` label on the PR, and post `PRESERVATION ANCHOR` commit comment linking to `https://github.com/Foundation-0/ground0`.
6. Clone `Foundation-0/ground0` into `$HOME/.cache/s249-ship/ground0`, add the new `pi-packing-covering-dichotomy` entry (203 pure-Init Lean theorems, exact 40-char SHA, tag, dual UTC timestamps) into `01-pi-base-polytopes-and-lattices/` + root `INDEX.md` + `PROVENANCE_MANIFEST.json` + `SHA256SUMS`, verify `scripts/verify_ground0.py` (`3x -I`, `0` findings/warnings), open PR on `Foundation-0/ground0`, wait for green CI, approve via `43therean` -> switch back to `ahrazzle` -> squash-merge!
7. Clean up `$HOME/.cache/s249-ship/` completely after remote `main` pushes are verified.
8. Write concise `<=12`-line receipt to `$HOME/Projects/expedition/scratch/EXT_SHIP_S249_RECEIPT.md`.
