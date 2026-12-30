# Mission: Ship Door 55 Spherical Codes (279 N1 Improvements in d=5..12, 114 Constructions in d=33..48, 1,057 Exact Duals) to Foundation-0/quotient-lp-bounds

## Source Payload
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door55_spherical_d5_12_33_48/`
Inspect `STAGING.md` inside that directory first to follow its exact verification commands and allowlist!

## Target Repository & Staging Rules
- **Repo:** `Foundation-0/quotient-lp-bounds`
- **Branch:** `feat/spherical-codes-d5-12-d33-48-exact-duals` (off fresh `origin/main`)
- **Destination directory:** `studies/spherical-codes-d5-12-d33-48/` (do NOT touch existing `studies/`!)
- **Stage ONLY in `$HOME/.cache/pr_stage/quotient-lp-door55/`** (NEVER `/tmp`). Delete after live PR verification!
- **Exclude:** `astra_ultra_door55.log`, `vibe_*.log`, `review_integer_directions.zip` (redundant zip if unpacked `codes/` are already present — OR check size `< 15 MB` and whether `verify_spherical.py` / `SHA256SUMS` references it; keep everything `< 15 MB` and verify `find . -size +15M` is empty!), `__pycache__`, `.pyc`, any compiled `.o`/`.so`/binaries.

## Mandatory Cleanliness & Verification
1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.** Apply `apros` strictly to ALL external prose (PR title, PR body, `README.md`, `REPORT.md`, `STAGING.md`): Raz's voice, zero em dashes (`—`), zero `@`-mentions, zero internal IDs (`Door 55`, `door55`, `Door 33`, `Door 42`, `door33`, `door42`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), zero `/home/<user>` paths, zero model/vendor/CLI names, zero duplicate URLs under `--dupes`.
2. **Public renames & consistent scrub:**
   - Rename `DOOR55_SPHERICAL_D5_12_33_48_REPORT.md` -> `REPORT.md`, `verify_door55_spherical.py` -> `verify_spherical.py` (update references inside `run_r4.sh`, `STAGING.md`, `README.md`, `REPORT.md`, `replay.sh`, etc. consistently!).
   - Run `git grep -iE 'door.?55|door.?33|door.?42|LPI-|SOP-|CS-[0-9]|Track S|KG-|[REDACTED_SECRET:unix_home_path]|codex|astra|claude|opus|gemini|mistral|vibe'` across the staged study -> MUST return ZERO matches!
3. **Full Verification Inside Final Staged Clone (`CUDA_VISIBLE_DEVICES=""`):**
   - Run `python3 -I -B verify_spherical.py --tests-only` -> MUST exit `0` (`31/31` mutations rejected!).
   - Run `./run_r4.sh` (`-I -B`, `-I -O -B`, `-I -B -W error`) -> ALL 3 MUST exit `0` with byte-identical stdout! Refresh `R4.txt` if script name changed and verify `verify_spherical.py --expect` passes!
   - Regenerate `SHA256SUMS` over all committed files in `studies/spherical-codes-d5-12-d33-48/` (excluding `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` exits `0` (`100% OK`).
4. **Mandatory `apros` Gate (`--dupes --strict`):**
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on PR title, PR body, `README.md`, `REPORT.md`, and `STAGING.md` -> ALL MUST exit `0` with `0` failures and `0` warnings!
5. **Open PR & Verify Live:**
   - Commit, push branch, open PR via `gh pr create --repo Foundation-0/quotient-lp-bounds --base main --head feat/spherical-codes-d5-12-d33-48-exact-duals ...`.
   - Re-fetch live PR title and body via `gh pr view <num> --repo Foundation-0/quotient-lp-bounds --json title,body` and re-run `verify_apros_gate.py --dupes --strict` on BOTH!
   - Delete `$HOME/.cache/pr_stage/quotient-lp-door55/` after live verification.
6. **Write Receipt:**
   - Save concise verification receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door55_spherical_d5_12_33_48/QUOTIENT_LP_DOOR55_PR_RECEIPT.md`.
