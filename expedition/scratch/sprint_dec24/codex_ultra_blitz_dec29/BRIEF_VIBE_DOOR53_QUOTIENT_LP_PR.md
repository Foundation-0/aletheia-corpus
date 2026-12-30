# Mission: Ship Door 53 Constant-Weight A(n,d,w) & Permutation M(n,d) Records (18 N1 Improvements) to Foundation-0/quotient-lp-bounds

## Source Payload
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door53_nonlinear_cw_perm_codes/`
Inspect `STAGING.md` inside that directory first to respect its exact allowlist and verification steps!

## Target Repository & Staging Rules
- **Repo:** `Foundation-0/quotient-lp-bounds`
- **Branch:** `feat/constant-weight-permutation-bounds` (off fresh `origin/main`)
- **Destination directory:** `studies/constant-weight-permutation-bounds/` (do NOT touch existing studies!)
- **Stage ONLY in `$HOME/.cache/pr_stage/quotient-lp-door53/`** (NEVER `/tmp`). Delete after live PR verification!
- **Exclude:** `astra_ultra_door53.log`, `vibe_*.log`, compiled binaries/objects (`*.o`, `*.so`, executables), `__pycache__`, `.pyc`, and any single file `> 15 MB` (check sizes; compress or exclude raw solver temps if any exceed 15 MB while preserving all witnesses/certificates needed by `verify_exact.py`).

## Mandatory Cleanliness & Verification
1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.** Apply `apros` strictly to ALL public prose (PR title, PR body, `README.md`, `REPORT.md`, `PROOFS.md`, `STAGING.md`): Raz's voice, zero em dashes (`—`), zero `@`-mentions, zero internal IDs (`Door 53`, `door53`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), zero `/home/<user>` paths, zero model/vendor/CLI names, zero duplicate URLs under `--dupes`.
2. **Public renames & consistent scrub:**
   - Rename `DOOR53_NONLINEAR_CW_PERM_CODES_REPORT.md` -> `REPORT.md`, `verify_door53_exact.py` -> `verify_exact.py` (update references inside `STAGING.md`, `README.md`, `PROOFS.md`, `REPORT.md`, and any scripts consistently!).
   - Run `git grep -iE 'door.?53|LPI-|SOP-|CS-[0-9]|Track S|KG-|[REDACTED_SECRET:unix_home_path]|codex|astra|claude|opus|gemini|mistral|vibe'` across the staged study -> MUST return ZERO matches!
3. **Full Verification Inside Final Staged Clone (`CUDA_VISIBLE_DEVICES=""`):**
   - Run `python3 -I -B verify_exact.py`, `python3 -I -O -B verify_exact.py`, `python3 -I -B -W error verify_exact.py` -> ALL 3 MUST exit `0` with byte-identical stdout & stderr! Refresh `R4.txt` if filenames changed and confirm byte-identical match.
   - Regenerate `SHA256SUMS` over all committed files in `studies/constant-weight-permutation-bounds/` (excluding `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` exits `0` (`100% OK`).
4. **Mandatory `apros` Gate (`--dupes --strict`):**
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on PR title, PR body, `README.md`, `REPORT.md`, `PROOFS.md`, and `STAGING.md` -> ALL MUST exit `0` with `0` failures and `0` warnings!
5. **Open PR & Verify Live:**
   - Commit, push branch, open PR via `gh pr create --repo Foundation-0/quotient-lp-bounds --base main --head feat/constant-weight-permutation-bounds ...`.
   - Re-fetch live PR title and body via `gh pr view <num> --repo Foundation-0/quotient-lp-bounds --json title,body` and re-run `verify_apros_gate.py --dupes --strict` on BOTH!
   - Delete `$HOME/.cache/pr_stage/quotient-lp-door53/` after live verification.
6. **Write Receipt:**
   - Save concise verification receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door53_nonlinear_cw_perm_codes/QUOTIENT_LP_DOOR53_PR_RECEIPT.md`.
