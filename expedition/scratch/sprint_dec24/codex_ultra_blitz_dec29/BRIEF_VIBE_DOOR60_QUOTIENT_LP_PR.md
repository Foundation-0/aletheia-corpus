# Task: Package, Clean, Verify, and Ship Grassmannian Subspace-Code & Binary Covering-Code Bounds Study (`4` Strict `N1` Improvements) to `Foundation-0/quotient-lp-bounds`

You are a meticulous release engineer shipping an exact algebraic-coding & LP-duals study to `Foundation-0/quotient-lp-bounds`. Do NOT use GPU or Lean. Stage ONLY inside `$HOME/.cache/pr_stage/quotient_lp_subspace_covering` (NEVER `/tmp`). Delete the staging directory after the PR is opened.

## 1. Source Artifacts
Source directory (read-only reference):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door60_subspace_covering_codes`

Headline verified results to preserve faithfully (zero exaggeration, explicit audit scope):
- **Four strict `N1` bound improvements** over the strongest located comparators (HKKW, Kiermaier–Kurz, Kéri's Tables):
  - $A_3(10, 6; 4) \le 558,731$ (down from `558,739`, gain `8`)
  - $A_4(10, 6; 4) \le 17,110,259$ (down from `17,110,273`, gain `14`)
  - $A_5(10, 6; 4) \le 246,503,728$ (down from `246,503,751`, gain `23`)
  - $K_2(27, 2) \ge 380,673$ (up from `380,496`, gain `+177`)
- **Total certified grid:** `128` Grassmannian subspace cells ($q = 2, 3, 4, 5$; $6 \le n \le 13$; $d = 4, 6$; $k = 3, 4$) and `159` covering-code cells, plus `66,118,955` unordered projective pairs checked in exact arithmetic.
- Preserve honest disclosure of the Bayreuth API timeout noted in the report's audit scope.

## 2. Clean Staging & Scrub (ZERO Internal IDs / Host Paths / Logs / Large PDFs)
1. Clone `Foundation-0/quotient-lp-bounds` cleanly to `$HOME/.cache/pr_stage/quotient_lp_subspace_covering`. Create branch `feat/subspace-covering-exact-bounds`.
2. Inspect recent PRs (`gh pr list -R Foundation-0/quotient-lp-bounds --limit 6`) to match `studies/<slug>/` layout (e.g., `studies/subspace-and-covering-bounds/`).
3. Read `STAGING.md` in the source directory for file guidance. Copy clean artifacts (`DOOR60_SUBSPACE_COVERING_REPORT.md` -> `REPORT.md` + clean `README.md`, `verify_door60_exact.py` -> `verify_subspace_covering_exact.py`, `results.csv`, `R4.txt`, `R4_modes.sha256`, `certificates/`, `witnesses/`, `search/`, `STAGING.md`). EXCLUDE `astra_ultra_door60.log`, third-party copyright PDFs inside `prior_art/` (replace PDF links in markdown with clean public arXiv/URL citations instead of committing third-party PDFs — check `find . -name '*.pdf'` and exclude third-party PDFs!), compiled binaries (`*.o`, executables), `__pycache__`, `.pyc`, and any file `> 15 MB`. Update all internal references to renamed files.
4. Scrub EVERY occurrence of:
   - Internal IDs (`Door 60`, `door60`, `Door60`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`)
   - Local host paths (`[REDACTED_SECRET:unix_home_path]`, `shahid`, `expedition/scratch`)
   - Model/vendor/CLI names (`codex`, `astra`, `vibe`, `mistral`, `gemini`, `claude`, `opus`)
   - Em dashes and `@`-mentions.

## 3. Verification (R4 3-Flag Parity + `SHA256SUMS` + `apros --dupes --strict`)
1. Run `verify_subspace_covering_exact.py` inside the staged repo under ALL THREE R4 modes with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""` (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming exit `0`, `0` bare `assert`s, byte-identical stdout! Refresh `R4.txt` and `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK).
2. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, `search/subspace_proofs.md`, `search/lower.md`, PR title, and PR body until `0` failures!
3. Verify zero scrub grep hits (`git grep -iE 'door.?60|LPI-|SOP-|CS-[0-9]|Track S|KG-|/home/|shahid|codex|astra|vibe|mistral|gemini|claude|opus'` -> 0 hits).

## 4. Push, Open PR, Cleanup, Receipt
1. Commit cleanly, push branch, open PR on `Foundation-0/quotient-lp-bounds` via `gh pr create`, verify live title/body via `gh pr view`.
2. Delete `$HOME/.cache/pr_stage/quotient_lp_subspace_covering` completely (`rm -rf`).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door60_subspace_covering_codes/QUOTIENT_LP_DOOR60_PR_RECEIPT.md` with live PR URL, commit SHA, staged directory path, R4 3-flag parity, `sha256sum -c` result, `apros --dupes --strict` result, scrub grep `0`, and cleanup confirmation.
