You are shipping an already cross-family audited (`PASS`, zero pre-ship fixes required) discrete-geometry obstruction study to `Foundation-0/math0` as a clean pull request.

### Source Material
- Audited deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/anti_prior_sub34/deliverable/`
- Audit verdict (PASS, 0 blockers): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/anti_prior_sub34/AUDIT_FLASH_VERDICT.md`

### Target Repository & Branch
- Repo: `Foundation-0/math0`
- Branch: `study/problem51-anti-prior-obstructions` (branch cleanly from latest `origin/main` in a clean temp clone under `/tmp/ship_anti_prior_sub34` — delete `/tmp/ship_anti_prior_sub34` after pushing and verifying!)
- Target path inside repo: `studies/problem51-anti-prior-obstructions/`
- Note: Do NOT touch any files outside `studies/problem51-anti-prior-obstructions/`.

### Exact Pre-Ship Steps
1. Clone `Foundation-0/math0` fresh into `/tmp/ship_anti_prior_sub34` (`gh repo clone Foundation-0/math0 /tmp/ship_anti_prior_sub34 -- --depth=1` or shallow fetch of `main`), create branch `study/problem51-anti-prior-obstructions`.
2. Copy all files from `deliverable/` into `studies/problem51-anti-prior-obstructions/` preserving directory layout (`logs/`, sources, `FINDINGS.md`, `README.md`, `ANTI_PRIOR_SUB34_REPORT.md`, `SHA256SUMS`, etc.). Verify `sha256sum -c SHA256SUMS` passes 36/36 inside `studies/problem51-anti-prior-obstructions/`.
3. Run safety & hygiene scans on `studies/problem51-anti-prior-obstructions/`:
   - Confirm ZERO occurrences of `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, model/vendor/CLI names, or U+2014 em-dashes (`—`).
   - Confirm ZERO bare `assert` in `.py` files and confirm 3-mode Python parity on `verify.py control34.txt` (exit 0) and `verify.py near12.txt` (exit 1).
   - Confirm `README.md` and `ANTI_PRIOR_SUB34_REPORT.md` use exact Kalmanovich-Nivasch Problem 5.1 occupied-lines wording ("in every direction, an even number of parallel lines meet S").
   - Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py <file> --dupes --strict` on every Markdown file in `studies/problem51-anti-prior-obstructions/` AND on your drafted PR body file `/tmp/pr_body_sub34.md`! Fix any gate failure before pushing/posting (and if any deliverable file changes, re-seal `SHA256SUMS`).
4. Draft `/tmp/pr_body_sub34.md` in crisp, grounded, Raz-clean prose (following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` — read it first!):
   - Zero em-dashes (U+2014), zero internal IDs, zero `/home/` paths, zero hype.
   - Include exact verified scope & numbers (850,295 orbit unions, 101,309,692 repair moves, 16,769,025 cap pairs with only 2 spanning sets at any size both size 34, full `[0,4]^3` exclusion at any size, `5x4` & `6x3` cap arrays at heights `0,1,h` (`h>=3`) fail even with real middle layers, grid-independent real-space central-symmetry obstruction proof, 36/36 SHA-256 checksums, 3-mode Python parity, `-O3 -Wall -Wextra -Werror` C++ verification).
   - End `/tmp/pr_body_sub34.md` with the exact once-per-thread footer:
     `> Automated posting by agentic team with human oversight.`
   - Verify `/tmp/pr_body_sub34.md` passes `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py /tmp/pr_body_sub34.md --dupes --strict` with 0 failures!
5. Commit cleanly, push `study/problem51-anti-prior-obstructions`, and open the PR against `main` via `gh pr create --repo Foundation-0/math0 --base main --head study/problem51-anti-prior-obstructions --title "Add Problem 5.1 anti-prior sub-34 obstructions and real-space central-symmetry proof" --body-file /tmp/pr_body_sub34.md`.
6. Live verification:
   - Read back the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/live_pr_body_sub34.md` and run `verify_apros_gate.py /tmp/live_pr_body_sub34.md --dupes --strict` (0 failures!).
   - Check CI status (`gh pr checks <num> --repo Foundation-0/math0`); wait briefly (up to ~120s max) for checks to settle and record exact check results.
   - Clean up `/tmp/ship_anti_prior_sub34` and temp files in `/tmp`.
7. Write a concise receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v4_open_conjectures/anti_prior_sub34/NANO_SHIP_ANTI_PRIOR_SUB34_RECEIPT.md`
   containing: PR URL, PR number, branch, commit SHA, `SHA256SUMS` result, `apros` local+live gate results, and exact CI check states.
