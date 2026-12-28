You are a meticulous GitHub & manifest scout (read-only on all study directories; do NOT open any PRs and do NOT modify any repository).

Task: Produce an exact, zero-duplicate manifest for submitting our verified CSS qLDPC codes to `unitaryfoundation/qldpc-challenge`.

Steps:
1. Run `gh pr list --repo unitaryfoundation/qldpc-challenge --state all --author ahrazzle --limit 100 --json number,state,title,headRefName,url,createdAt` and record every PR ever opened by `ahrazzle` (merged, open, closed), extracting the `[[n,k,d]]` parameters and weight `w` from each PR title/files if needed.
2. Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/NANO_SHIP_UNITARY_QLDPC9.log` (tail/summary) and inspect `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/unitary_qldpc9_submit` (list files/git status/branches, do NOT push or open PRs; note whether it can be safely removed).
3. Inspect the submission zip / code list in each of these 6 study directories (read-only):
   - `A_LOCAL3`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local3_qldpc_records` (AUDITED & SHIPPED to math0)
   - `B_LOCAL11`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local11_qldpc_sweep2` (AUDITED & SHIPPED to math0)
   - `C_LOCAL16`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local16_qldpc_w6_gross_breaker` (AUDIT PENDING)
   - `D_LOCAL27`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local27_qldpc_ultra_frontier` (AUDIT RUNNING)
   - `E_LOCAL32`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local32_qldpc_break80_frontier` (AUDIT RUNNING)
   - `F_LOCAL36`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local36_qldpc_break100_frontier` (AUDIT PENDING)
4. Also check `gh api repos/unitaryfoundation/qldpc-challenge/contents/codes` (or repo README/CONTRIBUTING) to confirm the exact file format & PR rules required by `unitaryfoundation/qldpc-challenge` (e.g. one code per PR vs multi-code PR, required JSON/CSV/zip/matrix schema, naming conventions, live leaderboard score checks).
5. Deduplicate every code across all 6 studies by exact `(n, k, d, w)` and matrix hash / code ID against:
   - All existing `ahrazzle` PRs on `unitaryfoundation/qldpc-challenge` (merged or open)
   - Duplicates across the 6 studies themselves (if any)
6. Write a crisp, exact report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/UNITARY_QLDPC_DEDUP_MANIFEST.md` containing:
   - Summary table of existing `ahrazzle` PRs on `unitaryfoundation/qldpc-challenge` (merged / open / closed)
   - Status of `NANO_SHIP_UNITARY_QLDPC9.log` and whether `$HOME/.cache/aletheia-snaps/unitary_qldpc9_submit` is safe to delete
   - Upstream repo submission rules (single vs batch PR, exact directory/file schema)
   - Exact count & list of **READY NOW** non-duplicate codes (from already-audited `LOCAL3` + `LOCAL11`)
   - Exact count & list of **READY AFTER AUDIT** non-duplicate codes (from `LOCAL16`, `LOCAL27`, `LOCAL32`, `LOCAL36`)
   - Any cross-study duplicates or already-submitted overlaps to skip.

Keep stdout minimal and verify the file exists before exiting.
