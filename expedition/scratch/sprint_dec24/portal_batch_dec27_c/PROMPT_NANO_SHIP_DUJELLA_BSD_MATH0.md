# Ship Dujella 2026 High-Rank Torsion & BSD Mellin-Bound Stress-Test Study to Foundation-0/math0

You are a meticulous release engineer (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
Before writing or editing ANY external prose (PR body or any edited markdown), MUST read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.

## Source Deliverable (Already Verified Across 6 Flag Combinations, 13/13 Controls Rejected, SquareGate.lean Included)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_c/bsd_dujella_strike/deliverable/`

## Exact Task (Single Clean PR ONLY on `Foundation-0/math0`)
1. **Check Open PRs & Clone Repo:**
   - Run `gh pr list --repo Foundation-0/math0 --state open --json number,title,headRefName` to avoid branch/folder collisions.
   - Clone `Foundation-0/math0` into `/tmp/ship_dujella_bsd_math0` (remove before finishing!).
2. **Stage Clean Study Folder in Branch `study/dujella-torsion-bsd-mellin-stress-test`:**
   - Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_c/bsd_dujella_strike/deliverable/` into `studies/dujella-torsion-bsd-mellin-stress-test/`.
   - Check if `verify_dujella_bsd.py` or `independent_crosscheck.py` reads any files from `raw_t0/dujella/` via relative or `/home/` paths!
     - If they reference `/home/` or `../raw_t0/`, check carefully: if self-contained data or bundled minimal public excerpts are needed, copy only what's required (or verify clean relative path!) so the study runs 100% standalone inside `studies/dujella-torsion-bsd-mellin-stress-test/` with ZERO `/home/` path references!
   - Run hygiene sweep: `rg -n '/home/|V[0-9]|M[0-9]|R1|R2|R4|SOP-|LPI-|EXP-|Track S|—' studies/dujella-torsion-bsd-mellin-stress-test/` -> fix any internal IDs, `/home/` paths, or em-dashes (U+2014) without breaking code or mathematical notation (note `M` in math expressions is fine; strip internal IDs like `M1`/`M2`/`M3`/`V6`/`R2`/`SOP-`!).
   - Verify BOTH `verify_dujella_bsd.py` and `independent_crosscheck.py` pass under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` inside the staged folder (zero warnings, byte-identical receipts!).
   - Also check `SquareGate.lean` compiles cleanly if Lean is in PATH (optional receipt note; never commit `.lake/`).
   - Regenerate `SHA256SUMS` cleanly if any file changed and verify `sha256sum -c SHA256SUMS` exits `0`.
3. **Mandatory `apros 0/0` Gate:**
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, `DUJELLA_BSD_STRESS_TEST.md`, and `/tmp/pr_dujella_body.md`. Fix until ALL return `0/0 PASS`!
   - End the PR body cleanly with the single line: `> Automated posting by agentic team with human oversight.`
   - Highlight: ICARM #5641 18 points & 52-digit regulator verified, 80-digit real period, rank >= 36 over Q(sqrt(-3)), all 26 quadratic-field torsion structures audited (including 2026 Benamara & Costa-Lozano-Robledo witnesses), 4 parity-conditional rank upgrades kept honestly PARTIAL, and the sharp 23x absolute-Mellin-term obstruction against transferring the 389A1 rank-2 odd-square Sha bound directly to rank 18 (`SquareGate.lean`).
4. **Push, Open PR, Live Read-Back & CI Check:**
   - Push `study/dujella-torsion-bsd-mellin-stress-test` and open PR on `Foundation-0/math0`.
   - Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body -q .body > /tmp/live_dujella_pr.md` and run `verify_apros_gate.py /tmp/live_dujella_pr.md --dupes --strict` (`0/0 PASS`).
   - Check CI (`gh pr checks <num> --repo Foundation-0/math0`); fix if anything fails!
5. **Cleanup & Receipt:**
   - Delete `/tmp/ship_dujella_bsd_math0` and temp files.
   - Write compact (`<=25L`) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_c/NANO_SHIP_DUJELLA_BSD_RECEIPT.md` with PR URL, commit SHA, checksum count, live `apros` gate result, and CI status.
