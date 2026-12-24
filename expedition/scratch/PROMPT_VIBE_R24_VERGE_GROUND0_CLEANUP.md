Complete the final engineering & verification cleanup leg for `Foundation-0/verge` and `Foundation-0/ground0` (V0 deterministic ship on branch-protected org repos).

### Part A — `Foundation-0/verge`: Export-Completeness & Negative-Control Tamper-Rejection Gate
1. Clone `https://github.com/Foundation-0/verge.git` into `/tmp/r24_cleanup/verge` and inspect its repo layout, existing scripts/tests/certificates/manifest/export code (including any `inventory.py`, `SHA256SUMS`, `P_CTW` / certificate exporters, and pytest/unittest suites).
2. Check open PRs (`gh pr list --repo Foundation-0/verge --state open`) to avoid duplicating an existing open PR.
3. On a clean branch `feat/export-completeness-tamper-gate` off `origin/main`:
   - Add an `inventory.py`-style export-completeness + negative-control tamper-rejection verification test/gate (`tests/` or matching repo test layout, pure stdlib, ZERO bare `assert`s in standalone verifier scripts so `-I -O -B` checks everything identically, or clean `unittest`/pytest test suite that runs under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`).
   - Specifically verify:
     1. **Export completeness:** every exported artifact / certificate / manifest entry exists on disk, parses cleanly, matches its recorded SHA-256 digest, and has no missing or unregistered orphan artifact where applicable.
     2. **Negative-control tamper rejection (100% mutant kill):** working strictly in an isolated `tempfile.TemporaryDirectory()` copy (NEVER mutating tracked repo files!), systematically inject realistic tampering mutations:
        - single-byte content corruption in a certificate/artifact,
        - digest mismatch in manifest/checksums,
        - missing required exported file,
        - truncated/malformed JSON payload,
        and verify that the verifier STRICTLY REJECTS every single tampered mutation (`100%` mutant kill rate)!
   - Run the existing test suite PLUS the new gate across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (all PASS, 0 failures).
   - Run `$HOME/.local/bin/aletheia audit-check` on the modified/added files (PASS, 0 leaks, 0 unix_home_path, 0 secrets).
   - Commit cleanly, push with `git push -q -u origin feat/export-completeness-tamper-gate` (NO `--force-with-lease`), and open a PR on `Foundation-0/verge` with crisp technical prose (author: Ahraz Arifuddin, NO internal IDs like Track/EXP/LPI/SOP/CS/AUDIT/Rank, NO `[REDACTED_SECRET:unix_home_path]` paths, NO AI/model/CLI names).

### Part B — `Foundation-0/ground0`: Stray Merge-Marker Audit & Cleanup
1. Clone `https://github.com/Foundation-0/ground0.git` into `/tmp/r24_cleanup/ground0` and check open PRs (`gh pr list --repo Foundation-0/ground0 --state open`).
2. Scan `README.md`, `packages/README.md`, and the whole repo for stray git conflict/merge markers (`<<<<<<<`, `=======`, `>>>>>>>`) using `rg -n '^(<{7}|={7}|>{7})'`.
3. If stray merge markers exist (and are not already fixed in an open PR):
   - Create clean branch `fix/remove-stray-merge-markers` off `origin/main`.
   - Resolve every stray merge marker cleanly preserving all accurate theorem/package content (do NOT silently drop legitimate entries!), verify 0 remaining markers repo-wide, verify any repo tests/checks still pass, run `$HOME/.local/bin/aletheia audit-check` on modified files (PASS, 0 leaks), push `git push -q -u origin fix/remove-stray-merge-markers`, and open PR on `Foundation-0/ground0` (crisp direct prose, 0 internal IDs/host paths/AI names).
4. If `origin/main` (or an existing open PR) ALREADY resolved all stray merge markers cleanly, verify with `rg` (`0` hits) and document the exact verified state in the receipt without opening an empty PR.

### Final Receipt
Write a concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/r24_verge_ground0_cleanup_receipt.txt` reporting:
- `Foundation-0/verge`: PR URL (or status), branch, commit SHA, `3x -I` test counts & mutant-kill rate (`M/M`), `audit-check` verdict.
- `Foundation-0/ground0`: marker scan counts before/after, PR URL (or verified-already-clean status + SHA), `audit-check` verdict.
