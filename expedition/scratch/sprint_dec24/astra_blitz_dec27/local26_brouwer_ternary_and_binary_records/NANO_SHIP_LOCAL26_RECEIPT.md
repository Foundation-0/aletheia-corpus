# NANO SHIP RECEIPT: PR #411 Foundation-0/math0 (brouwer-integer-count-upper-bounds)

- PR: https://github.com/Foundation-0/math0/pull/411 (open, base main)
- Branch: study/brouwer-integer-count-upper-bounds, pushed to origin
- Target path studies/brouwer-integer-count-upper-bounds/ confirmed absent on main before copy
- Source deliverable: sha256sum -c SHA256SUMS = 35/35 OK, zero junk (.lake, __pycache__, .pyc, .o, .html); source untouched (read-only)
- Copy into target: 35/35 OK inside studies/brouwer-integer-count-upper-bounds/
- Staged: git add -f; git status --short = exactly 36 files (35 checksummed + SHA256SUMS), zero extra, zero missing
- Commit: author and committer shahid arifuddin <shahid@askaconsult.com>, no Co-Authored-By, no vendor/CLI names
- git archive HEAD:studies/brouwer-integer-count-upper-bounds extracted to /tmp/pr76_tree_check: 35/35 OK (36 files); dir deleted
- PR body figures verified against README.md / RESULTS.md: 67 bounds (32 constant-weight incl. A(28,6,11) 104,230 to 102,987 (-1,243) and A(30,12,10) 159 to 155; 35 unrestricted = 2 binary + 9 ternary + 14 quaternary + 10 quinary, with 30 stronger and 5 equal earlier literature); 42 D + 19 N + 6 S proofs; C++17 GMP + 3 Python modes + 64 corruption rejections; 7 Init-only Lean 4.37.1 modules, 127 axiom reports standard-only, leanchecker --fresh
- Apros gate on staged body: 0 failures, 0 warnings (--dupes --strict); footer present once
- PR created via gh pr create --body-file; live body read back to /tmp/pr76_brouwer67_live.md: gate 0 failures, 0 warnings; footer count 1
- CI: CodeQL pass, Analyze (actions) pass, Analyze (python) pass (gh pr checks 411 --watch exit 0)
- Cleanup: clone dir [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr76_math0_brouwer67 deleted (chmod -R u+w first); /tmp/pr76_tree_check, /tmp/pr76_brouwer67_body.md, /tmp/pr76_brouwer67_live.md deleted
- Post-cleanup source re-verify: sha256sum -c SHA256SUMS = 35/35 OK
