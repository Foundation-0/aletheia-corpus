# NANO SHIP RECEIPT: PR #405 (Foundation-0/math0)

- PR: https://github.com/Foundation-0/math0/pull/405
- Branch: study/permutation-arrays-records -> main
- Commit: e1425a5, author and committer shahid arifuddin <shahid@askaconsult.com>, no co-author trailer
- Path added: studies/permutation-arrays-records/ (32 files: 31 checksummed + SHA256SUMS)

## Verification chain
- Source sha256sum -c SHA256SUMS: 31/31 OK, zero junk; re-verified 31/31 OK after shipping
- Target path absent on main before copy: confirmed
- Copy verified in target: 31/31 OK
- Staged: exactly 32 files, all additions, zero extra, zero missing
- git archive HEAD:studies/permutation-arrays-records extracted: 31/31 OK, 32 files
- PR body gate (staged and live read-back): 0 failures, 0 warnings, footer exactly once
- CI: CodeQL pass, Analyze (actions) pass, Analyze (python) pass

## Cleanup
- Clone dir [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr70_math0_perm11 deleted
- /tmp/pr70_perm11_body.md, /tmp/pr70_perm11_live.md, /tmp/pr70_tree_check deleted

## Deviation from brief (flagged)
- Brief said "330 tamper rejections"; the deliverable itself and a fresh run of
  tamper.py both give 264 (11 files x 4 attacks x 2 oracles x 3 modes;
  tamper.py asserts count == 264; verification.txt says 264). The PR body
  states the verified 264. All other figures matched the source exactly:
  31,776 bijections, 60,646,128 pairwise checks, 31/31 zero-axiom Lean checks.
