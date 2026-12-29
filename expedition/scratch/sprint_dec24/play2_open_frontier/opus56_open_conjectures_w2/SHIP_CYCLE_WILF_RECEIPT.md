# CycleWilf ship receipt

- math0 PR: https://github.com/Foundation-0/math0/pull/445
- Branch: `study/cycle-wilf-nontrivial-equivalence`
- Commit: `8b33276439e838b980582b93d6567fa4443dc2f3` (required single author identity, zero co-author trailers)
- Files: 15 (14 checksummed files plus `SHA256SUMS`)
- `sha256sum -c SHA256SUMS`: 14/14 OK staged, 14/14 OK from `git archive HEAD`
- Hygiene: zero forbidden directories, bytecode, em dashes, internal IDs, host paths, secrets, or broken relative links
- `python3 -I -B src/check_bijection.py 6`: PASS (also `-I -O -B` and `-I -B -W error`)
- apros gate `--dupes --strict`: README 0/0, staged PR body 0/0, live PR body 0/0, staged issue comment 0/0, live issue comment 0/0
- Live CI/CodeQL on PR #445: `CodeQL` SUCCESS, `Analyze (actions)` SUCCESS, `Analyze (python)` SUCCESS
- Issue comment: https://github.com/google-deepmind/formal-conjectures/issues/12708#issuecomment-8165025145
- Honest credit: explicitly states this is not the first mathematical proof and credits Caleshu/math-conjectures, blakestone-x/math, and Matthew-Eucaristo/math-problems in both PR and comment
- `ship_work/` deleted after verification
