# NANO_SHIP_LOCAL36_RECEIPT

PR: Foundation-0/math0 #416
https://github.com/Foundation-0/math0/pull/416
Branch: study/break100-cyclic-css-codes -> main
Commit: 6ab9acc (author and committer: shahid arifuddin <shahid@askaconsult.com>, no co-author trailer)

## Source verification
- Source deliverable sha256sum -c SHA256SUMS: 49/49 OK, exit 0 (before and after shipping)
- Zero junk (.lake/, __pycache__/, .pyc, .o, .html) in source

## Ship checks
- Target dir studies/break100-cyclic-css-codes absent on main (verified)
- Clone --depth 1 into [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr77_math0_qldpc100 (deleted after)
- Copied tree: sha256sum -c inside target: 49/49 OK
- git add -f: git status --short = exactly 50 files, all "A" under target path, zero extra
- git archive HEAD:studies/break100-cyclic-css-codes extracted to /tmp/pr77_tree_check: 49/49 OK (deleted after)

## PR body gate (apros)
- Staged body: verify_apros_gate.py --dupes --strict: 0 failures, 0 warnings
- Live body read back: 0 failures, 0 warnings; identical to staged (trailing newline only)
- Zero /home/ paths, zero internal IDs, zero em-dashes, footer present once

## CI
- CodeQL: pass
- Analyze (actions): pass
- Analyze (python): pass

## Cleanup
- Clone dir removed (chmod -R u+w first)
- /tmp/pr77_* removed (body, live, tree_check)
- Source re-verified after cleanup: 49/49 OK

## Content shipped (studies/break100-cyclic-css-codes/)
- [[800,204,20]] w=8 kd^2/n=102 (+2 over 202)
- [[952,242,20]] w=8 kd^2/n=12100/119=101.68 (+4 over 238)
- [[792,88,19]] w=6 kd^2/n=361/9=40.11 (+48 over 40)
- [[810,162,17]] w=7 kd^2/n=289/5=57.8 (+26 over 136)
- [[768,64,13]] w=5 kd^2/n=169/12=14.08 (+4 over 60)
- 10 minimum-weight logical witnesses, 3-mode Python oracle, 111/111 tamper rejections,
  C++17 exhaustive exclusions (2,034,968,735 nodes), 132 Init-only Lean 4.37.1 theorems
  replayed under leanchecker --fresh -v CyclicChecks
