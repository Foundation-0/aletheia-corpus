# Receipt: definition PR and tracker updates (2026-12-22)

- definition PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/13 (branch feat/lifted-cone-defect-verifiers)
- commit: ac3b686 (on top of main 0d19826)
- folder: studies/lifted-cone-defect-and-pr12-lifting/ (REPORT.md, 2 verifiers)
- verify_cubic_cone_killgate.py: CHECKS=295 FAILURES=0, stdout SHA-256 d1af45e456d88957035960f65874b15c3d91733199746ded25da75f3a2ad4241
- verify_lifted_cone_and_lifting.py: CHECKS=5933 FAILURES=0, stdout SHA-256 85bed6d73980cb824977638fe10718441fc7c90d18c76dd2be5d9d1025fefca3
- R4 (-I -B, -I -O -B, -I -B -W error): rc=0, empty stderr, identical stdout; 0 bare asserts, 0 __pycache__
- self-contained: external witness loader replaced by embedded 13 witnesses (same data); second script imports scripts/verify_witt_obstruction.py from the repo
- section headers relabelled for hygiene; all numeric lines unchanged vs original runs (diff checked)
- hygiene: audit_hygiene.py ok=True on REPORT.md and both scripts (0 dashes, 0 host paths, 0 internal IDs)
- worktree wt_definition_lifted_cone removed (local branch kept)
- math0: tracker #54, comment https://github.com/Foundation-0/math0/issues/54#issuecomment-7955347419
- continuum: tracker #21, comment https://github.com/Foundation-0/continuum/issues/21#issuecomment-7955348130
- point-charges: tracker #31, comment https://github.com/Foundation-0/point-charges/issues/31#issuecomment-7955348746
- verge: tracker #2, comment https://github.com/Foundation-0/verge/issues/2#issuecomment-7955349324
- definition: no open Breakthrough Tracker issue found (open: #1, #4, #10); PR #13 is the report
- none of the 4 trackers already mentioned these PRs (checked body and all comments)
- audit_hygiene.py ok=True on all 4 comment drafts before posting (0 private mentions); temp drafts deleted
- honest scope: 0/6 open target conjectures proved; open boundaries stated in REPORT.md
