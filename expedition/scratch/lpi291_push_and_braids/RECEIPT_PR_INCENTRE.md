# Receipt: incentre-lattices cubic Gram envelope duality
PR:       https://github.com/Foundation-0/incentre-lattices/pull/138 (open, base main b5fe513)
Branch:   feat/cubic-gram-envelope-duality
Commit:   e9c9f5103c1e60b11e409287caa3e4d22902bb2b (pushed; local HEAD == origin)
Files:    studies/cubic-gram-envelope-duality/{README.md, REPORT.md, verify_incentre_cubic_duality.py}
Root README: not changed (it has no studies index to extend)
R4:       -I -B / -I -O -B / -I -B -W error all rc=0, empty stderr, identical stdout
stdout SHA-256: 9784d61f61d44ea01f62a7e9895229616ecce78e7ef2c20ea3ef24c019d6755c
Checks:   1315 exact checks, 14 tamper controls all rejected, 0 bare asserts, 0 floats, 0 __pycache__
Hygiene:  audit_hygiene.py ok=True on all 3 files, the dir, the PR body and the tracker comment (dash=0, home=0, id=0, priv=0)
Tracker:  open Breakthrough Tracker #122 exists; comment https://github.com/Foundation-0/incentre-lattices/issues/122#issuecomment-7955295984
Worktree: wt_incentre_cubic removed with no --force; confirmed gone (ls and worktree list)
Caveats:  checker fixed one wrong constant in my own identity (27, not 3) before commit.
          The IncentreSq k-recurrence and the all-omega heptagon join are inputs, not re-derived; stated in REPORT.
          `apros` not installed here; audit_hygiene.py was the audit. Tracker topic is only loosely related.
