# Receipt: Foundation-0/continuum trace-one Gram moment envelope
PR:      https://github.com/Foundation-0/continuum/pull/96 (open, base main 0a660aa)
Branch:  feat/trace-one-gram-moment-envelope
Commit:  dade02dedbae9fc8f3d21fe56441181efc462a5e (pushed; local HEAD == origin)
Files:   studies/trace-one-gram-moment-envelope/{README.md, REPORT.md, verify_trace_one_gram_envelope.py, lean/}
Lean:    Lean 4.36.0, pure Init; lake build rc=0 ("Build completed successfully (6 jobs)")
Axioms:  22 theorems; 0 sorry; no user axioms; standard only [propext, Classical.choice, Quot.sound]
         (sq_lt_sq_of_lt, e3_nonneg: [propext]; eq_of_sq_eq: [propext, Quot.sound])
Checker: lake env leanchecker --fresh TraceOneGram.Envelope rc=0
R4:      python -I -B / -I -O -B / -I -B -W error all rc=0, "all 52 checks passed" (12 tamper controls)
stdout SHA-256 (identical in all 3 modes, re-run from the pushed blob):
         476ae4e260f8f95263d3e1f6c9c81a026fcacfa94c1ce5825e89ca0bc7fc993d
Asserts: 0 bare assert statements; stdlib only, exact Fraction / Q(sqrt 2)
Hygiene: audit_hygiene.py on all 9 added files and the study dir: ok=True, dash=0, home=[], id=[], priv=[], pyc=0
Git:     .lake/ ignored via lean/.gitignore, not committed; 0 __pycache__ tracked
Cleanup: worktree /tmp/continuum-pr-gram-envelope removed (no --force needed)
Caveats: `apros` is not installed here, so no apros audit ran; audit_hygiene.py was the audit.
         5-charge 24/24/18 equilibrium counts are cited, not re-proved (interval atlas not re-run);
         verifier checks table consistency only. Sharpness/spectral theorem not formalised in Lean.
