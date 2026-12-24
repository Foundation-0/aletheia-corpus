# Math0 verification receipt | 2026-12-21

Base commit: `321577cd7484938430ff29adcd4f0e1a641c8aea`. Python 3.14.8. Both conjectures remain open.

- Branch: `feat/frankl-union-closed-zero-axiom`
  - Commit: `60c724f2aeaab958d653bd8e746482fc7ae03265`
  - Worktree: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_frankl_wt`
  - Lean 4.36.0 rc=0 (14.694s), default 4.37.1 rc=0 (11.493s); 0 warnings, 0 imports, 0 sorry, 0 axioms (`[]`, 60/60 guards).
  - R4 modes `-I -B`, `-I -O -B`, `-I -B -W error`: rc=0/0/0, stderr empty; runtimes 0.136s, 0.135s, 0.127s.
  - R4 stdout SHA-256: `020dbe00160c9cc6b766638e85ed70bdce1d67b7da2950618650ce386deb49a6` (all three).
  - apros README: 0 FAIL / 0 WARN; PR body: 0 FAIL / 0 WARN.
  - PR body: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_frankl_pr_body.md`. Clean worktree, 0 bytecode caches.

- Branch: `feat/conway99-obstructions-zero-axiom`
  - Commit: `98b713913c23aab33256c1ece1a0be8dc6f829e4`
  - Worktree: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_conway99_wt`
  - Lean 4.36.0 rc=0 (29.319s), default 4.37.1 rc=0 (26.187s); 0 warnings, 0 imports, 0 sorry, 0 axioms (`[]`, 42/42 guards).
  - R4 modes `-I -B`, `-I -O -B`, `-I -B -W error`: rc=0/0/0, stderr empty; runtimes 3.391s, 3.206s, 3.297s.
  - R4 stdout SHA-256: `8625a19a92749a2315cbac88352277bf30c1c8650d7606e1cfdb3cc168556fa1` (all three).
  - apros README: 0 FAIL / 0 WARN; PR body: 0 FAIL / 0 WARN.
  - PR body: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/math0_conway99_pr_body.md`. Clean worktree, 0 bytecode caches.

Both commits authored and committed by Ahraz Arifuddin. Local branches only.
Both committed CI verification steps passed locally, including the hygiene audit, Lean kernel replay and pinned stdout digest. Remote CI has not run.
