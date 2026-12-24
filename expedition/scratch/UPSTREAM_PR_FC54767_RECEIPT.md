# UPSTREAM PR FC54767 — Receipt

- Status: PR_OPENED
- Upstream PR: https://github.com/google-deepmind/formal-conjectures/pull/10780 (state: OPEN)
- Title: feat(OEIS/54767): link formal proof of a_5 = 781
- Proof branch: `proof/oeis-54767-a5` @ `245b73d7683c87fba16ecc23ca29d9ec069e91c7` (live on GitHub)
- Proof blob (immutable): https://github.com/ahrazzle/formal-conjectures/blob/245b73d7683c87fba16ecc23ca29d9ec069e91c7/FormalConjectures/OEIS/54767.lean
- Feat branch: `feat/oeis-54767-a5` @ `6105625148206b843dbc40887deb3c08b36f5369` (live on GitHub), off `origin/main`
- Theorem: `OeisA54767.a_5 : a 5 = 781` (namespace is `OeisA54767`, not `OEIS54767`)
- Feat diff vs origin/main: only the `a_5` attribute — `formal_proof using lean4 at "<blob URL>"`; body stays `by sorry`; `a_1`–`a_4`, `bell_period`, `conjecture` untouched (no overlap with PR #9238)
- Build: `lake --wfail build 'FormalConjectures.OEIS.«54767»'` RC=0, zero warnings/errors (feat branch)
- Axioms (proof branch): `#print axioms OeisA54767.a_5` = `[propext, Classical.choice, Quot.sound]` — no `sorryAx`, no `Lean.ofReduceBool`
- Linter: clean under `--wfail`; Palomar linter not triggered (`a_5` is `category test`, not `research solved`)
- Leak check: 0 hits for `/home/`, `Track S`, `EXP-`, `SOP-`, `LPI-`, secrets in all diffs and the PR body
- Cleanup: `/tmp/FixedA5.lean`, `/tmp/TestA5.lean`, and the local clone `scratch/upstream_pr_fc54767` removed
