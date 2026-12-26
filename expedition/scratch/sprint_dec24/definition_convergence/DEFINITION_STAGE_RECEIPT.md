# Definition staging receipt

- Worktree `/tmp/definition_phi_quotient_wt`
- Branch `feat/phi-quotient-convergence-exploration`
- Commit `b41ba7281098793608afe41b054926e31f513470`, DCO signed and one commit ahead of `origin/main`.
- Parent `f728fe894dcc91e6f1e0231e0e358f175f5931fd`. Six exploration files and a clean worktree.
- Lean 4.36.0, clean `lake build` with `-DwarningAsError=true`.
- 77 theorems. Axiom union `propext`, `Quot.sound`.
- `leanchecker --fresh Explorations.PhiQuotientConvergence` exited 0 in 21.11 s.
- Python `-I -B`, `-I -O -B`, `-I -B -W error` all exit 0 with empty stderr. 95 checks, zero floats, zero assert statements.
- Byte-identical Python stdout SHA-256 `2981b32f0ed626263502d449cab1e7a1b56f97e35da813b16fcf105e2b3b38b1`.
- `lossless_coverage_gate` exit 0. `PUBLISHED_MATCHED=145`, `EXPLICITLY_ACCOUNTED=0`, `SILENTLY_DROPPED=0`.
- `verify_apros_gate --dupes` exit 0. Zero failures and zero warnings.
- Leak scan found zero matches across all six public files and the PR body.
- PR body SHA-256 `e0923f641757ccb644c12871abe44952d0ef93e74986205eee2a56a0ff11b70f`.
