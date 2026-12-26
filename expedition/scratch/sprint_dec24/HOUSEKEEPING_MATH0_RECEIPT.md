# Math0 housekeeping · 2026-12-25

- **Fast JL.** Source `5b4563d3`, `ExponentBoost.lean:213,229`. Both declarations were absent from math0 `origin/main` and 114 open PR heads. Ported to `FastJL.ExponentBoost` in the Pure-Init study with zero `sorry`, `axiom`, or `native_decide`. The rational proof uses local helpers and Init integer order lemmas.
- Guarded `lake build FastJL.ExponentBoost` returned 0 with zero warnings. Guarded `leanchecker --fresh FastJL.ExponentBoost` returned 0. Apros `--dupes` returned 0 before posting and on the exact live body. [math0 #340](https://github.com/Foundation-0/math0/pull/340)
- **Solved conjectures.** #2709 merged on 2026-12-21. Both bounds are absent from its merge snapshot and current main. A follow-up note to Raz is warranted. [solved-conjectures #2709](https://github.com/1337isnot1337/solved-conjectures/pull/2709)
- **Branches.** 28 gone refs after fetch, 16 deleted and 12 kept. Both checkouts are clean. Final `git branch -vv` shows 11 gone in `~/Projects/math0` and 1 in `publish/math0` (†). All PRs in the table are merged. A = ancestor, S = squash verified with replay-tested patches, U = local changes whose inclusion on main could not be verified.
- [Branch backup](housekeeping_backups/math0_gone_branches_20261225.txt) SHA-256 `efec8bc328bdfbb167de539087b408a48215e83de47489c867e97fd1ff181c49`. Full tip SHAs, subjects, diff stats, PR evidence, patch hashes, and final branch listings are in the backup.

| Branch | Tip | PR | Class | Action |
|---|---|---:|:---:|---|
| `content/blog-06-tusi-schur-clebsch-unity` | `28d21f20` | #327 | A | Deleted |
| `content/blog-eim1-mathematical-patterns` | `c5115014` | #326 | A | Kept (worktree) |
| `content/blog-writeups-batch-1` | `49a6cb1c` | #312 | A | Deleted |
| `feat/bell-periods-2adic-defect` | `ea3458e2feb1f954a6c69fa4eea0ca5314ac3590` | #189 | U | Kept · 7 files changed, 451 insertions(+) |
| `feat/continuum-wave-algebra-lean` | `65c2d758` | #83 | S | Deleted |
| `feat/dec05-pure-init-breakthroughs` | `b8d44b98` | #79 | S | Deleted |
| `feat/erdos-361-involution-reduction` | `05db5a27ec43048da790daf394a57c4cdb4a9340` | #187 | U | Kept · 8 files changed, 1954 insertions(+) |
| `feat/erdos-600-195-lean-theorems` | `2eee8cd513f35395404401ce19bb1c625c001a90` | #186 | U | Kept · 13 files changed, 5482 insertions(+) |
| `feat/erdos-616-644-lean-theorems` | `0bbf57da7d1483f90a9c7a955e63da33b47b2c71` | #188 | U | Kept · 8 files changed, 3008 insertions(+) |
| `feat/erdos-open-progress-batch1` | `c39907d7ce752152622434be0f06df784a316293` | #181 | U | Kept (worktree) · 224 files changed, 60451 insertions(+) |
| `feat/erh-tensor-ruzsa-braid` | `224a2d1e` | #105 | A | Deleted |
| `feat/exact-finite-witnesses-ultrametric-spectral` | `58dfe271` | #53 | A | Deleted |
| `feat/oeis-all-r-fuss-catalan-quasimodular` | `b4ae0884` | #112 | A | Deleted |
| `feat/openai-math-tensor-schanuel-abc` | `306b407f` | #91 | S | Kept (worktree) |
| `feat/portal-convergence-pure-init-theorems` | `62393cc8` | #82 | S | Deleted |
| `feat/qldpc-exact-certifier` | `b4c02d62` | #107 | A | Kept (worktree) |
| `feat/quasimetric-holonomy-universal-jerk` | `0d35611c` | #78 | S | Deleted |
| `feat/stepanov-auxiliary-frontier` | `99e9d319` | #90 | S | Kept (worktree) |
| `feat/sum-or-gap-148-q149` | `bd40c512` | #80 | S | Deleted |
| `feat/tropical-farkas-z5-and-erdos311-crossing` | `9b4dd718` | #194 | S | Deleted |
| `feat/universal-curvature-rigidity-wave` | `d9c06cf0ed2b203d11c71588fc41b3b15f3ef622` | #191 | U | Kept · 7 files changed, 5084 insertions(+) |
| `w18c-exact-matmul-collatz-grh-audits` | `6125a9a6` | #299 | S | Kept (worktree) |
| `feat/round4-pure-math-studies` † | `273ff84d` | #17 | A | Deleted |
| `feat/round5-camail-alphaxiv-math` † | `5f966226` | #18 | S | Kept (worktree) |
| `feat/s87-universal-higher-order-atlas` † | `8809a66c` | #43 | A | Deleted |
| `feat/s89-islamic-heritage-corpus-atlas` † | `5afd6db3` | #42 | A | Deleted |
| `feat/s94-wave6-convergence` † | `51c994f0` | #48 | A | Deleted |
| `studies/track-s20e-sokoban-farkas` † | `f065b123` | #49 | A | Deleted |

- **fc_fast_push.** Clean at `scratch/portal_lsernau_abc_lean/fc_fast_push`. Kept `783733803f0135c2d4ab5a5507b0b7de85dd5e17` and backed up its [ref](housekeeping_backups/fc_fast_push_ref.txt). The fork points to open #10793 at `0aecc43b`, which links all three results using placeholders. Merged math0 #190 proves all three under abc and covers the local theorem claims. [formal-conjectures #10793](https://github.com/google-deepmind/formal-conjectures/pull/10793) · [math0 #190](https://github.com/Foundation-0/math0/pull/190)
