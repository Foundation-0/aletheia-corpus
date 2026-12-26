# LoopedWSP staging record

Branch `fix/cli-guards-and-sparse-flops` at `bbcb650a8440cb09f62d8159bf6969c0ab42d723`.
Upstream main `faa5fa4f7fc5c0d82a7a47895ad7521d9cbc40dd` verified. Clean index and worktree, one commit, zero overlap with the 179 paths in PR #1.
CPU unittest discovery (5 new, 3 existing). `-I -B` 8/8 in 2.274s, `-I -O -B` 8/8 in 1.983s, `-I -B -W error` 8/8 in 2.202s. All RC=0.
apros `--dupes` receipts. `PR_BODY.md` RC=0 and `ISSUE_PARABOLIC_FP32.md` RC=0, each with 0 failures and 0 warnings.
Dense FLOPs matched in 285 cases. At chess n=80, R=100000, the full sparse count is 1.416e13. The 3.151e12 subtotal excludes embedding, biases, activations and residuals.
```text
 weights/more_networks/runner/README.md | 10 ++++-
 weights/more_networks/runner/flops.py  | 63 +++++++++++++++++++++++++----
 weights/more_networks/runner/looped.py | 35 +++++++++++------
 weights/run.py                         |  3 +-
 weights/run_grid.py                    | 22 +++++++++--
 weights/test_cli_guards_and_flops.py   | 72 ++++++++++++++++++++++++++++++++++
 6 files changed, 179 insertions(+), 26 deletions(-)
SHA-256 (relative to LoopedWSP)
e6a3bf18006c4f2d34c0078b94aaf6491922d2bd6a26e20d5cf39d6814d5f437  weights/more_networks/runner/README.md
4ee0790ce5db0c3d9d8dcccca4ff279d2642cec8531c8b130ed2d45dd7aa39ef  weights/more_networks/runner/flops.py
9fec3c40c4133d319c3aea030047e1c73fd4549ea113d58c199ed9e5207045ed  weights/more_networks/runner/looped.py
b828a16d3000470d064d36b3234671611b0f3530030a22f08d1804b409f2c9bf  weights/run.py
0e6e04701e3635dbe05de45fbcb3a5055fb427a81176ad89753dc4fbbfd810da  weights/run_grid.py
29f51c7c64ba5099cd3cb8589c4e2aa9be5284fdc29eee184b3cd9dfbc09def3  weights/test_cli_guards_and_flops.py
de5d76d91377b47c6f311fc5bed4f14b11fb20832fdf9ea09020ff23dcc93ebe  ../LoopedWSP_docs/PR_BODY.md
e656d166863b7c5f88d89110ea28f1845513ebf3974b14b4b3b5f8efa27a82ff  ../LoopedWSP_docs/ISSUE_PARABOLIC_FP32.md
```
