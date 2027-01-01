# Issue #1 Maiden Eval Comment - Posting Receipt

## Comment URL

https://github.com/ahrazzle/grok-swarm/issues/1#issuecomment-8275081631

## Local gate (pre-post)

Command: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict ./ISSUE1_MAIDEN_EVAL_COMMENT.md`

Result: PASS, 0 failures, 0 warnings, exit 0.

## Live read-back gate (post-post)

Command: `gh api repos/ahrazzle/grok-swarm/issues/1/comments --jq '.[-1].body' > ./ISSUE1_LIVE_READBACK.md` then `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict ./ISSUE1_LIVE_READBACK.md`

Result: PASS, 0 failures, 0 warnings, exit 0.

## Content diff (local vs live)

Identical except for a single trailing newline added by the GitHub API.

## Oracle replay receipts (pre-post verification)

`python3 -I -B oracle_rmsnorm_radial_split.py` -> `RESIDUAL=0`, `ARITHMETIC=fractions.Fraction`, `RC=0`.

`python3 -I -B oracle_block_unmask_gate.py` -> `ceiling 1/576`, `ind_err 8`, `unconst_err 16`, `alike 4 0 8`, `pzt 4 0 8`, `gap_alike 141077/135360`, `pzt_minus_t_parallel_ones True`, `RC=0`.
