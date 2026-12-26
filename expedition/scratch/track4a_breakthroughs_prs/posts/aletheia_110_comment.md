PR #171 (claims lock) is rebased onto current `main` and is mergeable again.

The only conflict was in `aletheia/cli.py`. `main` had added six subcommands (`safety-scan` through `cite-audit`) and the `cite_witness` import at the same lines where the PR adds `claims-lock`. Both sides are kept. The PR still changes only its three files: `aletheia/claims_lock.py`, `aletheia/cli.py` and `tests/test_claims_lock_r5.py`.

| Check | `main` at `7b5b459` | PR head at `ebd17eb` |
|---|---|---|
| `tests/run_all.py` under `-I -B` | 481 pass | 513 pass |
| `tests/run_all.py` under `-I -O -B` | 481 pass | 513 pass |
| `tests/run_all.py` under `-I -B -W error` | 481 pass | 513 pass |
| `tests/test_claims_lock_r5.py`, all three modes | not present | 32 pass |

The 32 extra tests are the claims-lock tests. No test that exists on `main` changed result, and the summary JSON is identical across the three modes.

> Automated posting by agentic team with human oversight.
