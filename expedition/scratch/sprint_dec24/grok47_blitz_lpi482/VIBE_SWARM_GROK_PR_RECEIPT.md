# Vibe Swarm Grok PR Receipt

## Published artifacts

- PR: https://github.com/ahrazzle/vibe-swarm/pull/4
- Issue comment: https://github.com/ahrazzle/vibe-swarm/issues/2#issuecomment-8272941868
- Commit: `79abd612ddc107cc20fc7d48307c0393535889ab`
- Branch: `feat/grok-4.7-backend`
- PR base: `feat/external-peer-and-codex-backend`

The remote branch head and the PR head both equal the commit above.

## Verification

- Git worktree: clean before and after the R4 run and publication.
- Host-path scan: 0 matches for `/home/` in tracked files at the commit.
- Internal-ID scan: 0 matches for `LPI-*`, `SOP-*`, or `EXP-Q*` in tracked files at the commit.
- `python3 -I -B tests/run_r4.py`: `PASS 3 modes x 2 suites, identical stdout per suite, empty stderr`.
- Unit suite: `PASS 20 named checks` (20/20).
- Mutation suite: `PASS 88/88 mutations killed (100%), 0 survivors`.
- Live swarm at comment posting: `grok47-pisot-witt-fmm` reported `grok-math`, `astra-prover`, and `mistral-oracle` in `working` state on the Grok, Codex, and Vibe backends respectively.

## apros gates

Command: `verify_apros_gate.py --dupes --strict`.

| Surface | Staged draft | Live read-back |
| --- | --- | --- |
| PR #4 body | 0 failures, 0 warnings | 0 failures, 0 warnings |
| Issue #2 comment | 0 failures, 0 warnings | 0 failures, 0 warnings |

The live PR body was read with `gh pr view 4 --repo ahrazzle/vibe-swarm --json body -q .body`. The live issue comment was read through the GitHub API using comment ID `8272941868`. Each read-back differed from its staged file only by one extra trailing newline from the read-back command.

## Known limitation

`SHA256SUMS.txt` was not regenerated in the requested commit. Its check reports mismatches for the eight files changed by that commit. The commit was not altered, and this limitation is also stated in the PR body.
