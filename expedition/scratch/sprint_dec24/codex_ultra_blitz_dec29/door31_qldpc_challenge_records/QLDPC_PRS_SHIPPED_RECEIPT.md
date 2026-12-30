# qLDPC PR shipping receipt

29 December 2026. CPU only (`CUDA_VISIBLE_DEVICES=""` throughout). No Lean builds.

## Part A — Foundation-0/math0 build-in-public PR

- PR: https://github.com/Foundation-0/math0/pull/455
- Branch: `studies/qldpc-css-frontier` (from `origin/main` = `b2654c27`)
- Commit: `86d1032796aaf233269c44fdf641ce8b74ea44d0`
- Content: `studies/qldpc-css-frontier/` (README.md, SHA256SUMS over 38 files, verify_independent.py, codes/, certs/, circuits/, notes/, routing/). Total 368 KB.
- R4 3/3 independent re-verification inside the staged directory, all rc=0 with identical result sets:
  - `python3 -I -B verify_independent.py` → `PASS 6 codes and 12 memory experiments`
  - `python3 -I -O -B verify_independent.py` → same
  - `python3 -I -B -W error verify_independent.py` → same
  - (run with the frozen challenge venv Python 3.13.18, stim 1.16.0, networkx 3.6.1; system python3 has no stim)
- Bare-assert AST scan of the committed verifier: 0 assertions. No host paths, internal IDs or secrets in any committed file.
- apros gate (`verify_apros_gate.py --dupes --strict`): README 0/0, PR body 0/0 (re-checked on the live body), commit message 0/0.
- Note: `git worktree add` and full checkouts in `/tmp` failed on the tmpfs user quota, so the PR was staged from a sparse shared clone at `/tmp/math0_qldpc_pr` (only the new study directory in the working tree).

## Part B — upstream freshness gate

- Live `unitaryfoundation/qldpc-challenge` main at check time: `cd3e7d9291242ddd941e505cedd884623107cfc8`, exactly the pinned snapshot. Nothing merged since the pin.
- Open PRs at check time: 33. None adds or revises any of the six codes (`76-13-5`, `21-9-3-b`, `18-6-3`, `21-7-3`, `9-5-2-b`, `13-9-2`); no open PR title or branch matches those parameters.
- Result: all six codes survived; none skipped.
- Fork `ahrazzle/qldpc-challenge` synced by fast-forward to `cd3e7d9291242ddd941e505cedd884623107cfc8` before branching.

## Part B — upstream PRs

Each code was applied on its own clean branch `submit/<slug>` from upstream main `cd3e7d92`, then verified inside the checkout with the repository's official suite (all rc=0): `qldpc_verify.py`, `circuit_verify.py`, `certify.py`, `check_validator_integrity.py`, `check_authorship.py`, `check_added_blobs.py`, `check_tree_consistency.py`, `check_orphans.py`, `check_size_budget.py`, `check_certs.py`, `check_prose.py`, `verify_all.py` (12092/12092 passed for every code).

| Code | PR | Commit | Official verifier | apros gate (live body) |
| --- | --- | --- | --- | --- |
| `76-13-5` | https://github.com/unitaryfoundation/qldpc-challenge/pull/19060 | `b9ee8b9373af4be3473cee6325e6815e8b8754e2` | 13/13 rc=0 | 0/0 |
| `21-9-3-b` | https://github.com/unitaryfoundation/qldpc-challenge/pull/19061 | `8d6e6a3095da69fc842372ba7b18fef167027045` | 13/13 rc=0 | 0/0 |
| `18-6-3` | https://github.com/unitaryfoundation/qldpc-challenge/pull/19062 | `d4fcb932f6800d8eb2a1bd849026b3e4f130ab89` | 13/13 rc=0 | 0/0 |
| `21-7-3` | https://github.com/unitaryfoundation/qldpc-challenge/pull/19063 | `5309bb14ba3d28b54632822eec2931a5ba43f8f1` | 13/13 rc=0 | 0/0 |
| `9-5-2-b` | https://github.com/unitaryfoundation/qldpc-challenge/pull/19064 | `7179b5bb0fac328b434847ac8e0069d07167f1b3` | 13/13 rc=0 | 0/0 |
| `13-9-2` | https://github.com/unitaryfoundation/qldpc-challenge/pull/19066 | `76ffc9bdcec5510c4d6bd569c591004cb515305e` | 13/13 rc=0 | 0/0 |

All six PRs confirmed OPEN via `gh pr view`. Each diff touches exactly five files (`codes/<slug>.json`, `certs/<slug>.json`, `circuits/<slug>/memory_{x,z}.stim`, `notes/<slug>.md`). Live diffs scanned: zero em dashes, zero `/home/` paths. PR bodies match `drafts/<slug>.md` byte-for-byte apart from a trailing newline added by GitHub. PRs were created about 2 s apart.

## Deviations and judgement calls

- `patches/21-9-3-b.patch` line 538 carried an em dash in the notes title (`# [[21,9,3]] — complete-graph ...`). It was replaced with a colon at staging time (`/tmp/qldpc_pr_stage/21-9-3-b.patch`); the records copy was left untouched. The submitted note title now reads `# [[21,9,3]]: complete-graph incidence checks with six CNOT slots`. The math0 mirror copy was fixed identically.
- The code JSONs keep `provenance.model` / `provenance.harness` as produced by `prepare.sh`. The upstream merge gate refuses an empty `provenance.model`, so removing them would fail the official verifier; they were kept so every PR passes RC=0. Flagging this against the literal "zero model names in committed files" rule for your call.
- Unspaced en dashes in numeric ranges (`sites 1–3, 4–6` in `notes/13-9-2.md`) were kept; they are typographically standard ranges, not clause punctuation, and the upstream verifier accepted them.
- Commit messages carry no agent trailer, per the mission's hard rule.
- The pre-existing `.runs/<slug>` checkouts in this records directory were used as the verification worktrees (no new full clones). Their `submit/<slug>` branches hold the shipped commits; the original `candidate/<slug>` branches are unchanged.

## Cleanup

- Removed: `/tmp/math0_qldpc_pr` (sparse math0 clone), `/tmp/qldpc_pr_stage` (patch copies, runner script, verification logs), `/tmp/qldpc_r4` (R4 logs), `/tmp/math0_qldpc_pr_body.md`, `/tmp/math0_live_body.md`, `/tmp/math0_commit_msg.txt`.
- No temporary git worktrees were left registered; no full repositories were cloned into `expedition/`.
