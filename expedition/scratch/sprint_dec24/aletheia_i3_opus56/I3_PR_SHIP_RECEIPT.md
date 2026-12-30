# VERDICT: I3_PR_BLOCKED

The I3 (`satisfiable-hypothesis` witness guard) patch could not be shipped as a clean,
isolated PR against `origin/main`, because its entire baseline is an open, unmerged
pull request. No commit was created, nothing was pushed, and no PR was opened. The
read-only source tree was not modified. Details and the exact blocker are below.

## 0. Repository identity (important correction)

The task named the target `Foundation-0/aletheia-s168-velocity-engine`. No GitHub
repository with that name exists (`gh pr list` returns "Could not resolve to a
Repository"). The read-only source tree at
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine/` has
`origin = https://github.com/Foundation-0/aletheia.git`. All remote operations below
were therefore performed against the real repository, `Foundation-0/aletheia`.
`aletheia-s168-velocity-engine` is the local directory name, not the GitHub repo name.

## 1. Open PRs on Foundation-0/aletheia (step 1)

`gh pr list --state open` shows, among others:

- PR #171 `feat/claims-lock-and-planted-faults` -> `main` : OPEN
- PR #174 `feat/claims-lock-law2b-sop12-hardening` -> `main` : OPEN
- PR #172 `feat/claims-lock-transitive-digest-main` -> `main` : OPEN

PR #171 (`feat/claims-lock-and-planted-faults`) is the branch that introduces the
claims-lock feature. It is OPEN and NOT merged into `main`.

## 2. Live `origin/main` state (fresh shallow clone, step 2/3)

A fresh `git clone --depth 1 --single-branch https://github.com/Foundation-0/aletheia.git`
was made into `ship_work_i3/`. Live `main` HEAD = `7b5b459` ("Merge pull request #168"),
identical to the source tree's `origin/main` ref (so the local ref was not stale).

On live `origin/main`:

- `aletheia/claims_lock.py` : MISSING (`git cat-file -e` -> "does not exist in HEAD")
- `aletheia/hypothesis_witness.py` : MISSING
- `tests/test_claims_lock_r5.py` : MISSING
- `tests/test_hypothesis_witness_i3.py` : MISSING
- Only `aletheia/cite_witness.py` and `aletheia/claim_witness.py` exist (different modules).

## 3. The exact blocker (structural conflict)

The I3 patch is layered on top of the claims-lock feature introduced by the OPEN,
UNMERGED PR #171. It cannot be ported onto `origin/main` as an isolated change:

1. `aletheia/claims_lock.py` (1132 lines) does not exist on `origin/main`. The I3
   changes to it (report claims +21/-5) are incremental diffs against PR #171's
   `claims_lock.py`, which is absent from `main`. There is no baseline to apply them to.

2. Circular import dependency, confirmed by grep on the source tree:
   - `aletheia/hypothesis_witness.py:87` -> `from . import claims_lock as cl`
   - `aletheia/claims_lock.py:713,771,867,1073` -> `from .hypothesis_witness import ...`
   Neither module can be imported on `origin/main`, because `claims_lock.py` is absent.

3. The I3 CLI wiring in `aletheia/cli.py` (`--satisfiable-hypotheses`, lines 168-174,
   202, 326-357) attaches to the `claims-lock` subcommand and to
   `generate_lock` / `verify_lock` / `run_planted_faults`, all of which live in
   `claims_lock.py` and exist only via PR #171.

4. The I3 wiring in `aletheia/audit_check.py` (lines 234, 2279-2298, 2506) calls
   `verify_lock(..., hypotheses=satisfiable_hypotheses)` from `claims_lock.py`.

5. The uncommitted working-tree delta on the shared files mixes I3 with unrelated work,
   so I3 cannot be mechanically separated. Working tree vs committed HEAD (`26f3c71`)
   on the 6 files: `claims_lock.py` +262, `cli.py` +156, `audit_check.py` +62,
   `test_claims_lock_r5.py` +103 (514 insertions total). But the patch report attributes
   only +21/-5 of `claims_lock.py` to I3. The discrepancy confirms unrelated changes
   (law2b / sop12 / etc.) are interleaved in the same files.

6. Committed HEAD (`26f3c71`, PR #171 branch) itself contains NO I3 wiring:
   `git show HEAD:aletheia/cli.py | grep -c satisfiable` = 0, and
   `git show HEAD:aletheia/claims_lock.py | grep -c hypothesis_witness` = 0.
   All I3 wiring is uncommitted.

7. PR #171's branch has itself diverged heavily from `main`:
   `git diff origin/main..HEAD --stat` = 47 files, +1765 / -31891. Even basing I3 on
   PR #171's head and targeting `main` would yield a large, conflict-laden diff, not
   "only the clean I3 changes."

Shipping anyway would require either (a) also porting the entire claims-lock feature
(PR #171) plus resolving its ~32k-line divergence from `main`, then re-running every
Lean gate (strictly forbidden in this task), or (b) pushing a broken branch in which
`hypothesis_witness.py` cannot import `claims_lock`. Both violate explicit constraints
("port ONLY the clean I3 changes", "NEVER break any newer code on origin/main",
"STRICTLY DO NOT RUN lake/lean"). This is the structural conflict the task's step 7
reserves for a BLOCKED verdict.

## 4. Source-tree read-only invariance (verified)

All six SHA-256s re-checked after all operations and match the task's stated values
exactly; `find . -name __pycache__ | wc -l` = 0; `git status --short` still lists the
same 22 uncommitted paths as at the start. Nothing in the publish tree was modified,
staged, committed, or checked out. Only read-only git/grep/sha256sum commands were run.

| File | SHA-256 (matches task) |
|---|---|
| `aletheia/hypothesis_witness.py` | `1e418667bc0123a79134c0e736d47508db47fd6503451c764cfe359a401ccbeb` |
| `aletheia/claims_lock.py` | `23b2a2541ad70e55cdeb83fcd5c14d4515236265a85a9983c5b3bbf50fe4e4f2` |
| `tests/test_hypothesis_witness_i3.py` | `a153a789872182fff2a38721bbb00e612fd43419591f9d27f5f04085f13a36fc` |
| `tests/test_claims_lock_r5.py` | `b02ab934e8dbc95dfbe123f3903db15a4b72c3a2b9b7b5d37d48ecfaaa2d6f65` |
| `aletheia/cli.py` | `a1005f86f074c0f3de4bb3e240967c298f923eae1fdc68bb8f717795ef05148e` |
| `aletheia/audit_check.py` | `f2668d3a9cd72116bbdca9f3c3752e58a87a2268511b1b2af1060113d5d2feb6` |

## 5. Steps not reached, and why

- R4 3/3 pure-Python verification (step 4): NOT RUN. There is no valid `origin/main`
  tree containing the I3 code to test; the I3 modules cannot even be imported without
  the absent `claims_lock.py` baseline. Running them would also risk spawning Lean
  subprocesses, which is forbidden.
- Hygiene / apros gate (step 5): NOT RUN. No commit message, PR title, or PR body was
  produced, so there was nothing to gate. (No PR body file exists.)
- Commit / push / PR (step 6): NOT DONE. No commit, no push, no PR.

## 6. Cleanup and disk receipt

- `ship_work_i3/` shallow clone: DELETED (`rm -rf`), confirmed absent
  (`ls` -> "No such file or directory").
- `df -h /home`: `952G total, 918G used, 26G available (98%)`.
- No `__pycache__` created in the publish tree (count 0 before and after).

## 7. Path(s) forward (decision for the owner, not taken unilaterally)

The I3 work's true baseline is PR #171's branch, not `main`. To ship it cleanly, one of
the following must happen first (each needs owner sign-off and, where noted, Lean
re-verification that this task forbids):

- Option A: Rebase PR #171 onto current `main`, resolve its ~32k-line divergence, merge
  it, then branch I3 from the updated `main`. Requires full Lean re-verification.
- Option B: Open the I3 PR with base = `feat/claims-lock-and-planted-faults` (PR #171's
  branch) instead of `main`, so the diff is I3-only. Note PR #171 is itself diverged
  from `main` and its publish-tree working copy mixes I3 with unrelated uncommitted work.
- Option C: On a fresh branch from PR #171's head, manually separate the I3 hunks from
  the unrelated uncommitted changes (law2b / sop12 / etc.) within `claims_lock.py`,
  `cli.py`, `audit_check.py`, and `test_claims_lock_r5.py`, then re-run the full gate
  suite including Lean. Requires Lean re-verification.

No PR URL and no commit SHA exist because no push or PR was attempted.
