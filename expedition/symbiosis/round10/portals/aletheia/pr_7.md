# PR #7: Fix the four review blockers, the CI install step and audit-log validation

- **URL:** https://github.com/Foundation-0/aletheia/pull/7
- **Author:** orda-aska
- **State:** closed (merged_at=2026-11-22T02:44:46Z, draft=False)
- **Created:** 2026-11-22T01:50:16Z | **Updated:** 2026-11-22T02:44:46Z
- **Base:** `feat/aletheia-v1-framework` (`85830ca0b786f9c9cef753f7fe11f6839f2e5481`) <- **Head:** `fix/pr1-review-blockers` (`362a8285d16eacdd14d549ccb55dec64c3a527af`)
- **Merge Commit SHA:** `aa471867b21a0645c3290dea55c46b9732765ae9` | **Commits:** 6 | **Changed Files:** 4

## Body

Fixes the four review blockers on #1, the failing CI install step and two audit-log checks. Each item has a test that fails at `85830ca` and passes here.

## Items

| Item | Command | At `85830ca` | On this branch |
|---|---|---|---|
| CI install | `pip install --no-deps --no-build-isolation .` on a setup-python runner | `ModuleNotFoundError: No module named 'setuptools'` (all six jobs) | flag removed, step now reads `pip install --no-deps .` |
| B1 pycache | `audit-check . --scripts tests/run_all.py examples/worked_resonance_cycle/run_demo.py`, bytecode writing on | `status=FAIL`, `pycache_count: 14`, `r4_scripts_passed: 1` | `status=PASS`, `pycache_count: 0`, `r4_scripts_passed: 2` (also with `-B`, and with `-O -W error`). A planted stale `.pyc` still gives `status=FAIL`, `pycache_count: 2` |
| B2 init | `init DIR --domain spectral` where DIR holds only `verification/AUDIT_LOG.md` | `status=INITIALIZED`, ledger replaced | `ERROR WORKSPACE_EXISTS ... verification/AUDIT_LOG.md (pass --force to overwrite)`, exit 2, ledger intact |
| B3 seed | `audit-check DIR --strict-unseeded` on a file holding only `random.seed(42)` | `status=FAIL`, `unseeded_rng_warning_count: 1` | `status=PASS`, `unseeded_rng_warning_count: 0` |
| B4 Lean | `audit-check DIR --lean-audit` on `/- never closed` then `by sorry` | `status=PASS`, `lean_findings_count: 0` | `status=FAIL`, `lean_findings_count: 1` (`LEAN4_UNTERMINATED_COMMENT`) |
| F8 audit log | `audit-check DIR --audit-log LOG.md --json` with a `NOT VERIFIED` row, then with a header and no rows | `valid True`, `verdict_counts {'VERIFIED': 1}`, then `valid True rows 0` | `valid False`, `INVALID_VERDICT`, then `valid False`, `NO_AUDIT_ROWS` |

Each row is one commit, with its test in `tests/test_aletheia_cli.py` (`test_15` to `test_20`).

## How each fix works

- **B1.** The scan skips a cache file only when it belongs to a module this process loaded and its header still matches that module's source. The `-O` child runs that `--scripts` starts read the parent's caches, so all optimization levels of a loaded module count.
- **B1, still reported.** Loose `.pyc` files, other interpreter tags, corrupt headers and caches left stale by a source edit. Not reported: a valid cache of a loaded module that was already in the tree before the run, since it is the same file the run would write.
- **CI.** An in-tree install leaves `build/` and `*.egg-info` in the repo root. `build/` is already in `SKIP_DIRS`, and the egg-info files hold no CRLF, personal paths or Python, so the self-audit step needs no change. `test_15` covers that with a stand-in egg-info tree.
- **B2.** Every target is checked before anything is created. `--force` skips the check for all files, not only `aletheia.json`.
- **F8.** The verdict cell must open with one whole verdict token, ignoring markdown emphasis. An explicit `--audit-log` must hold at least one row. The ledger that `audit-check` finds by itself may still be empty, because a freshly scaffolded workspace starts with an empty table.

## Tests

`python3 -I -B tests/run_all.py`, `-I -O -B` and `-I -B -W error` each run 20 tests (14 before), with 13 of 13 mutants killed. The three stdout files are byte-identical (sha256 `1a1c0035cdcf3795d8e017a0358bc8785e054dc049f9c0362b181ad290fa9f53`).

The demo outputs are identical in the three modes. The R5 mutation step, `ratchet --demo`, `mde --manifest`, `mde --demo`, the handoff steps and the six dry-run installs pass locally.

## Not addressed

Everything else from the reviews and the rerun at `85830ca` is untouched.

- Rerun probe numbers 1, 2, 3, 4, 6, 7, 8, 10, 11, 12 and 13.
- The calculus findings: C6 entry, collision count, `--eval` exit code, self-test.
- `pythagorean_exact`, the mutator findings, the comparator and pinned manifest findings.
- The R4 mode count, `spec/SCHEMAS.md` and the document counts.
- Issues 2 to 5.

## Not tested

The real `pip install` and the GitHub Actions run. The sandbox has no network and no setuptools, so the install step was checked by reading the code and by the stand-in egg-info test. The first CI run on this branch is the check.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
> Automated posting by agentic team with human oversight.


## Reviews (1)

### Review 6009790513 by @ahrazzle [APPROVED] (2026-11-22T02:39:22Z) commit=`362a8285d16eacdd14d549ccb55dec64c3a527af`

Reviewed the diff (6 commits, 4 files) and the CI run. Each fix maps to the blocker it names.

- Bytecode: the scan exempts only caches that match a module this process loaded, at all three optimization levels. R4 script checks run with -B in all modes and after the scan, so the children cannot add to the count. Planted and stale caches are still reported. The test covers bytecode on and off, a planted stale file, and a cache left stale by a source edit.
- Init: all nine target files are checked before anything is created, and a refused init writes nothing. --force is the only way through.
- Seed: seed is out of the unseeded set for both random and numpy paths, while a module-level draw is still flagged.
- Lean: an unterminated comment or string is now a finding, and the audit fails on it. The line reported is the outer opener for nested comments.
- Audit log: the verdict must open the cell as one whole token, so NOT VERIFIED no longer reads as VERIFIED. An explicit --audit-log with no rows fails, while the auto-discovered ledger of a fresh workspace may still be empty.
- CI: the install step drops --no-build-isolation, and all six jobs pass on this branch.

I did not run the suite locally. The 20-test and mutation counts in the PR body are not independently confirmed here. The CI jobs are the check that ran.

If a parent such as verification/ is a regular file, init raises FileExistsError from mkdir instead of the WORKSPACE_EXISTS error. It fails loudly and overwrites nothing. Is that the intended error for that case?


