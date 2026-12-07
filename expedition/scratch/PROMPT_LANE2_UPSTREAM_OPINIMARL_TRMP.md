You are an autonomous open-source engineering worker executing Lane 2 (SOP-23 Reciprocal Upstream Contributions) for Wave-34 portals: `flipbagels/OpiniMARL` (MIT) and `rel-int/TRMP` (NO LICENSE — issues-only!).

STRICT RULES:
- Work strictly as ONE agent. Do NOT spawn subagents.
- NON-CLAUDE WORKER (OpiniMARL is MARL/RL).
- Read `$HOME/Projects/expedition/scratch/WAVE34_OPINIMARL_TRMP_REPORT.md` Section 6 & Section 9 inside your own context to get the exact verified bugs (`B1..B7` in OpiniMARL, `T1..T4` in TRMP, and `discopy-next` details).
- **PUBLIC HYGIENE (ZERO EXCEPTIONS):**
  - Verify `isPrivate == false` via `gh api` on every target repo before opening any fork, PR, or issue.
  - Verify `gh auth status` has `ahrazzle` active (`38987266+ahrazzle@users.noreply.github.com` for git commits).
  - ZERO internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `WAVE-34`, `#45xx`), ZERO raw `/home/` paths, ZERO secrets, ZERO model/CLI names in any PR title, PR body, commit message, code, or issue body!
  - Respect each repo's exact license and `CONTRIBUTING.md`:
    - `flipbagels/OpiniMARL` (**MIT**): PR-eligible!
    - `rel-int/TRMP` (**NO LICENSE**): **DO NOT fork, DO NOT open a PR, DO NOT redistribute or modify code!** File ONLY a polite, factual, concise upstream GitHub issue reporting reproducible bugs and kindly asking whether they intend to add an open-source license.
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` (or the repo's venv / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` if numpy/jax/torch needed — NEVER download multi-GB models!). Work inside a temporary directory `/tmp/lane2_upstream_work/` and delete `/tmp/lane2_upstream_work/` when done!

TASK A — `flipbagels/OpiniMARL` (MIT, PR-eligible):
1. Verify `isPrivate == false` and check if there are any existing open PRs/issues on `flipbagels/OpiniMARL` so we don't duplicate anyone's work.
2. Clone `https://github.com/flipbagels/OpiniMARL` into `/tmp/lane2_upstream_work/OpiniMARL`.
3. Independently verify and reproduce EACH candidate bug from Section 6.1 (`B1` entropy NaN, `B2` misplaced LayerNorm across 3 heads, `B3` train/eval `NUM_ENVS` reshape crash, `B5` attention reshape layout assumption, `B7` Barabasi-Albert `m=1` NaN) by reading the actual source lines and writing clean minimal reproduction tests!
   - **HONESTY GATE:** Only include bugs you genuinely verify and reproduce cleanly on the actual `main` code! Drop any finding that turns out to be a false positive or intentional behavior!
4. Fork `flipbagels/OpiniMARL` under `ahrazzle` (`gh repo fork flipbagels/OpiniMARL --clone=false` if not already forked), create a clean descriptive branch (e.g., `fix/numerical-stability-and-shape-bugs`), apply ONLY minimal, surgical, idiomatic fixes + clean unit tests (`tests/test_bugfixes.py`), verify ALL tests FAIL before fix and PASS after fix (including `3x -I` if pure-Python/numpy or repo test runner), verify `git diff` is crystal clean and strictly scoped.
5. Push branch to `ahrazzle/OpiniMARL` and open ONE clean, respectful, well-documented upstream PR against `flipbagels/OpiniMARL` `main` (clear problem statement, exact root cause with line numbers, minimal reproducer, before/after test results, zero internal jargon!).

TASK B — `rel-int/TRMP` (NO LICENSE — ISSUES-ONLY!):
1. Verify `isPrivate == false` and check existing issues on `rel-int/TRMP` so we don't duplicate.
2. Read the exact relevant source lines of `rel-int/TRMP` (via read-only API/clone in `/tmp`, deleting clone afterward — NEVER fork!) and independently verify each candidate bug (`T1..T4` from Section 6.2). Drop any false positive!
3. Open ONE concise, constructive, respectful GitHub issue on `rel-int/TRMP` documenting ONLY the genuinely verified bugs with exact file/line references and minimal reproduction steps, plus a brief polite note asking whether they plan to add a license file so outside contributors know whether PRs are welcome.

TASK C — CHECK `discopy-next` UPSTREAM READINESS (READ-ONLY TRIAGE FOR NEXT STEP):
- Verify the exact GitHub repo URL, `isPrivate == false`, license (`BSD-3-Clause`), open issues/PRs, `CONTRIBUTING.md`, and `lean/` directory layout (`Audit.lean` & existing Lean files) so we know the exact PR surface for a follow-up pure-`Init` Lean PR.

REQUIRED OUTPUT:
Write a strictly bounded `<=15`-line summary receipt to:
`$HOME/Projects/expedition/scratch/LANE2_UPSTREAM_RECEIPT.md`
containing:
- Exact PR URL(s) opened on `flipbagels/OpiniMARL` + verified bugs fixed + test counts (before/after)
- Exact Issue URL opened on `rel-int/TRMP` + verified bugs reported (confirming 0 fork / 0 code PR)
- Exact `discopy-next` repo URL + Lean/PR readiness 1-liner
- Confirm `/tmp/lane2_upstream_work/` cleaned up and `0` leaks.

Print ONLY that <=15-line receipt on exit.
