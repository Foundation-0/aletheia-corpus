You are an autonomous non-Claude open-source engineer finishing Lane 2 (SOP-23 Reciprocal Upstream Contributions) after a prior worker hit max-session-turns (`RC=53`).

STRICT RULES:
- Work strictly as ONE agent. Do NOT spawn subagents.
- NON-CLAUDE WORKER (`OpiniMARL` is MARL/RL).
- Verify `gh auth status` (`ahrazzle` active, `38987266+ahrazzle@users.noreply.github.com` for git commits) and `isPrivate == false` on every target repo.
- ZERO internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `WAVE-34`, `#45xx`), ZERO raw `/home/` paths, ZERO secrets, ZERO model/CLI names in any PR, commit, code, or issue!
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`.

TASKS:
1. First check what the prior worker already completed (inspect `/tmp/lane2_upstream_work/`, `gh pr list --repo flipbagels/OpiniMARL --author ahrazzle`, `gh issue list --repo rel-int/TRMP --author ahrazzle`, and tail of `$HOME/Projects/expedition/scratch/LANE2_UPSTREAM_qwen.log`) so you NEVER duplicate an already-opened PR or issue!
2. **`flipbagels/OpiniMARL` (`MIT`, PR-eligible):**
   - If the upstream PR is NOT yet opened: finish verifying & testing ONLY genuinely reproduced bugs on `main` (`tests/test_bugfixes.py` fails before fix, passes after fix), push branch to `ahrazzle/OpiniMARL`, and open ONE clean, respectful, well-documented PR against `flipbagels/OpiniMARL` `main`.
   - If the PR IS already opened: verify CI/diff cleanliness & zero leaks, record exact PR URL.
3. **`rel-int/TRMP` (`NO LICENSE` — ISSUES-ONLY, ZERO FORK / ZERO CODE PR):**
   - Verify NO fork exists under `ahrazzle/TRMP` (if any fork was created accidentally, do NOT push code to it; report cleanly).
   - If the factual upstream issue is NOT yet opened: open ONE concise, respectful GitHub issue on `rel-int/TRMP` reporting ONLY genuinely verified bugs with exact file/line references + a polite inquiry on whether an open-source license is planned.
4. **`discopy-next` (`BSD-3-Clause`):**
   - Check the exact public GitHub repo URL, `isPrivate == false`, license, open issues/PRs, `CONTRIBUTING.md`, and `lean/` layout (read-only triage for our follow-up pure-`Init` Lean PR).
5. Clean up `/tmp/lane2_upstream_work/` when finished.
6. Write a concise `<=15`-line summary receipt to `$HOME/Projects/expedition/scratch/LANE2_UPSTREAM_RECEIPT.md` with exact PR URL, Issue URL, verified bugs/tests counts, `discopy-next` URL + Lean readiness, and `0` leaks confirmation.

Print ONLY that <=15-line receipt on exit.
