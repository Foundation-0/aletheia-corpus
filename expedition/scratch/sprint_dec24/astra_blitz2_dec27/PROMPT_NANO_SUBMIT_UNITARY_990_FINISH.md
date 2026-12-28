You are finishing the submission of our verified `[[990, 110, 22]]` (`w=6`, `kd^2/n = 484/9 = 53.78`, `4.48x` Gross) qLDPC code to `unitaryfoundation/qldpc-challenge` (standing PI approval).

A prior run already prepared `/tmp/unitary_qldpc_990_110_22` (branch `submit/990-110-22-w6`) and pushed right before hitting its timeout.

### Exact Steps (Complete cleanly in <= 5 min!)
1. Inspect `gh pr list --repo unitaryfoundation/qldpc-challenge --state all --search "990-110-22" --limit 10` to confirm whether a PR was already opened or not.
2. Inspect `/tmp/unitary_qldpc_990_110_22` (`git status`, `git log -n 2`, `ls codes/990-110-22.json notes/990-110-22.md`). If `/tmp/unitary_qldpc_990_110_22` is missing or broken, re-clone cleanly using `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/deliverable/data/codes/990-110-22.json`.
3. Verify `/tmp/unitary_990_body.md` exists (or draft it cleanly following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: Raz's direct voice, zero em dashes, zero internal IDs, zero `/home/` paths, zero `.html`, zero vendor/model/CLI names, exact `[[990, 110, 22]]`, `w=6`, `kd^2/n = 484/9 = 53.78`, ending with exactly one footer line: `> Automated posting by agentic team with human oversight.`).
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/unitary_990_body.md --dupes --strict` (`0` failures, `0` warnings required!).
5. Run `timeout 180 ./qldpc preflight --body-file /tmp/unitary_990_body.md` inside `/tmp/unitary_qldpc_990_110_22` (DO NOT run unbounded `./qldpc gate` — use `timeout 120` max if re-running gate!). Confirm `preflight` exits 0!
6. Ensure commit author/committer is `shahid arifuddin <shahid@askaconsult.com>` with NO `Co-Authored-By` trailer, push branch `submit/990-110-22-w6` to `ahrazzle/qldpc-challenge` (`origin`), and open the PR against `unitaryfoundation/qldpc-challenge:main` via `gh pr create` (unless step 1 found it already open).
7. Re-fetch live PR body (`gh pr view <PR_NUM> --repo unitaryfoundation/qldpc-challenge --json body -q .body > /tmp/unitary_990_live.md`) and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/unitary_990_live.md --dupes --strict` (`0/0` required!).
8. Check initial CI status (`gh pr checks <PR_NUM> --repo unitaryfoundation/qldpc-challenge` — do NOT block >30s waiting for long upstream distance jobs).
9. Clean up `/tmp/unitary_qldpc_990_110_22`, `/tmp/unitary_990_body.md`, `/tmp/unitary_990_live.md`.
10. Write concise receipt (`<=30` lines) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/NANO_SUBMIT_UNITARY_990_RECEIPT.md`
    containing PR URL, branch, commit SHA, preflight exit 0, live `apros` 0/0, and initial CI status.
