# Ship Blinded-Audit-Passed Upstream PR to Toolbloxindex/OpenStriker

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!

## Context
Our independent cross-family blinded audit returned **VERDICT: PASS (0 blocking defects)** on the two-commit upstream PR bundle in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_arxiv34628_openstriker/deliverable/upstream_pr_openstriker/`:
- `01_decimal_gate_bypass.patch`
- `02_playbook07_enclosures_and_watchdog.patch`
- `PR_DRAFT.md`

## Steps
1. **Fork & Clone `Toolbloxindex/OpenStriker` Cleanly:**
   - Check if `ahrazzle/OpenStriker` fork already exists (`gh repo view ahrazzle/OpenStriker 2>/dev/null`); if not, fork `Toolbloxindex/OpenStriker` (`gh repo fork Toolbloxindex/OpenStriker --clone=false`).
   - Clone `https://github.com/ahrazzle/OpenStriker.git` (or `gh repo clone`) into `/tmp/ship_openstriker_pr`, sync `main` with `Toolbloxindex/OpenStriker` `main`, and create branch `fix/verify-dual-json-gate-and-playbook07`.
2. **Apply Both Patches Cleanly & Run ALL CI Checks Locally:**
   - Apply `01_decimal_gate_bypass.patch` and `02_playbook07_enclosures_and_watchdog.patch` as two clean commits (preserving clean commit messages, no host paths or internal IDs).
   - Inspect `.github/workflows/` in the repo and actually run EVERY test / preflight / CI command locally (Python unit tests, `preflight_release.py`, etc.) so every claim in `PR_DRAFT.md` is 100% locally verified!
3. **Polish `PR_DRAFT.md` with Two Minor P2 Clarifications & Verify `apros 0/0`:**
   - Copy `PR_DRAFT.md` to `/tmp/ship_openstriker_pr_body.md`.
   - Polish two tiny P2 wordings spotted in audit:
     - Soften "the text and the test cannot drift apart" -> accurately state that the test executes the Python code blocks extracted directly from the playbook.
     - Explicitly note that only the exact CI commands actually run and passed locally are claimed as verified (update wording to match the exact commands you just ran and passed!).
   - Confirm `PR_DRAFT.md` has the subtle disclosure footer `> Automated posting by agentic team with human oversight.` (add once at bottom if not already present), ZERO internal IDs, ZERO `/home/` paths, ZERO em-dashes (`—`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/ship_openstriker_pr_body.md --dupes --strict` -> MUST return `0` failures / `0` warnings!
4. **Push Branch & Open Upstream PR on `Toolbloxindex/OpenStriker`:**
   - Push `fix/verify-dual-json-gate-and-playbook07` to `ahrazzle/OpenStriker` (standalone `git push`!).
   - Open the PR against `Toolbloxindex/OpenStriker` `main` using `gh pr create --repo Toolbloxindex/OpenStriker --head ahrazzle:fix/verify-dual-json-gate-and-playbook07 --title "..." --body-file /tmp/ship_openstriker_pr_body.md`.
   - Fetch back the live PR body via `gh pr view <url> --json body -q .body` and run `verify_apros_gate.py --dupes --strict` on the live body (`0/0` PASS!).
5. **Write Receipt (`<=15` lines):**
   - Save `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_arxiv34628_openstriker/UPSTREAM_PR_SHIP_RECEIPT.md` with Live PR URL, commit SHAs, local test/CI pass counts, and live `apros` verdict.
