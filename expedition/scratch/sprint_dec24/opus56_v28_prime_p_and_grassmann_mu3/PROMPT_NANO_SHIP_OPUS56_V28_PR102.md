You are shipping **PR #102** to **`Foundation-0/math0`** (`studies/prime-mod-p2-lifting-and-grassmann-covers/`) from the verified, audited deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v28_prime_p_and_grassmann_mu3/deliverable`

Also read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v28_prime_p_and_grassmann_mu3/OPUS56_V28_REPORT.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before drafting the PR title/body.

### Strict Rules & Hygiene
1. **Repo & Branch:** Work in a clean clone or worktree of `Foundation-0/math0` off latest `origin/main` (e.g. `/tmp/ship_math0_pr102`, delete `/tmp/ship_math0_pr102` on finish!). Branch name: `feat/prime-mod-p2-lifting-and-grassmann-covers`.
2. **Copy Deliverable Cleanly:**
   - Copy ALL contents of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v28_prime_p_and_grassmann_mu3/deliverable/` (including `.gitignore`!) into `studies/prime-mod-p2-lifting-and-grassmann-covers/`.
   - **CRITICAL `Foundation-0/math0` `.gitignore` CHECK:** Root `.gitignore` ignores `*.log`! After `git add studies/prime-mod-p2-lifting-and-grassmann-covers`, check `git status --ignored` and compare tracked files against `SHA256SUMS`; `git add -f` any `.log` files referenced in `SHA256SUMS`!
   - Confirm ZERO binaries, ZERO `lean/.lake/`, ZERO `__pycache__/`, ZERO `/home/` host paths, and ZERO internal IDs (`OPUS56`, `V28`, `V26`, `LOCAL`, `CLOUD`, `LPI-`, `SOP-`, `AUDIT-`, `EXP-Q`, `KG-`, `CS-`, `#45xx`).
3. **Pre-Push Verification inside the target study directory:**
   - Run `(cd studies/prime-mod-p2-lifting-and-grassmann-covers && sha256sum -c SHA256SUMS)` -> MUST be 100% OK!
   - Verify `g++ -O3 -std=c++20 -Wall -Wextra -Werror src/grcover.cpp -o /tmp/grcover_pr102_check && rm -f /tmp/grcover_pr102_check`.
   - Verify `verify_apros_gate.py studies/prime-mod-p2-lifting-and-grassmann-covers/README.md --dupes --strict` passes `0/0` (script is at `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py`).
   - Run a quick `lake build --wfail` in a temporary copy (NOT inside the git tree, or delete `.lake/` afterward so `.lake/` is NEVER committed) ONLY if needed — note `AUDIT_FLASH_OPUS56_V28_VERDICT.md` already passed 7/7 Lean + `leanchecker --fresh` checks, so keep the git tree spotless!
4. **Commit Hygiene:**
   - Author & committer MUST be: `shahid arifuddin <shahid@askaconsult.com>`.
   - ZERO `Co-Authored-By` lines.
   - Clean, descriptive commit message with zero internal IDs or em dashes.
5. **External Writing (`apros` Gate — Mandatory):**
   - Write PR title and PR body following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: plain direct prose, zero em dashes, zero internal IDs / host paths / agent or model names, British or consistent natural phrasing matching Raz's register, end the PR body with the exact footer line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" /tmp/pr102_body.md --dupes --strict` -> MUST pass `0/0` BEFORE opening the PR!
6. **Push, Open PR, Live Read-Back, Wait for 100% CI + CodeQL GREEN:**
   - Push branch to `origin` and open PR against `Foundation-0/math0` `main` using `gh pr create`.
   - Read back the live PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr102_live.md` and run `verify_apros_gate.py /tmp/pr102_live.md --dupes --strict` -> confirm `0/0`!
   - Poll `gh pr checks <PR_NUM> --repo Foundation-0/math0` (every 20–30s, up to 10 minutes) until EVERY check (including CodeQL and Lean/CI workflows) finishes.
   - If ANY check fails (e.g. CodeQL C++ alert, Lean check, formatting), inspect the exact log, fix cleanly on the same branch, update `SHA256SUMS` if any tracked file changed, re-verify `sha256sum -c SHA256SUMS`, push, and re-wait until **100% GREEN**!
7. **Cleanup & Receipt:**
   - Delete `/tmp/ship_math0_pr102`, `/tmp/pr102_body.md`, `/tmp/pr102_live.md`.
   - Write receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v28_prime_p_and_grassmann_mu3/NANO_SHIP_OPUS56_V28_PR102_RECEIPT.md`
     Include: PR URL, PR number, commit SHA, `SHA256SUMS` count & status, live `apros` read-back result (`0/0`), exact list of all CI + CodeQL checks with final conclusion (`SUCCESS`/`PASS`), and final status (`SHIPPED_100PCT_GREEN` or exact blocker).
