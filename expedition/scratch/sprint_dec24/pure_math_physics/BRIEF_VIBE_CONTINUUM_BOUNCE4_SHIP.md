# Ship Fourth-Bounce Continuum Update to PR #106 and Post Peer Replies on PR #102 & PR #101

## Context & Authorization
You are shipping an already-verified independent fourth-bounce replication, algebraic obstruction proof, and five-target preregistration package to our active collaboration PR `Foundation-0/continuum#106` and posting `apros`-gated peer replies on `Foundation-0/continuum#102` and `Foundation-0/continuum#101`.

Source directory:
`SRC=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra49_continuum_bounce4`

Receipt output path:
`RECEIPT=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/CONTINUUM_BOUNCE4_SHIP_RECEIPT.md`

Staging directory (NEVER use `/tmp`! Delete after fresh-clone verification!):
`STAGE=[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/continuum-bounce4-ship`

Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`.

## Step-by-Step Execution Plan
1. **Read Mandatory Writing Skill First:**
   Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and locate `verify_apros_gate.py`). Every single GitHub PR update, README/report committed, and issue/PR comment MUST pass `verify_apros_gate.py --dupes --strict` with **0 errors and 0 warnings** (staged AND live re-fetched!).
   - ZERO em dashes (`—`), ZERO en dashes (`–`), ZERO `@`-mentions, ZERO `/home/<user>` host paths, ZERO internal IDs (`ASTRA-*`, `OPUS-*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`), ZERO model/vendor/CLI names (use word boundaries `\b` when scanning so scientific surnames stay intact).
   - End every GitHub PR update comment and reply on `#106`, `#102`, and `#101` with the exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
     (Replace any earlier draft footer such as `Automated posting by agentic team with human oversight.`!)

2. **Inspect PR #106, #102, #101 & Stage Clean Checkout:**
   - Query `gh pr view 106 --repo Foundation-0/continuum --json headRefName,headRefOid,isDraft,title` (and verify `#101` & `#102` are still open and check whether any brand-new comment landed after `2026-12-30T17:42Z` on `#102` so we don't miss anything).
   - Clone `https://github.com/Foundation-0/continuum.git` (or `gh repo clone`) into `$STAGE`, checkout PR `#106`'s head branch, and inspect its existing study folder layout.

3. **Copy & Clean the Fourth-Bounce Study Payload into PR #106's Branch:**
   - Place the study under PR `#106`'s existing convention (e.g. `studies/entropic-madelung-equilibrium/fourth_bounce/` or matching sibling directories already in PR `#106` — check `git ls-tree -r --name-only HEAD` first!).
   - Copy all deliverable files from `$SRC`: `evolution.cpp`, `build_fast.py`, `initial.py`, `first_minimum.py`, `replay.py`, `symbolic_crosscheck.py`, `verify_bounce4.py`, `mutate_bounce4.py`, `run_r4.py`, `PREREGISTRATION.json`, `anchors.json`, `audit.json`, `experiments.json`, `first_minimum.json`, `mutations.json`, `sources.json`, `witnesses.json`, `surface.json`, `R4.json`, `runs/` (and any other files listed in `$SRC/SHA256SUMS`), plus a clean public `REPORT.md` (derived from `ASTRA49_CONTINUUM_BOUNCE4_REPORT.md` — rename so no internal codename appears in filename or prose!).
   - **EXCLUDE:** `astra49_continuum_bounce4.log`, `BRIEF_ASTRA49_CONTINUUM_BOUNCE4.md`, `DRAFT_PR106.md`, `DRAFT_REPLY_PR101.md`, `DRAFT_REPLY_PR102.md`, any `*.pyc`, `__pycache__/`, or binaries.
   - Verify total added payload size is `< 2 MiB`, `WEIGHTS=0`, ZERO secrets, ZERO `/home/<user>` paths, ZERO internal IDs (`ASTRA-*`/`OPUS-*`/`LPI-*`/`SOP-*`/`CS-*`), and ZERO bare `assert`s in Python scripts.
   - Notice: if renaming `ASTRA49_CONTINUUM_BOUNCE4_REPORT.md` -> `REPORT.md` (or cleaning references inside `verify_bounce4.py` / `sources.json` / `SHA256SUMS`), update any filename reference cleanly, regenerate `SHA256SUMS` (sorted, deterministic), and run:
     - `sha256sum -c SHA256SUMS`
     - `python3 -I -B verify_bounce4.py`
     - `python3 -I -B mutate_bounce4.py` (confirm `200/200` killed, `0` survivors)
     - `python3 -I -B run_r4.py` (confirm `3x R4` `-I -B`, `-I -O -B`, `-I -B -W error` byte-identical stdout, `0` stderr)
   - Run `verify_apros_gate.py --dupes --strict` on `REPORT.md` (fix any warnings/errors cleanly without altering a single numerical value, equation, or hash!).

4. **Commit, Push to PR #106, and Fresh-Clone Verify:**
   - Commit cleanly on PR `#106`'s branch with an accurate commit message (no internal IDs, no model names) and push to `origin`.
   - Perform a **fresh shallow clone** of `Foundation-0/continuum` at the newly pushed HEAD SHA into `$STAGE-fresh`, run `sha256sum -c SHA256SUMS`, `python3 -I -B verify_bounce4.py`, and `python3 -I -B run_r4.py`, confirm exit `0`, and record the exact HEAD SHA and verification digests.

5. **Draft, Gate (`apros 0/0`), Post, and Live-Verify All 3 GitHub Comments:**
   - Read `$SRC/DRAFT_PR106.md`, `$SRC/DRAFT_REPLY_PR102.md`, and `$SRC/DRAFT_REPLY_PR101.md` as technical sources.
   - Revise each into crisp, accurate Raz-voice prose (`apros` compliant, zero em/en dashes, zero `@`-mentions, zero internal IDs, zero host paths, ending with `Posted via an automated research workflow on behalf of ahrazzle.`). Include the exact pushed commit SHA / file paths in `#106` and cross-link `#106` cleanly from `#102` and `#101`.
   - Run `verify_apros_gate.py --dupes --strict` on every staged draft file -> MUST be **`0 errors, 0 warnings`** before posting!
   - Post via `gh pr comment`:
     1. Update comment on `Foundation-0/continuum#106`
     2. Peer reply on `Foundation-0/continuum#102` (third-bounce 7/7 reproduction `max grid discrepancy 0.0495%`, fourth-peak 6/6 `<1%`, open `A100` crossings, and the 5 frozen fourth-bounce replication targets for Apple Silicon M1 Max!)
     3. Peer reply on `Foundation-0/continuum#101` (exact `tr X` algebraic obstruction, matrix logarithm indefinite-signature trace cancellation, and explicit constraint counterexample showing bounded scalar curvature does not bound full spatial Ricci norm!)
   - Re-fetch ALL THREE live comment bodies via `gh api`, run `verify_apros_gate.py --dupes --strict` and leak scan on every live body (must be `0/0` and `0` leaks; edit via `gh api -X PATCH` if anything ever needed fixing).

6. **Cleanup & Write Receipt:**
   - Delete `$STAGE` and `$STAGE-fresh` completely (verify they do not exist).
   - Write `$RECEIPT` containing:
     - Live PR `#106` URL, branch name, pushed HEAD SHA, committed file count & total size
     - All 3 live comment URLs (`#106`, `#102`, `#101`)
     - Fresh-clone verification receipts (`SHA256SUMS`, `verify_bounce4.py`, `mutate_bounce4.py` `200/200`, `3x R4` parity)
     - Staged AND live `apros --dupes --strict` `0/0` receipts + `0` leaks confirmation + staging cleanup confirmation.
