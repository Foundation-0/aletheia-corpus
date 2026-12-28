You are shipping a verified, audited pure-math study (Exact weight-19 non-cofactor logical obstruction on the `P=61` pair-deleted `4x10` weight-8 CSS code, certified in Init-only Lean 4.37.1, plus block-count profile `24 -> 23 -> 21 -> 19` and honest open status on `P=127`) as a clean pull request to `Foundation-0/math0`.

Source deliverable directory (ALREADY audited 100% clean across Gates 1-6!):
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v25_4x10_exact_distance/deliverable

Target repository: `Foundation-0/math0`
Target branch: `feat/pair-deleted-4x10-noncofactor-obstruction`
Target subdirectory: `studies/pair-deleted-4x10-noncofactor-obstruction/`

### Mandatory Steps (Execute Cleanly & Verify Every Gate)
1. Clone fresh `Foundation-0/math0` into `/tmp/math0_pr98_noncofactor`, checkout `-b feat/pair-deleted-4x10-noncofactor-obstruction` from `main`.
2. Copy ONLY `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v25_4x10_exact_distance/deliverable/*` (30 files = 29 hashed + `SHA256SUMS`) into `studies/pair-deleted-4x10-noncofactor-obstruction/`. (NEVER copy parent-dir logs, prompts, `OPUS56_V25_*.md`, `SOP27_WHY_PEEL_*.md`, or `AUDIT_FLASH_*.md`!).
3. Keep `lean/lean-toolchain` at `leanprover/lean4:v4.37.1` (matching recent `Foundation-0/math0` PRs `#421..#424` and our local `leanchecker`!). Do NOT add new `.github/workflows/*.yml` files (follow the exact pattern of `#422`, `#423`, `#424`).
4. **Verify in PR Copy (`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2`):**
   - Confirm `sha256sum -c SHA256SUMS` = `29/29 OK`.
   - Confirm 0 bare `assert`s via AST scan and `-I -B`, `-I -O -B`, `-I -B -W error` parity on `py/build_codes.py` and `py/certify.py`.
   - Confirm `g++ -std=c++17 -O3 -Wall -Wextra -Werror cpp/isd.cpp -o /tmp/pr98_isd` compiles cleanly with 0 warnings, then delete `/tmp/pr98_isd`.
   - Confirm `verify_apros_gate.py studies/pair-deleted-4x10-noncofactor-obstruction/README.md --dupes --strict` = `0/0`.
   - Hygiene grep across all 30 files (case-insensitive) for `/home/`, `v22`, `v23`, `v25`, `opus56`, `local4`, `local5`, `cloud`, `lpi-`, `sop-`, `exp-q`, `sprint_dec`, `co-authored-by`, model/vendor/CLI names -> MUST be **0 matches**!
5. **Draft PR Body, `git archive` Verify, Push, Open PR & Poll CI:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly.
   - Draft `/tmp/pr98_body.md` in clean direct technical prose (noting `d_Z <= 19` Lean-certified on `P=61`, `24 -> 23 -> 21 -> 19` block-count profile refuting cofactor-ceiling proxy, honest scope caveats: upper bounds only, `X`-logical checked by C++ exact rowspace not Lean, `P=127` `d <= 36` open with `d >= 25` NOT established, sparse-row-to-indicator link noted, once-per-thread footer `> Automated posting by agentic team with human oversight.`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr98_body.md --dupes --strict` (`0/0`!).
   - Commit with author `shahid arifuddin <shahid@askaconsult.com>` and ZERO `Co-Authored-By` trailers.
   - Verify `git archive HEAD studies/pair-deleted-4x10-noncofactor-obstruction | tar -x -C /tmp/pr98_archive_check` -> `sha256sum -c SHA256SUMS` = `29/29 OK` and ZERO binaries / `.lake` / `.pyc` / `__pycache__`.
   - Push `feat/pair-deleted-4x10-noncofactor-obstruction` to `origin` and open PR on `Foundation-0/math0` via `gh pr create --body-file /tmp/pr98_body.md`.
   - Fetch live PR body (`gh pr view <num> --json body -q .body > /tmp/pr98_live.md`) and verify `verify_apros_gate.py /tmp/pr98_live.md --dupes --strict` (`0/0`!).
   - Poll `gh pr checks <num>` (bounded up to 240s, every 20s) until all checks including CodeQL go GREEN!
6. **Cleanup & Receipt:**
   - Remove `/tmp/math0_pr98_noncofactor`, `/tmp/pr98_archive_check`, `/tmp/pr98_body.md`, `/tmp/pr98_live.md`.
   - Write concise receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v25_4x10_exact_distance/NANO_SHIP_OPUS56_V25_RECEIPT.md`
     with PR URL, commit SHA, `git archive` `29/29 OK`, live `apros 0/0`, and final `gh pr checks` table.
