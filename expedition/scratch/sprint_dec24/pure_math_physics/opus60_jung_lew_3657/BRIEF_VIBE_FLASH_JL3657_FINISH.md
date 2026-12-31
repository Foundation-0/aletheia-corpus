# Resume & Complete Jung-Lew #3657 Public Shipping (Idempotent Finish Pass)

You are resuming a shipping pass that hit its 30-minute deadline near the end of verification in `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus60_jung_lew_3657`.

## Original Requirements
Read `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus60_jung_lew_3657/BRIEF_VIBE_FLASH_JL3657_SHIP.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.

## STRICT IDEMPOTENT EXECUTION STEPS (NO DUPLICATE PRs OR COMMENTS!)
1. **Inspect Live GitHub State FIRST:**
   - Check open PRs in `Foundation-0/math0` (`gh pr list -R Foundation-0/math0 --state open --limit 10`) to find the Jung-Lew #3657 PR opened by the previous run.
   - Check recent comments on `Foundation-0/math0#54` AND `1337isnot1337/solved-conjectures#3657` to see which comments (if any) are ALREADY posted.
2. **Finish Only Unfinished Steps:**
   - If the `Foundation-0/math0` PR exists, verify its head SHA, check `SHA256SUMS.txt` and `3x R4` + mutation check in the existing fresh clone `$HOME/.cache/pr_stage/math0_jl3657_verify/studies/jung-lew-3657` (if not already completely clean), and re-verify live PR body with `verify_apros_gate.py --dupes --strict` (`0/0` errors/warnings, ends with `Posted via an automated research workflow on behalf of ahrazzle.`, zero internal IDs, zero model/vendor/CLI names, zero `/home/<user>` paths, zero em/en dashes, zero `@`-mentions).
   - If the `Foundation-0/math0#54` tracker comment is NOT yet posted, draft in Raz's voice (`apros`), gate `verify_apros_gate.py --dupes --strict` `0/0`, post it, then fetch live comment body and re-verify `0/0`.
   - If the `1337isnot1337/solved-conjectures#3657` comment is NOT yet posted, draft in Raz's voice (`apros`, honest `N0`/`N1_provisional` scope, linking our `Foundation-0/math0` PR URL + commit SHA), gate `verify_apros_gate.py --dupes --strict` `0/0`, post it, then fetch live comment body and re-verify `0/0`.
3. **Mandatory Cleanup:**
   - Delete `$HOME/.cache/pr_stage/math0_jl3657` and `$HOME/.cache/pr_stage/math0_jl3657_verify` (`rm -rf`) ONLY AFTER all live verifications pass.
4. **Write Receipt:**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus60_jung_lew_3657/JL3657_SHIP_RECEIPT.md` (`<= 40` lines) recording:
     - `Foundation-0/math0` PR URL + head commit SHA + CI status
     - `Foundation-0/math0#54` comment URL / ID
     - `1337isnot1337/solved-conjectures#3657` comment URL / ID
     - Fresh-clone `SHA256SUMS.txt` + `3x R4` + mutation check summary
     - `verify_apros_gate.py --dupes --strict` live pass (`0/0`) for all posted bodies
     - Confirmation that `$HOME/.cache/pr_stage/math0_jl3657*` directories were removed.
