# Mission: Promote `EXP-HOLOEMIT-IR-LIFT` (`27/27` Blinded PASS) to Clean PR on `Moissanite-Labs/holoemit` (`SOP-14`)

Load shipper profile from `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/shipper.md` first (if present; bounded read).
`EXP-HOLOEMIT-IR-LIFT` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/holoemit_ir_lift/`) has ALREADY passed cross-architecture blinded verification (`AUDIT_HOLOEMIT_IR_LIFT_R2.md`, `P0=0 | P1=0 | P2=2`):
- `107/107` Pure-`Init` Lean `4.36.0` theorems (`1,497/1,497` `FullEnvAudit` `choice=0`, `leanchecker --fresh RC=0`)
- `8/8` Volta+/Blackwell-safe `sm_90`/`sm_120` `0`-spill `ptxas` kernels (`shfl.sync.bfly.b32`, `.reqntid`, `@%p1` guards, active `bar.sync 0`)
- `180/180` default / `195/195` extended `aletheia mutate`

## Execution Steps (`SOP-14` / Public Repo Zero-Leak Gate)
1. **Check Repo Visibility, Default Branch, Existing Open PRs, & CodeQL Setup:**
   - Run standalone `gh` commands (NEVER chain `gh` with `&&`/`;`/`||`/`$(...)`):
     - `gh repo view Moissanite-Labs/holoemit --json isPrivate,defaultBranchRef,licenseInfo`
     - `gh pr list -R Moissanite-Labs/holoemit --state open`
     - `gh api repos/Moissanite-Labs/holoemit/code-scanning/default-setup --jq .state`
   - Clone a clean staging copy into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/stage_holoemit_pr/` (do NOT dirty any existing user clone).
2. **Inspect `Moissanite-Labs/holoemit` Layout & CI Workflows:**
   - Match the repo's exact directory structure, license, `lean-toolchain`, naming conventions, and CI workflows (`0` duplicate `codeql.yml` if default-setup is `"configured"`).
3. **Stage a Clean, Zero-Leak Feature Branch (`feat/lean4-ptx-ir-lift`):**
   - Port the verified Lean `4.36.0` IR-lift modules, `VerifyAxioms.lean`, PTX emission / `ptxas` verification harness, tests, and clean technical documentation into an add-only module/study path that integrates cleanly with `Moissanite-Labs/holoemit`.
   - **STRICT PUBLIC ZERO-LEAK SCRUB:**
     - **ZERO** internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`, `#61xx`).
     - **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`, `shahid`, usernames) or secrets.
     - **ZERO** model/vendor/CLI names in repo code/docs.
     - **ZERO** `__pycache__`, `.pyc`, `.o`, binaries, or `0 B` spills.
4. **Full Local Verification Gate BEFORE Pushing:**
   - Run `lake build` + `lake env leanchecker --fresh` (confirm `RC=0` and `choice=0`).
   - Run `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on all Python verification tests.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <staged_dir> --safety-scan --include-host-hygiene` (must return `0` findings!).
   - Run `git diff --check` and confirm add-only / zero unintended edits to existing repo files.
5. **Push Branch & Open Clean PR (DO NOT merge to `main`!):**
   - Standalone `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/stage_holoemit_pr push -u origin feat/lean4-ptx-ir-lift`
   - Standalone `gh pr create -R Moissanite-Labs/holoemit --head feat/lean4-ptx-ir-lift --title "..." --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_HOLOEMIT_BODY.md`
   - Check if `Moissanite-Labs/holoemit` has an open Breakthrough Tracker issue (`SOP-15`) and note its number (do NOT spam if none exists; only post a crisp 5L signpost if an open tracker exists).
   - Clean up temporary build artifacts inside `scratch/stage_holoemit_pr/`? Keep the receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_HOLOEMIT_RECEIPT.md` with PR URL, commit SHA, `leanchecker RC`, `3x -I`, and `audit-check` output.

## Hard Rules
- Standalone `git push` and `gh` commands (no `&&`/`;`/`||`/`$(...)`).
- Never merge PRs or force-push `main`.
- Keep context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, PR URL, commit SHA, `isPrivate`, `leanchecker RC`, `audit-check` status, receipt path + `sha256sum`) AND `swarm_wait` in the same turn.
