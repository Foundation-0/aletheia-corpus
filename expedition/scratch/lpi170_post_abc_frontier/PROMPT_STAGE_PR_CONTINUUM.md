# Stage Public Org PR for Foundation-0/continuum (Signed-Defect Curvature Calculus & DAZE-Continuum Bridge)

You are staging a clean, verified PR branch for `Foundation-0/continuum` (our own public org repo — PR-first per SOP-11b). DO NOT run `git push` or `gh pr create`; leave the verified committed branch ready in `/tmp/pr_continuum_daze_bridge` so the coordinator executes the standalone push & PR creation.

## Mandatory Prose Gate (SOP-24 / apros)
BEFORE writing `README.md` or `PR_BODY_CONTINUUM.md`, you MUST read:
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` (if present; check `ls [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/`)
Write ALL external prose (`README.md`, `PR_BODY_CONTINUUM.md`, commit messages) in Raz's composed scientific voice: direct, dense causal connections, British spelling where natural, honest about boundaries/scope, zero stock intros ("In this PR, we introduce..."), zero AI filler.

## Strict Zero-Leak Rules
ZERO occurrences in ANY committed file, Lean comment, `README.md`, commit message, or `PR_BODY_CONTINUUM.md` of:
- `[REDACTED_SECRET:unix_home_path]` or any local user/home path
- Internal tracking IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `KG-*`, `S1`–`S7`, `W1`–`W5`, `B1`–`B4`, `N0`/`N1`/`N2`, `AUDIT-*`, `Track S*`)
- Model, CLI, or vendor names (`Claude`, `Fable`, `Mistral`, `Vibe`, `Codex`, `Astra`, `Gemini`, `Neon`, `Hermes`, `Ergo`, `OpenAI`, `Anthropic`, `Co-Authored-By`)

## Step-by-Step Execution (<= 240s)
1. Clone `https://github.com/Foundation-0/continuum.git` (depth 1) into `/tmp/pr_continuum_daze_bridge`, inspect the existing directory layout (`studies/` or `packages/` or `lean/`), and create branch `feat/signed-defect-daze-continuum-bridge`.
2. Create a clean self-contained study folder (matching repo convention, e.g., `studies/signed-defect-daze-bridge/`):
   - Copy and rename/sanitize comments (keeping 100% identical mathematical definitions/proofs, stripping any internal IDs/host paths/model names from comments!) of:
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeConservedCurrent.lean`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeContinuumSeam.lean`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeCounting.lean`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeSchurDichotomy.lean`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/SignedDefectCalculus.lean`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/SignedDefectDazeBridge.lean`
   - Write a crisp `README.md` (following `apros`, honest about exact scope: exact integer/real algebraic models, genuine Lean cross-imports, what is proved unconditionally vs what remains open analytically, and exact reproducible Lean `v4.36.0` build & `leanchecker -v` instructions).
3. **Fresh Clean-Room Verification inside `/tmp/pr_continuum_daze_bridge`:**
   - Compile ALL 6 `.lean` files using pinned Lean `v4.36.0` (`LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"`, Mathlib from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/packages/*/.lake/build/lib/lean`) into a temporary `/tmp/pr_continuum_olean` (NOT inside the git repo!).
   - Run `leanchecker -v` on EVERY module (all 6 must exit 0!).
   - Verify `#print axioms` on key theorems ⊆ `[propext, Classical.choice, Quot.sound]` and zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
   - Remove `/tmp/pr_continuum_olean` after verification (zero `.olean` files committed!).
4. **Zero-Leak Scan & Clean Commit:**
   - Run `rg -n` across all staged files AND `PR_BODY_CONTINUUM.md` for forbidden patterns (`/home/`, `LPI-`, `SOP-`, `CS-`, `EXP-`, `Claude`, `Fable`, `Mistral`, `Vibe`, `Codex`, `Astra`, `Gemini`, `Neon`, `Hermes`, `Ergo`, `Co-Authored-By`, `S2`, `S7`, `W2`, `W5`, `sorry`, `admit`, `native_decide`). Must have **0 hits**!
   - Commit on branch `feat/signed-defect-daze-continuum-bridge` with author & committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
5. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/PR_BODY_CONTINUUM.md` (ready for `gh pr create --body-file`, `apros` prose, zero leaks).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/STAGE_CONTINUUM_SUMMARY.md` (`<=20` lines: branch, commit SHA, 6/6 leanchecker status, leak-scan=0, PR title).
