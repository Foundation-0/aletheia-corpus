# Stage `LPI-355` (`e^{V/39}` / `e^{V/40}` Bapat–Gurvits Sharpening + Erdős 36 `t^3` & `217/2` Dual-Flow) PR for `Foundation-0/math0` (NO `git push`)

**Inputs (READ-ONLY — do NOT modify originals in `scratch/`):**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/unlocks_1337_dec25/Unlocks1337.lean` (186 named Lean 4 proofs, Lean 4.33.1 / math0 Mathlib `0df444a3`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/unlocks_1337_dec25/verify_1337_unlocks.py` (exact-$\mathbb{Q}$ 3-mode verifier)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/unlocks_1337_dec25/UNLOCKS_1337_SYNTHESIS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/unlocks_1337_dec25/LPI355_UNLOCKS_RECEIPT.md`

**Mandatory Skills & Hygiene:**
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing any public markdown (`README.md`, writeup, PR body) and verify with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes <file>` (exit `0`, `0` failures, `0` warnings).
- ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/CLI/vendor names, ZERO secrets!
- Explicitly credit `1337isnot1337/solved-conjectures` (`BapatGurvitsStability`, `#2929` Erdős 36 successive LP) honestly for the upstream baseline (`1/48`, `exp(V/50)`, `t^4`, `203/2`) and separate general Lean theorems cleanly from finite Python-verified certificates (`Law 4`!).

**Steps:**
1. Locate local clone of `Foundation-0/math0` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0` or `[REDACTED_SECRET:unix_home_path]/Projects/math0`; verify remote is `Foundation-0/math0`). Fetch `origin/main` cleanly WITHOUT dirtying the main checkout.
2. Create isolated worktree `/tmp/math0_bapat_gurvits_wt` on new branch `feat/bapat-gurvits-exp-v39-and-erdos36-lp` based on `origin/main`.
3. Inspect recent PR layout in `Foundation-0/math0` (especially `Math0/FiberUnidentifiability.lean` or recent `explorations/` / `lean/Math0/` conventions) so the new module fits the repo's exact structure cleanly:
   - Place the Lean module at `lean/Math0/BapatGurvitsSharpening.lean` (updating `module`/`import` headers cleanly if needed; verify `lakefile` picks it up or add cleanly to `Math0.lean` only if convention requires it — match `FiberUnidentifiability`!).
   - Place the exact-$\mathbb{Q}$ verifier and plain-language + formal README/writeup in a dedicated folder (e.g. `bapat_gurvits_sharpening/` matching repo layout).
   - Keep the plain-language first-principles opening right at the top of the writeup alongside the full formal statements, Why-Peel, and attribution table.
4. **Verification Gates (ALL MUST PASS!):**
   - `lake build Math0.BapatGurvitsSharpening` (with `-DwarningAsError=true` or zero warnings) AND `$HOME/.local/bin/leanchecker --fresh Math0.BapatGurvitsSharpening` (`RC=0`!). Confirm ZERO `sorry`/`admit`/`axiom`/`implemented_by`/`opaque` and standard axioms only.
   - Run verifier in 3-mode isolated parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) -> exit 0, empty stderr, byte-identical stdout!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py harvest` on the new Lean file + `check --require-t0-provenance` on the writeup (`SILENTLY_DROPPED=0`!).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on BOTH the repo writeup AND the staged PR body `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/unlocks_1337_dec25/MATH0_LPI355_PR_BODY.md` (exit `0`, `0` failures, `0` warnings; include closing line `> Automated posting by agentic team with human oversight.` in the PR body).
   - Check `git diff --cached --check`, zero `/home/<user>` leaks, zero internal IDs, zero model names.
5. Commit cleanly with `git commit -s` (`Signed-off-by:` for DCO!). **Do NOT push and do NOT run `gh pr create`!** Leave `/tmp/math0_bapat_gurvits_wt` intact for coordinator standalone push + PR creation.
6. Write compact receipt (`<=25L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/unlocks_1337_dec25/LPI355_MATH0_PR_STAGED_RECEIPT.md` with exact branch, commit SHA, `lake build` + `leanchecker --fresh` status, 3-mode verifier SHA-256, `apros` + `lossless_coverage_gate` status, and exact standalone `git push` + `gh pr create` commands.
