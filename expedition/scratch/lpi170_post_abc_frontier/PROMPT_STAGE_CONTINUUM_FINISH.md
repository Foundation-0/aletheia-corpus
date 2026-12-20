# Finish Staging Foundation-0/continuum PR Branch (<= 150s)

`/tmp/pr_continuum_daze_bridge` ALREADY has branch `feat/signed-defect-daze-continuum-bridge` and `studies/signed-defect-daze-bridge/` populated!

## Strict Finish Steps (<= 150s)
1. Check `ls /tmp/pr_continuum_daze_bridge/studies/signed-defect-daze-bridge/` — ensure all 6 `.lean` files (`DazeConservedCurrent.lean`, `DazeContinuumSeam.lean`, `DazeCounting.lean`, `DazeSchurDichotomy.lean`, `SignedDefectCalculus.lean`, `SignedDefectDazeBridge.lean`) and `README.md` (`apros` voice — read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` if `README.md` not yet written) are present and sanitized.
2. Verify all 6 compile with pinned Lean `v4.36.0` into `/tmp/pr_continuum_olean` (NOT inside the repo), run `leanchecker -v` on all 6 (all exit 0), and remove `/tmp/pr_continuum_olean`.
3. Run zero-leak `rg -n` across `studies/signed-defect-daze-bridge/` AND `PR_BODY_CONTINUUM.md` for `/home/`, `LPI-`, `SOP-`, `CS-`, `EXP-`, `Claude`, `Fable`, `Mistral`, `Vibe`, `Codex`, `Astra`, `Gemini`, `Neon`, `Hermes`, `Ergo`, `Co-Authored-By`, `S2`, `S7`, `W2`, `W5`, `sorry`, `admit`, `native_decide`. Fix any hits so count = **0**.
4. `git add studies/signed-defect-daze-bridge/` and commit with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`. Do NOT run `git push` or `gh pr create`.
5. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/PR_BODY_CONTINUUM.md` (`apros` voice, zero leaks).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/STAGE_CONTINUUM_SUMMARY.md` (`<=20` lines: branch, commit SHA, 6/6 leanchecker PASS, leak-scan=0, PR title).
