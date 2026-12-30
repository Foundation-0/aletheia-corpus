# VIBE-FETCH-CONT102: Stage Local Read-Only Reference Bundle for `Foundation-0/continuum` PR #102 & #106

Read-only fetch job (ZERO GitHub writes, ZERO Lean, ZERO GPU).
Create `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus20_continuum102_third_bounce/ref/` and populate it with:
1. `gh pr view 102 -R Foundation-0/continuum --json number,title,headRefName,headRefOid,body,comments > ref/pr102_meta.json`
2. `gh pr view 106 -R Foundation-0/continuum --json number,title,headRefName,headRefOid,body,comments > ref/pr106_meta.json`
3. Clone `Foundation-0/continuum` into `ref/pr102_repo` at PR `#102` head (`gh pr checkout 102` or `git fetch origin pull/102/head:pr102 && git checkout pr102`) AND into `ref/pr106_repo` at PR `#106` head (`git fetch origin pull/106/head:pr106 && git checkout pr106`).
4. Write a concise `<= 30`-line manifest to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus20_continuum102_third_bounce/REF_MANIFEST.md` listing the exact SHAs, key new files in PR #102 (`QUIET_STRETCH_SPIN.md`, `PREREGISTRATION_THIRD_BOUNCE_CHECK.md`, third-bounce scripts/results) and PR #106, and the exact open questions from `orda-aska`'s latest comment `8213339644`.
