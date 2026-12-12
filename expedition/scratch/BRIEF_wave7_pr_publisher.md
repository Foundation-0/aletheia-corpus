# Brief: `wave7-pr-publisher` (Continuous GitHub PR Publisher — Wave 3V + `siliquant#148` CI Polish)

Follow `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and global `apros` skill (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` + `references/source-examples.md`).
- **Hard Rules:** `gh` active account `orda-aska`, branch-protected PRs ONLY (NEVER push to `main`), `WEIGHTS=0`, ZERO secrets / `chabi` / `.env` / `/home/<user>` paths / internal tracking IDs (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`, `EXP-Q`, `#75xx`) / model or vendor names in ANY repo file or PR prose, ZERO Lean builds.

## Tasks (Execute in Order)
1. **Publish Wave 3V (`Native-Width Whitened Merging`) → `Moissanite-Labs/pc-wsc` PR:**
   - Source: `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3v-whitened-merge` (`a40a15d1ef3482a8a02733384a26e57d7672091a`) & receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3V_WHITENED_MERGE_DEC11.md`.
   - Clone/fetch fresh `Moissanite-Labs/pc-wsc` into `[REDACTED_SECRET:unix_home_path]/Projects/publish/pc-wsc-w3v-pr` on new branch `feat/native-width-whitened-merge`.
   - Place cleanly under orthogonal subdirectory `studies/native_width_whitened_merge/` (verify zero path overlap with open `pc-wsc#8` and `pc-wsc#9` `studies/balanced_product_merge/`!).
   - Scrub any local paths/internal tags if present, confirm `WEIGHTS=0`, verify `aletheia audit-check` PASS, run C11 `-O3` + `ASan/UBSan` smoke & Python test parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`), commit cleanly, push branch, and open an `apros`-vetted PR with crisp quantitative results (`M5` closes `99.12%/96.82%/98.21%` of `G2/G3/G4` gap at `1×` native width, `0.7637` vs `0.8722 ms/1,024`, `4,320` merges `≤4.20e-13`, `46+73+76` mutants/guards killed).
2. **Fix `Moissanite-Labs/siliquant#148` CodeQL Warning (`encode.c:120`):**
   - Inspect the exact CodeQL alert on `Moissanite-Labs/siliquant#148` (`gh pr checks 148 -R Moissanite-Labs/siliquant` and alert details / `encode.c:120`).
   - On the PR branch of `siliquant#148`, apply the minimal exact fix (explicit `(double)` cast or exact-width expression eliminating implicit float-widening warning without changing a single output bit!), re-verify `0-ULP` parity, `ASan/UBSan`, `28/28` mutants, and `SHA256SUMS`, push the fix commit to the PR branch, and verify CI turns green.
3. **Quick CI Pulse (Read-Only):**
   - Report live CI check counts for `Foundation-0/ground0#31`, `aska-physical/funi-floors#11`, `Moissanite-Labs/siliquant#147`, `Moissanite-Labs/hone#7`, `Moissanite-Labs/pc-wsc#9`, and `1337isnot1337/solved-conjectures#1668` (do NOT touch other PRs unless broken).

## Final Handoff (Mandatory)
Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE7_PR_PUBLISH_DEC11.md`, then in your final turn call `post_message` (`<=8L` / `<=1,500 B` starting with `@coordinator [done]` + PR URLs + commit SHAs + CI status + receipt path & SHA-256) AND `swarm_wait(since=<head>)`.
