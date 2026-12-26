SINGLE agent; 0 workflow tools.
Work strictly inside `/tmp/alpoge_v0_solo16` (do NOT use `/var/tmp`).

Task: Prepare V0 Solo PR #16 for `1337isnot1337/alpoge-lean-deobfuscated` (high-signal human-readable mathematical explanation + exact source citations for ONE self-contained opaque passage in `Guides/*.md`), ready for immediate fork push & PR creation.

Exact steps:
1. Create a fresh clone at `/tmp/alpoge_v0_solo16` directly from `https://github.com/1337isnot1337/alpoge-lean-deobfuscated.git` (latest `origin/main`), and add remote `fork` = `https://github.com/ahrazzle/alpoge-lean-deobfuscated.git`. Do NOT run `git push` or `gh` (commit locally).
2. Read `CONTRIBUTING.md` and inspect `Guides/` on latest `origin/main` (note: check `git log -n 20 --oneline` so you see what has already landed on `main`!).
3. Pick ONE compact, high-value, self-contained opaque passage in `Guides/*.md` (20–45 lines added, focused on 2–4 `P.Mxxxxx` Lean source symbols/lemmas that are NOT yet explained in `Guides/` and do NOT overlap):
   - our 15 already-merged PRs (`#261` `Vojta` sign-dependent, `#254` `PolynomialValues` eventual periodicity `P.M25217`, `#250` `EffectiveShafarevich` halving descent, `#244` `LangSilvermanConjecture` regulator generation, `#240` `UniformBombieriLang` linear lift & closure transport, `#223` FourTermEquation distinct-term split, `#219` BombieriLangHeights determinant maximisation, `#216` HeightConjecture three-singularity split, `#211` EffectiveFaltings Ackermann index 17, `#205` BogomolovMiyaokaYau `w395860`, `#194` EffectiveMordellSharp uniform vanishing rule, `#187` DedekindConjecture quotient-character, `#176` TorsionConjecture trace-projection multiplier, `#157` Artin holomorphy, `#156` ERH)
   - active open PRs (`#319` project-07, `#318` Fibonacci radicals, `#317` Gaussian fraction, `#316` primes, `#315` coset walk, `#313` rational nearest, `#312` two-fixed short orbit, `#311` precision nearest, `#310` clipped bounded sequences, `#309` cyclic, `#308` power, `#307` viscosity, `#306` power roots, `#305` dot-complete, `#304` dot-prime, plus avoid `Szpiro`, `ClassGroupsAndFields`, `EffectiveSubspace`, `EffectiveMordellPlaneCurves`, `ReadingLibrary`).
   - Prefer an untouched passage inside `Guides/` such as `Guides/EffectiveMordell.md`, `Guides/HeightConjecture.md`, `Guides/BombieriLangHeights.md`, `Guides/FourTermEquation.md`, `Guides/UniformBombieriLang.md`, `Guides/LangSilvermanConjecture.md`, `Guides/VojtaConjecture.md`, `Guides/AbcConjecture.md`, or `Guides/EffectiveShafarevich.md` (pick whichever has a crisp, clearly unexplained `P.Mxxxxx` block on current `origin/main`!).
4. Verify EVERY cited `P.Mxxxxx` symbol and exact line range directly using `python3 -B scripts/edition.py --restore <project> P.Mxxxxx` (`0` guesses, `0` mismatches!).
5. Edit the chosen `Guides/<File>.md` cleanly on a new descriptive branch `feat/<short-descriptive-slug>` off `origin/main`:
   - Clear, concise mathematical exposition matching the guide's exact voice (direct, technically precise, zero hype or filler, natural British/plain academic prose).
   - Use exact repository citation format: space before line range `P.Mxxxxx a–b` (NEVER a colon!).
   - ZERO internal IDs (`LPI-*`, `SOP-*`, `V0`, `EXP-*`, `Track *`), ZERO host paths, ZERO mention of AI tools/models/harnesses.
6. Verify mechanically (DO NOT run `lake build` — this repo targets Lean 4.34.1):
   - Run `PYTHONPATH=scripts python3 -B scripts/check.py` (MUST exit `0`!).
7. Commit cleanly on `feat/<short-descriptive-slug>` with a crisp 1-line commit message (NO `Co-authored-by`, NO AI mentions, NO internal IDs).
8. Write a compact 8-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v0_alpoge_solo16_receipt.txt` with: `REPO_DIR`, `BRANCH`, `COMMIT`, `FILE`, `SYMBOLS`, `CHECKS`, `PR_TITLE`, `PR_BODY_ONELINER`.
