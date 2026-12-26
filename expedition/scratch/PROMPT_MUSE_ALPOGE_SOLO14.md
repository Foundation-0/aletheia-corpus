SINGLE agent; 0 workflow tools.
Work strictly inside `/tmp/alpoge_v0_solo14` (do NOT use `/var/tmp`).

Task: Prepare V0 Solo PR #14 for `1337isnot1337/alpoge-lean-deobfuscated` (high-signal human-readable mathematical explanation + exact source citations for ONE self-contained opaque passage in `Guides/*.md`), ready for immediate fork push & PR creation.

Exact steps:
1. Create a fresh clone at `/tmp/alpoge_v0_solo14` from `/tmp/alpoge_v0_solo13` checked out at `origin/main` (`454eea7c7`), with `origin` = `https://github.com/1337isnot1337/alpoge-lean-deobfuscated.git` and `fork` = `https://github.com/ahrazzle/alpoge-lean-deobfuscated.git`. Do NOT run `git push` or `gh` (commit locally).
2. Read `CONTRIBUTING.md` and inspect `Guides/` on `origin/main` (`454eea7c7`).
3. Pick ONE compact, high-value, self-contained opaque passage in `Guides/*.md` (20–45 lines added, focused on 2–4 `P.Mxxxxx` Lean source symbols/lemmas) that does NOT overlap:
   - our 13 already-merged/open PRs (`#250` `Guides/EffectiveShafarevich.md` halving descent `P.M26877`/`P.M07251`, `#244` `Guides/LangSilvermanConjecture.md` regulator generation, `#240` `Guides/UniformBombieriLang.md` linear lift & closure transport, `#223` FourTermEquation distinct-term split, `#219` BombieriLangHeights determinant maximisation, `#216` HeightConjecture three-singularity split, `#211` EffectiveFaltings Ackermann index 17, `#205` BogomolovMiyaokaYau `w395860`, `#194` EffectiveMordellSharp uniform vanishing rule, `#187` DedekindConjecture quotient-character, `#176` TorsionConjecture trace-projection multiplier, `#157` Artin holomorphy, `#156` ERH)
   - active open PRs (`#248` Szpiro three conductor bounds `P.M75345`, `#247` maximal minor ratios replacing reference row, `#245` two ramification cases prime-degree generator, `#237` inverse archimedean factor Dedekind zeta, `#236` residue-class zero periodicity Skolem, `#229`/`#228` Lifts)
   - claimed issues (`#249`, `#243`, `#239`, `#145`, `#122` Szpiro, `#99` ClassGroupsAndFields, `#81` Effective Subspace, `#48` Effective Mordell Plane Curves, `#46`, `#20`, `#8`).
4. Verify EVERY cited `P.Mxxxxx` symbol and exact line range directly using `python3 -B scripts/edition.py --restore <project> P.Mxxxxx` (`0` guesses, `0` mismatches!).
5. Edit the chosen `Guides/<File>.md` cleanly on a new descriptive branch `feat/<short-descriptive-slug>` off `origin/main` (`454eea7c7`):
   - Clear, concise mathematical exposition matching the guide's exact voice (direct, technically precise, zero hype or filler).
   - Use exact repository citation format: space before line range `P.Mxxxxx a–b` (NEVER a colon!).
   - ZERO internal IDs (`LPI-*`, `SOP-*`, `V0`, `EXP-*`, `Track *`), ZERO host paths, ZERO mention of AI tools/models/harnesses.
6. Verify mechanically (DO NOT run `lake build` — this repo targets Lean 4.34.1):
   - Run `PYTHONPATH=scripts python3 -B scripts/check.py` (MUST exit `0`!).
7. Commit cleanly on `feat/<short-descriptive-slug>` with a crisp 1-line commit message (no `Co-authored-by`, no AI mentions, no internal IDs).
8. Print in your final response: `REPO_DIR`, `BRANCH`, `COMMIT`, `FILE`, `CHECKS`, `ISSUE_TITLE`, `PR_TITLE`.
