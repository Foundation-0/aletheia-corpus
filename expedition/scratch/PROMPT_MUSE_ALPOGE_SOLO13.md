SINGLE agent; 0 workflow tools.
Work strictly inside `/tmp/alpoge_v0_solo13` (do NOT use `/var/tmp`).

Task: Prepare V0 Solo PR #13 for `1337isnot1337/alpoge-lean-deobfuscated` (high-signal human-readable mathematical explanation + exact source citations for ONE self-contained opaque passage in `Guides/*.md`), ready for immediate fork push & PR creation.

Exact steps:
1. Create a fresh clone/worktree at `/tmp/alpoge_v0_solo13` from `/tmp/alpoge_v0_solo10` checked out at `origin/main` (`9cefdcb9d`), with `origin` = `https://github.com/1337isnot1337/alpoge-lean-deobfuscated.git` and `fork` = `https://github.com/ahrazzle/alpoge-lean-deobfuscated.git`. Do NOT run `git push` or `gh` (commit locally and write exact metadata to the receipt).
2. Read `CONTRIBUTING.md` and inspect `Guides/` on `origin/main` (`9cefdcb9d`).
3. Pick ONE compact, high-value, self-contained opaque passage in `Guides/*.md` (20–45 lines added, focused on 2–4 `P.Mxxxxx` Lean source symbols/lemmas) that does NOT overlap:
   - our 12 already-merged/open PRs (`#244` `Guides/LangSilvermanConjecture.md` regulator generation `P.M62711`/`P.M07222`/`P.M83250`, `#240` `Guides/UniformBombieriLang.md` linear lift & closure transport `P.M93769`/`P.M16746`/`P.M87477`, `#223` FourTermEquation distinct-term split, `#219` BombieriLangHeights determinant maximisation `P.M06974`/`P.M98187`, `#216` HeightConjecture three-singularity split `P.M61702`, `#211` EffectiveFaltings Ackermann index 17, `#205` BogomolovMiyaokaYau `w395860`, `#194` EffectiveMordellSharp uniform vanishing rule, `#187` DedekindConjecture quotient-character, `#176` TorsionConjecture trace-projection multiplier, `#157` Artin holomorphy, `#156` ERH)
   - recently merged `#212` (late zero residue class), `#225` (Cartier scalars / Witt coordinates), Szpiro restoration, `#232` (stale proof records)
   - active open PRs (`#231` Lifts simultaneous prim..., `#230` Lifts independent sum, `#229` Lifts box-average, `#228` Lifts single prelim, `#227` ratio of..., `#226` greatest exponent, `#224` number-field tuples, `#221` cofinite integral, `#220` computability of Skolem, `#217` Lifts tower equivariance, `#214` Lifts Hadamard energy, `#213` conditional square...)
   - claimed issues (`#243`, `#239`, `#145`, `#122` Szpiro, `#99` ClassGroupsAndFields, `#81` Effective Subspace, `#48` Effective Mordell Plane Curves, `#46`, `#20`, `#8`).
4. Verify EVERY cited `P.Mxxxxx` symbol and exact line range directly using `python3 scripts/edition.py --line <project> P.Mxxxxx <line>` and `Edition/Index/*.tsv` (`0` guesses, `0` mismatches!).
5. Edit the chosen `Guides/<File>.md` cleanly on a new descriptive branch `feat/<short-descriptive-slug>` off `origin/main` (`9cefdcb9d`):
   - Clear, concise mathematical exposition matching the guide's exact voice (direct, technically precise, zero hype or filler).
   - Use exact repository citation format: space before line range `P.Mxxxxx a–b` (NEVER a colon!).
   - ZERO internal IDs (`LPI-*`, `SOP-*`, `V0`, `EXP-*`, `Track *`), ZERO host paths, ZERO mention of AI tools/models/harnesses.
6. Verify mechanically (DO NOT run `lake build` — this repo targets Lean 4.34.1):
   - Run `PYTHONPATH=scripts python3 -B scripts/check.py` (MUST exit `0`!).
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan <modified_guide_path>` (MUST PASS).
7. Commit cleanly on `feat/<short-descriptive-slug>` with a crisp 1-line commit message (no `Co-authored-by`, no AI mentions, no internal IDs).
8. Write a concise `<=12`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v0_alpoge_solo13_receipt.txt` with `REPO_DIR`, `BRANCH`, `COMMIT`, `FILE`, `CHECKS`, `ISSUE_TITLE`, `ISSUE_BODY`, `PR_TITLE`, `PR_BODY`.
