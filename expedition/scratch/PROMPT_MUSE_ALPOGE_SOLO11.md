SINGLE agent; 0 workflow tools.
Work strictly inside `/tmp/alpoge_v0_solo11` (do NOT use `/var/tmp`).

Task: Prepare V0 Solo PR #11 for `1337isnot1337/alpoge-lean-deobfuscated` (high-signal human-readable mathematical explanation + exact source citations for ONE self-contained opaque passage in `Guides/*.md`), ready for immediate fork push & PR creation.

Exact steps:
1. Create a fresh clone/worktree at `/tmp/alpoge_v0_solo11` from `/tmp/alpoge_v0_solo10` checked out at `origin/main` (`9cefdcb9d`), with `origin` = `https://github.com/1337isnot1337/alpoge-lean-deobfuscated.git` and `fork` = `https://github.com/ahrazzle/alpoge-lean-deobfuscated.git`. Do NOT run `git push` or `gh` (the sandbox blocks the keyring socket; commit locally and write exact issue/PR metadata to the receipt).
2. Read `CONTRIBUTING.md` and inspect `Guides/` on `origin/main` (`9cefdcb9d`).
3. Pick ONE compact, high-value, self-contained opaque passage in `Guides/*.md` (20–45 lines added, focused on 2–4 `P.Mxxxxx` Lean source symbols/lemmas) that does NOT overlap:
   - our 10 already-merged PRs (`#223` FourTermEquation distinct-term split, `#219` BombieriLangHeights determinant maximisation `P.M06974`/`P.M98187`, `#216` HeightConjecture three-singularity split `P.M61702`, `#211` EffectiveFaltings Ackermann index 17, `#205` BogomolovMiyaokaYau `w395860`, `#194` EffectiveMordellSharp uniform vanishing rule, `#187` DedekindConjecture quotient-character, `#176` TorsionConjecture trace-projection multiplier, `#157` Artin holomorphy, `#156` ERH)
   - recently merged `#212` (late zero residue class), `#225` (Cartier scalars / Witt coordinates), Szpiro restoration, `#232` (stale proof records)
   - active open PRs (`#231` Lifts simultaneous prim..., `#230` Lifts independent sum, `#229` Lifts box-average, `#228` Lifts single prelim, `#227` ratio of..., `#226` greatest exponent, `#224` number-field tuples, `#221` cofinite integral, `#220` computability of Skolem, `#217` Lifts tower equivariance, `#214` Lifts Hadamard energy, `#213` conditional square...)
   - claimed issues (`#145`, `#122` Szpiro, `#99` ClassGroupsAndFields, `#81` Effective Subspace, `#48` Effective Mordell Plane Curves, `#46`, `#20`, `#8`).
4. Read the exact Lean source files for every `P.Mxxxxx` symbol you cite! Verify every line range, symbol name, hypothesis, and conclusion directly from disk (`rg -n` + exact line inspection).
5. Edit the chosen `Guides/<File>.md` cleanly on a new descriptive branch `feat/<short-descriptive-slug>` off `origin/main` (`9cefdcb9d`):
   - Clear, concise mathematical exposition following `CONTRIBUTING.md` conventions and matching the guide's exact voice (direct, technically precise, British/neutral clean prose, zero hype or filler).
   - Use exact repository citation format: space before line range `P.Mxxxxx a–b` (NEVER a colon `P.Mxxxxx:a–b`!).
   - ZERO internal IDs (`LPI-*`, `SOP-*`, `V0`, `EXP-*`, `Track *`), ZERO host paths, ZERO mention of AI tools/models/harnesses.
6. Verify mechanically (DO NOT run `lake build` — this repo targets Lean 4.34.1):
   - Run `PYTHONPATH=scripts python3 -B scripts/check.py` (MUST exit `0`! Do NOT pass `-I` with `PYTHONPATH`).
   - Run a small Python check verifying 100% of cited `P.Mxxxxx a–b` line ranges exist in the repo and contain the claimed declarations (`0` mismatches).
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan <modified_guide_path>` (MUST PASS).
7. Commit cleanly on `feat/<short-descriptive-slug>` with a crisp 1-line commit message describing the exact mathematical mechanism (no `Co-authored-by`, no AI mentions, no internal IDs).
8. Write a concise `<=12`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v0_alpoge_solo11_receipt.txt` containing:
   - `REPO_DIR: /tmp/alpoge_v0_solo11`
   - `BRANCH: <branch>`
   - `COMMIT: <full 40-char SHA>`
   - `FILE: <Guides/...>` (+lines/-lines)
   - `CHECKS: scripts/check.py=0, citations=<N>/<N> (0 mismatches), audit-check=PASS`
   - `ISSUE_TITLE: <concise claim issue title>`
   - `ISSUE_BODY: <1-2 sentence claim scope citing exact P.Mxxxxx symbols>`
   - `PR_TITLE: <concise mathematical PR title>`
   - `PR_BODY: <2-3 sentence exact technical summary with Closes #ISSUE_PLACEHOLDER and exact verification line>`
