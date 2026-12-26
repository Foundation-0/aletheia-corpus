SINGLE agent; 0 workflow tools.
Work strictly inside `/tmp/alpoge_v0_solo10` (do NOT use `/var/tmp`).

Task: Prepare V0 Solo PR #10 for `1337isnot1337/alpoge-lean-deobfuscated` (high-signal human-readable mathematical explanation + exact source citations for ONE self-contained opaque passage in `Guides/*.md`), ready for immediate fork push & PR creation.

Exact steps:
1. Create a fresh clone/worktree at `/tmp/alpoge_v0_solo10` directly from `/tmp/alpoge_v0_solo9` at `origin/main` (`e816e70a2`), with `origin` pointing to `https://github.com/1337isnot1337/alpoge-lean-deobfuscated.git` and `fork` pointing to `https://github.com/ahrazzle/alpoge-lean-deobfuscated.git`. Do NOT run `git push` or `gh` (the sandbox blocks the keyring socket; you will commit locally and write exact issue/PR metadata to the receipt).
2. Read `CONTRIBUTING.md` and `Guides/` on `origin/main` (`e816e70a2`).
3. Pick ONE compact, high-value, self-contained opaque passage in `Guides/*.md` (20–45 lines added, focused on 2–4 `P.Mxxxxx` Lean source symbols/lemmas) that does NOT overlap:
   - our already-merged/open PRs (`Guides/BombieriLangHeights.md` determinant maximisation `P.M06974`/`P.M98187` `#218`, `Guides/HeightConjecture.md` three-singularity split `P.M61702` `#216`, `Guides/EffectiveFaltings.md` Ackermann index 17 `#211`, `Guides/BogomolovMiyaokaYau.md` w395860 packaging `#205`, `Guides/EffectiveMordellSharp.md` uniform vanishing rule `#194`, `Guides/DedekindConjecture.md` quotient-character `#187`, `Guides/TorsionConjecture.md` trace-projection multiplier `#176`, Artin holomorphy `#157`, ERH `#156`)
   - active open PRs (closed walk height insertion `#207`, root-free Mahler two translates `#206`, vertical Laplace decay `#203`, periodic-zero induction `#202`, Skolem residue-class cutoff `#201`, generated-field descent `#200`, Mahler discriminant product cancellation `#190`)
   - claimed issues (`#145`, `#122` Szpiro, `#99` ClassGroupsAndFields, `#81` Effective Subspace, `#48` Effective Mordell Plane Curves, `#46`, `#20`, `#8`).
4. Read the exact Lean source files for every `P.Mxxxxx` symbol you cite! Verify every line range, symbol name, hypothesis, and conclusion directly from disk (`rg -n` + exact line inspection).
5. Edit the chosen `Guides/<File>.md` cleanly on a new descriptive branch `feat/<short-descriptive-slug>` off `origin/main`:
   - Clear, concise mathematical exposition following `CONTRIBUTING.md` conventions and matching the guide's exact voice (direct, technically precise, zero hype or filler).
   - Use exact repository citation format: space before line range `P.Mxxxxx a–b` (NEVER a colon `P.Mxxxxx:a–b`!).
   - ZERO internal IDs (`LPI-*`, `SOP-*`, `V0`, `EXP-*`, `Track *`), ZERO host paths, ZERO mention of AI tools/models/harnesses.
6. Verify mechanically (DO NOT run `lake build` — this repo targets Lean 4.34.1):
   - Run `PYTHONPATH=scripts python3 -B scripts/check.py` (MUST exit `0`! Do NOT pass `-I` with `PYTHONPATH`).
   - Run a small Python check verifying 100% of cited `P.Mxxxxx a–b` line ranges exist in the repo and contain the claimed declarations (`0` mismatches).
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan <modified_guide_path>` (MUST PASS).
7. Commit cleanly on `feat/<short-descriptive-slug>` with a crisp 1-line commit message describing the exact mathematical mechanism (no `Co-authored-by`, no AI mentions, no internal IDs).
8. Write a concise <=12-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v0_alpoge_solo10_receipt.txt` containing:
   - `REPO_DIR: /tmp/alpoge_v0_solo10`
   - `BRANCH: <branch>`
   - `COMMIT: <full 40-char SHA>`
   - `FILE: <Guides/...>` (+lines/-lines)
   - `CHECKS: scripts/check.py=0, citations=<N>/<N> (0 mismatches), audit-check=PASS`
   - `ISSUE_TITLE: <concise claim issue title>`
   - `ISSUE_BODY: <1-2 sentence claim scope citing exact P.Mxxxxx symbols>`
   - `PR_TITLE: <concise mathematical PR title>`
   - `PR_BODY: <2-3 sentence exact technical summary with Closes #ISSUE_PLACEHOLDER and exact verification line>`
