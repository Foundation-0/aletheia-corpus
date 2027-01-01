# Ship PI-Authorized Peer PR to `emad-ii/physics` (`proofs/signed-clock-horizons-mirror-kernel`)

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST and obey EVERY rule strictly.

## Verified Inputs (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/emad_physics_lpi486/`)
- `EMAD_PR_PATCH.diff` (4 modified files, `+380/-32`: `Derivations/Alike.lean`, `Derivations/ClockProjection.lean`, `Limits.lean`, `Physics/Cascade/EightCurrent.lean`)
- `EMAD_PR_STAGE_REPORT.md` (exact theorem signatures, isolated check receipts, `#print axioms` for all 19 audited declarations)
- `INTEGRATED_VERIFY_RECEIPT.txt` (full integrated Lean `4.35.0` `-DwarningAsError=true` cone build: `46/46` modules `rc=0`, `FAILURES=0`, `AXIOM_AUDIT_RC=0`, `712.88s`!)

## Steps
1. **Hygiene Audit of Patch:** Inspect `EMAD_PR_PATCH.diff` to confirm ZERO `/home/` paths, ZERO secrets, ZERO internal tracking IDs (`LPI-*`, `SOP-*`, `K-*`), ZERO AI vendor/model/CLI names, ZERO `sorry`/`admit`/`axiom` additions.
2. **Fork & Clean Push:**
   - Ensure `ahrazzle/physics` fork exists: `gh repo fork emad-ii/physics --clone=false` (ignore if already forked).
   - Clone cleanly into `./pr_ship_clone` (rm -rf first if present):
     `gh repo clone ahrazzle/physics ./pr_ship_clone`
   - Inside `./pr_ship_clone`, add upstream `https://github.com/emad-ii/physics.git`, fetch upstream `main`, checkout a fresh branch `proofs/signed-clock-horizons-mirror-kernel` from `upstream/main`.
   - Apply `../EMAD_PR_PATCH.diff` cleanly (`git apply --check ../EMAD_PR_PATCH.diff && git apply ../EMAD_PR_PATCH.diff`).
   - Verify `git status --short` shows ONLY the 4 modified `.lean` files (`Derivations/Alike.lean`, `Derivations/ClockProjection.lean`, `Limits.lean`, `Physics/Cascade/EightCurrent.lean`) and `git diff --stat` matches `+380/-32`.
   - Commit cleanly (`git commit -m "Prove signed clock, horizon trichotomy, mirror row-sum, and hidden current rank 59"`) and `git push -u origin proofs/signed-clock-horizons-mirror-kernel`.
3. **Draft & `apros`-Gate PR Body (`./EMAD_PR_BODY.md`):**
   - Crisp, respectful, peer-to-peer technical PR summary (British English, ASCII punctuation only — NO em/en dashes, NO curly quotes, NO `/home/` paths, NO internal IDs, NO vendor/model names, NO duplicate URLs, include the standard automated-posting blockquote).
   - Summarize the 4 proved additions (`Derivations/ClockProjection.lean` signed cubic classification, `Limits.lean` Kottler horizon trichotomy at critical mass `1/(3 sqrt 3)`, `Derivations/Alike.lean` exact constant row-sum `G 1 = lambda 1` characterization + diagonal & 5-cycle witnesses, `Physics/Cascade/EightCurrent.lean` global `1 + 3 + 5` hidden-current split and exact ambient rank `59`).
   - Report the exact Lean `4.35.0` (`-DwarningAsError=true`) verification receipts honestly (`46/46` integrated module dependency-cone build `rc=0` including all 4 modified modules & direct consumers `Determination`, `Derivations.Gravity`, `Derivations.EventMoments`, `Derivations.SignedLimit`; all 19 audited declarations depend only on `[propext, Classical.choice, Quot.sound]`; note honestly that full repo `Checks.lean`/`Replay.lean` can run in CI).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict ./EMAD_PR_BODY.md` until `0 failures, 0 warnings, exit 0`.
4. **Open PR & Live Read-Back Gate:**
   - Open PR on `emad-ii/physics`:
     `gh pr create --repo emad-ii/physics --base main --head ahrazzle:proofs/signed-clock-horizons-mirror-kernel --title "Signed clocks, spherical horizons, mirror row-sum criterion, and hidden current rank 59" --body-file ./EMAD_PR_BODY.md`
   - Fetch the live PR body (`gh pr view <URL> --json body --jq '.body' > ./EMAD_PR_LIVE_READBACK.md`) and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict ./EMAD_PR_LIVE_READBACK.md` (`0/0 PASS`).
5. Write the live PR URL, commit SHA, diff stat, and staged + live `apros` gate results to `./EMAD_PR_SHIPPED_RECEIPT.md`.
