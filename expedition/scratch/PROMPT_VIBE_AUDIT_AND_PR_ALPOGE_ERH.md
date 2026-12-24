# Blinded European Verification & Conditional Live PR Open — `1337isnot1337/alpoge-lean-deobfuscated` (`Guides/ERH.md` Passages 1–2, Claim #152)

## Strict Rules
- **K-06 RAM safety:** Do NOT run `lake build`.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing the PR title/body (`0` internal IDs like `LPI-*`/`SOP-*`/`P669`, `0` `[REDACTED_SECRET:unix_home_path]` host paths, `0` model/vendor/CLI names in the blinded report or PR).
- Work ONLY in `/var/tmp/alpoge_erh_strike` (branch `feat/translate-erh-passages-1-2`, commit `2eb6e87896bce1e4b1dc145d755659e9f5101e74`).

## Step 1 — Independent Blinded Mathematical & Citation Verification
1. Inspect `git -C /var/tmp/alpoge_erh_strike show 2eb6e87896bce1e4b1dc145d755659e9f5101e74` in full.
2. Re-run:
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/verify_erh_citations.py`
   - `python3 -I -B /var/tmp/alpoge_erh_strike/scripts/check.py` (from inside `/var/tmp/alpoge_erh_strike`)
   - `$HOME/.local/bin/aletheia audit-check /var/tmp/alpoge_erh_strike/Guides/ERH.md`
3. Independently read the exact referenced lines of `P.M66326`, `P.M14558`, `P.M56340`, `P.M42408`, and `P.M97673` inside `/var/tmp/alpoge_erh_strike` to verify EVERY key formula and logical step in the diff:
   - Threshold lifting in `P.M66326`, `A = c + c' + 3` & `ℓ = D log m` in `P.M14558`
   - Frobenius bound `4 log(q)/d + 10^7(c+b+1)^2 ℓ^(2c+8)/m` in `P.M56340`
   - Smoothing kernel `12 exp(-u) - 24 exp(-2u) + 12 exp(-3u)` & error bound `5(Σ_E log p)t exp(-t)` in `P.M42408`
   - `≥ log 2` jump iteration, weighted `L¹`, `δ < 1/2`, and Laplace inversion → nonvanishing on `Re s > 1/2` in `P.M97673`
   - Confirm zero overclaiming beyond the Lean source and full adherence to `CONTRIBUTING.md`.
4. Write the blinded audit report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPOGE_ERH_STRIKE1.md` (`0` model/vendor/CLI names, `0` `/home/` paths, `0` internal IDs; verdict `PASS`, `PASS_WITH_MINOR_NOTES`, or `FAIL`).

## Step 2 — Conditional Live PR Open on `1337isnot1337/alpoge-lean-deobfuscated`
- **IF verdict is `PASS` or `PASS_WITH_MINOR_NOTES` with `0` blocking accuracy/factual errors:**
  1. Ensure `origin` / fork remote works cleanly: check `gh repo view ahrazzle/alpoge-lean-deobfuscated` or fork `1337isnot1337/alpoge-lean-deobfuscated` (`gh repo fork 1337isnot1337/alpoge-lean-deobfuscated --clone=false`), add fork remote in `/var/tmp/alpoge_erh_strike`, push `feat/translate-erh-passages-1-2` to our fork, and run `gh pr create --repo 1337isnot1337/alpoge-lean-deobfuscated --head ahrazzle:feat/translate-erh-passages-1-2 --base main ...` referencing `Closes #152` (or `Addresses #152`) with crisp, honest `apros` prose matching the repo's PR style (note exact verified citation counts & `scripts/check.py` pass; do not claim `lake build` was run).
  2. Append ONE concise row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` logging the blinded audit & live PR URL.
- **IF ANY blocking accuracy error is found:** Do NOT open the PR! Report exact `file:line` blockers cleanly so we fix them first.

## Step 3 — Write Receipt
Write a compact `<= 18`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alpoge_erh_pr_ship_receipt.txt` with blinded verdict, exact checks passed, live PR URL (or blockers), and `AUDIT_LOG.md` status.
