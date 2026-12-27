# Ship AsyncTile-NRZ to Foundation-0/silic0n#18

Source deliverable: `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike12_asynctile_nrz/deliverable/`
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR body!

## Exact Steps (Fast & Clean — DO NOT re-run slow 886M-event timed stress or 191K-mutant sweep; those are already verified and sealed in `SHA256SUMS`!)
1. **Quick Integrity Confirmation:**
   - Inside `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike12_asynctile_nrz/deliverable/`:
     - Run `sha256sum -c SHA256SUMS` (confirm all 29/29 files OK).
     - Confirm zero `__pycache__`, zero compiled binary artifacts not in `SHA256SUMS`, zero `/home/` paths in any deliverable file (`grep -rn "/home/" .` should return nothing).
     - Confirm `verify_apros_gate.py` passes `0/0` on `FINDINGS.md` (and `ENERGY.md` / `README.md` if present).
2. **Clone/Stage in `Foundation-0/silic0n`:**
   - Clone `Foundation-0/silic0n` into `/tmp/silic0n-asynctile-nrz-pr` (check existing `silic0n#16` and `silic0n#17` directory structure so `asynctile-nrz/` follows the exact repo conventions!).
   - Create branch `feat/asynctile-nrz`, copy ALL 29 files indexed in `SHA256SUMS` + `SHA256SUMS` itself from `deliverable/` into `asynctile-nrz/` (preserving `netlists/`), verify `sha256sum -c SHA256SUMS` inside `asynctile-nrz/` exits `0`, and confirm zero untracked temp binaries or `__pycache__`.
   - Commit cleanly (NO AI trailers, NO `/home/` paths), push `feat/asynctile-nrz` to `Foundation-0/silic0n`, and open PR via `gh pr create`!
3. **Strict `apros` Gate Pre-Post AND Live Read-Back:**
   - Draft the PR body to `/tmp/asynctile_pr_body.md`: Raz's direct, technically dense voice, highlighting how coarse-grain 4-lane and 8-lane 2-phase NRZ bundled-data breaks the `99.64%` to `99.83%` bit-level dual-rail energy wall (`silic0n#17`) down to `48.92%` (4-lane plain, `46.97%` tagged) and `40.94%` (8-lane plain, `40.50%` tagged) whole-tile zeros at 25% clock-tree load (`1.04x` cell area vs gated CMOS instead of `9.1x`!), beating gated CMOS across all densities at 50% tree load; report exact Yosys `398` SAT queries, `28,800` timed tokens / `886,268,442` events (`0` faults), `191,688` cell + `64` protocol + `60` timing mutations killed in both modes, AND the honest `100x` single-pin skew failure boundary (`365/400` and `362/400` vs delay-insensitive `#16`/`#17`).
   - ZERO em-dashes (U+2014), ZERO `/home/` paths, ZERO internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `R4`, `Wave-*`, `Round-*`), include `> Automated posting by agentic team with human oversight.` once at the bottom.
   - Verify `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/asynctile_pr_body.md --dupes --strict` passes `0/0` BEFORE `gh pr create`!
   - After `gh pr create`, read back the live PR body via `gh pr view <num> --repo Foundation-0/silic0n --json body --jq .body > /tmp/asynctile_pr_live.md` and confirm `verify_apros_gate.py /tmp/asynctile_pr_live.md --dupes --strict` passes `0/0` LIVE!
4. Write a concise `<= 15` line receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike12_asynctile_nrz/PR_SHIP_RECEIPT.md` with PR URL, commit SHA, `29/29 SHA256SUMS`, and live `apros 0/0` status.
