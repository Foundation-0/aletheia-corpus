# Task: Sync Disk Ledgers (`SOP-7`) + Check Open `Foundation-0/math0` Tracker Issues

1. **Read-only GitHub check:**
   Run `gh issue list --repo Foundation-0/math0 --state open --limit 25 --json number,title,url` and check which open issues are (a) the clean Breakthrough Tracking issue and (b) the Erdős Problems Tracking issue. Also check open PRs `#10589` and `#10776` on `google-deepmind/formal-conjectures` (`gh pr view 10589 --repo google-deepmind/formal-conjectures --json title,state,files` and `10776`) to see if either already proves Beal finiteness from `abc` or if they only touch other parts of `BealConjecture.lean`!
2. **Update disk ledgers cleanly (`SOP-7`, additive append only — zero deletions!):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md`: record all 6 LIVE PRs from this wave (`lsernau/abc-lean#1`, `Foundation-0/math0#190`, `google-deepmind/formal-conjectures#10793`, `google-deepmind/formal-conjectures#10794`, `facebookresearch/atlas-lean#59229`, `facebookresearch/atlas-lean#59231`) with exact commit SHAs, theorem summaries, and CI/CLA status.
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`: append ONE crisp, valid entry logging the `25/25` `leanchecker v4.36.0` kernel-verified modules (`18/18` Wave 1–3 + `7/7` Wave 4 `Erdos367/935/393/364` + `Wave4{ABC,Block,Factorial}`), `lsernau/abc-lean#1` (`lake build` 19,626 jobs `RC=0`), `formal-conjectures#10793/#10794` (ALL GREEN), `atlas-lean#59229/#59231` (`EXIT=0`, `0` warnings), and `BealOfABC.lean` (`--wfail`, `[propext, Classical.choice, Quot.sound]`).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`: update `LPI-144` / `LPI-148` status lines with the 6 live PR links and `25/25` `leanchecker` receipts.
3. Write a concise `<=25L` summary to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LEDGER_AND_ISSUES_SUMMARY.md`
   including exact `Foundation-0/math0` Breakthrough & Erdős tracker issue numbers + what `#10589`/`#10776` on `formal-conjectures` do.
