Blinded independent cross-family verification, maintainer-guidance polish, and PR shipping for `1337isnot1337/alpoge-lean-deobfuscated` (`Guides/TorsionConjecture.md`), staged in `/var/tmp/alpoge_opus_strike1`.

### Strict Blinded, Hygiene & Maintainer Rules
- **NEVER** mention any AI model, vendor, CLI, or internal tracking IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`) or `/home/` host paths in ANY repo file, PR body, audit report, or receipt!
- **NEVER** run `lake build` or `lean` locally (`MemAvailable < 2 GiB`). This is a pure source review only.
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/MAINTAINER_GUIDANCE_1337.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first. Enforce EVERY rule (short declarative sentences, zero em-dash rhetoric, archive line refs beside every step, exact Lean excerpt / abbreviated-form labels, zero uncalled black-box symbols, explicit scope note `"This is a source review only. No Lean build is claimed."`).

### Step-by-Step Procedure
1. **Check Claim Issue & Latest `origin/main`:**
   - In `/var/tmp/alpoge_opus_strike1`, inspect `git remote -v`, `git status -s`, `git branch -a`.
   - Check `gh issue list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 30` and `gh pr list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 30`.
   - Check whether a claim issue for `Guides/TorsionConjecture.md` (`P.M98369`, `P.M35410`, `P.M84879`, `P.M29306`) is already open by `ahrazzle`.
     - If already open by `ahrazzle`, note its issue number `#<N>`.
     - If NOT open and zero overlap with any other open issue/PR, open it now using `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/claim_torsion_body.md` (title: `Translate Guides/TorsionConjecture.md trace-projection multiplier chain (P.M98369, P.M35410, P.M84879, P.M29306)`) and capture `#<N>`.
     - If someone else already claimed/opened a PR covering lines 64–72, STOP and report `OVERLAP_BLOCKED`.
2. **Independent Blinded Verification of the Staged Diff:**
   - Inspect `git diff Guides/TorsionConjecture.md` in `/var/tmp/alpoge_opus_strike1`.
   - Inspect `/var/tmp/alpoge_opus_strike1/verify_torsion_citations.py` (confirm ZERO bare `assert`s; fix if any exist!) and run it under full `3× -I` parity (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`).
   - Independently read the primary archive lines (`P.M98369`, `P.M35410`, `P.M84879`, `P.M29306` + any helper module referenced in the diff) to spot-check mathematical accuracy, `+1` offsets, quantifier ordering, hypothesis conditions, and zero black-box symbols.
   - Polish `Guides/TorsionConjecture.md` for any factual, citation, or `MAINTAINER_GUIDANCE_1337.md` style defect found (keep prose crisp, factual, no em-dash rhetoric).
   - Run `PYTHONPATH=scripts python3 -I -B scripts/check.py` (must exit `0`!) and re-run `verify_torsion_citations.py` `3× -I` after any edit.
3. **Clean Workspace, Commit, Push & Open PR (if `PASS`):**
   - Move `verify_torsion_citations.py` out of `/var/tmp/alpoge_opus_strike1` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/verify_torsion_citations.py` so ONLY `Guides/TorsionConjecture.md` is modified in git!
   - `git fetch origin` (check if `origin/main` moved since `299d4d5f8`; rebase cleanly if needed so `Guides/TorsionConjecture.md` merges cleanly with zero conflicts).
   - Commit ONLY `Guides/TorsionConjecture.md` on `feat/translate-torsion-trace-multiplier`.
   - Check which remote is our push fork (`git remote -v`; use existing `fork` remote or `ahrazzle/alpoge-lean-deobfuscated` matching PRs `#156`/`#157`; inspect `gh pr view 157 --repo 1337isnot1337/alpoge-lean-deobfuscated --json headRefName,headRepositoryOwner` if unsure!).
   - Push `feat/translate-torsion-trace-multiplier` to our fork and open a clean `apros`-style PR to `1337isnot1337/alpoge-lean-deobfuscated` (`Closes #<N>`, concise summary, exact archive line range, citation check count, explicit `"This is a source review only. No Lean build is claimed."`).
4. **Deliverables:**
   - Write blinded referee audit report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPOGE_TORSION_STRIKE3.md` (`PASS` / `PASS_WITH_MINOR_NOTES` / `BLOCK`).
   - Write `<=12`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alpoge_torsion_pr_receipt.txt` with Verdict, Issue URL, PR URL, Commit SHA, `scripts/check.py` exit status, Citation count + `0` mismatches (`3× -I`, script SHA-256), and Report path.
