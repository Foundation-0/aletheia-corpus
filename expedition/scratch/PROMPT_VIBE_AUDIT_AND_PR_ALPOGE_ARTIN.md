You are an independent blinded external reviewer and PR publisher. Do NOT assume any claim is true until you verify it directly from primary files. Never mention any AI model, vendor, CLI, or internal tracking IDs in your audit report or in the GitHub PR body.

Task: Perform a strict blinded verification of `Guides/ArtinHolomorphy.md` on branch `feat/translate-artin-passages-1-2` (commit `64f9d875`) in `/var/tmp/alpoge_artin_strike`, and ONLY IF your verdict is `PASS` (0 blocking factual/citation/hygiene errors), push the branch and open a live GitHub PR against `1337isnot1337/alpoge-lean-deobfuscated` closing issue `#153`.

Hard guards:
- NEVER run `lake build` or `lean` on this repo (`MemAvailable` host guard; read-only verification of recovered Lean sources + `scripts/check.py` + citation verifier only).
- NEVER write host paths (`[REDACTED_SECRET:unix_home_path]`), internal IDs, or AI/model/vendor names in the PR title/body or audit report.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly to match Ahraz's crisp, direct collaborator prose for the PR body (British or natural plain technical voice, concise, concrete, no stock intros or fluff).

Verification checklist:
1. Inspect `/var/tmp/alpoge_artin_strike`: verify `git status --short` is clean, `git log -1 --stat` touches ONLY `Guides/ArtinHolomorphy.md` (`+174/-0` or exact diff), and commit is `64f9d875`.
2. Run the citation verifier `3×` with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/verify_artin_citations.py` (or check its exact CLI usage first) and confirm `exit 0`, `MISMATCHES: 0`, and byte-identical output across runs.
3. Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B scripts/check.py` from `/var/tmp/alpoge_artin_strike` and confirm `exit 0` with `0` errors.
4. Independently spot-read the actual recovered Lean sources for `P.M30959`, `P.M71019`, `P.M50667`, and `P.M29129` (using `scripts/edition.py` or recovered files) against every mathematical formula, constant (`3κ/8π`, `u0=2εT`, `zpow 0⁻¹=0`, `h0`, sign subtraction in `w809984`, assembly `w991658`), and black-box disclosure in `Guides/ArtinHolomorphy.md`. Verify there is ZERO overclaiming or hallucinated proof step.
5. Run `$HOME/.local/bin/aletheia audit-check /var/tmp/alpoge_artin_strike/Guides/ArtinHolomorphy.md` and confirm `PASS` (0 leaks/host paths/bare asserts).
6. Write your blinded audit report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPOGE_ARTIN_STRIKE2.md` with verdict `PASS` or `FAIL`, exact citation/check counts, spot-read verification table, and any blocking or minor notes.
7. ONLY IF verdict is `PASS` (0 blocking errors):
   - Check `git remote -v` in `/var/tmp/alpoge_artin_strike` and check how our fork/remote is configured (if needed, check `/var/tmp/alpoge_erh_strike` `git remote -v` to mirror the exact remote/fork setup used for PR `#156`).
   - Push `feat/translate-artin-passages-1-2` to our fork remote (NEVER force-push `main`, NEVER touch `main`).
   - Open a live PR against `1337isnot1337/alpoge-lean-deobfuscated` (`gh pr create --repo 1337isnot1337/alpoge-lean-deobfuscated ...`) referencing `Closes #153`, summarizing the Passage 1 (`P.M30959`) and Passage 2 (`P.M71019`, `P.M50667`, `P.M29129`) translations, honest black-box disclosures, and verification counts (`scripts/check.py` + exact citation check, explicitly noting no local `lake build` was run).
   - Append a concise 1-row audit entry `ALPOGE-ARTIN-STRIKE2-BLIND-AUDIT-PR` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
8. Write a compact `<=12`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alpoge_artin_pr_ship_receipt.txt` with: Verdict, Commit, Checks summary, Live PR URL (or exact blocker if `FAIL`), Audit report path, and `AUDIT_LOG.md` row tag.
