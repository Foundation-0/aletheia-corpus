SINGLE agent; 0 workflow tools.

Task: Polish, strictly audit against maintainer review guidance, verify, and ship the PR for Issue `#159` (`Guides/DedekindConjecture.md` in `/var/tmp/alpoge_free_w1_savant`) on `1337isnot1337/alpoge-lean-deobfuscated`.

Strict Rules & Guards:
- NEVER run `lake build` or `lean` locally (`MemAvailable` host guard; source review + `scripts/edition.py` + `scripts/check.py` + `3× -I` citation verifier + `aletheia audit-check` only).
- NEVER include any AI model/vendor/CLI names, internal tracking IDs, or host paths (`[REDACTED_SECRET:unix_home_path]`) in any repo file, commit, audit report, or PR body.
- Zero bare `assert` statements in any Python script.

Step-by-Step Procedure:
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/MAINTAINER_GUIDANCE_1337.md` IN FULL and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly.
2. Inspect `/var/tmp/alpoge_free_w1_savant`: check `git status`, `git diff Guides/DedekindConjecture.md`, and `gh issue view 159 --repo 1337isnot1337/alpoge-lean-deobfuscated --comments` (confirm `#159` is our claim and read any maintainer reply on `#159`!).
3. Recover the cited Lean files via `scripts/edition.py` (especially `P.M15249 31–81` and all referenced lemmas/modules) and strictly audit EVERY line of our draft diff in `Guides/DedekindConjecture.md` against `MAINTAINER_GUIDANCE_1337.md`:
   - Every constant, exponent, sign, positivity hypothesis, quantifier/choice order, and error term must match the archived Lean source literally;
   - Keep archive line references (`P.Mxxxxx a–b`) beside EVERY step;
   - Distinguish statements traced in source from black-box cited inputs (and NEVER list uncalled symbols as black boxes!);
   - Never call an abbreviated excerpt "Exact Lean signature" — use "Lean excerpt or abbreviated form";
   - Short declarative sentences, NO em-dash rhetoric, bold only for quantifier distinctions that matter;
   - Fix any errors or house-style deviations directly in `Guides/DedekindConjecture.md` (touch ONLY `Guides/DedekindConjecture.md`!).
4. Run/update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/verify_free_w1_citations.py` `3×` with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, confirming `exit 0`, `MISMATCHES: 0`, and byte-identical SHA-256 across all 3 runs.
5. From `/var/tmp/alpoge_free_w1_savant`, run `PYTHONPATH=scripts PYTHONDONTWRITEBYTECODE=1 python3 -I -B scripts/check.py` (confirm `exit 0`, `0` errors) and `$HOME/.local/bin/aletheia audit-check /var/tmp/alpoge_free_w1_savant/Guides/DedekindConjecture.md` (`PASS`, `0` leaks/paths).
6. Write a concise blinded verification report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPOGE_DEDEKIND_159.md` (`PASS` or `FAIL`, zero vendor/CLI/model names).
7. ONLY IF `PASS` (0 blocking errors):
   - Sync branch cleanly (`git fetch origin && git rebase origin/main` if needed without conflicts; check `/var/tmp/alpoge_erh_strike` `git remote -v` for our fork remote URL), commit ONLY `Guides/DedekindConjecture.md`, push branch `feat/translate-dedekind-quotient-character` to our fork remote, and open a live PR against `1337isnot1337/alpoge-lean-deobfuscated` referencing `Closes #159` (crisp collaborator prose, explicitly noting source review + `scripts/check.py` + exact citation check, no local Lean build claimed).
   - Do NOT edit `AUDIT_LOG.md` (coordinator logs centrally).
8. Write a compact `<=12`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alpoge_dedekind_159_pr_receipt.txt` with Verdict, Commit SHA, Checks summary (`3× -I` SHA-256 + counts + `check.py`), Live PR URL (or exact blocker), and Audit report path.
