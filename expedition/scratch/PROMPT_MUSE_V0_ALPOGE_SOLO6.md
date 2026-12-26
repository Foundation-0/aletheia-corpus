SINGLE agent; 0 workflow tools. Tier `V0` 1-Pass Solo Contribution to `1337isnot1337/alpoge-lean-deobfuscated` (high-velocity solo mode — deterministic mechanical gate ONLY, open PR directly in 1 pass!).

### Strict Rules & Maintainer Guidance
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/MAINTAINER_GUIDANCE_1337.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
- NEVER run `lake build` or `lean` locally (`MemAvailable ~ 2 GiB`). Pure source review only.
- NEVER mention AI models, vendors, CLIs, internal IDs, or `/home/` host paths in any repo file, issue, or PR!
- Enforce EVERY maintainer rule: short declarative sentences, zero em-dash rhetoric, archive line refs (`P.Mxxxxx a–b` with space, NOT colon!) beside every step, exact Lean excerpt / abbreviated-form table (`Identifier dictionary`), and explicit source-level scope notice (`No Lean build is claimed here.`).
- Note: Run `scripts/check.py` as `PYTHONPATH=scripts PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check.py` (drop `-I` when setting `PYTHONPATH`!).

### 1-Pass Procedure (`<= 300s`)
1. Prepare fresh working clone at `/var/tmp/alpoge_v0_solo6` (clone `https://github.com/1337isnot1337/alpoge-lean-deobfuscated.git` and add `fork` remote `https://github.com/ahrazzle/alpoge-lean-deobfuscated.git`).
2. Check ALL open issues & open PRs (`gh issue list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 50` and `gh pr list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 50`) so you DO NOT touch any file/section already claimed by an open issue or open PR (including `#176`, `#187`, `#194`, or any `orda-aska` PRs!).
3. Pick ONE compact, self-contained, unclaimed single-paragraph black-box summary in `Guides/*.md` (target ~30–60 added lines, referencing 1–3 `P.Mxxxxx` archive modules — small enough to verify 100% accurately in `< 2 minutes`!).
4. Open a crisp claim issue on `1337isnot1337/alpoge-lean-deobfuscated` naming the exact guide file, section, and archive modules (`P.Mxxxxx`).
5. Create feature branch `feat/translate-<short-slug>`, read the EXACT Lean archive lines via `python3 scripts/edition.py --restore <project> P.Mxxxxx`, expand the chosen summary into a tight, accurate step-by-step passage translation + `Identifier dictionary` inside `<!-- passage-translation:start --> ... <!-- passage-translation:end -->`.
6. Run deterministic `V0` mechanical gates:
   - Write a standalone citation checker in `/var/tmp/verify_alpoge_solo6.py` (ZERO bare asserts, NOT inside git repo!) verifying every `P.Mxxxxx a–b` citation in the modified guide file against restored archive line counts; run `PYTHONDONTWRITEBYTECODE=1 python3 -B /var/tmp/verify_alpoge_solo6.py` confirming `MISMATCHES: 0`!
   - Run `PYTHONPATH=scripts PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check.py` (confirm `exit 0`).
   - Run `"$HOME/.local/bin/aletheia" audit-check --safety-scan /var/tmp/alpoge_v0_solo6/<modified_guide>` (`PASS`, `0` leaks/paths).
7. Commit ONLY the modified guide file, push branch to `fork` (never force-push), and open the live PR on `1337isnot1337/alpoge-lean-deobfuscated` (`Closes #<issue>`) in crisp, direct prose.
8. Write a `<= 8`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v0_alpoge_solo6_receipt.txt` with claim issue URL, live PR URL, commit SHA, citation check count (`0` mismatches), `scripts/check.py` exit `0`, and `audit-check PASS`.
