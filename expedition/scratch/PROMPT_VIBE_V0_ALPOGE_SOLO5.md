Tier `V0` 1-Pass Solo Contribution to `1337isnot1337/alpoge-lean-deobfuscated` (high-velocity solo mode — deterministic mechanical gate ONLY, open PR directly in 1 pass!).

### Strict Rules & Maintainer Guidance
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/MAINTAINER_GUIDANCE_1337.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
- NEVER run `lake build` or `lean` locally (`MemAvailable < 2 GiB`). Pure source review only.
- NEVER mention AI models, vendors, CLIs, internal IDs, or `/home/` host paths in any repo file, issue, or PR!
- Enforce EVERY maintainer rule: short declarative sentences, zero em-dash rhetoric, archive line refs beside every step, exact Lean excerpt / abbreviated-form labels, zero uncalled black-box symbols, explicit `"This is a source review only. No Lean build is claimed."`
- Note: Run `scripts/check.py` as `PYTHONPATH=scripts PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check.py` (drop `-I` when setting `PYTHONPATH`!).

### 1-Pass Procedure (`<=210s`)
1. Prepare fresh working clone at `/var/tmp/alpoge_v0_solo5` (clone `https://github.com/1337isnot1337/alpoge-lean-deobfuscated.git` and add `fork` remote `https://github.com/ahrazzle/alpoge-lean-deobfuscated.git`, or fetch/reset to `origin/main`).
2. Check open issues and open PRs on `1337isnot1337/alpoge-lean-deobfuscated` (`gh issue list --state open --limit 40` and `gh pr list --state open --limit 40`) to guarantee ZERO overlap!
3. Inspect `Guides/` files (look for a concise, clearly bounded remaining gap or single-sentence black-box summary in one of the guides — e.g. `Guides/TorsionConjecture.md`, `Guides/DedekindConjecture.md`, `Guides/ArtinHolomorphy.md`, `Guides/ERH.md`, or another `Guides/*.md` file NOT touched by any open issue/PR!). Pick ONE clean, high-signal, bounded passage (`~50–120` lines of source in 1–3 archive files) so you can finish cleanly inside `210s`!
4. Open a crisp claim issue on `1337isnot1337/alpoge-lean-deobfuscated` naming the exact guide file, line range, and archive modules (`P.Mxxxxx`), confirming zero overlap with open issues/PRs.
5. Create a clean feature branch `feat/translate-<short-slug>`, read the exact Lean archive lines via `scripts/edition.py` (or directly in the repo), expand the guide passage with line-anchored steps + source dictionary + scope note, touching ONLY that one guide file!
6. Run deterministic `V0` mechanical gates:
   - Write a standalone citation checker in `/var/tmp/verify_alpoge_solo5.py` (ZERO bare asserts, NOT inside git repo!) and run it `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming `MISMATCHES: 0`.
   - Run `PYTHONPATH=scripts PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check.py` (confirm `exit 0`).
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on the modified guide file (`PASS`, `0` leaks/paths).
7. Commit ONLY the modified guide file, push branch to `fork` (`https://github.com/ahrazzle/alpoge-lean-deobfuscated.git`), and open the live PR on `1337isnot1337/alpoge-lean-deobfuscated` (`Closes #<N>`, `apros` prose, exact check results, `"This is a source review only. No Lean build is claimed."`).
8. Write a `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alpoge_v0_solo5_receipt.txt` with Issue URL, PR URL, Target guide & modules, Commit SHA, `check.py` exit status, Citation count + `0` mismatches, and `audit-check` status.
