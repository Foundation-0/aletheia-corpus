Pure-mathematics formal proof deobfuscation task on `1337isnot1337/alpoge-lean-deobfuscated` (Lean 4 number theory proof library; zero ML/RL/inference scope).

Strict Rules & Guards:
- NEVER run `lake build` or `lean` locally (`MemAvailable` host guard; verify exclusively via `scripts/edition.py`, `scripts/check.py`, exact line-citation verification, and `aletheia audit-check`).
- NEVER include any AI model/vendor/CLI names, internal tracking IDs, or host paths (`[REDACTED_SECRET:unix_home_path]`) in any repo file, commit message, or GitHub issue.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly so all public prose (issues and guide explanations) is direct, crisp, mathematically exact, and free of generic boilerplate.
- Zero bare `assert` statements in any Python script you create.

Phase 1 — Excavate Maintainer Feedback & Review Guidance FIRST:
1. Inspect ALL comments, review bodies, inline review comments, and merge notes on `1337isnot1337/alpoge-lean-deobfuscated`:
   - `gh pr view 156 --repo 1337isnot1337/alpoge-lean-deobfuscated --comments`
   - `gh pr view 157 --repo 1337isnot1337/alpoge-lean-deobfuscated --comments`
   - `gh api repos/1337isnot1337/alpoge-lean-deobfuscated/pulls/156/reviews`
   - `gh api repos/1337isnot1337/alpoge-lean-deobfuscated/pulls/157/reviews`
   - `gh api repos/1337isnot1337/alpoge-lean-deobfuscated/pulls/156/comments`
   - `gh api repos/1337isnot1337/alpoge-lean-deobfuscated/pulls/157/comments`
   - `gh issue view 152 --repo 1337isnot1337/alpoge-lean-deobfuscated --comments`
   - `gh issue view 153 --repo 1337isnot1337/alpoge-lean-deobfuscated --comments`
   - `gh issue list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 50`
   - `gh pr list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 50`
2. Also check `/var/tmp/alpoge_free_w1_savant` (`git status` / `git branch` if it exists) to see what target our parallel free worker already touched, so there is ZERO overlap.
3. Save a crisp, accurate synthesis (with verbatim quotes of key maintainer directives!) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/MAINTAINER_GUIDANCE_1337.md`, covering:
   - What she praised / merged in `#156` and `#157`,
   - Every specific style, formatting, workflow, citation, claim-issue, or scope preference she mentioned,
   - Which next targets / guides / passages / modules she explicitly recommended or prioritized!

Phase 2 — Execute Pure-Math Deobfuscation Contribution Following 100% of Her Guidance:
4. Clone fresh `1337isnot1337/alpoge-lean-deobfuscated` (`main`, post-merge of `#156`/`#157`) into `/var/tmp/alpoge_opus_strike1` (check `git remote -v` in `/var/tmp/alpoge_erh_strike` to add our fork remote cleanly too).
5. Read latest `README.md` and `CONTRIBUTING.md` on `main`. Choose the SINGLE highest-impact UNCLAIMED target aligned with her review guidance (either continuing an explicit next passage she asked for, or the highest-priority unclaimed Guide/EntryPoint — zero collision with open issues/PRs or `/var/tmp/alpoge_free_w1_savant`).
6. Follow her preferred claim workflow (e.g., open a concise Claim Issue if `CONTRIBUTING.md` / her review says to; omit or adapt if her review gave different guidance).
7. Create branch `feat/translate-<slug>`, recover all relevant Lean modules via `scripts/edition.py` (verifying SHA-256 against `data/source-files.tsv.gz`), read every theorem, constant, sign, and black-box callee in full, and write a crystal-clear, mathematically faithful translation matching EVERY single formatting/depth rule she asked for.
8. Create a standalone zero-bare-assert citation verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/verify_opus_s1_citations.py` and run it `3×` with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, verifying `exit 0`, `MISMATCHES: 0`, and byte-identical SHA-256 across all 3 runs.
9. Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B scripts/check.py` from `/var/tmp/alpoge_opus_strike1` (`exit 0`, `0` errors) and `$HOME/.local/bin/aletheia audit-check` on every modified file (`PASS`, `0` leaks/paths).
10. Commit cleanly on your branch and **STOP before `gh pr create`** (so a separate cross-family blinded auditor can verify & open the PR).
11. Write a compact `<=16`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/claude_alpoge_guidance_strike1_receipt.txt` starting with a 4-line summary of 1337isnot1337's exact review guidance from `#156/#157`, followed by: Claim Issue (if opened), Target file(s), Branch + Commit SHA + Repo dir, Diff stat, Verifier counts + `3× -I` SHA-256, `scripts/check.py` result, `aletheia audit-check` result, and concise mathematical summary of what was decoded.
