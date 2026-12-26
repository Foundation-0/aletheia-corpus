# Brief: Consolidate & Submit 49a PR on teorth/optimizationproblems (Folding #1093, #1127, #1135, #1144)

ALETHEIA-SCOPE: pure-math
Work as a SINGLE agent — do NOT spawn background subagents!
Git author/committer: `Ahraz Arifuddin <shahid@askaconsult.com>`. Never force-push. Never add `Co-Authored-By`.

## Mandatory Writing Gate (SOP-24)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` before writing ANY PR body, comment, or tracker update.

## Context
The user explicitly approved consolidating the `49a` PR cluster on `teorth/optimizationproblems` (folding external contributor `@dxspacescience`'s open PR `#1144`, which un-starred `[DuC492026b]` `1.571634061627` via Palomar verification, together with `#1093`, `#1127`, and our strictly stronger `1.571689079515775735` record in `#1135` / `Foundation-0/math0#174`) and submitting the consolidated PR immediately!

## Exact Steps
1. **Inspect Live State First (Fresh!):**
   - Check live `teorth/optimizationproblems:main` SHA and list ALL currently open PRs on `teorth/optimizationproblems` that mention `49a` (`gh pr list -R teorth/optimizationproblems --state open --limit 100 --json number,title,author,url,headRefName`).
   - If ANY brand-new `49a` PR beyond `{1093, 1127, 1135, 1144}` has opened, inspect its diff and fold it cleanly too (or stop and report if it strictly beats `1.571689079515775735`!).
   - Inspect exact diffs of `#1093`, `#1127`, `#1135`, and `#1144` via `gh pr diff <num> -R teorth/optimizationproblems`.
   - Inspect our already-posted consolidated PRs `#1145` (`100a`) and `#1146` (`98a`), plus pointer comments on `#1136` and `#1137`, so our `49a` PR body and `#1135` pointer comment match the exact approved house style!
   - Also inspect our prior staged branch `ahrazzle:49a-consolidated-1093-1127-1135` (commit `0234e47`) for reference.

2. **Build Clean Consolidated Branch in `/tmp/teorth_49a_consolidate`:**
   - Clone `https://github.com/teorth/optimizationproblems.git` (or use `gh repo clone`) into `/tmp/teorth_49a_consolidate`, add fork remote `ahrazzle` (`https://github.com/ahrazzle/optimizationproblems.git` / `git@github.com:ahrazzle/optimizationproblems.git` — check which push auth works!).
   - Create branch `49a-consolidated-1093-1127-1135-1144` off fresh `origin/main`.
   - Apply the exact clean union of `#1093`, `#1127`, `#1144`, and `#1135`:
     * Preserve EVERY legitimate citation, table row, bibliography entry, and history entry from `#1093`, `#1127`, `#1144`, and `#1135`.
     * Specifically honor `#1144`'s Palomar verification un-starring of `[DuC492026b]` (`1.571634061627`) in BOTH `README.md` (verified lower bound column!) AND `problems/49a/progress.md` (or whatever files `#1144` edits!), while placing our strictly stronger `1.571689079515775735*` (`Foundation-0/math0#174`) as the best lower bound according to `teorth/optimizationproblems`'s exact column conventions!
     * Check `problems/49a/progress.md`, `README.md`, and any BibTeX / YAML / script files touched by any of the 4 PRs.
   - Run all repo validation scripts (e.g. `python3 check_pages.py` or `pytest` or CI workflow checks defined in `.github/workflows/`). Verify exit code `0`!
   - Verify `git diff origin/main` is minimal, clean, zero merge markers, zero edits outside `49a` + `README.md`.

3. **Push & Open Consolidated PR on `teorth/optimizationproblems`:**
   - Commit with author `Ahraz Arifuddin <shahid@askaconsult.com>` and push NON-FORCE to `ahrazzle` branch `49a-consolidated-1093-1127-1135-1144`.
   - Open PR against `teorth/optimizationproblems:main`.
   - **MANDATORY PR BODY RULES (user explicitly approved these exact constraints):**
     * Write in crisp scientific third-person `apros` prose — ZERO first-person pronouns (`I`, `we`, `our`).
     * Include the exact past-tense verification sentence: `A separately written verifier found zero violations and rejected 28 negative controls.`
     * Refer to AI assistance simply as `AI` — ZERO vendor/model names (`OpenAI`, `Codex`, `Claude`, `Astra`, `Gemini`, etc.).
     * Do NOT include `"The asterisk stays pending third-party verification."` or `"Human review ... remains pending."`.
     * ZERO internal IDs (`Track S*`, `SOP-*`, `EXP-*`, `LPI-*`, `V2`, `v2`, `AUDIT-*`) and ZERO `[REDACTED_SECRET:unix_home_path]` paths.
     * Clearly list and credit all four consolidated PRs (`#1093`, `#1127`, `#1135`, `#1144`), noting how `#1144`'s verified bound `1.571634061627` (`[DuC492026b]`) is preserved alongside the strictly stronger lower bound `1.571689079515775735` (`Foundation-0/math0#174`).

4. **Post Pointer Comment on `#1135` & Update `Foundation-0/math0#173`:**
   - Post a concise pointer comment on `teorth/optimizationproblems#1135` linking the new consolidated PR (matching `#1136`/`#1137` — do NOT close `#1135`).
   - Update ONLY the `49a` entry in `Foundation-0/math0#173` so it links the newly opened consolidated `teorth/optimizationproblems` PR cleanly (preserve the clean two-section format of `#173`, zero extra noise, zero hygiene leaks!).
   - Remove `/tmp/teorth_49a_consolidate` cleanly after pushing.

5. **Write Concise Receipt (`<=20L`):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_49a_consolidated_posted_receipt.txt` containing:
   - `UPSTREAM_MAIN_SHA`
   - `OPEN_49A_PRS`
   - `BRANCH` & `HEAD_SHA`
   - `PR_49A_URL`
   - `COMMENT_1135_URL`
   - `MATH0_173_UPDATED`
   - `CHECK_PAGES_RC`
   - `HYGIENE_CHECKS` (no I/we/our, no vendor/model names, past-tense verifier sentence present, no asterisk/human-review boilerplate, no internal IDs/paths, no force push, `/tmp` cleaned).
