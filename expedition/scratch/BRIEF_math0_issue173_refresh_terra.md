# Refresh Clean Erdős Tracking Issue (Foundation-0/math0#173)

Update **Foundation-0/math0#173** cleanly (and mirror to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/MATH0_ERDOS_CLEAN_TRACKER.md`) following the PI's strict format rule:

## Strict Format Rules (ZERO Exceptions!)
1. **ONLY TWO SECTIONS:**
   - Section 1: **New Solves & Record Improvements** (most important highlights first)
   - Section 2: **Meaningful Progress on Open Problems** (below Section 1)
2. **ZERO NOISE:** NO repo management, NO CI status, NO mergeability, NO branch/worktree/status tables, NO file-count/link-count appendices, NO internal IDs (`LPI-*`, `SOP-*`, `Track *`, `AUDIT-*`, `EXP-*`, `Wave *`), NO AI vendor/model names, NO host paths.
3. **Voice:** Crisp, direct `apros` prose (read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first — match the concise, clean style already live on `Foundation-0/math0#173`).

## Exact Updates to Incorporate (Preserve All Existing Accurate Entries & Verified Links!)
Read the live body of `Foundation-0/math0#173` via `gh issue view 173 --repo Foundation-0/math0 --json body --jq .body` and update it minimally to include these newly shipped, verified results:
1. **Erdős `#840` / `C_{1a}` (`Foundation-0/math0#170`):** Add live upstream record PR link **[teorth/optimizationproblems#1133](https://github.com/teorth/optimizationproblems/pull/1133)** (`C_{1a} < 1.502664611731`, verified against the official repository verifier + independent exact-integer oracle).
2. **Erdős `#160` (`Foundation-0/incentre-lattices#135`):** Note independent third-party-style proof audit passed (`\log h(N) = O((\log N)^{13/14}\log\log N)` + finite repairs) and add live joint PR link **[1337isnot1337/solved-conjectures#2581](https://github.com/1337isnot1337/solved-conjectures/pull/2581)**.
3. **Erdős `#1095` & `#1100` (`Foundation-0/math0#171`):** Note independent proof audit passed on `\limsup_{k\to\infty} (\log g(k))/k \le 1 - \gamma - \log(\pi/4) \approx 0.66435`, exact `G(8) = 62` confirmed with full AVX-512 vs scalar parity (`128` refutations), and add live joint PR link **[1337isnot1337/solved-conjectures#2582](https://github.com/1337isnot1337/solved-conjectures/pull/2582)**.
4. **Section 2 Check:** Ensure **[Foundation-0/math0#172](https://github.com/Foundation-0/math0/pull/172)** (Erdős `#149` & `#61`) and **[Foundation-0/incentre-lattices#136](https://github.com/Foundation-0/incentre-lattices/pull/136)** (Erdős `#634`) are cleanly listed if missing or concise.
5. Verify every link in the updated issue body is valid, check length stays crisp (~9–11 KB, single clean page), update `Foundation-0/math0#173` via `gh issue edit 173 --repo Foundation-0/math0 --body-file ...`, and save the exact mirror to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/MATH0_ERDOS_CLEAN_TRACKER.md`.

## Required Receipts (Write BOTH Identically, `<=12` Lines!)
Write identical key=value receipts to BOTH:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_issue173_refresh_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_issue173_refresh_ext_receipt.txt`
Keys: `STATUS`, `ISSUE_URL`, `BODY_BYTES`, `SECTION_COUNT`, `HAS_REPO_OPS_NOISE` (`NO`), `LINKS_VERIFIED`, `MIRROR_PATH`, `HYGIENE`, `PYCACHE`.
