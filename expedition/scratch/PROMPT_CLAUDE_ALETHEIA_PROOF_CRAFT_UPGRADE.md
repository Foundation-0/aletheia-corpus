ALETHEIA-SCOPE: systems

You are distilling four strictly internal mathematical proof-craft and repository-archive methodology lessons into a clean, general-purpose Aletheia reference playbook and optional lightweight lint/test improvement, synced to both the local plugin (`[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/`) and a clean PR on `Foundation-0/aletheia`.

STRICT GUARDRAILS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` before writing any public markdown or PR body. Author+committer must be `Ahraz Arifuddin <shahid@askaconsult.com>` with ZERO `Co-Authored-By` trailers, ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI vendor/model names, ZERO bare `assert`s.
2. **RESPECTFUL ANONYMIZATION IN PUBLIC REPO:** Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/portal_1337_portfolio_meta/ALETHEIA_PROCESS_LESSONS_FROM_1337.md` as your source material, and distill its 4 core patterns into **general, first-principles mathematical research methodology** inside `Foundation-0/aletheia` and the plugin's `references/` — DO NOT name `1337isnot1337`, third-party account counts, or individual third-party repositories in the public `Foundation-0/aletheia` PR or plugin docs! (Keep provenance mapping strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`.)
3. **CRITICAL BYTE BUDGET (`AGENTS.md` & `SKILL.md`):**
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` is currently `23,838 B` (only `162 B` below the strict `24,000 B` cap!). **DO NOT EDIT `AGENTS.md` AT ALL** (leave it untouched at `23,838 B`!).
   - Check the byte size of `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md` before touching it; only add a single concise pointer line if it remains comfortably `< 23,500 B` (else put the pointer in `QUICK_REFERENCE.md` and `references/PROOF_CRAFT_AND_ARCHIVE_HYGIENE.md`).
4. **NO BLOAT / NO OVER-VERIFICATION THEATER:** Keep every addition lean, directly actionable for proof construction and archive provenance hygiene, and strictly aligned with risk-tiered verification (`V0`/`V1`/`V2`).
5. **WORK IN FRESH HTTPS CLONE** under `$HOME/.cache/aletheia-work/aletheia_proof_craft` and delete the clone directory cleanly after pushing (`CLEANUP_OK`). Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` (`0` `__pycache__`). `LAKE_BUILDS=0`.

STEP 1 — READ SOURCE LESSONS & CURRENT ALETHEIA LAYOUT
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/portal_1337_portfolio_meta/ALETHEIA_PROCESS_LESSONS_FROM_1337.md` completely.
- Inspect `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/references/` and `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/skills/aletheia-research/` and `QUICK_REFERENCE.md` to match existing style and structure.
- Check open PRs on `Foundation-0/aletheia` (especially `#165` so there are zero file/branch conflicts — base your branch cleanly off `origin/main` and touch ONLY non-overlapping files!).

STEP 2 — AUTHOR THE GENERAL PLAYBOOK & LIGHTWEIGHT CHECKS
1. Create `references/PROOF_CRAFT_AND_ARCHIVE_HYGIENE.md` in the local plugin (`[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/references/PROOF_CRAFT_AND_ARCHIVE_HYGIENE.md`) and mirror it into the `Foundation-0/aletheia` PR:
   - **Tactic 1 — Conserved-Defect & Equality-Cycle Collapse:** Collapse delayed/sliding combinatorial constraints into a conserved defect invariant and equality cycles; always separate and track the strict-inequality branch explicitly rather than lumping it with the equality case.
   - **Tactic 2 — Pre-Analytic Support Splitting & Deletion-Resistant Slack:** Split support equalities and active-facet combinatorics BEFORE applying analytic/asymptotic estimates; carry explicit positive slack into witnesses so small deletions or boundary perturbations do not collapse the bound.
   - **Tactic 3 — Uniform-Direction Isolation & Priced Variance (Anti-Symmetry Trap):** Isolate the uniform/symmetric direction first, explicitly price the discarded variance term (Cauchy-Schwarz / spectral remainder), and always probe nonsymmetric counterexamples early rather than assuming extremal symmetry.
   - **Tactic 4 — Negative-Test Preservation & Provenance-Clean Archiving:** Preserve failed sufficient tests (and exact boundary witnesses of why they failed) alongside proofs so future waves do not re-try dead attacks; strictly separate original theorem provenance dates/commits from mechanical refreshes, CI updates, or batch merges.
   - Include a crisp, operational pre-flight checklist for pure-math proof workers (`V0`/`V1`/`V2` compatible, zero extra ceremony).
2. Wire a concise 1–2 line pointer in `QUICK_REFERENCE.md` (and `SKILL.md` ONLY if `SKILL.md` stays `< 23,500 B`).
3. If `Foundation-0/aletheia` has a test suite (`tests/run_all.py`) and plugin validator (`agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research`), run BOTH and ensure 100% PASS! (Check whether `tests/run_all.py` checks file registries or reference listings and keep everything synced cleanly.)
4. Also run `aletheia audit-check` and `--safety-scan` on the staged `Foundation-0/aletheia` changes (`0` findings, `0` bare asserts, `0` host paths).

STEP 3 — SHIP PR TO `Foundation-0/aletheia` & UPDATE INTERNAL LEDGERS
- Clone `https://github.com/Foundation-0/aletheia.git` to `$HOME/.cache/aletheia-work/aletheia_proof_craft`, create branch `feat/proof-craft-archive-hygiene` from `origin/main`, apply the clean changes, commit as `Ahraz Arifuddin <shahid@askaconsult.com>` (`0` trailers), push, and open PR via `gh pr create --body-file - <<'EOF'` (`apros` prose, zero mention of any third-party username).
- Update internal `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (logging the internal `LPI-116` Aletheia methodology capture and linking the PR).
- Append a concise audit entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete `$HOME/.cache/aletheia-work/aletheia_proof_craft` cleanly (`CLEANUP_OK`).

STEP 4 — WRITE CONCISE RECEIPT (`<= 20` LINES)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/aletheia_proof_craft_pr_receipt.txt` with:
- `PR_URL`, `COMMIT_SHA`, `FILES_CHANGED`
- `AGENTS_MD_BYTES` (must remain untouched <= 24000 B), `SKILL_MD_BYTES` (<= 24000 B)
- `TESTS_RUN_ALL`, `PLUGIN_VALIDATE`, `AUDIT_CHECK`, `SAFETY_SCAN`
- `THIRD_PARTY_HANDLES_IN_PUBLIC_PR=0`
- `BARE_ASSERTS=0 PATH_LEAKS=0 LAKE_BUILDS=0 CLEANUP_OK`
