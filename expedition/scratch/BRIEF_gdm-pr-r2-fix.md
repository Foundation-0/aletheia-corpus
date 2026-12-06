# Brief: gdm-pr-r2-fix

Role: Surgical Lean `4.36.0` R2 fix engineer closing `3/3 P1 + 11/11 P2` from `AUDIT_GDM_FORMAL_PR_R1_DEC05.md` on our staged `google-deepmind/formal-papers` PR & hygiene issue package (`$0.00`, local staging ONLY — ZERO pushes/PRs/issues!).

## Context & Required Skills
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.agents/skills/apros/SKILL.md` (`SOP-24`).
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_GDM_FORMAL_PR_R1_DEC05.md` (`sha256:16dd2a37...`) carefully for every exact P1 & P2 line number and reproducer!

## Exact Fixes Required
1. **P1-1 (CRITICAL):** Fix `peelSpecBinders` (`VacuityAudit.lean:215-218`) to stop cleanly on `P -> False` in the direct `.forallE` arm so valid negation specs (`P -> False`, matching `1,345` `PaperLib` files!) pass (`rc=0`), while still catching vacuous `1=2 -> ...` / `MyEq` hypotheses! Add explicit positive regression test `valid_neg_arrow`!
2. **P1-2 (CRITICAL — 5th Bypass!):** Fix `check_source_options` / `lean_source` guillemet handling so `@[«implemented_by» my_impl]` (and any guillemet-escaped restricted attribute/option like `«extern»`, `«unsafe»`, etc.) is properly decoded and caught rather than blanked to `{}`! Add adversarial negative test proving `@[«implemented_by» ...]` fails cleanly while keeping `0` corpus false positives!
3. **P1-3:** Refresh `GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md` §3 against live `formal-papers-2025` (`toc-v021a010/README.md:27-28` -> `Papers/toc-v021a010.lean`, removing dead `toc-v021a009` 404 ref!).
4. **P2-1..11:** Close all 11 P2 polishes noted in `AUDIT_GDM_FORMAL_PR_R1_DEC05.md` cleanly across patch + PR draft + hygiene issue draft.
5. **Full Verification (`0` regressions):**
   - `git apply --check` clean against `google-deepmind/formal-papers` HEAD
   - Lean `4.36.0` `lake build -j2` (`0`w) + `leanchecker --fresh` `RC=0`
   - Full Python `unittest` (`101+` tests including new `valid_neg_arrow` positive & `@[«implemented_by»]` negative tests) `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) + `pre_commit --fast` PASS!
   - `audit-check --safety-scan --include-host-hygiene` PASS on all files in `scratch/upstream_prs_gdm/` + receipt (`0` leaks/paths/internal IDs/AI `Co-Authored-By`).
6. Save R2 closure receipt to `$HOME/Projects/expedition/scratch/GDM_FORMAL_PR_R2_CLOSURE_RECEIPT.md`.

## Constraints
- **ZERO pushes, PRs, or issues** on `google-deepmind/formal-papers`! Local staging ONLY!
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with patch/draft SHA-256s, `3/3 P1 + 11/11 P2` status, test counts, receipt path + SHA-256) + `swarm_wait`.
