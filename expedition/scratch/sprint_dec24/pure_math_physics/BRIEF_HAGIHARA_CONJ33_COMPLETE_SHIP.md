# Ship Brief: Hagihara Conjecture 3.3 Complete Equivalence (All Cases) -> Foundation-0/math0 PR + math0#54 (+ Check #3904)

You are shipping our cross-family-audited (`PASS_WITH_FIXES`, zero mathematical blockers, all 4 required fixes `B1-B4` + `P7/P8` already patched and verified in `review/patched/`) complete all-cases necessity proof for Hagihara's Conjecture 3.3 (`arXiv:2611.10920v2`, Theorem A covering all regimes `(I)`, `(II-1)`, `(II-2)`, `(II-3)`).

PI ALREADY PRE-APPROVED PUBLIC ORG PRs AND THIRD-PARTY CONTRIBUTIONS (strictly post cross-family blinded audit, which PASSED) — EXECUTE AUTONOMOUSLY.

## Source Artifacts (Read-Only Reference — Copy to Staging)
- Audited, pre-patched candidate tree (`B1-B4` + `P7/P8` applied):
  `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_conj33_blinded_audit_r1/review/patched/`
- Independent audit verdict (read for `P1-P6` optional polish & regression verification commands):
  `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_conj33_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`
- Independent regression checker:
  `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_conj33_blinded_audit_r1/review/release.py`
- Prior sibling PRs (reference cleanly, do NOT duplicate or overwrite):
  - `Foundation-0/math0#511` (`studies/hagihara-example-3-7-sign-changes/`, Example 3.7)
  - `Foundation-0/math0#512` (`studies/hagihara-conjecture-3-3-case-ii2/`, Case (II-2) necessity only)

## Mandatory Requirements
1. **Stage ONLY in `$HOME/.cache/pr_stage/hagihara-conj33-complete/`** (NEVER `/tmp`), fresh clone of `Foundation-0/math0` from `origin/main` onto branch `feat/hagihara-conjecture-3-3-complete`.
2. **Target study directory:** `studies/hagihara-conjecture-3-3-complete/` containing:
   - `README.md` (new, concise, passes `apros --dupes --strict` `0/0`)
   - `HAGIHARA_CONJ33_COMPLETE_REPORT.md` (from `review/patched/`, applying clean `P1-P6` wording/typo polish AND removing any internal workflow labels such as `(Law 4)` or references to "blinded, cross-family audit" — replace with plain honest note that the algebraic/witness verifiers and proof underwent independent zero-shared-code review and novelty remains `N1_provisional` pending full literature check)
   - `CLAIMS_SPEC.md`, `verify_conj33_complete.py`, `independent_recheck.py`, `mutation_test.py`, `build_cert.py`, `cert/conj33_certificate.json`, `run_r4.sh`, `R4.json`, `SHA256SUMS` (regenerated AFTER final edits!).
3. **Full Verification on Staged Tree (BEFORE push) AND on a Separate Fresh Clone (AFTER push):**
   - Run `python3 -I -B -W error "$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_conj33_blinded_audit_r1/review/release.py" <study_dir> --patched` (must pass Boolean-exclusion regressions for `W6`/`W12`/`W13`, `W14` substitution rejection, zero bare `assert`s, `build_cert.py` byte-identical rebuild).
   - Run full 9/9 R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, zero stderr, byte-identical stdout across modes) on `verify_conj33_complete.py`, `independent_recheck.py`, and `mutation_test.py` (`1,790+` mutants killed, `0` survivors, `0` crashes).
   - Generate and verify `sha256sum -c SHA256SUMS` (`100% OK`).
   - Run leak scan across every file in the study directory: `0` `/home/<user>` paths, `0` secrets, `0` internal IDs (`ASTRA-*`/`OPUS-*`/`LPI-*`/`SOP-*`/`CS-*`/`AUDIT-*`), `0` model/vendor/CLI names, `WEIGHTS=0`, `0` `__pycache__`.
4. **Mandatory `apros` Writing Gate (SOP-24):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, the PR body, the `math0#54` comment, and any upstream comment (`0 fail / 0 warn` required!).
   - Zero em/en dashes (`—`, `–`), zero `@`-mentions, zero internal IDs, zero model/vendor/CLI names.
   - End EVERY GitHub PR/issue/comment body with exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
5. **Ship Actions:**
   - Single clean commit (no co-author trailers), push `feat/hagihara-conjecture-3-3-complete` to `Foundation-0/math0`, open PR cleanly referencing `#511` and `#512`.
   - Re-fetch the live PR body via `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` (`0/0` live!).
   - Clone a fresh copy into `$HOME/.cache/pr_stage/hagihara-conj33-complete-fresh/`, check out the PR branch, and re-verify `sha256sum -c SHA256SUMS` + 9/9 R4 parity (`0` stderr) + zero leaks; then DELETE both staging directories under `$HOME/.cache/pr_stage/`.
   - Post a concise `apros 0/0`-verified tracker comment on `Foundation-0/math0#54` linking the live PR.
   - **Check `1337isnot1337/solved-conjectures#3904`:** Inspect `#3904` via `gh issue view 3904 -R 1337isnot1337/solved-conjectures`. ONLY post an upstream comment on `#3904` if `#3904` asks about or tracks Conjecture 3.3 (or explicitly links Conjecture 3.3 / Example 3.7 from `arXiv:2611.10920v2` without our complete all-cases Conjecture 3.3 proof already posted there). If `#3904` is strictly Example 3.7 and already answered, do NOT spam it — check instead whether another open issue in `1337isnot1337/solved-conjectures` tracks Hagihara Conjecture 3.3 (`gh issue list -R 1337isnot1337/solved-conjectures --search "Hagihara OR 2611.10920 OR holonomic" --state all`), and only post if an exact matching open issue exists. Document the exact decision in your receipt!
6. **Receipt:** Write a concise receipt (`<= 90` lines) to:
   `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HAGIHARA_CONJ33_COMPLETE_SHIP_RECEIPT.md`
   including live PR URL, HEAD SHA, `math0#54` comment URL, upstream check/URL, `SHA256SUMS` count, R4 9/9 & mutation counts, `apros` staged+live `0/0` receipts, and confirmation that `$HOME/.cache/pr_stage/` staging dirs were deleted.
