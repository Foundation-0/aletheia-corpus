# VIBE-FLASH-HR3519-SHIP — Ship Cross-Family Audited All-Ranks Proof of Huang-Rao Q5.1 (`solved-conjectures#3519`) to `Foundation-0/math0` + `1337isnot1337/solved-conjectures`

**AUTHORIZATION:** PI ALREADY PRE-APPROVED THIRD-PARTY CONTRIBUTIONS TO `1337isnot1337/solved-conjectures` POST CROSS-FAMILY BLINDED AUDIT — EXECUTE AUTONOMOUSLY. Cross-family blinded adversarial audit (`hr3519_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`) returned **`PASS` (0 blockers, 91,228 independent exact checks, 0 failures)**.

Source directory (read-only reference):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra57_hr3519_all_ranks`

Audit verdict (read-only reference for NB1-NB9 polish):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hr3519_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`

Deliverable receipt:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HR3519_SHIP_AND_UPSTREAM_RECEIPT.md`

## Strict Discipline & Rules
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing ANY public prose (PR body, issue comments, README, report polish).
- Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` on EVERY public text (staged AND live re-fetched from GitHub!) and require **0 failures**.
- Strict zero-leak hygiene across ALL shipped files and public posts:
  - ZERO internal IDs (`ASTRA*`, `OPUS*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `KG-*`, `AUDIT-*`)
  - ZERO host paths (`[REDACTED_SECRET:unix_home_path]`, `~/`), ZERO model/vendor/CLI names (`gpt`, `astra`, `codex`, `claude`, `opus`, `gemini`, `vibe`, `mistral`, `openai`, `anthropic`, `aletheia`)
  - ZERO em dashes (`—`) or spaced en dashes (` – `), ZERO `@`-mentions
  - End EVERY GitHub PR body and issue comment with the exact footer line:
    `Posted via an automated research workflow on behalf of ahrazzle.`
- Stage clones ONLY under `$HOME/.cache/pr_stage/<slug>/` (NEVER `/tmp`). Delete clones cleanly after fresh-clone verification. `WEIGHTS=0`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`.

## Step-by-Step Execution
1. **Stage Clean Bundle & Apply Non-Blocking Audit Polish (`NB1, NB2, NB5, NB6, NB8, NB9`):**
   - Copy the 9 release files (`ASTRA57_HR3519_REPORT.md` -> renamed to `HR3519_ALL_RANKS_REPORT.md`, `CLAIMS_SPEC.md`, `PRIOR_ART_HR3519.md`, `claims.json`, `verify_hr3519.py`, `independent_recheck.py`, `mutate_hr3519.py`, `run_r4.py`, `R4.json`) into `$HOME/.cache/pr_stage/hr3519_bundle/`.
   - Scrub all internal/model/host identifiers (update any reference to `ASTRA57_HR3519_REPORT.md` -> `HR3519_ALL_RANKS_REPORT.md` in docs/scripts).
   - Apply the crisp non-blocking audit edits from `BLINDED_AUDIT_VERDICT.md` §3:
     - `NB1` (S1): clarify Lovasz secant on `[binom(x-1, w), binom(x, w)]` and explicit `a=0 => |F|=1` edge case.
     - `NB2` (S2): remove or move to clearly marked appendix note the external-material paragraph ("Audit of the supplied triple argument") not used by the proof.
     - `NB5` (Result, S9): mark references to `#3494` and Huang-Rao contents clearly as external citations not required by the proof.
     - `NB6` (S9): add one sentence stating strict majority fails gap-2 for `n >= 2k+3` by the main theorem.
     - `NB8` (S10): update `mutate_hr3519.py` and `run_r4.py` to use `tempfile.TemporaryDirectory()` (so they work cleanly even from a read-only directory!) — verify ZERO weakening of any check!
     - `NB9` (S3): state slope monotonicity in `i` explicitly.
   - Regenerate `R4.json` (`python3 -I -B run_r4.py`) and `SHA256SUMS` covering all 9 release files + `README.md` (write a concise, crisp `README.md` passing `apros --dupes --strict`).
   - Run full verification on staged bundle:
     - `sha256sum -c SHA256SUMS` (100% OK)
     - `python3 -I -B verify_hr3519.py` (PASS, 0 stderr)
     - `python3 -I -B independent_recheck.py` (PASS, 0 stderr)
     - `python3 -I -B mutate_hr3519.py` (59/59 killed x2, 0 survivors, 0 crashes)
     - `python3 -I -B run_r4.py` (9/9 R4 parity, 0 stderr, matches `R4.json`)
     - Full-bundle leak scan (0 matches for internal IDs, host paths, vendor/model/CLI names, em dashes).
2. **Ship 1 — `Foundation-0/math0` PR + Tracker Comment (`math0#54`):**
   - Clone `Foundation-0/math0` into `$HOME/.cache/pr_stage/hr3519_math0`, branch `feat/hr3519-all-ranks-gap3`, place bundle under `studies/hr3519-all-ranks/`.
   - Check default branch (`main` vs `master`), commit cleanly, push branch, open PR via `gh pr create` with `apros --dupes --strict 0/0`-verified PR body (ending with required footer).
   - Fresh-clone verify the pushed PR branch in `$HOME/.cache/pr_stage/hr3519_math0_fresh`: re-run `sha256sum -c SHA256SUMS`, `verify_hr3519.py`, `independent_recheck.py`, `mutate_hr3519.py`, and `run_r4.py`! Delete both clones afterwards.
   - Re-fetch live PR body via `gh pr view` and verify `verify_apros_gate.py --dupes --strict` passes with 0 failures.
   - Post a concise `apros --dupes --strict 0/0`-verified update on `Foundation-0/math0#54` (and verify live re-fetched comment!).
3. **Ship 2 — Check & Contribute to `1337isnot1337/solved-conjectures#3519`:**
   - First inspect live `gh issue view 3519 --repo 1337isnot1337/solved-conjectures --comments` and check recent repo `CONTRIBUTING.md` / recent merged PRs to see whether solutions are submitted as an issue comment, a PR, or both.
   - **HONEST PRIOR-ART CHECK:** Check whether anyone else ALREADY posted an all-ranks proof of Huang-Rao Q5.1 on `#3519` or in open PRs on `1337isnot1337/solved-conjectures`!
     - If `#3519` is still open / unsolved for all ranks: post a crisp, honest, `apros --dupes --strict 0/0`-verified solution comment on `1337isnot1337/solved-conjectures#3519` (linking directly to our live `Foundation-0/math0` PR and clearly stating the theorem, proof architecture, exact finite-certificate + analytic-tail boundary $k \le 598$ / $b \ge 600$, independent zero-float verification, sharpness examples, and honest `N1_provisional` / human-referee-pending note; ending with required footer). Also check if a PR to `1337isnot1337/solved-conjectures` is standard per their `CONTRIBUTING.md` — if they use issue comments for solutions, do the issue comment cleanly; if they accept clean PRs, note exact policy in receipt!
     - Re-fetch live comment on `#3519` via `gh api` and run `verify_apros_gate.py --dupes --strict` (must be 0 failures!).
4. **Write Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HR3519_SHIP_AND_UPSTREAM_RECEIPT.md` with exact live URLs (math0 PR, math0#54 comment, `solved-conjectures#3519` comment/status), commit SHA, fresh-clone verification receipts, `apros` staged + live gate receipts, and clean-up confirmation.
