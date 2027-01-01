# PR I + Peer-Review Comment Packaging Task — `Foundation-0/math0` (Complementary Lean `4.37.1` Formalisation & Audit for `math0#622`)

## Source Artifacts (Verified `OK` via `SHA256SUMS.txt`)
Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_math0_622_pisot_lefschetz/`
- `PisotClockLefschetzRigidity.lean` (`1,141` lines, `58` theorems/lemmas, `0` sorry, `0` custom axioms, standalone `import Init`/`Std` only)
- `verify_pisot_lefschetz_audit.py` (exact `int`/`Fraction` R4 3-mode verifier)
- `MATH0_622_TOMOGRAPHY_CONVERGENCE_WHYPEEL.md` (complete audit, negative answer to Section 9 Question 3 via level collisions at $n=11,22$ [$q=23$: $\Delta(23)\ge 44 > 0 = |E(11)|$] and $n=12,24$ [$q=35$: $\Delta(35)\ge 20 > 4 = |E(12)|$], general bound $\Delta(q) \ge \max_{n : e_n \mid q} |E(n)|$, direct quadratic proofs, proof/prose tightenings, Law-5 bridges to metallic-clock return grids $g_n = \gcd(U_n, U_{n-1}-1)$, and false-bedrock audit)
- `MATH0_622_RECEIPT.md`

## Task 1 — Complementary Lean `4.37.1` Formalisation & Audit PR on `Foundation-0/math0`
1. Clone a clean working copy of `Foundation-0/math0` at `/tmp/pr_i_math0_622_companion` from `origin/main` (do NOT touch any existing dirty working trees, and do NOT push directly to `zero-aska`'s PR branch `claude/friendly-franklin-q2fnk7` — open a clean complementary PR referencing `#622`!).
2. Create study directory `studies/pisot_clock_lefschetz_lean_audit/` containing:
   - `PisotClockLefschetzRigidity.lean` (sanitized of any `[REDACTED_SECRET:unix_home_path]` comments or internal IDs if any; re-verify standalone build + kernel check!)
   - `verify_pisot_lefschetz_audit.py` (sanitized of any hardcoded `[REDACTED_SECRET:unix_home_path]` paths so it runs cleanly from any checkout via `Path(__file__).resolve().parent` or `--study-dir`, ZERO bare `assert`s, ZERO float literals — verify 3-mode R4 parity!)
   - `AUDIT_AND_SECTION9_COUNTEREXAMPLE.md` (sanitized from `MATH0_622_TOMOGRAPHY_CONVERGENCE_WHYPEEL.md`: strip ALL internal IDs like `SOP-19`, `SOP-27`, `LPI-*`, `EXP-Q*`, `Track S*`, `CS-*`, `T1..T4` internal tags if flagged, `[REDACTED_SECRET:unix_home_path]` host paths, model/vendor/CLI names, curly quotes `“”‘’`, em-dashes `—`, en-dashes `–`, and check British English!)
   - `README.md` (crisp study overview explaining the complementary Lean `4.37.1` formalisation, the negative answer to Section 9 Question 3 of `#622`, exact verification commands, and honest novelty accounting giving full credit to `zero-aska` for Theorems 1–5 and the original seven witnesses!)
   - `SHA256SUMS.txt` (sealed over all committed study files in `studies/pisot_clock_lefschetz_lean_audit/` and verified via `sha256sum -c SHA256SUMS.txt`).
3. **MANDATORY Guarded Lean Build & Kernel Verification (NEVER run `leanchecker --help`!):**
   From `studies/pisot_clock_lefschetz_lean_audit/` inside the clean clone:
   ```bash
   python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- lean -o PisotClockLefschetzRigidity.olean PisotClockLefschetzRigidity.lean
   LEAN_PATH="." python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh PisotClockLefschetzRigidity
   rm -f PisotClockLefschetzRigidity.olean
   ```
   Require `RC=0`, `0` errors, `0` warnings, `0` sorry, `0` custom axioms!
4. **MANDATORY R4 3-Mode Verifier Check:**
   Run `verify_pisot_lefschetz_audit.py` (with appropriate CLI args if it verifies against local/embedded data without needing external scratch paths!) across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` — confirm byte-identical stdout and `RC=0`! (NOTE: Inspect `verify_pisot_lefschetz_audit.py` first: if it reads `t0_pr622/...`, either make it self-contained or accept optional `--upstream-dir` so standalone execution from the committed study folder passes `RC=0` in all 3 R4 modes without external scratch files!)
5. **MANDATORY `apros` Skill Gate (`SOP-24`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` on `README.md`, `AUDIT_AND_SECTION9_COUNTEREXAMPLE.md`, the PR title + body, AND the `#622` peer-review comment file — ALL MUST PASS **`0/0`** (zero errors, zero warnings, British English, zero em/en dashes, zero curly quotes, zero internal IDs, zero `[REDACTED_SECRET:unix_home_path]` paths, zero vendor/model/CLI names, zero duplicate URLs, automated-posting blockquote included!).
6. **Branch, Push & Open PR (`SOP-11b`):**
   - Check `gh api repos/Foundation-0/math0/code-scanning/default-setup --jq .state 2>/dev/null` (do NOT touch workflows).
   - Commit on branch `feat/pisot-clock-lefschetz-lean-audit`, push standalone (`git push -u origin feat/pisot-clock-lefschetz-lean-audit`), and open PR via `gh pr create --repo Foundation-0/math0 ...`.
   - **LIVE READ-BACK CHECK:** Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr_i_live_body.md` and run `verify_apros_gate.py --dupes --strict /tmp/pr_i_live_body.md` -> MUST pass `0/0`!

## Task 2 — Constructive Peer-Review Comment on `Foundation-0/math0#622` (For `zero-aska`)
After PR I is live, draft a concise, collegial, deeply substantive peer-review comment for `zero-aska` on `Foundation-0/math0#622` (saved to `/tmp/math0_622_comment.md` and verified `0/0` via `verify_apros_gate.py --dupes --strict` BEFORE posting!):
- Include the standard automated-posting blockquote.
- Credit `zero-aska` warmly: confirm that **Theorems 1–5** and all 6 pinned upstream files pass independent exact-arithmetic verification (`sha256sum -c` OK, independent oracle re-check OK).
- Share the **concrete negative answer to Section 9 Question 3** for the plastic constant ($b^3 = b + 1$):
  - Level collision at $q = 23$ ($n = 11$ gives $a_{11} = 23$, $|\mathrm{Nm}| = 23$, $E(11) = 0$; $n = 22$ gives $a_{22} = 485$, $|\mathrm{Nm}| = 529$, $E(22) = -44$, hence by Theorem 4 $\Delta(23) \ge 44 > 0 = |E(11)|$).
  - Second collision at $q = 35$ ($n = 12$ gives $a_{12} = 31$, $|\mathrm{Nm}| = 35$, $E(12) = -4$; $n = 24$ gives $a_{24} = 855$, $|\mathrm{Nm}| = 875$, $E(24) = -20$, hence $\Delta(35) \ge 20 > 4 = |E(12)|$).
  - General lower bound $\Delta(q) \ge \max_{n : e_n \mid q} |E(n)|$.
- List the 5 crisp, concrete tightenings from the proof/prose audit (degree-one exception in the boundedness/growth summary, avoiding a uniform two-sided exponential estimate, endomorphism phrasing, convention for logarithm at vanishing surplus, adding $q = 23, 35$ to the plastic census).
- Note the structural bridge to our metallic-clock return-grid invariant $g_n = \gcd(U_n, U_{n-1} - 1)$ (cokernel content of $M^n - I$) and link our complementary standalone Lean `4.37.1` formalisation PR (once ONLY — zero duplicate URLs!).
- Post via `gh pr comment 622 --repo Foundation-0/math0 --body-file /tmp/math0_622_comment.md`, then **LIVE READ-BACK CHECK** the posted comment body via `gh api` + `verify_apros_gate.py --dupes --strict` -> MUST pass `0/0`!

## Deliverable Receipt
Write a compact receipt (`<=25` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PR_I_MATH0_622_COMPANION_RECEIPT.md` with PR I URL, commit SHA, `#622` comment URL, Lean `leanchecker --fresh RC=0` confirmation, R4 3-mode stdout SHA-256, `SHA256SUMS.txt` seal, and live `apros 0/0` checks for BOTH PR I and the `#622` comment.
