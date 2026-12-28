You are a careful release engineer shipping a verified pure-mathematics Lean 4.37.1 (`Init`-only) study (`DiophantineReciprocity`) to `Foundation-0/math0` as a clean Draft PR (matching `#433` and recent `math0` study PRs).

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- NEVER edit `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v38_diophantine_reciprocity/deliverable/` directly (read-only source).
- Author MUST be `shahid arifuddin <shahid@askaconsult.com>` with ZERO `Co-Authored-By` trailers.
- ZERO internal IDs (`OPUS56*`, `V38`, `Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`), ZERO model/vendor/CLI/agent names, ZERO `/home/` host paths, ZERO em dashes (`—`), ZERO `.lake/`, ZERO `__pycache__`/`*.pyc`.
- MUST follow `apros` skill (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`): read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first, check `README.md`, `FINDINGS.md`, and the PR body with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0` errors, `0` warnings) BEFORE creating the PR AND verify live read-back via `gh pr view` AFTER creating the PR!

SOURCE DELIVERABLE:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v38_diophantine_reciprocity/deliverable/`
- Independent blinded 7-gate audit PASSED (`VERDICT: PASS`, 0 R1, 0 R2, 0 R3 defects! `29/29 SHA256SUMS` OK, `352` public Lean 4.37.1 `Init`-only theorems, `40` axiom-free, `0` forbidden axioms, `leanchecker --fresh` PASS, `1,343/1,343` kernel==Python parity across `143` stored + `1,200` random mutants across all `30` fault codes, byte-identical 3-mode Python, `apros 0/0` on BOTH docs, `0` `.lake/`, `0` `.log`).

TARGET REPO & PATH:
- Repo: `Foundation-0/math0`
- Fresh clone into `/tmp/ship_diophantine_math0_pr` (DELETE `/tmp/ship_diophantine_math0_pr` after PR is created and ALL CI + CodeQL checks pass!).
- Branch: `studies/diophantine-reciprocity-pell-splitting` (off `origin/main`).
- Destination directory inside repo: `studies/diophantine-reciprocity-pell-splitting/`

STEPS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
2. Clone `Foundation-0/math0` into `/tmp/ship_diophantine_math0_pr` and create branch `studies/diophantine-reciprocity-pell-splitting` from `origin/main`.
3. Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v38_diophantine_reciprocity/deliverable/.` into `/tmp/ship_diophantine_math0_pr/studies/diophantine-reciprocity-pell-splitting/`.
4. Verify inside `/tmp/ship_diophantine_math0_pr/studies/diophantine-reciprocity-pell-splitting/`:
   - `sha256sum -c --status SHA256SUMS` (`29/29` OK).
   - Confirm `0` `.lake/`, `0` `__pycache__`, `0` `/home/` paths, `0` internal IDs, `0` em dashes.
   - Run `verify_apros_gate.py --dupes --strict` on `README.md` and `FINDINGS.md` (`0/0` on both).
   - Check `git status` and ensure ALL 30 files (`29` hashed + `SHA256SUMS`) are staged cleanly (`git add -f` if any file is matched by root `.gitignore`, verify zero missing hashed files!).
5. Commit cleanly with `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "Add exact Lean 4.37.1 continued fractions, Pell, quadratic reciprocity and prime splitting study"` (ZERO `Co-Authored-By`), and push branch `studies/diophantine-reciprocity-pell-splitting` to `origin`.
6. Write PR body to `/tmp/pr_body_diophantine_math0.md` in Raz's voice with exact verified numbers:
   - `352` public Lean 4.37.1 (`Init`-only) theorems (`40` axiom-free, `0` forbidden axioms, `leanchecker --fresh` PASS, `0` external deps).
   - Five unified pillars: continued-fraction `SL_2(Z)` matrix laws & sharp 1st/2nd-kind best approximations (`2s > q_{n+1}`) + kernel table for `d < 200`; Pell & negative-Pell group structure, universal obstructions (`4 | d`, `q = 3 mod 4`), least solutions for 17 discriminants including `d = 61` positive minimality (`1766319049, 226153980`) certified by squaring after scanning only `3,804` values, and `d = 34` proved unsolvable despite passing both local congruence checks; complete `Init`-only Quadratic Reciprocity (Fermat, Wilson, Euler, Gauss, both supplementary laws, full reciprocity, `(-3/p)`); Gaussian & Eisenstein constructive Euclidean division (`N(r) <= N(b)/2`, `<= 3 N(b)/4`), full iff two-square & Loeschian splitting criteria, and `4^a(8b+7)` three-square obstruction; bilateral exact verifier with `1,343/1,343` kernel==Python parity across `143` stored certificates + `1,200` random mutants across all `30` fault codes.
   - Honest limits stated clearly (general Pell existence for arbitrary nonsquare `d`, general palindromic period, and three-square converse remain open beyond the verified ranges).
   - `29/29 SHA256SUMS`, byte-identical 3-mode Python (`0` bare asserts, `0` floats).
   Run `verify_apros_gate.py /tmp/pr_body_diophantine_math0.md --dupes --strict` until `0` errors & `0` warnings!
7. Open a DRAFT PR (`--draft`, matching `#433`) via `gh pr create --repo Foundation-0/math0 --draft --base main --head studies/diophantine-reciprocity-pell-splitting --title "..." --body-file /tmp/pr_body_diophantine_math0.md`.
8. Read back live PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /tmp/pr_live_diophantine_math0.md` and confirm `verify_apros_gate.py /tmp/pr_live_diophantine_math0.md --dupes --strict` reports `0/0`!
9. Poll `gh pr checks <PR_NUM> --repo Foundation-0/math0` until ALL CI + CodeQL checks complete (timeout 600s). Confirm 100% PASS!
10. Clean up `/tmp/ship_diophantine_math0_pr`, `/tmp/pr_body_diophantine_math0.md`, `/tmp/pr_live_diophantine_math0.md`, and write a concise receipt (`<= 35` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v38_diophantine_reciprocity/NANO_SHIP_OPUS56_V38_RECEIPT.md` with PR URL, PR number, commit SHA, file count, `SHA256SUMS` status, live `apros` score, and exact CI+CodeQL status.
