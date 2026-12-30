# Finish Shipping Double-Family-Audited K_G(3) / 2-Qubit Werner Visibility World Record to `Foundation-0/math0`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` FIRST before touching any prose or PR body.

## Context — Resuming Nearly Complete Staged PR

The previous run already built and hardened `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_kg3_werner_ship/studies/grothendieck-kg3-werner-threshold/` on branch `feat/grothendieck-kg3-werner-threshold` (with `verify_kg3_werner.py`, `independent_kg3_recheck.py`, `audit_kg3_mutations.py`, `kg3_certificate.json.gz`, `README.md`, `REPORT.md`, `PRIOR_ART_KG3.md`, `verify_stdout.txt`, `audit_stdout.txt`) and only timed out while running the final R4 pass of `independent_kg3_recheck.py all`.

Strictly CPU-only (`CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`). Zero GPU, zero Lean.

## Fast Completion Checklist (Resume Directly in `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_kg3_werner_ship/`)

1. **Inspect existing staged files** in `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_kg3_werner_ship/studies/grothendieck-kg3-werner-threshold/` AND cross-check against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kg3_werner_blinded_r1/BLINDED_AUDIT_VERDICT.md` (read-only) to confirm ALL findings `F1`–`F11` are already addressed in the staged files.
2. **Verify `verify_stdout.txt`, `audit_stdout.txt`, and complete `independent_recheck_stdout.txt`:**
   - Check the contents of existing `verify_stdout.txt` and `audit_stdout.txt`. Confirm they are valid, complete PASS outputs (and if `verify_kg3_werner.py` was not modified after `verify_stdout.txt`, confirm `verify_kg3_werner.py` has 3× R4 receipts; if not recorded yet, run 3× R4 on `verify_kg3_werner.py` cleanly).
   - Run **3× R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `independent_kg3_recheck.py all` (check if it supports `--workers 4` to stay fast without overloading CPU; keep `<= 4` workers!), confirm byte-identical stdout across all 3 runs, and save to `independent_recheck_stdout.txt` (recording its exact SHA-256 in `REPORT.md`!).
   - Run `python3 -I -B -W error audit_kg3_mutations.py` once more ONLY if any `.py` file was edited since `audit_stdout.txt`, verifying `0` survivors and `0` bare asserts across all `.py` files!
3. **Seal `SHA256SUMS`:** Generate `SHA256SUMS` covering EVERY file in `studies/grothendieck-kg3-werner-threshold/` (except `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` returns `RC=0`.
4. **Strict Prose Gate (`apros 0/0`) & Zero-Leak Scan:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on:
     - `README.md`
     - `REPORT.md`
     - `PRIOR_ART_KG3.md`
     - Staged PR body (ending with the exact line: `Posted via an automated research workflow on behalf of ahrazzle.`)
     Fix any failure or warning until ALL FOUR return **`0/0` PASS**!
   - Run `rg -in "/home/|shahid|astra|opus|codex|claude|gemini|mistral|vibe|aletheia|LPI-|SOP-|CS-[0-9]|Track S|AUDIT-"` across the entire study directory -> MUST be **0 hits**! Zero `__pycache__`/`.pyc`, zero bare asserts, zero `@`-mentions, zero em dashes!
5. **Check branch freshness, Commit, Push & Open PR to `Foundation-0/math0`:**
   - Fetch `origin/main`; if `main` moved since `e4162525`, cleanly rebase or fast-forward branch `feat/grothendieck-kg3-werner-threshold` onto `origin/main` so there are zero merge conflicts!
   - Single clean commit (NO vendor or co-author trailers!), push `feat/grothendieck-kg3-werner-threshold` to `origin`, open PR via `gh pr create --repo Foundation-0/math0`.
   - Re-fetch the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body` and run `verify_apros_gate.py --dupes --strict` on the live body -> MUST be **`0/0` PASS**!
6. **Fresh-Clone Verification (Efficient & Complete!):**
   - Clone the pushed branch fresh into `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_kg3_werner_verify/`.
   - Run `sha256sum -c SHA256SUMS` (RC=0), `git grep '/home/' -- studies/grothendieck-kg3-werner-threshold/` (0 hits), AND run ONE full verification pass each of `python3 -I -B -W error verify_kg3_werner.py`, `python3 -I -B -W error audit_kg3_mutations.py`, and `python3 -I -B -W error independent_kg3_recheck.py all`, verifying their stdouts are **byte-identical** to `verify_stdout.txt`, `audit_stdout.txt`, and `independent_recheck_stdout.txt`!
   - **DELETE BOTH** `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_kg3_werner_ship/` and `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_kg3_werner_verify/` immediately after verification passes!
7. **Write Receipt:** Save complete receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KG3_WERNER_MATH0_SHIP_RECEIPT.md` (live PR URL, commit SHA, `SHA256SUMS` counts, 3× R4 SHA-256 table staged vs fresh clone, exact certified rational bounds for BOTH verifiers [$v_c \ge 13839711/20000000 = 0.69198555$ and $v_c > 0.69198566317002088$, $K_G(3) < 1.4451166451$], `F1`–`F11` checklist, mutation kill count, `apros 0/0` on all 4 texts + live PR body, leak scan `0`, and stage-dir cleanup confirmation).
