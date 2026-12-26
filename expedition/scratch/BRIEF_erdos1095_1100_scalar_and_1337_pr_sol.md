# Hardening Scalar Check for `Foundation-0/math0#171` (`#1100` `G(8)=62` & `#1095` `1 - γ - log(π/4)`) + Joint-Credit Math-Only PR to `1337isnot1337/solved-conjectures`

You are an autonomous mathematician & engineer working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.

## Part 1 — Fulfill Referee Hardening Note on `Foundation-0/math0#171`
An independent cross-family referee audited `Foundation-0/math0#171` (`feat/erdos-1100-1095-chambers-carry-sieve`, `erdos_1100_1095/`) and returned:
- `VERDICT_1095_ASYMPTOTIC: PASS` ($\limsup \frac{\log g(k)}{k} \le 1 - \gamma - \log(\pi/4) \approx 0.66435$ holds line by line!)
- `VERDICT_1100_G8_EXACT: PASS_WITH_MINOR_FIX` (`G(8)=62` holds, requesting ONE logged full scalar run of `verify.py --full` checking `chambers.cpp:84-92` AVX-512 vs scalar pruning table across all orders, plus any minor wording/clarification notes in the verdict).

1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_blinded_audit_erdos1095_1100_verdict.md` in full.
2. Clone `Foundation-0/math0` branch `feat/erdos-1100-1095-chambers-carry-sieve` into `/tmp/math0_171_scalar`.
3. Add a clean scalar-mode flag/verification test (or force scalar comparison across all orders in `chambers.cpp` / `verify.py`), run a complete logged scalar `verify.py --full` (confirming exact agreement with the AVX-512 path and exact `G(8)=62` + `128` score-`63` refutations!), verify `3x` R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), commit as `Ahraz Arifuddin <shahid@askaconsult.com>`, push to `feat/erdos-1100-1095-chambers-carry-sieve`, and confirm `math0#171` remains `MERGEABLE` with `0` overlaps.

## Part 2 — Joint-Credit Math-Only PR to `1337isnot1337/solved-conjectures` (Erdős #1095 & #1100)
PI explicitly pre-approved pushing verified math-only improvements back to `1337isnot1337/solved-conjectures` with joint credit (STRICTLY MATH ONLY — zero process/meta commentary!).
1. Inspect live `1337isnot1337/solved-conjectures` via `gh api`:
   - Check `CONTRIBUTING.md`, `LICENSE`, existing `results/erdos-1095-uniform-lcm/` (Davis) and open PR `#1324` (`farilyaz` for `#1100`), plus any other open PRs touching `#1095` or `#1100`.
   - Note: if `CONTRIBUTING.md` requires human review confirmation before opening a PR, push the clean branch to `ahrazzle/solved-conjectures` and stop with `PR_1337_STATUS=PENDING_HUMAN_REVIEW_CONFIRMATION`; otherwise open the clean jointly-credited PR (crediting Davis on `#1095` and farilyaz on `#1100` explicitly!).
2. Apply `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, `Ahraz Arifuddin <shahid@askaconsult.com>`, **strictly math only — ZERO internal IDs, ZERO host paths, ZERO AI vendor/model names, ZERO `Co-Authored-By`, `PYCACHE=0`**.
3. Remove ALL `/tmp/*` clones via `shutil.rmtree` (`CLEANUP_OK=YES`).

## Receipt (`<=18L`)
Write exact 1-per-line receipt to BOTH:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos1095_1100_scalar_and_1337_pr_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos1095_1100_scalar_and_1337_pr_ext_receipt.txt`
Include: `MATH0_PR171_SHA`, `SCALAR_FULL_VERIFY=PASS`, `AVX_SCALAR_PARITY=EXACT`, `PR_1337_STATUS`, `PR_1337_URL`, `FORK_BRANCH`, `R4_PARITY=3/3`, `HYGIENE=PASS`, `PYCACHE=0`, `CLEANUP_OK=YES`.
