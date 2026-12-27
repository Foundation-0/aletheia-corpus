# Cross-Silicon x86_64 Verification & Review of `Foundation-0/math0#367`

You are an independent x86_64 verification engineer (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
Before posting ANY GitHub comment, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and pass `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0 PASS`) BOTH pre-post AND on live read-back!

## Strictly Scoped Task (1 PR ONLY: `Foundation-0/math0#367`)
1. Check `gh pr view 367 --repo Foundation-0/math0 --comments` to verify `ahrazzle` has NOT already reviewed it (if already reviewed, skip posting!).
2. Shallow-clone or check out PR #367 into `/tmp/review_math0_367` (delete before finishing!).
3. Run EVERY local verification check in the PR's study directory on x86_64:
   - `sha256sum -c SHA256SUMS` if present
   - Python scripts under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (skip any slow >120s script or note timeout honestly)
   - C/C++ builds with `-Wall -Wextra -Werror` if present
   - `lake build` ONLY if fast/cached — otherwise note Lean check scope honestly!
4. Check exact numbers, negative/tampered controls, AST hygiene (bare asserts, `/home/` paths, internal IDs), and honesty of claims (do NOT rubber-stamp; flag any real bug, discrepancy, or scope limit!).
5. Draft a concise x86_64 verification comment in Raz's voice (`apros`, zero em-dashes U+2014, zero internal IDs, zero `/home/` paths, ending with `> Automated posting by agentic team with human oversight.`), pass `verify_apros_gate.py --dupes --strict` (`0/0 PASS`), post via `gh pr comment 367 --repo Foundation-0/math0 --body-file ...`, and verify live read-back `0/0 PASS`!
6. Clean up `/tmp/review_math0_367` and temp files, and write a compact (`<=15L`) receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANO_REVIEW_MATH0_367_RECEIPT.md`
   with exact comment URL, x86_64 test results, any bugs/caveats found, and live `apros` gate results.
