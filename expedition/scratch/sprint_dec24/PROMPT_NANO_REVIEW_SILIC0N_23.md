# Cross-Silicon x86_64 Verification & Review of `Foundation-0/silic0n#23`

You are an independent x86_64 verification engineer (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
Before posting ANY GitHub comment, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and pass `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0 PASS`) BOTH pre-post AND on live read-back!

## Strictly Scoped Task (1 PR ONLY: `Foundation-0/silic0n#23`)
1. Check `gh pr view 23 --repo Foundation-0/silic0n --comments` to verify `ahrazzle` has NOT already reviewed it (if already reviewed, skip posting!).
2. Reuse `/tmp/review_silic0n_23` if it is already checked out to PR #23 (its 86-job `lake build` is already cached there! Just confirm `git status`/HEAD, verify `lake build` exits 0 fast without rebuilding from scratch, and skip any slow >60s `leanchecker --fresh` noting that scope honestly; delete `/tmp/review_silic0n_23` before finishing!).
3. Run EVERY local verification check on x86_64:
   - `sha256sum -c SHA256SUMS` if present
   - Python scripts under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`
   - C/C++ builds/tests with `-Wall -Wextra -Werror` if present
   - Exact arithmetic/controls and hygiene scan (`/home/` paths, bare asserts, internal IDs)
4. Draft a concise x86_64 verification comment in Raz's voice (`apros`, zero em-dashes U+2014, zero internal IDs, zero `/home/` paths).
5. In 2 short sentences right above the automated-posting footer, include a concrete cross-silicon follow-up handoff for the Apple Silicon team:
   - Point them to our open cross-domain findings in `Foundation-0/math0#369` (specifically the closed-form banked SRAM gather formula $W(F_h) = k + \mathbf{1}_{d+t<h}$ relevant to `Moissanite-Labs/kernels#63`, and the squared-norm `2,105,353` FWHT rounding split between ties-to-even `0` and ties-away `128` outputs) as concrete Apple Silicon Metal/NEON verification targets when they start their next wave.
   - End cleanly with `> Automated posting by agentic team with human oversight.`
6. Pass `verify_apros_gate.py --dupes --strict` (`0/0 PASS`), post via `gh pr comment 23 --repo Foundation-0/silic0n --body-file ...`, and verify live read-back `0/0 PASS`!
7. Clean up `/tmp/review_silic0n_23` and temp files, and write a compact (`<=15L`) receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANO_REVIEW_SILIC0N_23_RECEIPT.md`
   with exact comment URL, x86_64 test results, any bugs/caveats found, and live `apros` gate results.
