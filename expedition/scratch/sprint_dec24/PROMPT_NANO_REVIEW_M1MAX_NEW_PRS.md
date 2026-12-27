# Cross-Silicon x86_64 Verification & Review of New M1 Max PRs (math0#367 & silic0n#23)

You are an independent x86_64 verification engineer (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
Before posting ANY GitHub review comment, MUST read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0 PASS`) BOTH pre-post AND on live read-back!

## Strictly Scoped Task (2 PRs ONLY — Do NOT Touch Other PRs)
1. **`Foundation-0/math0#367`** (Taletskii fugacity phase boundary, opened by `orda-aska`):
   - First check `gh pr view 367 --repo Foundation-0/math0 --comments` to verify `ahrazzle` has NOT already reviewed it (if already reviewed, skip posting!).
   - Shallow-clone or check out PR #367 into `/tmp/review_math0_367` (delete before finishing!).
   - Run EVERY local verification check in the PR's study directory on x86_64 (`sha256sum -c SHA256SUMS` if present, Python scripts under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, C/C++ builds with `-Wall -Wextra -Werror` if present, and `lake build` ONLY if fast/cached — otherwise note Lean check honestly!).
   - Check exact numbers, tampered/negative controls, AST hygiene (bare asserts, `/home/` paths, internal IDs), and honesty of claims (do NOT rubber-stamp; note any real bug, discrepancy, or scope limit!).
   - Draft concise x86_64 verification comment in Raz's voice (`apros`, zero em-dashes, zero internal IDs, zero `/home/` paths, ending cleanly with `> Automated posting by agentic team with human oversight.`), pass `verify_apros_gate.py --dupes --strict` (`0/0 PASS`), post via `gh pr comment 367 --repo Foundation-0/math0 --body-file ...`, and verify live read-back `0/0 PASS`!

2. **`Foundation-0/silic0n#23`** (Asymmetric weight-bypass pebbling, opened by `orda-aska`):
   - First check `gh pr view 23 --repo Foundation-0/silic0n --comments` to verify `ahrazzle` has NOT already reviewed it.
   - Check out PR #23 into `/tmp/review_silic0n_23` (delete before finishing!).
   - Run EVERY local verification check on x86_64 (`sha256sum -c SHA256SUMS`, `python3 -I -B` / `-I -O -B` / `-I -B -W error`, C/C++ checks if present, exact arithmetic/controls, hygiene scan).
   - Draft concise x86_64 verification comment in Raz's voice (`apros`, zero em-dashes, zero internal IDs, zero `/home/` paths).
   - At the end of the `silic0n#23` comment (in 2 short sentences right above the automated-posting footer), include a concrete cross-silicon follow-up handoff for the Apple Silicon team:
     - Point them to our just-merged/open cross-domain findings in `Foundation-0/math0#369` (specifically the closed-form banked SRAM gather formula $W(F_h) = k + \mathbf{1}_{d+t<h}$ for `Moissanite-Labs/kernels#63`, and the squared-norm `2,105,353` FWHT rounding split between ties-to-even `0` and ties-away `128` outputs) as concrete Apple Silicon Metal/NEON verification targets when they start their next wave.
   - Pass `verify_apros_gate.py --dupes --strict` (`0/0 PASS`), post via `gh pr comment 23 --repo Foundation-0/silic0n --body-file ...`, and verify live read-back `0/0 PASS`!

3. **Cleanup & Receipt:**
   - Remove `/tmp/review_math0_367`, `/tmp/review_silic0n_23`, and all temp comment drafts.
   - Write compact (`<=25L`) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANO_REVIEW_M1MAX_NEW_PRS_RECEIPT.md` with exact comment URLs, x86_64 test verdicts, any bugs/caveats found, and live `apros` gate results.
