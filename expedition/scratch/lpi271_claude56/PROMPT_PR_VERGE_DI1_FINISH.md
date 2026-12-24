You are finishing the in-progress `Foundation-0/verge` soundness and oracle hardening PR on branch `fix/di1-gate-and-falsifiable-oracles` in `/tmp/verge_di1_fix_wt`.

Already written in the working tree (`3 files changed, 563 insertions(+), 76 deletions(-)`):
- `verge/lean_axiom_auditor.py`
- `verge/ef_compression.py`
- `verge/reverse_math.py`

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/PROMPT_PR_VERGE_DI1_FIX.md` first so you know every original acceptance criterion, then inspect `git diff` in `/tmp/verge_di1_fix_wt` and complete ONLY what remains:

1. **Check all callers & CI workflows:**
   - Check `verge/benchmark.py` and any other callers of `lean_axiom_auditor.py`, `ef_compression.py`, `reverse_math.py` so every signature, return key, and CLI output is 100% consistent.
   - Fix `.github/workflows/verify-physics-conservation-braid.yml` (`KeyError: 'unused_hypotheses'` if still present).
   - Ensure ZERO bare `assert` statements in modified/new files (use explicit `if ...: raise AssertionError(...)` or `raise ValueError(...)` so `-O` parity holds).
   - Ensure ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`) in all touched files and PR text.

2. **Add & run regression tests in all 3 R4 modes:**
   - Add targeted regression tests (in `tests/test_lean_axiom_auditor.py` and `tests/test_verge_independent.py` or a new `tests/test_di1_and_oracles.py`) proving:
     - Adversarial DI-1 bypass cases (unreduced `efTotal >= baseTotal`, mismatched theorem statements, private/local `def` axiom smuggling) are REJECTED by the live DI-1 gate.
     - Legitimate reductions remain ADMITTED.
     - Adversarial fake steps (`0 = 1` labeled `ADD_COMM`, single-transposition forgery, hardcoded null `delta_k`) are REJECTED by `reverse_math.py` and `ef_compression.py`.
   - Run EVERY test script cleanly across all 3 modes:
     - `python3 -I -B ...`
     - `python3 -I -O -B ...`
     - `python3 -I -B -W error ...`
   - Do NOT run heavy `lake build` if another Lean process is active; fast Python + targeted single-file checks only.

3. **Clean git commit:**
   - Verify `git status` has no untracked temp files (`/tmp/...` leftovers stay out of repo).
   - Commit on branch `fix/di1-gate-and-falsifiable-oracles` with:
     `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com" git commit -m "..."`

4. **Write external PR body & receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/PR_VERGE_DI1_BODY.md` in crisp, direct engineering prose (zero internal IDs like `LPI-*`/`SOP-*`/`AUDIT-*`/`task-*`, zero host paths, zero em/en dashes, concrete before/after evidence and test results).
   - Check it with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/PR_VERGE_DI1_BODY.md` (must exit 0 with `0F/0W`).
   - Write `<=25L` `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/RECEIPT_VERGE_DI1_FIX.md` with: commit SHA, exact modified files, 3-mode test pass counts, apros gate result, and `READY_TO_PUSH: YES`.
