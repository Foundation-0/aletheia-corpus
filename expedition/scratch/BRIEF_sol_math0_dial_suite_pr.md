# Package & Open Clean `Foundation-0/math0` PR: Bronze Dial Certifying Compiler Suite (Steps 0–7), EIM-1 Other-Artifact Tomography & T4 Why-Peel Bedrocks

## Scope & Rules
- Work in a clean temporary git worktree of `Foundation-0/math0` branched from `origin/main` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_dial_suite_pr` on branch `feat/bronze-dial-compiler-and-eim1-tomography`.
- **DO NOT touch `content/blog/` or `site/`** (another worker owns the blog upgrade PR — zero merge conflicts!).
- **DO NOT run GPU commands and DO NOT run `lake build` or Mathlib** (RTX 3080 is busy; single-file `lean DialScheduleCert.lean` is pure `Init`, ~1s, <200 MiB and IS safe to verify!).
- **Strict Hygiene & Law 4 / SOP-24 (`apros`):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` before writing `README.md` and the PR body.
  - ZERO internal IDs (`LPI-*`, `Track *`, `SOP-*`, `KG-*`, `CS-*`, `EXP-*`, `AUDIT-*`, `#45xx`), ZERO `/home/<user>` paths, ZERO secrets, ZERO em-dashes, ZERO model/vendor/CLI names, ZERO bare `assert`s in Python, ZERO ML/AI/inference claims (pure systems/scheduling/math/forensics only!).
  - Validate `README.md` and PR body with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes <file>` -> `0` errors, `0` warnings!

## Target Directory & Contents (`studies/bronze_dial_compiler_and_eim1_tomography/`)
Copy & make cleanly self-contained (fixing any hardcoded `[REDACTED_SECRET:unix_home_path]/...` paths into relative paths or optional CLI/env overrides with graceful skip/message if raw EIM-1 JSON/register files aren't in git, while keeping all pure-math/compiler/C++/Lean/arbiter checks 100% runnable on a clean checkout!):
1. **`compiler_suite/`** from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/dial_compiler_suite/`:
   - All production code & docs (`dial_compiler.py`, `dial_verifier.hpp`, `test_dial_verifier.cpp`, `dial_telemetry.hpp`, `DialScheduleCert.lean`, `bank_stride_lint.py`, `event_wire_codec.py`, `sturmian_credit_arbiter.sv`, `sim_credit_arbiter.py`, `copy_engine_calibrator_spec.md`, `PURE_SYSTEMS_COMPUTE_MULTIPLIERS.md`, `run_suite_r4.py`, plus any helper `.py`/`.cpp`/`.hpp` files required by `run_suite_r4.py` — do NOT commit compiled binaries or `.log` files!).
   - Verify `run_suite_r4.py` passes cleanly on a clean checkout (`3x` R4 `-I -B`, `-I -O -B`, `-I -B -W error` byte-identical stdout, compiling C++20 `g++ -std=c++20 -O2 -Wall -Wextra -Werror` cleanly in a temp dir so no binary is left tracked!) AND verify single-file `lean compiler_suite/DialScheduleCert.lean` exits `0` with `0` `sorry`!
2. **`other_artifacts_tomography/`** from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/other_artifacts_deep/`:
   - `OTHER_ARTIFACTS_DEEP_REPORT.md`, `FINDINGS.md`, `analyze_other_eim1_artifacts.py` (clean of any `/home/<user>` paths; support `--artifacts-dir` CLI arg with clear usage message).
3. **`bedrock_whypeels/`** from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/`:
   - `OPUS56_WHYPEEL_BEDROCK.md`, `verify_whypeel_bedrock.py`, `OTHER_ARTIFACTS_WHYPEEL.md`, `verify_other_whypeel.py` (scrub any `/home/<user>` paths / internal IDs; verify standalone checks pass `3x` R4 cleanly!).
4. **`README.md` & `SHA256SUMS`**:
   - Concise `apros`-clean `README.md` linking back to `#348`, summarizing all verified theorems/tools (all `2,016/2,016` shared-port machines settled, `ceil(P(a+b)/2)` + 2-adic exception, universal `O(1)` Lean 4 separate-port optimality, `2.83x` counter vs `1.59x` fence gap, `159/159` exact $\ell_\infty$ text-dial reconstruction + binary64 ULP collapse, `8/8` draw-order watermark swaps, `35`-bit garment code, honest Holm nulls), exact reproduction commands, and honest scope tags (no real hardware timed yet; SystemVerilog not simulated).
   - Run `sha256sum` across all committed study files -> `SHA256SUMS` (`sha256sum -c SHA256SUMS` OK).

## Git Push, PR & Cleanup
1. Audit staged diff: `0` `/home/` paths, `0` internal IDs, `0` compiled binaries, `0` bare `assert`s, `0` secrets, `verify_apros_gate.py --dupes` `0/0`.
2. Push branch `feat/bronze-dial-compiler-and-eim1-tomography` to `Foundation-0/math0` and open a clean PR referencing `#348` (`gh pr create` with `apros`-verified body).
3. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` cleanly with the new PR URL & commit SHA.
4. Remove the temporary worktree `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_dial_suite_pr` cleanly (`git worktree remove`) after pushing.
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/DIAL_SUITE_PR_RECEIPT.md` (`<=35L`) with PR URL, commit SHA, R4 stdout SHA-256, `lean` exit status, `apros` `0/0` result, and `SHA256SUMS` status.
