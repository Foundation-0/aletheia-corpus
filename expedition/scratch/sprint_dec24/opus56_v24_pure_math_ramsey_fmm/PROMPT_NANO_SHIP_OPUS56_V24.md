You are shipping a verified, audited pure-math study (Ramsey witness verification, non-abelian Cayley exclusions, Lean Parity-Deficit theorems, and the General Rank-Deficit Mod-4 Tensor Lifting Lower Bound with exhaustive `mu_i >= 2` across all 7 binary FMM schemes) as a clean pull request to `Foundation-0/math0`.

Source directory:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm
Blinded Audit Verdict (READ THIS COMPLETELY FIRST — apply EVERY Gate 1, Gate 5, and Gate 7 remediation in the PR copy ONLY!):
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm/AUDIT_FLASH_OPUS56_V24_VERDICT.md

Target repository: `Foundation-0/math0`
Target branch: `feat/ramsey-and-mod4-lifting-bounds`
Target subdirectory: `studies/ramsey-and-mod4-lifting-bounds/`

### Mandatory Steps (Execute Cleanly & Verify Every Gate)
1. Clone fresh `Foundation-0/math0` into `/tmp/math0_pr97_ramsey_mod4`, checkout `-b feat/ramsey-and-mod4-lifting-bounds` from `main`.
2. Copy ONLY the 54 files listed in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm/SHA256SUMS` (preserving relative paths under `studies/ramsey-and-mod4-lifting-bounds/`). NEVER copy `PROMPT_*.md`, `*.log`, `OPUS56_V24_REPORT.md`, `SOP27_WHY_PEEL_*.md`, or `AUDIT_FLASH_*.md`!
3. **Apply ALL Audit Remediations in the PR Copy ONLY (never touch source!):**
   - **Gate 1 (Internal ID Rename):** Rename Lean package/module namespace `opus56_v24` -> `ramsey_mod4_lifting` and `V24` -> `RamseyMod4` cleanly across:
     `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/V24.lean` -> `lean/RamseyMod4.lean`, `lean/V24/` -> `lean/RamseyMod4/`, `lean/RamseyMod4/{ParityDeficit,R36Witness,LiftingCore,LiftingToy}.lean`, `lean/PrintAxioms.lean.txt`, `trackA/gen_r36_lean.py`, and `README.md`!
   - **Gate 5 (C++ `-Wall -Wextra -Werror` + CodeQL `cpp/int-overflow` + Buffer Guard):**
     Read the exact line numbers from `AUDIT_FLASH_OPUS56_V24_VERDICT.md` Gate 5 & Gate 7 and fix EVERY ONE cleanly:
     - Fix all `-Werror` warnings (unused variables/params, misleading indentation) across all 5 `.cpp` files so EVERY `.cpp` compiles cleanly with `g++ -O3 -Wall -Wextra -Werror`!
     - Fix all 3 CodeQL `cpp/int-overflow` lines (`trackB/mu.cpp:43`, `trackB/mu2.cpp:43`, `trackA/cayley.cpp:10,33` — use `std::size_t` / explicit bounds checks!).
     - Add the `if (KP > 1024) { fprintf(stderr, "KP too large\n"); exit(2); }` buffer-overflow guard at the top of `pairs()` in `trackB/mu2.cpp`!
     - Test-compile ALL 5 `.cpp` files into `/tmp/pr97_cpp_bin/` with `g++ -O3 -Wall -Wextra -Werror`, verify exit 0 on every one, verify `mu` / `cayley` quick sanity check still matches, and delete `/tmp/pr97_cpp_bin/` so ZERO compiled binaries enter git!
   - **Gate 7 (`NOTICE` & Python `-W error`):**
     - Keep `trackB/seeds/LICENSE.flips` (upstream attribution for the flips seed tensors, matching `studies/fmm-oblique-and-lifting-obstructions/seeds/LICENSE.flips` already in `Foundation-0/math0`!), and update `trackB/seeds/NOTICE` to remove the dangling reference to nonexistent `PORTAL_EXCAVATION.md` (point to `README.md` instead).
     - Fix any unclosed file handles (`with open(...)`) in the `.py` files so `python3 -I -B -W error` runs cleanly with zero `ResourceWarning`s!
4. **Re-Build Lean, Fresh `leanchecker`, Python R4 Checks, Refresh `SHA256SUMS`:**
   - Inside `studies/ramsey-and-mod4-lifting-bounds/lean`: run `lake build --wfail`, then run `lake env "$HOME/.local/bin/leanchecker" --fresh -v RamseyMod4` (confirm exit 0, 0 sorry, 0 custom axioms, Init-only!), refresh `lean/leanchecker_fresh.log` if tracked (0 `/home/` paths!), and DELETE `.lake/` cleanly!
   - Confirm 0 bare `assert`s (AST check) and `-I -B`, `-I -O -B`, `-I -B -W error` parity on `r36_n17.py`, `verify_mu.py jac`, `cayley_verify.py Z17`, `toy_small.py` (capped `timeout 60` each).
   - Regenerate `SHA256SUMS` inside `studies/ramsey-and-mod4-lifting-bounds/` covering every tracked file except `SHA256SUMS` itself, and verify `sha256sum -c SHA256SUMS` passes 100%.
5. **Strict Hygiene, Privacy & `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly.
   - Scan every staged file (case-insensitive, excluding upstream GNU boilerplate in `LICENSE.flips`) for `/home/`, `v24`, `opus56`, `local4`, `local5`, `lpi-`, `sop-`, `exp-q`, `sprint_dec`, `co-authored-by`, or model/vendor/CLI names -> MUST be **0 matches**!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/ramsey-and-mod4-lifting-bounds/README.md --dupes --strict` (`0/0`!).
   - Draft `/tmp/pr97_body.md` (with once-per-thread footer `> Automated posting by agentic team with human oversight.` and honest scope caveats: `D21` C++-only, `f444` dim-2 unverified, `mu_i >= 3` open, `N2` provisional pending full prior-art sweep) and verify `verify_apros_gate.py /tmp/pr97_body.md --dupes --strict` (`0/0`!).
6. **Git Archive Verification, Commit, Push, Open PR & Poll CI:**
   - Commit with author `shahid arifuddin <shahid@askaconsult.com>` and ZERO `Co-Authored-By` trailers.
   - Verify `git archive HEAD studies/ramsey-and-mod4-lifting-bounds | tar -x -C /tmp/pr97_archive_check` -> `sha256sum -c SHA256SUMS` passes 100% (`N/N OK`) and ZERO `.lake`/`.pyc`/`__pycache__`/compiled binaries!
   - Push `feat/ramsey-and-mod4-lifting-bounds` to `origin` and open PR on `Foundation-0/math0` via `gh pr create --body-file /tmp/pr97_body.md`.
   - Fetch live PR body (`gh pr view <num> --json body -q .body > /tmp/pr97_live.md`) and verify `verify_apros_gate.py /tmp/pr97_live.md --dupes --strict` (`0/0`!).
   - Poll `gh pr checks <num>` (bounded up to 240s, every 20s) until all checks including CodeQL (C++ & Python!) go GREEN; if anything fails, inspect and fix cleanly!
7. **Cleanup & Receipt:**
   - Remove `/tmp/math0_pr97_ramsey_mod4`, `/tmp/pr97_archive_check`, `/tmp/pr97_cpp_bin`, `/tmp/pr97_body.md`, `/tmp/pr97_live.md`.
   - Write concise receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm/NANO_SHIP_OPUS56_V24_RECEIPT.md`
     with PR URL, commit SHA, `git archive` `SHA256SUMS` count, C++ `-Werror` & CodeQL fixes, Lean fresh replay result, live `apros` gate result, and final `gh pr checks` table.
