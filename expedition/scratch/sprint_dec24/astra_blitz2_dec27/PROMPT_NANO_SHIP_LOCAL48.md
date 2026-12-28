You are shipping a verified, audited research study (`SiliForge v1` — 7-model memory planner + 5-pillar guarded braid) as a clean pull request to `Moissanite-Labs/weft-loom`.

Source directory:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local48_ultra_siliforge_7model_braid
Audit verdict:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local48_ultra_siliforge_7model_braid/AUDIT_FLASH_LOCAL48_VERDICT.md (PASS 7/7, with 1 proactive Gate-7 CodeQL advisory on `src/cpp/braid.cpp:44,47,53,54`).

Target repository: `Moissanite-Labs/weft-loom`
Target branch: `feat/siliforge-v1-braid`
Target subdirectory: `experiments/siliforge_v1_braid/`

### Mandatory Steps (Execute Cleanly & Verify Every Gate)
1. Clone fresh `Moissanite-Labs/weft-loom` into `/tmp/weft_loom_pr94_siliforge` (`gh repo clone Moissanite-Labs/weft-loom /tmp/weft_loom_pr94_siliforge -- --depth 1` or full clone), checkout `-b feat/siliforge-v1-braid` from `main`.
2. Inspect the source directory to locate the exact deliverable tree (check whether files live under `deliverable/` or directly under the source root alongside `SHA256SUMS`), and copy ONLY the deliverable files into `experiments/siliforge_v1_braid/` (do NOT copy audit logs, prompts, or `AUDIT_FLASH_LOCAL48_VERDICT.md`!).
3. **Apply the Proactive Gate-7 CodeQL Fix (CRITICAL for 1st-run CodeQL Green!):**
   - Inspect `experiments/siliforge_v1_braid/src/cpp/braid.cpp` around lines 40–60.
   - Change `size` and `size * 8` (lines 44, 47, 53, 54) and any other signed `int` index/byte multiplications widened to `size_t` to explicit `std::size_t` arithmetic (after checking `n >= 0 && n <= 2048`), so CodeQL `cpp/int-overflow` finds **0 alerts**.
   - Also scan all `.cpp` / `.hpp` files in `experiments/siliforge_v1_braid/` for any other signed `int * int` widened to `size_t` or pointer offset and fix them cleanly.
4. **Re-Verify in PR Copy & Refresh `SHA256SUMS`:**
   - Run `./reproduce.sh` inside `experiments/siliforge_v1_braid/` (with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2`), confirming EXIT=0, `-Wall -Wextra -Werror`, all 25/25 tests pass, byte-identical results, and Lean `leanchecker --fresh` passes.
   - Remove all build artifacts created during reproduction (`*.o`, compiled C++ executables in `build/` or wherever `reproduce.sh` puts them, `.lake/`, `__pycache__/`, `*.pyc`) — KEEP the 162-byte `forge` bash script and all tracked source/result/doc files!
   - Regenerate `SHA256SUMS` cleanly inside `experiments/siliforge_v1_braid/` (covering every tracked file in that directory except `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` passes 100%.
5. **Update Repository Index (`experiments/README.md`):**
   - Inspect `experiments/README.md` in `weft-loom` (and recent PRs like `#85`, `#84`, `#83`) to match the exact table format and link style, adding a clean entry for `siliforge_v1_braid/`.
6. **Strict Hygiene, Privacy & `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly to confirm voice/style rules (zero em dashes, Raz's concise direct technical voice, British/clean prose, zero hype, honest scope caveats).
   - Scan every staged file (`git diff --cached` and all files in `experiments/siliforge_v1_braid/`) for: `/home/`, secrets, `Co-Authored-By`, model/vendor/CLI names, or internal IDs (`LOCAL48`, `SiliForge` is fine as the study name — check if `LOCAL4*`/`LOCAL5*`/`EXP-Q*`/`LPI-*`/`SOP-*`/`CS-*`/`Track S*`/`sprint_dec` exist; must be ZERO!).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on EVERY `.md` file added/modified AND on the staged PR body `/tmp/pr94_body.md` (`0 failures, 0 warnings`!).
   - Include the once-per-thread footer at the bottom of the PR body:
     `> Automated posting by agentic team with human oversight.`
7. **Git Archive Verification, Commit, Push & Open PR:**
   - Commit with author `shahid arifuddin <shahid@askaconsult.com>` and ZERO `Co-Authored-By` trailers.
   - Verify via `git archive HEAD experiments/siliforge_v1_braid | tar -x -C /tmp/pr94_archive_check` that `sha256sum -c SHA256SUMS` passes 100% (`N/N OK`) and ZERO ELF binaries / `.pyc` / `.lake` / `__pycache__` exist in the archive!
   - Push `feat/siliforge-v1-braid` to `origin` and open the PR on `Moissanite-Labs/weft-loom` via `gh pr create --body-file /tmp/pr94_body.md`.
   - Immediately fetch the live PR body (`gh pr view <num> --json body -q .body > /tmp/pr94_live.md`) and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr94_live.md --dupes --strict` (`0/0`!).
   - Wait briefly (bounded loop up to 240s, checking `gh pr checks <num>` every 20s) for CI checks (`indexes`, tests, `CodeQL`) to finish; if ANY check fails, inspect the exact failure log and fix cleanly before finishing!
8. **Cleanup & Receipt:**
   - Remove `/tmp/weft_loom_pr94_siliforge`, `/tmp/pr94_archive_check`, `/tmp/pr94_body.md`, `/tmp/pr94_live.md`.
   - Write concise receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local48_ultra_siliforge_7model_braid/NANO_SHIP_LOCAL48_RECEIPT.md`
     with PR URL, commit SHA, `git archive` `SHA256SUMS` count, live `apros` gate result, Gate-7 CodeQL fix summary, and final `gh pr checks` table.
