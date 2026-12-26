# Brief: Fix Both Blockers + Minor Edges on Moissanite-Labs/weft#560 (abu-aska Review)

STRICT CONSTRAINTS:
- Strict H4 compliance: ZERO Claude references. No local CUDA (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
- Do NOT run `git push` or `gh pr comment` yet — prepare the verified commit(s) and `apros`-gated `REPLY_WEFT560.md` locally for coordinator inspection and push.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting `REPLY_WEFT560.md` and editing `README.md`.

WORKSPACE:
- Clone `https://github.com/Moissanite-Labs/weft.git` cleanly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_pr560_fix` and check out branch `feat/poincare-h3-causal-and-m3-wy-injector` (current head `abfa6f69`).
- Study path inside repo: `studies/poincare-h3-m3/`.

EXACT REVIEW ITEMS FROM `abu-aska` (`CHANGES_REQUESTED`, 2026-12-26T05:15:49Z):
1. **Blocker 1 — Cross-BLAS / NumPy 1.26.4 tolerance bounds in `verify.py` (`cell()`) & `test_r4`:**
   - On NumPy 1.26.4, `test_r4` fails because `verify.py` raises `"depth law or anchor violation"` with measured depth gap `4.0e-15` vs `gap < 3e-15` and anchor drift `1.41e-15` vs `drift <= 1.19e-15`.
   - Fix: widen the synthetic/cross-BLAS FP64 invariant bounds in `verify.py` (`cell()`) and `tests/test_...` (`test_r4`) to `1e-14` (keeping the frozen-run values strictly as reported numbers in `README.md`!). Also explicitly state the pinned CI requirements file (`scripts/requirements-ci.txt`) in `studies/poincare-h3-m3/README.md` so readers know how to match the exact CI environment.
2. **Blocker 2 — Value assertions tying `--shards` mode to the README table:**
   - Currently `benchmark()` checks only ordering (`BoundedLLG < ball < RMSNorm` crest, ball drift lowest) and `--shards` asserts nothing about table values.
   - Fix: add explicit value assertions in `--shards` mode checking the measured table entries (crest, drift, percentage reductions, control percentages) against the reported README table values within rounding tolerance!
   - VERIFY LIVE against the real cached local BF16 shards on disk (find where the cached shards referenced in `studies/poincare-h3-m3/README.md` live in `$HOME/.cache/huggingface/hub/` with `HF_HUB_OFFLINE=1` — NEVER leak `[REDACTED_SECRET:unix_home_path]` into any tracked repo file!). Run BOTH synthetic mode AND `--shards` mode so we prove the new value assertions pass against the actual real shards!
3. **Minor Edges Noted by `abu-aska` (clean, surgical fixes + unit tests):**
   - `quantise`: raise `ValueError` cleanly on non-finite (`NaN` or `Inf`) inputs instead of silently returning `NaN`.
   - `mobius`: guard antipodal unit-vector singularity (`1 + 2<a,b> + |a|^2|b|^2 <= eps` or `a = -b` on the boundary sphere) cleanly with `ValueError` and make the docstring state the exact domain (unit ball / non-antipodal sphere points) accurately!
   - Add targeted unit tests for both edge guards.
4. **Verification Gate:**
   - Run the full study test suite + `verify.py` in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s in `verify.py` / scripts; check existing test conventions) AND run `--shards` mode against the real local shards!
   - Check `git diff` has ZERO `/home/` paths, ZERO internal IDs, clean `Signed-off-by:` DCO line on commit (`git commit -s` — inspect author/committer on `abfa6f69` to match DCO!).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes` on BOTH updated `studies/poincare-h3-m3/README.md` AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_pr560_fix_docs/REPLY_WEFT560.md` -> MUST exit 0!
   - Remember for `REPLY_WEFT560.md`: check whether the PR body already contains `Automated posting by agentic team with human oversight.` — per `apros/SKILL.md`, once per thread, do NOT repeat it if the PR body already carries it! State cleanly what changed per blocker + minor edges, exact commit SHA, exact synthetic + `--shards` test results, no fluff, no openers, no em-dashes, no `@abu-aska` self-noise (wait: check `apros` rule on `@username` — omit `@` mentions unless strictly needed!).
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_pr560_fix_docs/FINDINGS.md` (`<=25L`) with new commit SHA, diff summary, test/R4/`--shards` results, and `verify_apros_gate.py --dupes` RC=0 receipts.
