# NANO SHIP PR #104 — Ship OPUS56_V29 (`Delta2SegreTangent`) to `Foundation-0/math0`

Ship the audited deliverable `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent/deliverable` cleanly into `Foundation-0/math0` under `studies/delta2-segre-tangent-cayley-obstruction/` as a Draft PR and verify **100% CI + CodeQL GREEN**.

**Receipt path (required):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent/NANO_SHIP_OPUS56_V29_PR104_RECEIPT.md`

---

## Step-by-Step Checklist
1. **Fresh shallow clone:** Clone `https://github.com/Foundation-0/math0.git` into `/tmp/ship_math0_pr104` (remove any pre-existing `/tmp/ship_math0_pr104` first). Create branch `feat/delta2-segre-tangent-cayley-obstruction` from `origin/main`.
2. **Copy deliverable:** Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent/deliverable/` to `/tmp/ship_math0_pr104/studies/delta2-segre-tangent-cayley-obstruction/`.
   - Ensure there is NO `.lake/`, NO `__pycache__/`, NO `*.pyc`, NO binaries, and study-local `.gitignore` exists (`lean/.lake/`, `.lake/`, `__pycache__/`, `*.pyc`).
   - Run `sha256sum -c SHA256SUMS` inside `studies/delta2-segre-tangent-cayley-obstruction/` -> 33/33 OK, exit 0 (if `.gitignore` had to be adjusted, regenerate `SHA256SUMS` covering 100% of files except `SHA256SUMS` itself).
3. **Local pre-push checks (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`):**
   - Run `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `src/verify_independent.py` -> all exit 0, byte-identical output.
   - AST-check all `.py` files under `studies/delta2-segre-tangent-cayley-obstruction/` -> 0 bare `assert`s.
   - Hygiene grep across all copied files: 0 internal IDs (`OPUS56`, `V29`, `V28`, `V26`, `LPI-`, `SOP-`, `AUDIT-`, `EXP-Q`, `KG-`, `CS-`, `#45xx`), 0 `/home/` paths, 0 secrets, 0 model/agent/vendor names.
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/delta2-segre-tangent-cayley-obstruction/README.md --dupes --strict` -> 0/0 PASS.
4. **Commit cleanly (NOTE `.log` files!):**
   - `deliverable/lean/lake-build.log` and `deliverable/lean/leanchecker.log` are covered by `SHA256SUMS` — use `git add` AND **`git add -f`** for any `.log` files ignored by root `.gitignore` so `git ls-files studies/delta2-segre-tangent-cayley-obstruction/` matches **100% of `SHA256SUMS` + `SHA256SUMS` itself** (34 files total)!
   - Commit with author and committer `shahid arifuddin <shahid@askaconsult.com>`, **ZERO** `Co-Authored-By` trailers, clean technical commit message (no internal IDs, no em dashes).
5. **Draft `apros`-compliant PR body & push:**
   - First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` so PR prose matches Raz's direct, causally dense technical style, **ZERO em dashes (`—`)**, **ZERO internal IDs**, **ZERO agent/model/vendor names**.
   - Highlight the headline Lean 4.37.1 results (`140` declared theorems/lemmas across 10 `Init`-only modules, `leanchecker --fresh` exit 0): `delta2_mod_p2_iff_secant_or_tangent` for every prime `p` and all shapes, odd-prime Cayley hyperdeterminant squareness criterion (`isotropic_iff_cayley_square`, `F_3`: `864/6561` excluded), characteristic-2 split where `cayley_mod2_not_criterion` (`120` odd hyperdeterminant vs `12` excluded) is replaced by exact pencil-coefficient isotropy (`not_secTan_two_iff`), and exact FMM canonical defect checks.
   - Write PR body to `/tmp/pr104_body.md` and run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr104_body.md --dupes --strict` -> MUST be `0/0` PASS before posting!
   - Push branch `feat/delta2-segre-tangent-cayley-obstruction` and open a **Draft PR** (`gh pr create --draft`) against `main` in `Foundation-0/math0`.
   - Read back the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr104_live.md` and run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr104_live.md --dupes --strict` -> MUST be `0/0` PASS!
6. **Watch CI + CodeQL until 100% GREEN:**
   - Poll `gh pr checks <num> --repo Foundation-0/math0` until all checks finish (no pending). Fix any issue cleanly if needed until 100% PASS!
7. **Cleanup & Receipt:**
   - Delete `/tmp/ship_math0_pr104`, `/tmp/pr104_body.md`, `/tmp/pr104_live.md`.
   - Write concise receipt (`<= 60` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent/NANO_SHIP_OPUS56_V29_PR104_RECEIPT.md` with PR URL, PR number, branch, commit SHA, author/committer, `SHA256SUMS` count/hash, `apros` 0/0 pre-post & live read-back, exact CI + CodeQL table, and `Status: SHIPPED_100PCT_GREEN`.
