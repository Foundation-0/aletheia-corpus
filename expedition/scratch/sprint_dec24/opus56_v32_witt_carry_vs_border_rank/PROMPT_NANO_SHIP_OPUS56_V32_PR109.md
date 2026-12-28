# NANO SHIP PR #109 — Ship OPUS56_V32 (`WittCarryBorderRank`) to `Foundation-0/math0`

Ship the audited deliverable `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v32_witt_carry_vs_border_rank/deliverable` cleanly into `Foundation-0/math0` under `studies/witt-carry-vs-border-rank/` as a Draft PR and verify **100% CI + CodeQL GREEN**.

**Receipt path (required):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v32_witt_carry_vs_border_rank/NANO_SHIP_OPUS56_V32_PR109_RECEIPT.md`

---

## Step-by-Step Checklist
1. **Fresh shallow clone:** Clone `https://github.com/Foundation-0/math0.git` into `/tmp/ship_math0_pr109` (remove any pre-existing `/tmp/ship_math0_pr109` first). Create branch `feat/witt-carry-vs-border-rank` from `origin/main`.
2. **Copy deliverable:** Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v32_witt_carry_vs_border_rank/deliverable/` to `/tmp/ship_math0_pr109/studies/witt-carry-vs-border-rank/`.
   - Ensure there is NO `.lake/`, NO `__pycache__/`, NO `*.pyc`, NO binaries, and study-local `.gitignore` exists (`lean/.lake/`, `.lake/`, `__pycache__/`, `*.pyc`).
   - Run `sha256sum -c SHA256SUMS` inside `studies/witt-carry-vs-border-rank/` -> 100% OK, exit 0 (if `.gitignore` had to be adjusted, regenerate `SHA256SUMS` covering 100% of files except `SHA256SUMS` itself).
3. **Local pre-push checks (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`):**
   - Run `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `studies/witt-carry-vs-border-rank/src/verify.py` -> all exit 0, byte-identical output.
   - AST-check all `.py` files under `studies/witt-carry-vs-border-rank/` -> 0 bare `assert`s.
   - Hygiene grep across all copied files: 0 internal IDs (`OPUS56`, `V32`, `V31`, `V29`, `V28`, `V26`, `LPI-`, `SOP-`, `AUDIT-`, `EXP-Q`, `KG-`, `CS-`, `#45xx`), 0 `/home/` paths, 0 secrets, 0 model/agent/vendor names.
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/witt-carry-vs-border-rank/README.md --dupes --strict` -> 0/0 PASS.
4. **Commit cleanly:**
   - Stage with `git add` (and `git add -f` any `.log`/`.txt` listed in `SHA256SUMS` if root `.gitignore` ignores them; verify `git ls-files` matches 100% of `SHA256SUMS` + `SHA256SUMS` itself!).
   - Commit with author and committer `shahid arifuddin <shahid@askaconsult.com>`, **ZERO** `Co-Authored-By` trailers, clean technical commit message (no internal IDs, no em dashes).
5. **Draft `apros`-compliant PR body & push:**
   - First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` so PR prose matches Raz's direct, causally dense technical style, **ZERO em dashes (`—`)**, **ZERO internal IDs**, **ZERO agent/model/vendor names**, honest scope accounting (Lean proves general coset framework + `Δ=1` universally; census up to `3×3×3 Δ=6` / `𝔽_3 Δ=6` / `𝔽_5 Δ=4` finds 0 nonzero carry classes while noting codimension collapse past `Δ≥4` at `3×3×3`, leaving higher-codimension regimes explicitly open).
   - Write PR body to `/tmp/pr109_body.md` and run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr109_body.md --dupes --strict` -> MUST be `0/0` PASS before posting!
   - Push branch `feat/witt-carry-vs-border-rank` and open a **Draft PR** (`gh pr create --draft`) against `main` in `Foundation-0/math0`.
   - Read back the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr109_live.md` and run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr109_live.md --dupes --strict` -> MUST be `0/0` PASS!
6. **Watch CI + CodeQL until 100% GREEN:**
   - Poll `gh pr checks <num> --repo Foundation-0/math0` until all checks finish (no pending). Fix any issue cleanly if needed until 100% PASS!
7. **Cleanup & Receipt:**
   - Delete `/tmp/ship_math0_pr109`, `/tmp/pr109_body.md`, `/tmp/pr109_live.md`.
   - Write concise receipt (`<= 60` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v32_witt_carry_vs_border_rank/NANO_SHIP_OPUS56_V32_PR109_RECEIPT.md` with PR URL, PR number, branch, commit SHA, author/committer, `SHA256SUMS` count/hash, `apros` 0/0 pre-post & live read-back, exact CI + CodeQL table, and `Status: SHIPPED_100PCT_GREEN`.
