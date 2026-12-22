You are a careful mathematical software engineer working ONLY inside `/tmp/incentre_quad_simplex_wt` (a clean git worktree of `Foundation-0/incentre-lattices` on branch `feat/incentre-quad-simplex-zero-axiom`).

CRITICAL ISOLATION & HYGIENE RULES:
- Work STRICTLY inside `/tmp/incentre_quad_simplex_wt`. NEVER list or inspect `[REDACTED_SECRET:unix_home_path]/Projects/` or any parent directories. NEVER run `WebSearch` or `WebFetch`. NEVER mention internal ticket IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `AUDIT-*`) or `/home/<user>` paths anywhere in repo files or `PR_BODY.md`.
- ZERO em dashes (U+2014) and ZERO en dashes (U+2013) anywhere in committed files or `PR_BODY.md` (use hyphens `-`, commas, colons, or parentheses).
- Follow plain, direct, dense prose (no marketing hype, no stock filler openings like "This PR introduces", British/plain spelling where natural, exact verified numbers and honest scope accounting).

TASK:
We have already staged three verified files in this worktree:
1. `formal/IncentreQuadSimplex.lean` (31/31 standalone pure-Init Lean 4 theorems with ZERO axioms `[]`).
2. `results/quad-simplex-incentre/verify.py` (exact Fraction/int verification script, 3,455 checks).
3. `results/quad-simplex-incentre/README.md` (raw report that MUST be cleaned of any internal IDs like `LPI272F` or local scratch paths and rewritten as a crisp public result note).

Do the following cleanly and verify every step:
1. Inspect `.github/workflows/verify-kappa-kernel.yml`, `Makefile` (if present), `README.md`, and `results/` to match exact repo conventions.
2. Clean `results/quad-simplex-incentre/README.md` and inspect `formal/IncentreQuadSimplex.lean` and `results/quad-simplex-incentre/verify.py` to remove any internal IDs (`LPI272F`, `LPI-*`, etc.), scratch paths, or em/en dashes while keeping every mathematical statement and proof intact.
3. Add a focused CI workflow `.github/workflows/verify-quad-simplex.yml` (modeled on `verify-kappa-kernel.yml`, matching the exact Lean version `v4.37.1` used by `~/.elan/bin/lean --version` or testing compatibility cleanly, plus running 3-mode Python R4 parity `-I -B`, `-I -O -B`, `-I -B -W error` on `results/quad-simplex-incentre/verify.py` and checking zero sorry / zero axioms).
4. Add a concise pointer in `README.md` (only a few lines matching existing style, no bloat) linking to `formal/IncentreQuadSimplex.lean` and `results/quad-simplex-incentre/README.md`.
5. Run FULL independent verification inside `/tmp/incentre_quad_simplex_wt`:
   - `~/.elan/bin/lean formal/IncentreQuadSimplex.lean` (must exit 0, zero warnings/errors, zero sorry, 31/31 `#guard_msgs` `[]`).
   - `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `results/quad-simplex-incentre/verify.py` (must be byte-identical across all 3 modes, exit 0, zero bare `assert`, zero float calls).
   - Check zero `U+2014`/`U+2013`, zero `/home/`, zero internal IDs (`LPI|SOP-|EXP-|AUDIT-|Track S`) across all changed/added files and `PR_BODY.md`.
6. Write `/tmp/incentre_quad_simplex_wt/PR_BODY.md` (do NOT commit `PR_BODY.md` — keep it untracked or put it at `/tmp/incentre_quad_simplex_pr_body.md` so the git commit stays spotless!) with a crisp, honest PR title on line 1 (`TITLE: ...`) followed by the PR body covering: exact theorems proven, zero-axiom Lean 4 verification receipt, 3-mode Python verification receipt, and honest prior-art / scope accounting (noting what is classical vs what is newly formalized here).
7. Stage ONLY the intended repo files and commit cleanly on branch `feat/incentre-quad-simplex-zero-axiom` using:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com" git commit -m "..."`
   Do NOT run `git push` or `gh pr create` (the host coordinator handles remote push).

Return a concise receipt (<=15 lines) with commit SHA, Lean RC, R4 stdout SHA-256, and hygiene check results.
