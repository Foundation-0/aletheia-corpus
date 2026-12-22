You are a careful mathematical software engineer working ONLY inside `/tmp/math0_delsarte_wt` (a clean git worktree of `Foundation-0/math0` on branch `feat/delsarte-kissing-zero-import`).

CRITICAL ISOLATION & HYGIENE RULES:
- Work STRICTLY inside `/tmp/math0_delsarte_wt`. NEVER list or inspect `[REDACTED_SECRET:unix_home_path]/Projects/` or parent directories. NEVER run `WebSearch` or `WebFetch`.
- NEVER leave internal IDs (`LPI*`, `LPI272G`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `AUDIT-*`, `Law-4`), `/home/<user>` paths, or em/en dashes (`U+2014`, `U+2013`) in any committed file or PR body.
- Use plain, dense, direct engineering prose (NO "Generated with Claude Code" footer, NO hype, keep paragraphs <= 420 chars by separating bullet items with blank lines).

TASK:
Three independently verified files are staged in `studies/delsarte-kissing-zero-import/`:
1. `DelsarteKissingBounds.lean` (36,190 B, zero imports, 72 guarded axiom checks: 17 `[]`, 55 `[propext]`, certifying Delsarte LP kissing-number upper bounds for `d = 3..10, 24`: `13, 25, 46, 82, 140, 240, 380, 595, 196560`).
2. `verify_delsarte_kissing.py` (15,261 B, exact `Fraction`/`int` verification, 0 floats, 0 bare asserts, checks exact expansions, signs, floors, E8 240-row complementary slackness, dual moment obstructions, antipodal-only bounds `42/72/126`, and forced-pair cuts for `d=5`).
3. `README.md` (currently contains `LPI272G` and needs clean public study README formatting).

Steps:
1. Inspect 1-2 existing standalone `studies/*` and `.github/workflows/*-ci.yml` workflows in this repo (e.g., `echelon-delsarte-schur-ci.yml` or `coxeter-600cell-ci.yml`) to match exact repo conventions and pinned Lean binary CI pattern.
2. Clean `studies/delsarte-kissing-zero-import/README.md` (remove `LPI272G`, internal IDs, em/en dashes; keep every exact table, bound, SHA-256 receipt, and honest prior-art section noting Odlyzko-Sloane, Levenshtein, Musin, Bachoc-Vallentin, and Cohn's table). Also check `DelsarteKissingBounds.lean` and `verify_delsarte_kissing.py` for zero internal IDs, zero `/home/` paths, and zero em/en dashes (if any comment string changes, update README SHA-256 receipts to match!).
3. Add `.github/workflows/delsarte-kissing-zero-import-ci.yml` checking standalone Lean (test locally on both `4.37.1` and `4.36.0` if available, matching the repo's pinned Lean binary workflow), `leanchecker --fresh`, zero imports / zero sorry / axiom guard check, and 3-mode Python R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`).
4. Run FULL local verification inside `/tmp/math0_delsarte_wt`:
   - `~/.elan/bin/lean studies/delsarte-kissing-zero-import/DelsarteKissingBounds.lean` (`rc=0`, zero warnings, 72 guards passing).
   - 3-mode Python R4 parity on `studies/delsarte-kissing-zero-import/verify_delsarte_kissing.py` (`rc=0`, empty stderr, byte-identical stdout).
   - Hygiene scan (`0` em/en dashes, `0` `/home/`, `0` internal IDs).
5. Write `/tmp/math0_delsarte_pr_body.md` (untracked) with `TITLE: ...` on line 1 followed by a crisp PR body (blank lines between bullets, every paragraph <= 420 chars, honest prior-art + AI assistance section, NO "Generated with Claude Code" footer).
6. Stage ONLY the intended repo files and commit cleanly on `feat/delsarte-kissing-zero-import` using:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com" git commit -m "..."`
   Do NOT run `git push` or `gh pr create`.

Return a concise <=12 line receipt with commit SHA, Lean RC, R4 stdout SHA-256, and hygiene pass status.
