You are a careful mathematical software engineer working ONLY inside `/tmp/math0_matmul_wt` (a clean git worktree of `Foundation-0/math0` on branch `feat/matmul-rank-sparsity-zero-import`).

CRITICAL ISOLATION & HYGIENE RULES:
- Work STRICTLY inside `/tmp/math0_matmul_wt`. NEVER list or inspect `[REDACTED_SECRET:unix_home_path]/Projects/` or parent directories. NEVER run `WebSearch` or `WebFetch`.
- NEVER leave internal IDs (`LPI*`, `LPI272C`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `AUDIT-*`, `Law-4`), `/home/<user>` paths, or em/en dashes (`U+2014`, `U+2013`) in any committed file or PR body.
- Use plain, dense, direct engineering prose (NO "Generated with Claude Code" footer, NO hype, keep paragraphs <= 420 chars by separating bullets with blank lines).

TASK:
Three independently verified files are staged in `studies/matmul-rank-sparsity-zero-import/`:
1. `MatmulRankBounds.lean` (34,649 B, zero imports, 22 guarded axiom checks `10 []` and `12 [propext]`, proving `R(2,2,2)=7`, `R(2,2,1)=4`, general `20p <= 6r` over `F_2` and `Z`, Strassen, Karatsuba, rank submultiplicativity, and certified `<3,3,3>` rank-23 shear+flip sparsity path `144 -> 140 -> 139`).
2. `verify_matmul_schemes.py` (11,075 B, exact `int` arithmetic, 0 floats, 0 bare asserts, exhausts 576 binary flip vertices x 28^3 basis triples showing unique orbit min `139` in Grey component).
3. `README.md` (currently contains `LPI272C` and needs clean public study README formatting).

Steps:
1. Inspect 1-2 existing standalone `studies/*` and `.github/workflows/*-ci.yml` workflows in this repo (e.g., `echelon-delsarte-schur-ci.yml` or `coxeter-600cell-ci.yml`) to match repo conventions and pinned Lean binary CI pattern.
2. Clean `studies/matmul-rank-sparsity-zero-import/README.md` (remove `LPI272C`, internal IDs, em/en dashes; keep every exact theorem, scheme table, SHA-256 receipt, and honest prior-art note stating clearly that `139` support is already known from Smirnov / `arbenson/fast-matmul` and `R(2,2,2)=7` has prior Lean/Mathlib proof in `thomasahle/matrix-multiplication`, so this study contributes a zero-import Lean development + certified `144->140->139` path + `576`-vertex Grey component optimality).
3. Also verify `MatmulRankBounds.lean` and `verify_matmul_schemes.py` have zero internal IDs, zero `/home/` paths, and zero em/en dashes (do not alter proof semantics; if any header string changes, update README SHA-256 receipts to match!).
4. Add `.github/workflows/matmul-rank-sparsity-ci.yml` checking standalone Lean (test locally on both `4.37.1` and `4.36.0` if available, matching the repo's pinned Lean binary workflow), `leanchecker --fresh`, zero imports / zero sorry / axiom guard check, and 3-mode Python R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`).
5. Run FULL local verification inside `/tmp/math0_matmul_wt`:
   - `~/.elan/bin/lean studies/matmul-rank-sparsity-zero-import/MatmulRankBounds.lean` (`rc=0`, zero warnings, 22 guards passing).
   - 3-mode Python R4 parity on `studies/matmul-rank-sparsity-zero-import/verify_matmul_schemes.py` (`rc=0`, empty stderr, byte-identical stdout).
   - Hygiene scan (`0` em/en dashes, `0` `/home/`, `0` internal IDs).
6. Write `/tmp/math0_matmul_pr_body.md` (untracked) with `TITLE: ...` on line 1 followed by a crisp PR body (blank lines between bullets, every paragraph <= 420 chars, honest prior-art + AI assistance section, NO "Generated with Claude Code" footer).
7. Stage ONLY the intended repo files and commit cleanly on `feat/matmul-rank-sparsity-zero-import` using:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com" git commit -m "..."`
   Do NOT run `git push` or `gh pr create`.

Return a concise <=12 line receipt with commit SHA, Lean RC, R4 stdout SHA-256, and hygiene pass status.
