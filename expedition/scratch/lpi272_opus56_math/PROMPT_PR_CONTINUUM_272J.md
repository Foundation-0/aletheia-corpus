You are a careful mathematical software engineer working ONLY inside `/tmp/continuum_kirchhoff_wt` (a clean git worktree of `Foundation-0/continuum` on branch `feat/kirchhoff-schur-foster-zero-axiom`).

CRITICAL ISOLATION & HYGIENE RULES:
- Work STRICTLY inside `/tmp/continuum_kirchhoff_wt`. NEVER list or inspect `[REDACTED_SECRET:unix_home_path]/Projects/` or parent directories. NEVER run `WebSearch` or `WebFetch`.
- NEVER leave internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `AUDIT-*`, `Law-4`), `/home/<user>` paths, or em/en dashes (`U+2014`, `U+2013`) in any committed file or PR body.
- Use plain, dense, direct engineering prose (no marketing fluff, no "Generated with Claude Code" footer, honest prior-art & scope accounting).

TASK:
Three independently verified files are staged in `studies/kirchhoff-schur-foster/`:
1. `KirchhoffSchurFoster.lean` (94,729 B, zero imports, 51/51 literally zero-axiom `[]` theorems covering general-size block Schur complement, Kron reduction, Kirchhoff Matrix-Tree for `K_n`, `K_{a,b}`, wheels `W_n`, weighted Foster theorem, Sherman-Morrison, Rayleigh monotonicity, and Platonic solid instances).
2. `verify_kirchhoff_foster.py` (90,378 exact `Fraction`/`int` checks, 0 floats, 0 bare asserts).
3. `README.md` (currently a raw report containing `LPI-272J` and `Law-4` tags that MUST be cleaned into a crisp public study README matching other `studies/*` folders in this repo).

Steps:
1. Inspect 1-2 existing standalone Lean/Python studies and workflows in this repo (e.g. `.github/workflows/verify-exact-bareiss-diagdom-psd.yml` or `verify-gale-tight-frame-pfaffian-plucker.yml`) to match repo conventions and pinned Lean binary CI pattern.
2. Clean `studies/kirchhoff-schur-foster/README.md` (remove `LPI-272J`, `Law-4`, internal IDs, any em/en dashes; keep every exact theorem, SHA-256, and honest scope label). Also verify `KirchhoffSchurFoster.lean` and `verify_kirchhoff_foster.py` have zero internal IDs, zero `/home/` paths, and zero em/en dashes (do not alter any proof semantics).
3. Add `.github/workflows/verify-kirchhoff-schur-foster.yml` that runs standalone Lean (check compatibility on both `v4.37.1` and `v4.36.0` if available locally, pinning the matching archive/elan toolchain cleanly in CI) plus 3-mode Python R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and zero-sorry / zero-axiom checks.
4. Run full local verification inside `/tmp/continuum_kirchhoff_wt`:
   - `~/.elan/bin/lean studies/kirchhoff-schur-foster/KirchhoffSchurFoster.lean` (must exit 0, zero warnings, 51/51 `[]`).
   - 3-mode Python R4 parity on `studies/kirchhoff-schur-foster/verify_kirchhoff_foster.py` (exit 0, empty stderr, byte-identical stdout).
   - Hygiene scan (`0` em/en dashes, `0` `/home/`, `0` internal IDs `LPI|SOP-|EXP-|AUDIT-|Track S|Law-4`).
5. Write `/tmp/continuum_kirchhoff_pr_body.md` (NOT tracked in git) with `TITLE: ...` on line 1 followed by a concise, crisp PR body (put blank lines between bullet items so every paragraph stays <= 420 chars, NO "Generated with Claude Code" footer, explicit honest prior-art & AI assistance section).
6. Stage ONLY the intended repo files and commit cleanly on `feat/kirchhoff-schur-foster-zero-axiom` using:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com" git commit -m "..."`
   Do NOT run `git push` or `gh pr create`.

Return a concise <=12 line receipt with commit SHA, Lean RC, R4 stdout SHA-256, and hygiene pass status.
