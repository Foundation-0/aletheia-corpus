# PR Receipt — continuum Krawczyk & matrix diffusion certificates

- **PR URL:** https://github.com/Foundation-0/continuum/pull/89
- **Commit SHA:** `fe15fcc92284dafd7000b23064f8b2e8083afec7`
- **Branch:** `feat/krawczyk-matrix-diffusion-certificates` (off `origin/main` @ `4a378ab`)
- **Files:**
  - `studies/krawczyk-matrix-diffusion-certificates/verify_krawczyk_interior_certificates.py` (180 checks, SHA-256 `f370e988…db7e23`)
  - `studies/krawczyk-matrix-diffusion-certificates/verify_matrix_cross_diffusion_turing.py` (5,647 checks, SHA-256 `fd127d4b…f2942`)
  - `studies/krawczyk-matrix-diffusion-certificates/README.md`
- **3x R4 parity:** `python3 -I -B` / `-I -O -B` / `-I -B -W error` — all exit 0, stdout byte-identical per script (verified via `cmp`).
- **Hygiene:** 0 AST `Assert` nodes (both files); 0 matches for `LPI-|SOP-|CS-|FB-|EXP-|Track S|AUDIT-|[REDACTED_SECRET:unix_home_path]|TORAX|Portal|#49|#51|Strike|BOXES.md|FOLDS.md` across all three committed files.
- **Worktree:** `/tmp/wt_continuum_krawczyk_turing` removed; `[REDACTED_SECRET:unix_home_path]/Projects/continuum` untouched.
