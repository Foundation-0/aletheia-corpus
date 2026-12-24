# Push Verified 3D Trace-One Gram Moment Envelope & Lean Formalization to `Foundation-0/continuum`

Create a clean PR on `Foundation-0/continuum` adding the exact 3D trace-one Gram moment diagram `(E, F) = (e_2(S), e_3(S))`, the singular determinant identity `det(3S - I) = 27F - 9E + 2`, the sharp cubic feasible envelope `max(0, 1 - 3r^2 - 2r^3) <= 27F <= 1 - 3r^2 + 2r^3` (`r = sqrt(1 - 3E)`), and a pure-`Init` Lean 4 formalization of the exact polynomial Gram identities!

## Strict Safety & Repo Hygiene Rules
- NEVER modify `[REDACTED_SECRET:unix_home_path]/Projects/continuum` directly! Create a clean temporary worktree off `origin/main` at `/tmp/continuum-pr-gram-envelope`:
  `git -C [REDACTED_SECRET:unix_home_path]/Projects/continuum fetch origin main && git -C [REDACTED_SECRET:unix_home_path]/Projects/continuum worktree add -b feat/trace-one-gram-moment-envelope /tmp/continuum-pr-gram-envelope origin/main`
- Inspect `Foundation-0/continuum`'s directory structure, `lakefile.lean`/`lakefile.toml`, `lean-toolchain`, existing Lean modules, and Python verifiers so our new files fit natively into the repo.
- Source mathematics: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/c3_maxwell_continuum/SOP27_WHY_PEEL_MAXWELL_CONTINUUM.md` (Sections 6-8) and `verify_cluster3_maxwell_continuum.py`.
- Deliverables to add:
  1. Clean, self-contained **Lean 4 formalization** (matching `continuum`'s Lean toolchain; pure-`Init` or using only `continuum`'s existing dependencies, `0 sorry`, clean axioms verified via `lake build` AND `leanchecker --fresh` if available!) proving:
     - For any `a, b, c` with `a + b + c = 1`, `E = ab + bc + ca`, `F = abc`:
       - `(3a - 1)(3b - 1)(3c - 1) = 27F - 9E + 2` (exact trace-one determinant identity!)
       - `E <= 1/3` via `1 - 3E = ((a-b)^2 + (b-c)^2 + (c-a)^2)/2 >= 0`
       - Exact cubic discriminant factorization & sharp envelope bounds:
         `(27F - (1 - 3r^2))^2 <= 4 r^6` when `r^2 = 1 - 3E` (i.e., `27F <= 1 - 3r^2 + 2r^3` and `27F >= 1 - 3r^2 - 2r^3`, equivalently the nonnegativity of the cubic discriminant `(a-b)^2(b-c)^2(c-a)^2 >= 0`!)
       - Equality characterization on the two double-eigenvalue branches (`a = b`).
  2. Clean, self-contained report (`README.md` / `REPORT.md`) and exact 3-mode R4 verifier (`verify_trace_one_gram_envelope.py`) covering the sharp envelope, singular segment `2/9 <= E <= 1/3`, and electrostatic Hessian crossover (`det(3S - I) = 0`), with negative tamper controls.
- Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py` on all added/edited files -> `ok=True` (`dash=0`, `home=[]`, `id=[]`, `priv=[]`). Verify zero `__pycache__`.
- Commit cleanly, push branch `feat/trace-one-gram-moment-envelope` to `origin`, open a clean `apros`-audited PR on `Foundation-0/continuum` via `gh pr create`, and remove the temporary worktree cleanly.
- Write a `<=20` line receipt to `RECEIPT_PR_CONTINUUM.md` in the current working directory with PR URL, commit SHA, Lean build/axiom output, R4 stdout SHA-256, and hygiene status.
