Frontier `K-12` orthogonal Pure-`Init` Lean `v4.36.0` (`[]` axioms, ZERO Mathlib) formalization + `V0` 1-Pass Direct PR to `Foundation-0/continuum`: **`U-E2-PHYS` — `HermitianDescartesAbstain.lean` (Exact $\mathbb{Q}[i]$ Faddeev–LeVerrier Abstaining Oracle, Kuramoto 4-Cycle, Orbital $45^\circ$, `EP2` Jordan Defect & $O(3)$ Chirality Obstruction)**.

### Strict Rules & Hygiene (`V0` Mechanical Gate)
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first — write `README.md` and the PR description in crisp `apros` prose.
- **ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `unsafe`, ZERO `partial`, ZERO axioms in `#print axioms` (`[]` ONLY — pure `Init` Lean `v4.36.0`!).**
- **ZERO internal tracking IDs** (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `U-E2-*`, `E2-W1`), **ZERO `/home/` host paths**, and **ZERO AI/model/CLI names** in ANY committed file or PR body!
- Wrap `lake build` and `lake env "$HOME/.local/bin/leanchecker" --fresh` under `flock /tmp/lean_build.lock` (do NOT pass `-j 1` on Lean `v4.36.0`).

### Primary Reference to Read Briefly (`T^0`)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math_to_math_convergence_weave/WHY_PEEL_EMERGENCES.md` and `probe_emergences.py` (Section `E2`: exact $\mathbb{Q}[i]$ FL abstaining oracle, Wilkinson cliff, Kuramoto 4-cycle `-3/29273397577908224`, Orbital $45^\circ$ at $\delta = 2^{-54}$ `e_3 = 1/450359962737049600`, 3-charge Hessian, PT-Krein / `EP2`, walls `broken PT Descartes disc = -12 < 0` and `$O(3)$ chirality blindness det X_± = ±6`).
2. Copy exact pure-`Init` Lean `v4.36.0` `lean-toolchain` and `lakefile.toml` pattern from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/`.

### Exact Procedure (`<=330s`)
1. Clone `https://github.com/Foundation-0/continuum.git` into `/var/tmp/continuum_u_e2_phys` (inspect existing directory layout & open PRs briefly via `gh pr list --repo Foundation-0/continuum --state open --limit 10` so we don't collide with any open branch/folder!).
2. Create clean branch `feat/hermitian-descartes-abstain-lean` and add a clean subfolder (e.g. `hermitian-descartes-abstain/` matching repo layout) with:
   - `lean-toolchain`, `lakefile.toml`, `HermitianDescartesAbstain.lean` proving (`#print axioms` strictly `[]`!):
     1. Exact integer/Gaussian-integer (`Int × Int`) $2\times 2$ and $3\times 3$ Hermitian trace, elementary symmetric invariants $e_1, e_2, e_3$, and Faddeev–LeVerrier characteristic polynomial coefficients.
     2. **Abstaining Sign-Change / Descartes Certificate (`HermitianDescartesAbstain`):** When `det ≠ 0` (nonzero scaled integer determinant), prove strict sign-stability certificate (exact positive-definite vs indefinite classification via $e_1, e_2, e_3$ / Sylvester minors), and explicit `ABSTAIN` constructor when `det = 0` or discriminant `< 0`.
     3. **Concrete Exact Witnesses (`[]` axioms):**
        - Exact Kuramoto 4-cycle integer-scaled determinant witness (`-3` numerator / exact negative determinant sign),
        - Exact Orbital $45^\circ$ $\delta = 2^{-54}$ positive-definiteness witness (`e_3 > 0`, exact integer identity),
        - Exact **`EP2` Jordan Defect / Exceptional Point** witness (`[[0, 1], [0, 0]]` or PT-symmetric `[[i, 1], [1, -i]]`: zero trace, zero det, nilpotent square `M² = 0`, non-diagonalizable obstruction!),
        - Exact **Broken-PT Descartes Failure Wall** (real characteristic polynomial with `disc = -12 < 0` having non-real conjugate roots where naive Descartes sign rule misclassifies stability!),
        - Exact **$O(3)$ Chirality Blindness Obstruction** (`X_+` vs `X_-` with identical Gram matrices `X_+ X_+ᵀ = X_- X_-ᵀ` yet opposite orientation `det X_+ = +6`, `det X_- = -6`!).
   - Clean zero-dependency Python exact-$\mathbb{Q}[i]$ verifier `verify_abstain.py` (`0` bare asserts, `3× -I` PASS in `<2s`).
   - Crisp `apros` `README.md`.
3. Run deterministic `V0` mechanical gates:
   - `flock /tmp/lean_build.lock lake build`
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh HermitianDescartesAbstain`
   - `3× -I` parity on `verify_abstain.py` (`-I -B`, `-I -O -B`, `-I -B -W error`)
   - `$HOME/.local/bin/aletheia audit-check --safety-scan` on EVERY staged file (`PASS`, `0` leaks/paths/internal IDs).
4. Commit cleanly, push `feat/hermitian-descartes-abstain-lean` to `origin` (`Foundation-0/continuum`), and open a live PR on `Foundation-0/continuum` (`apros` title & body, theorem count, `[]` axioms, `leanchecker --fresh RC=0`, `verify_abstain.py` SHA-256).
5. Write a `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e2_phys_pr_receipt.txt` with Live PR URL, Commit SHA, Theorem count, `#print axioms` (`[]`), `leanchecker --fresh` RC, `3× -I` status, and `audit-check` status.
