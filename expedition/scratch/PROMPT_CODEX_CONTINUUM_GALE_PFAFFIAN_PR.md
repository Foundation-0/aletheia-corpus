Build, verify, and ship a Pure-`Init` Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-$\mathbb{Z}/\mathbb{Q}$ study in `Foundation-0/continuum` formalizing the **Gale Duality, Tight-Frame Spectral Optimality, and Dim-4 Pfaffian–Plücker Algebraic Core** (closing the unformalized algebraic cores noted in `mgpai22/math` `gori-two/REVIEW.md` and `gori-seven/REVIEW.md` via the unified exterior-power operator $\Lambda^k$):

Study path: `studies/gale-tight-frame-pfaffian-plucker`
Target repo: `Foundation-0/continuum`
Branch name: `feat/gale-tight-frame-pfaffian-plucker-lean`
Worktree CWD: `$HOME/.cache/aletheia-work/continuum_gale_pfaffian`

Primary certified reference inputs (read FIRST; ZERO internal IDs or host paths in the repo!):
1. `$HOME/Projects/expedition/scratch/mgpai22_gori_tomography/verify_gori_tomography.py` (`CERT_SHA256=73e8dc56187d753d3a1cc03dc8df27f6aaa51d16ba3bfb7c37f6e2238bac1d27`).
2. `$HOME/Projects/expedition/scratch/mgpai22_gori_tomography_receipt.txt`.
3. `$HOME/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/{gori-two,gori-seven}/{REVIEW.md,GoriTwo.lean,GoriSeven.lean}`.
4. Existing `studies/` sibling layout and CI workflows in `Foundation-0/continuum` (check ALL workflow triggers/scripts so CI passes 100%!).

Mathematical & Formalization Scope (ALL Pure-`Init`, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`, ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound` — EVERY theorem `#print axioms` MUST report `[]`!):
1. **Gale Duality & Complementary-Minor Identity (`gori-two` Algebraic Core):**
   - Exact orthogonality $V^\top G = 0$ and complementary-minor proportionality (Hodge duality $\Lambda^d A \sim \Lambda^2 G$ for concrete dimensions and exact rational/integer matrix families) + signed-permutation ordering preservation!
2. **Tight-Frame Spectral Optimality (`gori-two` Thm 2 Core):**
   - Exact algebraic Welch / Cauchy–Schwarz frame bound over exact ordered rings (`Int`/`Rat`):
     $$d \cdot \operatorname{tr}(G^2) \ge (\operatorname{tr} G)^2$$
     for symmetric Gram/frame operators $G = V^\top V$ (and equivalently $d \cdot \operatorname{tr}((VV^\top)^2) \ge (\operatorname{tr}(VV^\top))^2$), proved via exact sum-of-squares decomposition of $\|d \cdot F - (\operatorname{tr} F) I_d\|_F^2 \ge 0$, WITH **exact equality characterization** (`iff` tight frame $d \cdot F = (\operatorname{tr} F) I_d$) AND explicit non-tight strict-gap counterexample!
3. **Skew-Symmetric Pfaffian Identity & Grassmann–Plücker Quadratic Relations (`gori-seven` Algebraic Core):**
   - Exact $4\times 4$ skew-symmetric Pfaffian theorem for ALL integer/rational matrices:
     $$\det(A) = \operatorname{Pf}(A)^2, \qquad \operatorname{Pf}(A) = a_{01}a_{23} - a_{02}a_{13} + a_{03}a_{12}$$
     (plus exact $2\times 2$ and $6\times 6$ Pfaffian identities / concrete witnesses!).
   - Exact **Grassmann–Plücker 3-term quadratic relation** on $\operatorname{Gr}(2,4)$ (universal for ALL $2\times 4$ matrices over `Int`/`Rat`!):
     $$p_{01}p_{23} - p_{02}p_{13} + p_{03}p_{12} = 0$$
     AND exact Plücker 3-term relation on $\operatorname{Gr}(4,7)$ + `gori-seven` sign-forcing `exclude()` law + explicit non-decomposable bivector obstruction witness (where $p_{01}p_{23} - p_{02}p_{13} + p_{03}p_{12} \neq 0$)!
4. **Standalone Exact Python Verifier (`verify_gale_tight_frame_pfaffian_plucker.py`):**
   - ZERO bare `assert`s, ZERO floats, deterministic JSON cert `GALE_TIGHT_FRAME_PFAFFIAN_PLUCKER_CERT.json` + `SHA256SUMS`, `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` failures.
5. **Verification, Hygiene & Shipping:**
   - `flock /tmp/lean_build.lock lake build` (`v4.36.0`, NO `-j 1`, zero warnings).
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootMod>` -> `RC=0`.
   - EVERY theorem `#print axioms` MUST report `[]`.
   - Run `$HOME/.local/bin/aletheia audit-check studies/gale-tight-frame-pfaffian-plucker` -> MUST `PASS`.
   - `README.md` and PR description in Raz's direct technical voice (author **Ahraz Arifuddin**, citing `mgpai22/math` `gori-two` & `gori-seven`, ZERO internal IDs, ZERO host paths, ZERO AI/vendor mentions, ZERO `Co-Authored-By`).
   - Commit on branch `feat/gale-tight-frame-pfaffian-plucker-lean`, push (`git push -q -u origin feat/gale-tight-frame-pfaffian-plucker-lean`), open PR on `Foundation-0/continuum` with `gh pr create --body-file - <<'EOF'`.
6. **Write Receipt:**
   Write concise `<=15` line receipt to `$HOME/Projects/expedition/scratch/continuum_gale_pfaffian_pr_receipt.txt`:
   - `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=... (all [])`, `AXIOMS_NONEMPTY=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
