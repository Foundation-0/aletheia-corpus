Build, verify, and ship a Pure-`Init` Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-$\mathbb{Z}/\mathbb{Q}$ study in `Foundation-0/point-charges` formalizing the Maxwell 5-equal-charge trigonal-bipyramid ($D_{3h}$) **`18 > 16 = (5-1)^2`** equilibria certificate, exact Earnshaw harmonic trace ($\operatorname{tr} H(\Phi) = 0$) & origin saddle identity at $a = 28/25$, Miranda/Poincaré–Hopf orbit counting (`18` distinct pairwise-disjoint certified boxes), and matched-null separation at $a = 2$ (`6 < 16`)!

Study path: `studies/maxwell-five-charge-eighteen-equilibria`
Target repo: `Foundation-0/point-charges`
Branch name: `feat/maxwell-five-charge-eighteen-equilibria-lean`
Worktree CWD: `$HOME/.cache/aletheia-work/point_charges_maxwell5`

Primary certified reference inputs (read FIRST; ZERO internal IDs or host paths in the repo!):
1. `$HOME/Projects/expedition/scratch/p653_p654_optifab_maxwell5/verify_p653_p654.py` (`165/165` exact checks, `CERT_SHA256=85ef52ca4b53d43e194ee608c35050bbdd76beee502618f4e7cd1d0d772e8330`).
2. `$HOME/Projects/expedition/scratch/p653_p654_optifab_maxwell5/P653_P654_CERT.json` (`p654_maxwell5` section).
3. Existing repo layout, `lakefile.toml`/`lakefile.lean`, `studies/`, and `.github/workflows/` inside `Foundation-0/point-charges` (inspect FIRST — match the repo's exact conventions!).

Mathematical & Formalization Scope (ALL Pure-`Init`, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`, ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound` — EVERY theorem `#print axioms` MUST report `[]`!):
1. **Exact Earnshaw Harmonic Identity & Trigonal-Bipyramid Origin Hessian ($a = 28/25$):**
   - Formalize exact rational / integer arithmetic for the Coulomb Hessian $\partial_i \partial_j (r^{-1}) = \frac{3 x_i x_j - r^2 \delta_{ij}}{r^5}$ and prove the **universal Earnshaw trace identity**: for EVERY displacement $(x, y, z) \ne (0,0,0)$ with $r^2 = x^2 + y^2 + z^2$, the numerator of $\Delta(r^{-1})$ vanishes identically:
     $$(3x^2 - r^2) + (3y^2 - r^2) + (3z^2 - r^2) = 0,$$
     hence EVERY nondegenerate Coulomb equilibrium is strictly a saddle (never a local minimum or maximum)!
   - Prove the exact closed-form origin Hessian for the $D_{3h}$ five-equal-charge configuration ($q_1 = \dots = q_5 = 1$, three equatorial charges at unit circle $r = 1$, two axial charges at $(0, 0, \pm a)$):
     - $H_{xx}(0) = H_{yy}(0) = \frac{3}{2} - \frac{2}{a^3}$, $H_{zz}(0) = \frac{4}{a^3} - 3$ (or exact sign convention matching `verify_p653_p654.py`!).
     - At $a = 28/25$: exact rational values `origin_Juu = -839/10976`, `origin_Jvv = +839/5488`, exact trace `2 * (-839/10976) + 839/5488 = 0`, exact sign-flip threshold $a_c^3 = 4/3$ (`(28/25)^3 = 21952/15625 > 4/3 = 20833.33.../15625`, separating $a = 28/25$ from the $a_c = (4/3)^{1/3}$ pitchfork bifurcation!).
2. **Exact $D_{3h}$ Orbit Decomposition & Pairwise Disjointness of All `18` Certified Equilibrium Boxes (`18 > 16`):**
   - Formalize the exact rational isolating boxes from `verify_p653_p654.py` / `P653_P654_CERT.json` (plus exact $C_3 \times \mathbb{Z}_2$ orbit multiplicities summing strictly to `18`, and proving `18 > (5 - 1)^2 = 16`!).
   - Prove kernel-checked exact rational **pairwise disjointness** of all distinct isolating boxes AND exact **zero-avoidance** of all five charge locations $(1,0,0), (-1/2,\pm\sqrt{3}/2,0), (0,0,\pm 28/25)$ (via squared-distance strict lower bounds in exact $\mathbb{Z}/\mathbb{Q}$!).
   - Prove kernel-checked **exact rational boundary sign-change / Miranda interval inequalities** (using exact rational upper/lower square-root brackets $L^2 \le r^2 \le U^2$ with zero floats!) certifying opposite signs on opposite faces of the fundamental-domain boxes (axial $z_+$, equatorial, off-plane small, off-plane large) — AND verify the Poincaré–Hopf Morse-index sum matches the exact topological index for $5$ positive charges!
3. **Matched Null Separation ($a = 2$, `6 < 16`):**
   - Formally prove the exact origin Hessian sign and orbit count (`6 < 16`) for the matched null $a = 2$, proving the `a = 28/25` vs `a = 2` bifurcation gap (`18 - 6 = 12` extra equilibria!).
4. **Standalone Exact Python Verifier (`verify_maxwell_five_charge_18.py`):**
   - ZERO bare `assert`s, ZERO floats, deterministic JSON cert `MAXWELL_FIVE_CHARGE_18_CERT.json` + `SHA256SUMS`, `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` failures.
5. **Verification, Hygiene & Shipping:**
   - `flock /tmp/lean_build.lock lake build` (`v4.36.0`, NO `-j 1`, zero warnings).
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootMod>` -> `RC=0`.
   - EVERY theorem `#print axioms` MUST report `[]`.
   - Run `$HOME/.local/bin/aletheia audit-check studies/maxwell-five-charge-eighteen-equilibria` -> MUST `PASS`.
   - `README.md` and PR description in Raz's direct technical voice (author **Ahraz Arifuddin**, ZERO internal IDs, ZERO host paths, ZERO AI/vendor mentions, ZERO `Co-Authored-By`).
   - Commit on branch `feat/maxwell-five-charge-eighteen-equilibria-lean`, push (`git push -q -u origin feat/maxwell-five-charge-eighteen-equilibria-lean`), open PR on `Foundation-0/point-charges` using `gh pr create --body-file - <<'EOF'`.
6. **Write Receipt:**
   Write concise `<=15` line receipt to `$HOME/Projects/expedition/scratch/point_charges_maxwell5_pr_receipt.txt`:
   - `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=... (all [])`, `AXIOMS_NONEMPTY=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
