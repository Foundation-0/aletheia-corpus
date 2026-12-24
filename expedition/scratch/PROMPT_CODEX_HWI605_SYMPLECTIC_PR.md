You are a formal-methods and classical-mechanics engineer shipping a self-contained Pure-`Init` Lean `v4.36.0` (`[]` axioms) + exact-rational Python study to `Foundation-0/continuum` (working directory is already cloned on branch `feat/anisotropic-symplectic-friction`).

### Strict Hygiene & Build Constraints
- ZERO internal project IDs (`HWI-*`, `LPI-*`, `EXP-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`) anywhere in code, comments, Lean docstrings, README, or commit messages.
- ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/vendor/model names, ZERO `Co-Authored-By` trailers.
- Pure-`Init` Lean `v4.36.0` ONLY (`lean-toolchain` = `leanprover/lean4:v4.36.0`, NO Mathlib!). Every public theorem MUST report empty axioms `[]` under `#print axioms`.
- ALWAYS acquire `flock /tmp/lean_build.lock` around `lake build` and `lake env "$HOME/.local/bin/leanchecker" --fresh ...` (NO `-j 1` flag!).
- Pure Python stdlib ONLY (`fractions.Fraction`, `json`, `hashlib`, `math` — ZERO floats, ZERO bare `assert` statements).
- Reference verified Stage-1 oracle on disk (read-only inspiration; do NOT copy any internal IDs from filenames or comments): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi605_anisotropic_friction_elastic/verify_hwi605_anisotropic_friction.py`.

### Study Directory & Mathematical Architecture
Create `studies/anisotropic-symplectic-friction/` containing:
1. `lean-toolchain` (`leanprover/lean4:v4.36.0`), `lakefile.toml`, `.gitignore` (`.lake/`), `AnisotropicSymplectic.lean` root import, and modular Pure-`Init` Lean files under `AnisotropicSymplectic/`:
   - `AnisotropicSymplectic/Rational.lean` (or exact cleared-denominator `Int` arithmetic helpers — clean, fast compilation, zero warnings).
   - `AnisotropicSymplectic/DirectionalFriction.lean`:
     * Formalize the 2-step discrete heavy-ball / directional-damping recurrence $x_{n+1} = (1 - \alpha \lambda + \beta) x_n - \beta x_{n-1}$ via its $2 \times 2$ companion matrix $M(\alpha, \lambda, \beta)$ and exact characteristic polynomial $P(z) = z^2 - (1 - \alpha \lambda + \beta) z + \beta$.
     * Prove the exact Jury stability criteria ($P(1) > 0$, $P(-1) > 0$, $|\beta| < 1$) and determinant identity $\det M = \beta$.
     * Prove **Exact Transverse Deadbeat Annihilation**: when $\alpha \lambda_\perp = 1$ and $\beta_\perp = 0$, $M(1/\lambda_\perp, \lambda_\perp, 0)$ is nilpotent (annihilates the state in 1 step: $x_{n+1} = 0$ for all $x_n, x_{n-1}$!).
     * Prove **Strict Anisotropic Dominance Over All Isotropic Schedules**: for mixed-curvature spectrum ($\lambda_\parallel \neq \lambda_\perp > 0$) with an isotropic scalar momentum $\beta$, prove that NO single isotropic $\beta$ simultaneously achieves zero transverse memory ($\beta = 0$) and optimal longitudinal critical damping ($\beta = (1 - \sqrt{\cdot})^2 > 0$, or exact rational witness family where $\max(|\mu_\parallel(\beta)|, |\mu_\perp(\beta)|)$ has a strict positive lower bound across ALL $\beta \in \mathbb{Q}$ while the anisotropic diagonal pair $(\beta_\parallel^*, 0)$ achieves strictly smaller spectral radius / norm contraction!).
     * Prove **Honest Scope Boundaries**: (a) when $\lambda_\parallel = \lambda_\perp$ (isotropic curvature), the anisotropic advantage vanishes; (b) when the curvature tensor is rotated by an orthogonal matrix $Q$ with off-diagonal coupling ($K_{12} \neq 0$), coordinate-axis diagonal friction fails to decouple the modes unless transformed as $Q^\top D Q$.
   - `AnisotropicSymplectic/StormerVerlet.lean`:
     * Formalize exact discrete symplectic integrators on the harmonic/quadratic elastic oscillator ($H(q, p) = \frac{1}{2} p^2 + \frac{1}{2} \omega^2 q^2$) using exact integer/rational cleared-denominator algebra:
       - **Störmer–Verlet (Velocity Verlet / Leapfrog)** step $\Phi_h(q, p)$:
         $p_{1/2} = p - \frac{h}{2}\omega^2 q$, $q' = q + h p_{1/2}$, $p' = p_{1/2} - \frac{h}{2}\omega^2 q'$.
       - Prove **Exact Symplectic Area Preservation**: $\det D\Phi_h = 1$ for ALL $h, \omega$.
       - Prove **Exact Time-Reversibility**: $R(\Phi_h(R(\Phi_h(q, p)))) = (q, p)$ where $R(q, p) = (q, -p)$, for ALL $q, p, h, \omega$.
       - Prove **Exact Shadow Hamiltonian Conservation (Zero Drift for All $n \in \mathbb{N}$!)**: define the exact modified shadow energy $\tilde{H}_h(q, p) = p^2 + \omega^2 (1 - \frac{h^2\omega^2}{4}) q^2$ (scaled by 2 to clear fractions, or cleared denominator $4 p^2 + \omega^2(4 - h^2\omega^2) q^2$). Prove $\tilde{H}_h(\Phi_h(q, p)) = \tilde{H}_h(q, p)$ identically as a universal polynomial identity, and by induction $\tilde{H}_h(\Phi_h^n(q, p)) = \tilde{H}_h(q, p)$ for ALL $n : \mathrm{Nat}$!
       - Prove **Stability Cutoff Sharpness ($h \omega < 2$)**: prove $\tilde{H}_h(q, p) > 0$ for $(q, p) \neq (0, 0)$ iff $h^2 \omega^2 < 4$, and at $h \omega = 2$ the shadow stiffness vanishes identically (exact stability boundary!).
       - Prove **Exact Separation from Explicit & Implicit Euler**:
         * Explicit Euler $E_{\mathrm{exp}}(q', p') = (1 + h^2\omega^2) E(q, p) > E(q, p)$ (monotone exponential energy blowup for all nonzero $h, \omega, (q,p)$!).
         * Implicit Euler $(1 + h^2\omega^2) E_{\mathrm{imp}}(q', p') = E(q, p) < E(q, p)$ (monotone artificial dissipation!).
   - `AnisotropicSymplectic/VerifyAxioms.lean`: `#print axioms` on EVERY public theorem across all modules (`0` nonempty axiom sets!).
   Target ~75–110 crisp, universal, zero-warning theorems (avoid slow huge `decide` calls so the entire `lake build` finishes well within ~40s!).
2. `verify_anisotropic_symplectic.py` — Clean, self-contained pure-stdlib exact-$\mathbb{Z}/\mathbb{Q}$ verifier (adapted cleanly with zero internal IDs and zero host paths), generating `ANISOTROPIC_SYMPLECTIC_CERT.json` with deterministic `cert_sha256`. Pass 3x parity (`-I -B`, `-I -O -B`, `-I -B -W error`).
3. `README.md` — Crisp, technical, plain mathematical prose (no hype, no internal IDs, no model names) explaining theorems, exact formulas, honest boundaries, and reproduction commands.
4. `SHA256SUMS` — Covering all tracked files (excluding `.lake/` and `SHA256SUMS` itself); verify `sha256sum -c SHA256SUMS`.

### Build, Verify, Commit, Push & PR
1. Run locked Lean build & kernel check:
   `flock /tmp/lean_build.lock bash -c 'lake build AnisotropicSymplectic AnisotropicSymplectic.VerifyAxioms && lake env "$HOME/.local/bin/leanchecker" --fresh AnisotropicSymplectic && lake env "$HOME/.local/bin/leanchecker" --fresh AnisotropicSymplectic.VerifyAxioms'`
2. Verify `AXIOMS_NONEMPTY=0`, `PY_3X_PARITY=PASS`, `SHA256SUMS=PASS`, and:
   `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check "$HOME/.cache/aletheia-work/continuum_hwi605_symplectic_friction/studies/anisotropic-symplectic-friction" --safety-scan`
3. Commit cleanly on `feat/anisotropic-symplectic-friction` (do NOT track `.lake/`), push with `git push -q -u origin feat/anisotropic-symplectic-friction`, and open a clean PR on `Foundation-0/continuum` with `gh pr create --repo Foundation-0/continuum --base main --head feat/anisotropic-symplectic-friction --title "..." --body-file - <<'EOF'`.
4. Write a compact key=value receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi605_anisotropic_symplectic_pr_receipt.txt`:
   - `PR_URL=<url>`
   - `COMMIT_SHA=<sha>`
   - `THEOREM_COUNT=<int>`
   - `AXIOMS_NONEMPTY=0`
   - `LEANCHECKER_FRESH=RC0`
   - `PY_CHECKS=<int>`
   - `PY_FAILURES=0`
   - `CERT_SHA256=<hex>`
   - `PY_3X_PARITY=PASS`
   - `SHA256SUMS=PASS`
   - `AUDIT_CHECK=PASS`
