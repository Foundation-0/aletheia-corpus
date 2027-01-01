# Swarm AP Brief — `lean-arnold-casimir` (`LPI-495 U-3`: Pure-`Init` Lean 4.37.1 Formalization `ArnoldCasimirDss.lean`)

## Mission
Formalize the exact algebraic core of **Arnold's Energy–Casimir Second-Variation Sylvester-Inertia & Dissipation-Fiber Stability/Instability Theorem** in standalone, pure-`Init` Lean 4.37.1 (`lean_casimir/ArnoldCasimirDss.lean`)!

## Hard Safety & Verification Gates
- **PERMANENT BAN:** NEVER run `leanchecker --help` or `leanchecker -h`.
- Wrap EVERY `lean` / `leanchecker` call in:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --timeout-seconds 300 --exec ...`
- Use ONLY `import Init`, zero `sorry`, zero `axiom`, zero `native_decide`, zero warnings (`lean -DwarningAsError=true`), and `leanchecker --fresh` `rc=0`!

## Concrete Binder-Quantified Theorems (`lean_casimir/ArnoldCasimirDss.lean`)
Over an exact rational ring `Q` (binder-quantified `∀`, ZERO concrete-only toy stubs!):
1. **Lie–Poisson / Skew-Symmetric Conservation Law:** For any skew-symmetric structure matrix $J^\top = -J$ and quadratic energy $H(x) = \frac{1}{2} x^\top A x$, prove $\langle \nabla H(x), J \nabla H(x) \rangle = 0$ (exact energy conservation along Hamiltonian flow) AND for any Casimir $C$ satisfying $J \nabla C(x) = 0$, prove $\langle \nabla C(x), J \nabla H(x) \rangle = 0$ (exact Casimir invariance)!
2. **Exact Congruence & Schur-Complement Sylvester Inertia Preservation:** For exact $2\times 2$, $3\times 3$, and $4\times 4$ symmetric block matrices over `Q`, prove exact $L D L^\top$ congruence preserves quadratic-form positivity ($x^\top M x > 0$ for all $x \ne 0$ iff all pivots $d_i > 0$!) and exact Schur-complement inertia additivity!
3. **Arnold Energy–Casimir Fiber Restriction Theorem:** Prove that restricting a quadratic form $x^\top H_\Phi x$ to a Casimir-tangent subspace $x = Z y$ ($D C \cdot Z = 0$) yields $y^\top (Z^\top H_\Phi Z) y$ strictly positive definite whenever $Z^\top H_\Phi Z$ admits a positive-pivot $L D L^\top$ factorization — EVEN WHEN the ambient unconstrained form $H_\Phi$ is indefinite (explicit universal family witness)!
4. **Dissipation-Fiber Preservation vs Gyroscopic Destabilization Theorem:** Prove exact Lyapunov decrease $\frac{d}{dt} V = -x^\top (D + D^\top) x \le 0$ when $H_\Phi|_{T\mathcal{O}_C} \succ 0$ and $D \succeq 0$ preserves the Casimir fiber, AND prove the exact algebraic Routh–Hurwitz sign-flip theorem for a $2\times 2$ gyroscopically stabilized indefinite system under infinitesimal damping $\nu > 0$ (formalizing the exact Krechetnikov–Marsden falsifier boundary!).
5. Verify `lean -DwarningAsError=true` AND `leanchecker --fresh` before posting `[done]`!
