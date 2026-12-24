Build, verify, and ship a clean, self-contained Pure-Init Lean 4 (v4.36.0) + exact-Z/Q Python certification PR on `Foundation-0/verge` proving **Minimal-Dimension (`n = 4`) Persistent Failure of Quartic SOS Exactness and Exact Degree-4 Spherical Lasserre Gap on S^3**.

### Strict Engineering & Hygiene Rules
1. Clone `Foundation-0/verge` into `/tmp/verge_quartic_sos` (fresh clone from `main`), inspect existing directory/Lean conventions, and create branch `feat/quartic-sos-persistent-gap`.
2. **Pure-Init Lean 4 (`v4.36.0`, NO Mathlib!)**:
   - Check `verge`'s existing Lean toolchain/layout (if `lean/` exists, follow its convention; otherwise place under `studies/quartic_sos_persistent_gap/` with a self-contained `lean/` package pinned to `leanprover/lean4:v4.36.0`).
   - ZERO `sorry`, ZERO `axiom`, ZERO custom axioms — `#print axioms` MUST report `[]` (empty — NOT even `propext`, `Classical.choice`, or `Quot.sound`!) for EVERY theorem!
   - Wrap EVERY `lake build` and `lake env "$HOME/.local/bin/leanchecker" --fresh <Mod>` inside `flock /tmp/lean_build.lock ...` (NEVER pass `-j 1` to `leanchecker` on `v4.36.0`).
   - ZERO compiler warnings!
3. **Zero-Shared-Code Exact-Z/Q Python Verifier**:
   - Pure Python stdlib ONLY (`int`, `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`). ZERO floating-point arithmetic anywhere, ZERO third-party imports, ZERO bare `assert`s (use explicit `check(cond, label)` counting `total` and `failures`).
   - MUST pass 3x parity identically: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with `failures=0` and bit-identical `QUARTIC_SOS_GAP_CERT.json` (sorted keys, exact rational strings/ints, zero timestamps).
   - Also write exact matching files into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/quartic_sos_persistent_gap/` (for local audit).
4. **External Writing (`apros` / Law 4 / Hygiene)**:
   - Direct, concise mathematical prose (author: Ahraz Arifuddin).
   - ZERO internal tracking IDs (`Rank *`, `EXP-*`, `SOP-*`, `P662`, `LPI-*`, `AUDIT-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO AI/vendor/CLI names or `Co-Authored-By` trailers anywhere in code, docs, commits, or PR body!
   - Generate `SHA256SUMS` covering all study deliverables and verify `sha256sum -c SHA256SUMS` PASS.
   - Run `$HOME/.local/bin/aletheia audit-check <study_dir>` (PASS, 0 leaks).

### Mathematical Pillars to Prove & Certify (BOTH Lean `[]`-Axiom AND Python `3x -I`)

#### Pillar 1 — Universal Zero-Sqrt Non-Negativity of Choi-Lam `Q_CL` & Strict Positivity of `Q_eps`
- Define the Choi-Lam quaternary quartic:
  `Q_CL(w, x, y, z) = w^4 + x^2*y^2 + y^2*z^2 + z^2*x^2 - 4*w*x*y*z`
  and `S_2(w, x, y, z) = w^2 + x^2 + y^2 + z^2`.
- Prove universally in Pure-Init Lean (`∀ w x y z : Int`, with zero `sorry` and `[]` axioms!):
  1. Exact zero-sqrt algebraic identity:
     `(w^2 - |x|*|y|)^2 + z^2*(|y| - |x|)^2 + 2*|x|*|y|*(|w| - |z|)^2 = w^4 + x^2*y^2 + y^2*z^2 + z^2*x^2 - 4*|w|*|x|*|y|*|z|`.
  2. Universal non-negativity: `0 ≤ Q_CL(w, x, y, z)` for all integers `(w, x, y, z)` (hence all rationals by homogeneity!).
  3. Exact zero locus witnesses on the scaled sphere `(±1, ±1, ±1, ±1)` with `wxyz > 0` (`Q_CL = 0`) and strict positivity `Q_CL(w, x, y, z) + eps * S_2^2 ≥ eps * S_2^2 > 0` for any nonzero tuple when `eps > 0` (cleared denominators over `Int`).

#### Pillar 2 — Exact Strictly PD `10x10` Moment Matrix `M_2(L) > 0` Certifying Persistent Failure of Quartic SOS (`Q_eps ∉ Σ_{4,4}`)
- Order the 10 degree-2 monomials `[w^2, x^2, y^2, z^2, wx, wy, wz, xy, xz, yz]`.
- Construct an EXPLICIT exact rational (cleared to integers for Lean!) symmetric `10x10` moment matrix `M_2(L)` satisfying all Hankel/moment compatibility relations (`L(w^2*x^2) = L((wx)^2)`, `L(w*x*y*z) = L((wx)*(yz)) = L((wy)*(xz)) = L((wz)*(xy))`, etc.) parameterized cleanly (e.g. `L(w^4)=a, L(x^4)=L(y^4)=L(z^4)=b, L(w^2x^2)=L(w^2y^2)=L(w^2z^2)=c, L(x^2y^2)=L(y^2z^2)=L(z^2x^2)=d, L(wxyz)=e`, all odd-degree-in-any-variable moments `0`, or optimize over rationals to maximize `-L(Q_CL) / L(S_2^2)`!).
  - Note: `(a=1, d=1, c=4, b=47, e=19/10)` already gives `M_2(L) > 0` strictly PD and `-L(Q_CL)/L(S_2^2) > 1/50`; search over small exact rationals to get a sharp, clean tuple (with small cleared integer denominators!) and report the exact certified threshold `eps_cert` (e.g. `1/50` or sharper!).
- Prove universally in Pure-Init Lean (`[]` axioms!):
  1. Exact **cleared `LDL^T` quadratic-form identity** for ALL `10`-tuples `v : Int^10`:
     `D_scale * (v^T * M_2(L) * v) = ∑_{i=1}^{10} p_i * (L_i(v))^2` with ALL `p_i > 0` explicitly positive integers!
  2. Immediate corollary (`∀ v : Int^10`): `0 ≤ v^T * M_2(L) * v`, and `v^T * M_2(L) * v = 0 ↔ v = 0` (strict positive definiteness!).
  3. Therefore for EVERY finite sum of squares of quadratic forms `σ = ∑_k q_k^2`, `L(σ) = ∑_k c(q_k)^T M_2(L) c(q_k) ≥ 0` (prove the general `List` SOS lemma `L(σ) ≥ 0` in Pure-Init Lean!).
  4. Direct evaluation: `L(Q_CL) < 0` AND `L(Q_CL + eps_cert * S_2^2) < 0`, proving universally that **`Q_CL + eps_cert * S_2^2` CANNOT be written as ANY finite sum of squares of quadratic forms** — persistent failure of quartic SOS exactness in Hilbert's minimal dimension `n = 4`!

#### Pillar 3 — Universal Homogenization-to-Sphere Lifting Theorem (`S^3`) & Exact Degree-4 Lasserre Gap
- For ANY degree-4 homogeneous moment functional `L` with `L(S_2^2) > 0`, define the spherical lift `L_sph` (cleared by `N = L(S_2^2)`):
  - `L_sph(m_4) = L(m_4)` (degree 4), `L_sph(m_2) = L(S_2 * m_2)` (degree 2), `L_sph(1) = L(S_2^2)` (degree 0).
- Prove universally in Pure-Init Lean (`[]` axioms!):
  1. **Exact Spherical Ideal Annihilation** for ALL degree-≤2 polynomials `q(w,x,y,z)` (universal over arbitrary integer coefficients of `1` and the 10 degree-2 monomials):
     `L_sph((1 - S_2) * q) = 0` IDENTICALLY!
  2. **Exact Augmented `11x11` Spherical Moment PSD Identity** on `[1, w^2, x^2, y^2, z^2, wx, wy, wz, xy, xz, yz]`:
     For EVERY `11`-tuple `(u_0, v_1..v_10)`, show that shifting `(v_1..v_4) -> (v_1 + u_0, v_2 + u_0, v_3 + u_0, v_4 + u_0)` maps the `11x11` quadratic form IDENTICALLY to the `10x10` quadratic form `v'^T M_2(L) v' ≥ 0`!! (Wait — CHECK THAT: since `L_sph(1 * m_2) = L_sph(S_2 * m_2) = L(S_2 * m_2)` and `L_sph(1 * 1) = L(S_2^2)`, substituting `1 -> w^2+x^2+y^2+z^2` collapses ANY `u_0 + q_2` to `q_2 + u_0 S_2`, whose `10x10` quadratic form IS `M_2(L)`! That proves `11x11` PSD with exact 1D nullspace `e_0 - e_1 - e_2 - e_3 - e_4` in ONE universal algebraic theorem!!)
  3. **Strict Degree-4 Lasserre Relaxation Gap Theorem on `S^3`**:
     If `Q_CL - gamma = σ + (1 - S_2) * q` where `σ` is ANY finite sum of squares of degree-≤2 polynomials and `q` has degree ≤2, then `gamma * L(S_2^2) ≤ L(Q_CL) < 0`, so `gamma < 0 = min_{S^3} Q_CL`!

#### Pillar 4 — Exact Hilbert `n = 3` Contrast, Reznick Degree-6 Multiplier `S_2 * Q_CL` Analysis, & Negative Controls
- Prove universally in Pure-Init Lean (`[]` axioms!):
  1. **Hilbert `n = 3` ternary slices ARE exact SOS**:
     - `Q_CL(w, x, y, 0) = (w^2)^2 + (x*y)^2`,
     - `Q_CL(x, x, y, z) = (x^2 - y*z)^2 + (x*(y - z))^2`,
     - `Q_CL(w, x, y, y) = (w^2 - y^2)^2 + 2*(w*y - x*y)^2 + ...`? Check `w^4 + 2x^2y^2 + y^4 - 4wxy^2 = (w^2 - y^2)^2 + 2y^2(w - x)^2`!! CHECK: `w^4 - 2w^2y^2 + y^4 + 2y^2w^2 - 4xy^2w + 2x^2y^2 = w^4 + 2x^2y^2 + y^4 - 4wxy^2`! YES!!
  2. **Reznick Degree-6 Multiplier `S_2 * Q_CL`**:
     - Test algebraically in Python whether `S_2 * Q_CL` admits an exact rational degree-6 SOS decomposition in `Σ_{4,6}`! (Hint: check explicit monomial-grouped identities like `(w^2+x^2+y^2+z^2)(w^4+x^2y^2+y^2z^2+z^2x^2-4wxyz)`: notice `w^2*Q_CL = w^2(w^4+x^2y^2+y^2z^2+z^2x^2-4wxyz) = w^2(w^2-xy)^2?` No, check `w^4*x^2 + w^4*y^2 + w^4*z^2` vs `-4w^3xyz` etc., or solve the exact Gram system over `Q`! If `S_2 * Q_CL ∈ Σ_{4,6}` with an explicit exact rational SOS identity, formalize that exact identity in Pure-Init Lean! If `S_2 * Q_CL ∉ Σ_{4,6}`, prove the exact degree-6 separating moment functional in Lean/Python — strictly honest Law-4 reporting!)
  3. **Cubic Contrast on `S^2` (`xyz`)**: Compute exact rational degree-4 Lasserre lower bound on `min_{S^2} xyz` vs true minimum `-1/(3*sqrt(3))` (squared exact check `27 * gamma^2 = 1` vs gap), honestly documenting whether `S^2` degree-4 Lasserre is tight or gapped on `xyz`.
  4. **Negative Controls & Tamper Rejection** (in Python): Perturbed invalid moment matrix fails `LDL^T` positivity (`fail_count > 0`); sign-flipped `Q_CL` fails positivity witness; tampered JSON/SHA256SUMS fails integrity check.

### Shipping Steps
1. Verify `lake build` (`RC=0`, `0` warnings) + `lake env "$HOME/.local/bin/leanchecker" --fresh <Mod>` (`RC=0`) + `#print axioms` `[]` for EVERY theorem (all under `flock /tmp/lean_build.lock`).
2. Verify Python `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) all `failures=0` and bit-identical JSON.
3. Verify `sha256sum -c SHA256SUMS` PASS and `$HOME/.local/bin/aletheia audit-check <study_dir>` PASS.
4. Commit cleanly (NO AI trailers!), push `feat/quartic-sos-persistent-gap` to `Foundation-0/verge`, and open the PR via `gh pr create` (clear `apros` prose, zero internal IDs/AI mentions).
5. Write a concise receipt (`<=25` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/quartic_sos_verge_lean_pr_receipt.txt` containing: `PR_URL`, `COMMIT_SHA`, `LEAN_THEOREM_COUNT`, `AXIOMS`, `LEANCHECKER_RC`, `PY_3X_CHECKS`, `CERT_SHA256`, `EPS_CERT`, `S2_QCL_DEG6_VERDICT`, `AUDIT_CHECK`, and `SHA256SUMS_STATUS`.
