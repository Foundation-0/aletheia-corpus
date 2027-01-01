# Arnold Casimir U3 audit

Verdict: **HOLD**

Second-pass clock: 2027-01-01T13:00Z. Both Python certificates were replaced and rechecked under three interpreter modes. The new interior-glide, high-k MHD, Hall-coefficient, De Gregorio, and CLM witnesses recompute in the R4 arithmetic. `lean_casimir/ArnoldCasimirDss.lean` is now sha256 `87e81a8c4622f656e629566cddfda60ae20af33982286c31592ab90f2d17616d` (729 lines, 82 theorems). Guarded `lean -DwarningAsError=true` on an isolated copy of that hash returns rc 1. `leanchecker --fresh` was not run. `leanchecker --help` and `leanchecker -h` were not run. The module still ends at `-- PART2 marker` and still does not contain the LDL, Schur, indefinite-fiber, or Routh-Hurwitz theorems named in its header.

This audit imports neither peer module. Inertia order everywhere below is `(n+, n0, n-)`.

## Deliverable hashes

| Path | SHA256 | Bytes |
| --- | --- | --- |
| `casimir/arnold_casimir_schur_engine.py` | `0a137456fd8d27ef587f0eca91564772b9fe30769c8a611fb8633fa67b9ac9f8` | 59149 |
| `casimir/dissipation_fiber_falsifier.py` | `1e43f30ba2a2785ea99630cbf0553106382c12798b1b2288645813f7d99b0848` | 63230 |
| `lean_casimir/verify_arnold_casimir_r4.py` | `ec7638253e2e86216c52b9d524e7df5efea587e2bb8471e9743345432ea3e85e` | 40328 |
| `lean_casimir/ArnoldCasimirDss.lean` | `87e81a8c4622f656e629566cddfda60ae20af33982286c31592ab90f2d17616d` | 24463 |

Previous locks, superseded by the rows above: Arnold file `293729ef10f9a268c8b6567fa397740185c402d3936c54ccc10242bfed01336e` (39-line card `9a823a115d35d2ab877ae810aacfea3f2208dd37b9e1132275b6f09aaa6cacfb`, stdout `4f360aeb334b59590effe10b6707e802520d1c6c44db7607957828ab4a2db30d`), then `9c00423e90670447fb10598006cb013bb0a62bd0be17ce7248aafbbe156a4130`. Dissipation file `ea9d21bfb1d49a54e0ec12d0dcdf151bcbf2d96337e702d74f22604d0228e500`. Lean file `6488eb2c2f19d1af23f770b636dd96e7f69e99a6b7e06223c6353ca705c5714f`.

Source AST on both peer engines and on the R4 verifier: 0 `ast.Assert` nodes, 0 float constants. The R4 verifier imports `ast`, `hashlib`, `sys`, `fractions.Fraction`, and `pathlib.Path` only.

## Peer runs, three modes each

Modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`. Each trio produced identical stdout.

Arnold engine, third pass, stdout SHA256 `a5eb10482c74969d377abf0713d3e9f25c77973c613e19e6d3f2aa2ac325925d` (11811 bytes). Count: 243 `PASS`, 0 `FAIL`, 49 lines beginning `THEOREM `, card SHA256 `022e92327f4b75d75b7123659748293c18253be75cbc802696b1b1b986e87ab8`. Closing line `ALL_ARNOLD_CASIMIR_U3_PASS`. Zero `glide_char` self-checks. The 39-line card and stdout `4f360aeb334b59590effe10b6707e802520d1c6c44db7607957828ab4a2db30d` belong to superseded file `293729ef`. On that file the posted count 38 was one short of `theorem_lines()`. The current file's posted count 49 matches the source list.

Dissipation falsifier stdout SHA256 `d0ad3ac411542126dcfecda46e806095b3473c8f6a442a61fbaea4c5e4552c3f` (17359 bytes). Count: 400 `PASS`, 0 `FAIL`. Witness-block SHA256 `c635f9f54aeedbe81fed483d78f19dd15b4708dd7f02f9f8158f5d652c267d9a`. Closing line `DONE casimir-dissipation-test`. Previous stdout `32efa4fea6395b71c28073a8c7f84760031f4179e59934e4bbe686fb1f1ed3d5` and witness `7f08f45704d6dec5b92ffbd8e2c0e091b546b913b2b822b1e56aa49b4fb827ef` belong to the superseded file. The witness block remains a handwritten card. The `expect` suite and the independent rebuild certify the numbers.

## R4 receipt, 3/3

Verifier: `lean_casimir/verify_arnold_casimir_r4.py`. Same three modes. Shared stdout SHA256 `84800e1bd54ab966d056afed001879be47b64669042670666a7469cd94416fcd` (1066 bytes). Canonical receipt body SHA256 (the sorted `key=value` lines, excluding the `sha256` line) `38c5341a0d7c696df616f12a0880f0897496ef65d04bb6e099f297e146ad3d1d`. Schema `arnold_casimir_r4_v1`. Status `PASS`.

Receipt fields: `bare_assert=0`, `float_constants=0`, `ldl_suite_fail=0`, `pd_iff_positive_pivots=1`, `schur_inertia_add=1`, Schur identity term counts `3`, `9`, `52` for block shapes `(1,1)`, `(1,2)`, `(2,2)`. Skew energy, Casimir, Lyapunov (dimensions 2 and 3), and fiber Lyapunov identities all hold as polynomials. Own tilt family keeps ambient inertia `(2,0,1)` while the fiber reads `(1,0,1)`, `(1,1,0)`, `(2,0,0)` at `mu = 0, 1, 2`. Krechetnikov-Marsden family `a = b = -1`, `g = 3`: undamped polynomial `1,0,7,0,1`, discriminant `45`, damped polynomial at `epsilon = 1` is `1,-2,8,2,1`, two Routh sign changes, zero imaginary-axis roots. Definite Hurwitz body at `a=1,b=4,g=3,epsilon=1/5` is `497/5`. Leaf-breaking sample `dC/dt = -1`. Glide congruence preserves inertia (`1`). Weight shift on the Euler major fiber: `w = -1/2` gives `(2,0,0)`, `w = -2` gives `(0,1,1)`, `w = -3` gives `(0,0,2)`. Boundary flags in the receipt: 2x2 indefinite Hamiltonian already hyperbolic; Krechetnikov-Marsden needs a four-dimensional phase space; leaf-breaking dissipation; PDE stability not claimed.

## Independent rebuild

Matrices were rebuilt from the published formulas inside the R4 arithmetic (exact `Fraction`, checked Schur, nullity equals `n - rank`). The peer engines were not imported.

- Euler weights `1/9, 1/16, 1/25`. Fibers: `|k|=3` is `(0,0,2)` with diagonal `(0, -7/144, -16/225)`; `|k|=4` is `(1,0,1)`; `|k|=5` is `(2,0,0)`. Stokes leak on the longest mode is `-9 nu`. SQG weights `1/3, 1/4, 1/5` repeat the inertia pattern.
- Heavy top, sleeping axis, `mu = 4`, `Mgh = 1`. Oblate `(I1, I3) = (1, 2)`: full `(5,0,1)`, fiber `(4,0,0)`, block determinant `3`, `lambda1 = 7`, `lambda2 = -2`. Ideal fiber linearization satisfies `A^2 = -3 I`. The polynomial `x^2 + 3` is square-free, so the repeated frequency is semisimple. Metriplectic damping `nu = 1/10` has Hurwitz column `8/5, 734/125, 19968/15625, 132548832/9765625`, all positive. Transverse body friction `nu = 1/10` on the same positive-definite fiber has `Delta3 = -1/2500` and `V`-dot inertia `(2,0,2)`. That torque breaks `C2 = m · gamma` at quadratic order and does not dissipate `E + Phi`. Prolate `(I1, I3) = (2, 1)`: full `(3,0,3)`, fiber `(2,0,2)`, block determinant `-17/2`. Ideal polynomial low-to-high `[289/4, 0, 19, 0, 1]`, discriminant `72`, pure imaginary and simple. Metriplectic `nu = 1/10` has `Delta3 = -694885557/8000000`. Physical friction `nu = 1/10` has `Delta3 = -3601/5000`. Both are Krechetnikov-Marsden crossings, with `V` indefinite.
- MHD Beltrami static, `lambda_H = -2`: fiber on `(v2, b2)` is `diag(1, -1)`, inertia `(1,0,1)`. Helicity leak in the published sample is `-1/2`. Alfvén `v = b`: full `(2,2,0)`, fiber submatrix `[[1, -1], [-1, 1]]`, inertia `(1,1,0)`.
- Sub-Alfvénic `beta = 1/2` fiber `[[1, -1/2], [-1/2, -1/2]]`, determinant `-3/4`, inertia `(1,0,1)`. Super-Alfvénic `beta = 2` fiber `[[1, -2], [-2, 7]]`, determinant `3`, inertia `(2,0,0)`.
- Boussinesq `w = 1`: `[[7/4, 1/5], [1/5, 3/4]]`, determinant `509/400`, inertia `(2,0,0)`. Endpoint `w = -1/2`: determinant `-1/25`, inertia `(1,0,1)`.
- Glide elements `G+ = [[0, -1], [-1, 0]]` and `G- = [[0, 1], [1, 0]]` each have determinant `-1` and square to `I`. Congruence by `G+` swaps the `w = 1` diagonal to `[[3/4, 1/5], [1/5, 7/4]]` and keeps inertia `(2,0,0)`.
- Pillar wall `[[1/2, 1/2], [1/2, 1/2]]` has inertia `(1,1,0)`. The pillar routine's own order is `(n+, n-, n0)`; the Sylvester order used here is `(n+, n0, n-)`. Nonsymmetric block `[[1/2, -4/5], [4/5, 1/2]]` has determinant `89/100` and discriminant `-64/25`.
- Rank-1 map `H = [[1, 0], [-1, 0]]` pulls `I` back to `[[2, 0], [0, 0]]`, inertia `(1,1,0)`.
- Odd stiffness `K = diag(1, -1)` has constant term `-1` at gyroscopic strengths `1, 3, 4`.
- Chetaev sample `alpha = 2`, `gamma = 3`: undamped `(lambda^2 + 1)(lambda^2 + 4)`, damped `lambda^4 + 2 nu lambda^3 + (nu^2 + 5) lambda^2 - 4 nu lambda + 4`. For `nu > 0` the Routh column has signs `+, +, +, -, +` because the `s1` numerator is `-4 nu (nu^2 + 9)`. Control `K = +2 I` is the definite case. Odd `K = diag(2, -2)` has `mu`-root product `-4` for every `gamma`.
- Negative-energy block `S = diag(1, -1, 1, -1)`, inertia `(2,0,2)`. Positive block real part `-nu`. Negative block `lambda^2 - 2 nu lambda + (nu^2 + 1)`, discriminant `-4`, real part `+nu`.
- Viscous symbol `nu k^2 + drift_u` at `nu = 1`, `drift_u = -1/2`: equals `+1/2` when `k^2 = 1`, and equals `-1/2` when `k^2 = 0`.

## Dissipation-breaking boundary

1. A 2x2 Hamiltonian linearization `JS` with `S = diag(s1, s2)` and `s1 s2 < 0` has characteristic polynomial `lambda^2 + s1 s2`. The constant term is negative and the discriminant is positive, so the equilibrium is already hyperbolic at `nu = 0`. There is no 2x2 gyroscopically stabilized indefinite Hamiltonian equilibrium. Gyroscopic stabilization of an indefinite energy needs at least two degrees of freedom, hence a 4x4 phase space. The brief's 2x2 Routh-Hurwitz sign flip is the non-symmetric pencil `[[p nu, beta], [-beta, q nu]]`. At `nu = 0` and `beta != 0` it is a center. If `p + q > 0` and `nu > 0`, the spectral abscissa is positive. The concrete pair is `lambda^2 ± 2 nu lambda + (nu^2 + 1)`, discriminant `-4`.

2. The formula `dV/dt = -x^T (D + D^T) x` is the identity `S = I` (equivalently, a metriplectic law whose fiber Hessian is the identity). For a general fiber Hessian the derivative along `x' = (J - D) S x` is `-(S x)^T (D + D^T) (S x)`. The identity `S L + L^T S + 2 nu S^2 = 0` is the fiber form. A positive-definite fiber plus a damper that dissipates `E + Phi` and preserves the leaf gives a decrease. The oblate friction witness shows the converse gap: fiber inertia `(4,0,0)` together with `Delta3 = -1/2500`. Positive-definite fiber does not imply stability under every symmetric-looking damper.

3. The prolate fiber has `n- = 2`. Both the metriplectic damper and the physical friction at `nu = 1/10` have negative `Delta3`. That is the genuine Krechetnikov-Marsden crossing. The Chetaev quartic with numerator `-4 nu (nu^2 + 9)` is the same phenomenon in canonical coordinates.

4. Viscosity and resistivity break Casimir leaves. The quadratic sample `C = (1/2) x · x` along `x' = -K x` with `K = diag(1, 2, 3)` and `x = e1` has `dC/dt = -1`. The Euler enstrophy leak on the longest mode is `-9 nu`. The published resistive helicity leak is `-1/2`. An ideal Energy-Casimir certificate does not transfer unchanged onto the viscous or resistive equation. On the mean mode `k^2 = 0` the viscous symbol equals `-1/2`, so `D` positive definite is not the hypothesis there.

5. Invertible glide congruence preserves Sylvester inertia. The DSS weight shift changes fiber inertia through `(2,0,0)`, `(0,1,1)`, and `(0,0,2)`. These are different operations. The enclosure `(1143/200, 144/25)` now has an interior rational point. `sigma = 1197/500` gives `sigma^2 = 1432809/250000`, with gaps `4059/250000` above `1143/200` and `7191/250000` below `144/25`. Equal-rate even constant `nu^2 - sigma^2` is `-622809/250000` at `nu = 9/5`, zero at `nu = sigma`, and `129691/250000` at `nu = 5/2`. Unequal rates `a = 3/2` and `b = 477603/125000` satisfy `a b = sigma^2` with constant term 0. With the second rate fixed at 1, the enclosure endpoints give constants `-4059/250000` and `+7191/250000`. Constant term 0 is a zero eigenvalue of the even generator, so it is the marginal threshold of a hyperbolic sector (even Hessian inertia `(1,0,1)`), not an open left half-plane. The odd Hessian `diag(sigma, sigma)` stays `(2,0,0)`. The `sigma = 2` sample remains outside the enclosure: `nu^2 - 4` is negative at `nu = 1`, zero at `nu = 2`, and positive at `nu = 3`.

6. The heavy top is the finite-dimensional Euler-Poisson / semidirect-product analogue. The fiber-inertia calculations are finite-dimensional Galerkin and rigid-body models. They are not a theorem about the Buckmaster PDE monodromy, and they are not a nonlinear PDE stability theorem.

## Second-pass rebuild

The new witnesses were rebuilt with the R4 `Fraction` inertia routine. The peer modules were not imported. Result: 0 failures.

- `sigma = 1197/500`, `sigma^2 = 1432809/250000` lies strictly between `1143/200` and `144/25`. Gaps `4059/250000` and `7191/250000`. Equal-rate constants at `nu = 9/5`, `nu = sigma`, and `nu = 5/2` are `-622809/250000`, `0`, and `129691/250000`.
- U-3 drift `-1/2`, `k^2 = 4`, `sigma = 2`, `nu = eta = 1`: viscous symbol `[[7/2, 2], [2, 7/2]]`, determinant `33/4`, inertia `(2,0,0)`. Ideal symbol `[[-1/2, 2], [2, -1/2]]` has no `k^2` term, determinant `-15/4`, inertia `(1,0,1)` at every tested `k^2` in `{0, 1, 4, 9}`.
- Drift `+1/4` at `k^2 = 4` and `sigma = 2`: viscous symbol `[[17/4, 2], [2, 17/4]]`, determinant `225/16`, inertia `(2,0,0)`. The ideal symbol at that same drift and `sigma = 2` is `[[1/4, 2], [2, 1/4]]`, determinant `(1/4)^2 - 4 = -63/16`, inertia `(1,0,1)`. The determinant `-3/16` belongs only to `[[-1/4, 1/2], [1/2, -1/4]]` (`sigma = 1/2`, diagonal `-1/4`). The third-pass engine now pins both matrices, and the independent rebuild matches both determinants. Both ideal samples have inertia `(1,0,1)`. That triple matches the Beltrami Casimir fiber inertia. The matrices are not the same: the Beltrami fiber sample is `diag(1, -1)`.
- Unequal even rates `a = 3/2`, `b = 477603/125000`: `a + b = 665103/125000` and `a b - sigma^2 = 0`. Low-to-high polynomial `[0, 665103/125000, 1]` is the same polynomial as monic-first `[1, 665103/125000, 0]`. Odd polynomial at `nu = sigma`, low-to-high, is `[1432809/125000, 1197/250, 1]`.
- Hall coefficients at `k^2 = 4`: `(1 - 2) * 4 = -4`, `(1 - 1/2) * 4 = 2`, `(1 - 3/2) * 4 = -2`. These are scalar order comparisons. A positive-definite ideal fiber does not decide the sign of `(eta - d_i ||B||_inf) k^2`. The same split is the oblate friction witness: fiber `(4,0,0)` with `Delta3 = -1/2500`.
- De Gregorio at `a = alpha = 1`: `mu = (c0 - 1) - c0 = -1` for every rational `c0`, including `{0, 1, 2, 3/2, -5, 7}`. CLM `Gamma_s(0) = s - 3/2` is positive at `s in {2, 3, 4, 5, 8}` and negative at `s = 0` and `s = 1`. Vorticity origin drift `1 - 3/4 = 1/4`.
- Weight shift with `lambda_u(w) = 1/4 + w/2` agrees with `-1/2 + (3 + 2 w)/4`. Inertia is `(2,0,0)`, `(0,1,1)`, `(0,0,2)` at `w = -1/2, -2, -3`.

The canonical R4 receipt was not regenerated. It remains stdout `84800e1bd54ab966d056afed001879be47b64669042670666a7469cd94416fcd` and body `38c5341a0d7c696df616f12a0880f0897496ef65d04bb6e099f297e146ad3d1d`. The interior `sigma` is certified by the second-pass rebuild above, not by a new receipt field.

Neon engine `u3_pde_generalization_engine.py` sha256 `ab8ac9eb13ac518efeb05e0408435636ca788af3c1941ee1e32f301ac8de56fa`. Three-mode stdout sha256 `585d75006f6e52730d836f5775fcff7f7ed89a39da41cbac8f0ebefe44e74d07`. Source AST: 0 asserts, 0 float constants. The string `epsilon_B` does not occur in that file, so the sentence that both `epsilon_B = ±1` sectors are invariant is not a checked identity there. The checked Hall statement in that file is the sign of `eta - d_i ||B||_inf`.

## Lean gate

Snapshot sha256 `87e81a8c4622f656e629566cddfda60ae20af33982286c31592ab90f2d17616d`, 729 lines, 24463 bytes. Single import: `import Init`. Comment-stripped scan: 82 `theorem`. Hits for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, and `Mathlib`: 0. The file ends with `-- PART2 marker`.

Guarded command, pool `lean`, timeout 300 seconds, isolated copy, `--root` set to that copy: `lean -DwarningAsError=true` exit code 1. `MemAvailable` was about 18 GiB, above the 12 GiB floor. Error sites on this hash: line 128 (`q_sq_pos`, argument `hz` has type `0 = t * t`), lines 228, 232, 236, 240, 244, and 248 (`if_pos` / `if_neg` deprecated, and warnings are errors), line 412 (`mv_dot`, no goals), line 510 (`grad_directional`, rewrite finds no pattern), line 546 (`liePoisson_symmetric_energy`, `grind` failed), line 654 (unknown tactic `set`), with line 653 left unsolved. `leanchecker --fresh` was not run, because the elaborator did not accept the file. `leanchecker --help` and `leanchecker -h` were not run.

Statements present, all binder-quantified over `Q` or `Nat`, and not yet accepted by the kernel:

- `skew_dot_self_zero`, `liePoisson_energy_conservation`, `liePoisson_symmetric_energy`: `v^T J v = 0` for skew `J`, hence energy conservation.
- `casimir_invariance`, `casimir_invariance_of_energy`: `J g = 0` implies `g` is orthogonal to `J v`.
- `lyapunov_derivative_eq_neg_sym`: along `x' = (J - D) x`, `(2) x · x' = - x^T (D + D^T) x`. This is the identity-metric case. It is not the fiber identity `S L + L^T S + 2 nu S^2 = 0`.
- `lyapunov_decrease_of_psd`: if that symmetric form is nonnegative at the given `x`, the derivative is nonpositive.
- `dissipation_preserves_casimir_fiber`: assumes `D` already preserves the tangent condition, then the vector field stays tangent.
- `dissipation_can_break_casimir_leaf`: for `0 < d0`, the scalar rate `(1) * (-d0) + 0 + 0` equals `-d0 < 0`.
- `inertia_opposite_one` and `inertia_positive_two`: sign counts of two rational pivots. They are not a matrix congruence and not Schur additivity.

Required statements absent from this hash:

- Unpivoted `LDL^T` positivity on symmetric blocks: `x^T M x > 0` for every `x != 0` if and only if every pivot is positive, in dimensions 2, 3, and 4.
- Schur-complement inertia additivity for symmetric 2x2, 3x3, and 4x4 blocks.
- Fiber restriction `x = Z y` with `DC · Z = 0` positive definite while the ambient form is indefinite.
- The 2x2 non-symmetric sign flip `lambda^2 ± 2 nu lambda + (nu^2 + 1)` with discriminant `-4`, and the quartic numerator `-4 nu (nu^2 + 9)`.

The module comment names those four items as proved. The comment is ahead of the theorems. A later formalization that states a 2x2 indefinite Hamiltonian center would contradict the dissipation-breaking boundary above and would keep this audit on HOLD after the kernel accepts the file. The statements that match the checked algebra are the skew and Casimir laws above, the identity-metric Lyapunov law, LDL positivity and Schur additivity once they are actually theorems, a fiber that can be positive definite while the ambient form is indefinite, Lyapunov decrease only when the damper dissipates `E + Phi` and preserves the leaf, and the 2x2 non-symmetric sign flip together with a 4x4 Krechetnikov-Marsden quartic.

## Verdict

**HOLD.** The third Arnold certificate `0a137456fd8d27ef587f0eca91564772b9fe30769c8a611fb8633fa67b9ac9f8` recomputes, including ideal determinant `-63/16` at drift `+1/4` and `sigma = 2`, and the unequal-rate polynomial `[0, 665103/125000, 1]`. The Lean snapshot `87e81a8c4622f656e629566cddfda60ae20af33982286c31592ab90f2d17616d` is unchanged and still fails `lean -DwarningAsError=true` with rc 1. The LDL, Schur, indefinite-fiber, and Routh-Hurwitz theorems named in its header are still absent.
