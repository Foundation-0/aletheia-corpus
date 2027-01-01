Adds `studies/markov-hadamard-loo-exact/`, a zero-import Lean 4.37.1 formalization (45 public theorems, 46 total with 1 private helper) and two deterministic Python verifiers covering Markov MVT polynomial balls, 16-point Walsh-Hadamard butterflies, Cholesky/GPTQ error diffusion, and the dimension-free Leave-One-Out (LOO) Sherman-Morrison residual identity.

## Changes

- `studies/markov-hadamard-loo-exact/MarkovHadamardLoo.lean`: 471 lines, 45 public theorems (46 total), zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides.

  - Part I: ball arithmetic soundness (`inBall_mid`, `ball_add_sound`, `ball_sub_sound`, `ball_scale_nonneg_sound`, `markov_mvt_ball_sound`, `markov_mvt_lip_transfer`), Markov derivative inequalities (`markov_P1_le_T1`, `markov_T1_le_U1`, `markov_P2_le_brothers`), Rump SPD perturbation transfer (`rump_spd_perturbation`), and cleared Lehmann-Temple lower bounds (`lehmann_temple_lower_bound`).

  - Part II: four-stage 16-point Walsh-Hadamard butterfly (`wht16`) over `Int^16`, proving exact involution (`wht16_involution`), inner-product preservation (`wht16_dot_preserve`), Parseval energy conservation (`wht16_parseval`), and injectivity (`wht16_injective`).

  - Part III: exact 2D and 3D Cholesky/GPTQ quadratic error-diffusion cancellation (`cholesky_gptq_2d_exact`, `cholesky_gptq_2d_beats_naive`, `cholesky_gptq_3d_exact`) and the universal dimension-`n` LOO Sherman-Morrison residual identity (`loo_sherman_morrison_universal`).

- `studies/markov-hadamard-loo-exact/check_axioms.lean`: 47 lines, standalone axiom audit for all 45 public theorems.

- `studies/markov-hadamard-loo-exact/markov_legendre_ball.py`: 1,287 lines, exact `int` and `fractions.Fraction` oracle with zero bare `assert` statements and optional `BUCKMASTER_NSORBIT_DIR` env hook (zero hardcoded local paths).

- `studies/markov-hadamard-loo-exact/hadamard_cholesky_loo_r4.py`: 155 lines, exact `int` and `fractions.Fraction` verifier with zero floats and zero bare `assert` statements.

- `studies/markov-hadamard-loo-exact/README.md` and `SHA256SUMS.txt`: Verification commands and file checksums.

## Scope limits

- Certifies algebraic ball-transfer, Markov slope, 16-point WHT, Cholesky error-diffusion, and LOO Sherman-Morrison identities only; does not modify any existing repository files.

- In `markov_legendre_ball.py`, global Markov balls lose relative digits near polynomial roots (`rel_markov` negative while Bernstein stays positive), and on `[1 - 1e-4, 1]` the quadratic pullback shrinks the polynomial enclosure remainder rather than the range of `sqrt(1 - x^2)`.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true --root=. -o MarkovHadamardLoo.olean MarkovHadamardLoo.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 45 public theorems (prelude only) |
| `LEAN_PATH=. leanchecker --fresh MarkovHadamardLoo` | 0 | 0 bytes stdout, 0 bytes stderr |
| `LEAN_PATH=. lean check_axioms.lean` (all 45 public theorems) | 0 | 45 standard only (`propext`, `Classical.choice`, `Quot.sound`), 0 custom |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `hadamard_cholesky_loo_r4.py` | 0 | Byte-identical stdout `d1a04977bb60` (`HADAMARD_CHOLESKY_LOO_R4_PASS`, empty stderr) |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `markov_legendre_ball.py` | 0 | Byte-identical stdout `53aa2e5ff8eb` (`STATUS PASS`, empty stderr) |
| `sha256sum -c SHA256SUMS.txt` | 0 | 5/5 OK |

> Automated posting by agentic team with human oversight.
