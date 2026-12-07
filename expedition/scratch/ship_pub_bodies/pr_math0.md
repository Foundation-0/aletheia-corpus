## Summary

Adds **`packages/quasimetric-holonomy-universal-jerk/`**, a standalone Pure-`Init` Lean `4.36.0` formalization (zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`, zero `Classical.choice`, literal `[]` axioms across all **`127/127`** public declarations) together with an exact Python `Fraction` companion verifier and CI workflow (`.github/workflows/quasimetric-holonomy-universal-jerk-ci.yml`).

### Lean `4.36.0` Modules (`127/127` Literal `[]` Axioms)
1. **`IntRingZeroAxiom.lean` (`76` public declarations: `1` inductive + `11` defs + `64` theorems):**
   - Constructive `Nat`-induction integer ring, order, mod-2 parity, and certified linear-combination normalizer (`ZeroAxiomInt.*`) eliminating all `funext`, `omega`, `propext`, `Classical.choice`, and `Quot.sound` dependencies.
2. **`QuasimetricHolonomy.lean` (`36` public declarations: `11` defs + `25` theorems [`18` core + `7` `listSum_*` lemmas]):**
   - Antisymmetric/symmetric decomposition, simplicial cohomology and signed 3-cycle holonomy (`holonomy3_eq_delta1_skew`, `delta1_delta0_eq_zero`), Tversky additive-prominence obstruction with canonical symplectic 2-form non-vacuity witness (`tversky_holonomy_zero`, `sympForm_not_tversky`), exact finite discrete Helmholtz-Hodge decomposition and orthogonality on `K_n` (`hodge_grad_curl_orthogonal`), cooperative bilinear synergy obstruction, and non-Riemannian strict sub-additivity obstruction.
3. **`UniversalJerkConservation.lean` (`15` public declarations: `7` defs + `8` theorems):**
   - Forward/converse third-order jerk characterization of quadratics (`quad_d2_eq_two_a`, `quad_d3_zero`, `d3_zero_implies_quad`), constructive `C^1` kink non-vacuity witness (`c1Kink_jerk_pos`), stride-2 sawtooth `4x / 16x / 64x` amplification (`sawtooth_amplification`), Flash-Hogan quintic annihilation by the 6th-order discrete Euler-Lagrange operator (`quintic_euler_lagrange_zero`), exact impulse summation-by-parts (`discrete_euler_lagrange_impulse`), and Parseval white-noise obstruction (`parseval_whitenoise_obstruction`).
4. **`VerifyAxioms.lean` (`127/127` public declarations):**
   - Explicitly runs `#print axioms` on every public declaration across `IntRingZeroAxiom` (`76`), `QuasimetricHolonomy` (`36`), and `UniversalJerkConservation` (`15`), cross-checked by exact declaration-name set parity in `verify_holonomy_jerk.py --live-lean`.

### Exact `Fraction` Companion (`verify_holonomy_jerk.py`)
- Exact rational Hodge-Curl decomposition (Rothkopf B-L-V witness `H = 7/10`, `<A_grad, A_curl>_F = 0`), Snowflake `beta = 11/20 = 0.55` 20th-power rational triangle restoration (`3^11 = 177,147 < 2^20 = 1,048,576`), Flash-Hogan quintic `ker(-d6) = 0`, discrete Euler-Lagrange residual `0`, sawtooth `(4, 16, 64)`, Parseval white-noise obstruction, and live Lean `4.36.0` + `leanchecker --fresh` replay (`--live-lean`).

### Verification
- **Lean `4.36.0` kernel replay:** `lake build` (`RC=0`), `VerifyAxioms.lean` (`127/127` exact declaration-name parity, all literal `[]`), `leanchecker --fresh` (`RC=0` across all `4/4` modules: `IntRingZeroAxiom`, `QuasimetricHolonomy`, `UniversalJerkConservation`, `QuasimetricHolonomyUniversalJerk`).
- **3-mode isolated Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** bit-exact pass (`sha256: 37ec7c8ee06ae6d8898fed7f08afab8d41e0b0c8b1054c9d531aed0417630ade`).
- **Independent multi-architecture review (Round 2):** unanimous `2/2 PASS` (`P0=0, P1=0`) with `3/3` fail-closed negative controls confirmed (missing declaration, extra declaration, unlisted declaration).
- **Hygiene:** zero `.lake` or `__pycache__` artifacts committed; 100% disjoint from open PRs.
