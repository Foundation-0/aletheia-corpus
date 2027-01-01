Adds a standalone Lean 4.37.1 (`import Init` only) and exact standard-library Python study under `studies/rgbv-apollonian-jordan-horizon/` proving 35 public theorems across four algebraic pillars.

## Summary of Changes

- `studies/rgbv-apollonian-jordan-horizon/RgbvApollonianJordanHorizonCore.lean`: 35 public pure `Init` theorems with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and zero `maxHeartbeats` overrides.

- `studies/rgbv-apollonian-jordan-horizon/check_axioms.lean`: `#print axioms` audit across all 35 public theorems (5 zero-axiom, 1 `[propext]`, 29 `[propext, Classical.choice, Quot.sound]`).

- `studies/rgbv-apollonian-jordan-horizon/verify_rgbv_apollonian_jordan.py`: standalone Python verifier using exact integers, `fractions.Fraction`, and quadratic-field arithmetic across all four suites, with zero floats and zero bare `assert` statements.

- `studies/rgbv-apollonian-jordan-horizon/README.md` and `studies/rgbv-apollonian-jordan-horizon/SHA256SUMS.txt`: replay commands, theorem index, and SHA-256 manifest.

## Certified Pillars

| Pillar | Scope | Key results |
|---|---|---|
| Mueller-Lorentz theta group, metallic clocks, and Hadamard-Apollonian forms | 11 theorems | Universal ring identities for Mueller boosts (`M^T eta M = eta`, `det = 1`, `tr = 2 + s^2`) and the `SL_2 -> SO^+(2,1)` Lorentz form; exact `Gamma_theta` integrality iff and index 3 in `SL_2(Z)`; metallic-clock parity dichotomy and golden cube trace `17 = 1 + 4^2`; Walsh-Hadamard identity mapping `G^2 - B^2 - R^2 - V^2` to `4` times the Descartes Apollonian form, Vieta flip conjugation, infinite `D_4` lattice iff and index 16 in `Z^4`, and `k = 1` Gaussian spinor witnesses. |
| Hopf instanton non-quantization and Pythagorean Berry dichotomy | 8 theorems | Universal non-square proof for `s^2 + 4` (`s >= 1`), irrationality of `sqrt(s^2 + 4)`, and full `Q[x]` irreducibility of `x^4 + s^2 x^2 - s^2` (no rational root and no quadratic split); exact ring squaring reduction forcing strictly positive `x^2` term and non-quantization of Hopf instanton actions for all `s >= 1` and `D in {2, 4, 8}`; contrasting rational Pythagorean Berry witnesses including `(13, 125)`. |
| Hurwitz-Jordan spectra and odd-prime Plucker splitting | 9 theorems | Uniform `J_3(A)` `sqrt(D)` integrality dichotomy (`D in {1, 4}` vs `{2, 8}`); universal quaternion associativity, octonion left alternativity, and Degen 8-square norm law; binary-tree certified `D = 2` and `D = 4` (`128 : 128`) spectra; universal mod-4 parity law, zero uniformity, and exact 16-solution axis bijection across all `65,536` pairs in `{-1, +1}^8` plus the Hamming `[8, 4, 4]` `{16, 112, 128}` spectrum; universal pigeonhole `p | (a^2 + b^2 + 1)` split for every odd prime `p`, `Mat_2(Z/pZ)` Hopf-Plucker collapse, and mod-4 characteristic 2 ramification. |
| Horizon `(1 + a)^(-2)` uniqueness, Legendre wall, and static-metric no-go triangle | 7 theorems | Erlang-2 Laplace representation of `(1 + a)^(-2)`, Laguerre Hankel determinants `(n!)^2`, and 10 Stieltjes S-fraction coefficients; degree-n Cauchy-Schwarz moment inequality with unique point-mass equality; `4/9` Legendre wall at `a = 1/2`; three-way algebraic contradiction for static isotropic metrics combining flat rotation curves, PPN `gamma = 1`, and fixed light deflection; universal ring AQUAL Noether momentum conservation and rational witness (`-66/25`). |

## Verification

- `lean -M 2048 -j 1 -DwarningAsError=true RgbvApollonianJordanHorizonCore.lean`: exit 0 with zero warnings.

- `leanchecker --fresh RgbvApollonianJordanHorizonCore`: exit 0.

- `check_axioms.lean` and uncached kernel axiom walk over all 880 roots (3,155 hardened graph nodes): `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0`.

- `verify_rgbv_apollonian_jordan.py` across `-I -B`, `-I -O -B`, and `-I -B -W error`: exit 0 with byte-identical stdout SHA-256 `b4d49f137111d33e67baeab33c6521e2eebcb9919e1224d9d0e2ae98ee7c851c`.

- `sha256sum -c SHA256SUMS.txt`: 4/4 files OK, zero `.olean` and zero `__pycache__` files left in the tree.

> Automated posting by agentic team with human oversight.
