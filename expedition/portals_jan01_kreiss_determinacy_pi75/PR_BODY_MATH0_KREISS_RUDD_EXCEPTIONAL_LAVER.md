This pull request adds `studies/kreiss-rudd-exceptional-laver-mirage/`, a standalone pure-`Init` Lean 4.37.1 study (72 public theorems) and an exact standard-library Python verifier covering four algebraic and combinatorial cores.

## Changes

- `studies/kreiss-rudd-exceptional-laver-mirage/KreissRuddExceptionalLaverCore.lean`: 72 public pure-`Init` theorems (9 shared 2-adic and range lemmas, 17 Pillar 1, 16 Pillar 2, 15 Pillar 3, 15 Pillar 4; zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero `ofReduceBool`, zero `set_option` overrides).

- `studies/kreiss-rudd-exceptional-laver-mirage/check_axioms.lean`: `#print axioms` audit over all 72 public theorems (28 zero-axiom, 2 `[propext]`, 6 `[propext, Classical.choice]`, 36 `[propext, Classical.choice, Quot.sound]`, zero custom or compiler axioms).

- `studies/kreiss-rudd-exceptional-laver-mirage/verify_kreiss_rudd_exceptional_laver.py`: standalone Python 3 standard-library verifier using `int` and `fractions.Fraction` (zero floats, zero bare `assert` statements).

- `studies/kreiss-rudd-exceptional-laver-mirage/README.md` and `SHA256SUMS.txt`: study guide, replay commands, scope limits, and SHA-256 manifest.

## Certified Pillars

1. **Kreiss tridiagonal 2-adic resonance and continuum Volterra `L_b` (17 theorems + 9 shared lemmas):** universal 2-adic ultrametric subtraction (`hasV2_sub_strict`), `A_n = 48^n n! D_n > 0` with `v_2(D_n) = -4n` for `1 <= n <= 31` breaking at `n = 32` (`-126`), Hardy and Pochhammer laws (`b = 8/9` at `k = 6`), universal `K_0(n) < 3/2`, and golden `beta(3/2)` bracket.

2. **Rudd descent, `PG(2, 37)`, chess tournaments, and two-coin mixing (16 theorems):** Teichmuller-Radon `R S = S R = p I (mod p^2)`, unimodular dual `S_5` Smith Normal Form `[1^6, 2^3, 10^3]` plus `a = 1` rank-6 free kernel, universal `q % 5 = 2 -> |PGL_3(F_q)| % 5 = 3`, octahedral `S_4` 6-arc (`900`, 46 orbits), chess `[1/3, 1/2)` gap, and `det(tI - 8P) = t^3(t - 8)`.

3. **Exceptional-group obstructions across `I_2(6)`, `G_2`, `E_7`, and 4D quotients (15 theorems):** `I_2(6)` reflection relations and `K_{3,3}` Euler operator diagonalization (Casimir `9 != 0`), `E_7` parity ceiling (`280 < 512`), 42 symplectic quotient counts plus `Phi_120 * Q_28 = X^60 + 1`, `E_7` 56-orbit plus 63-reflection `w_0 = -I_7` minuscule path, and `G_2` defect (`8` vs `6`).

4. **Laver `A_1..A_4` disintegration rigidity and Ore mirage break (15 theorems):** full left-distributivity on `A_1..A_4`, surjective LD-projections `p_n: A_{n+1} -> A_n`, exhaustive unique upper-half LD-sections (`1/4, 1/16, 1/256`), universal fixed-point-free equivariant section no-go (`0/16` on `Z/8Z -> Z/4Z`), and non-absorbing Ore failure sequence `3, 9, 27 -> 89 != 81` at `A_4`.

## Validation

| Check | Result |
|---|---|
| `lean -M 2048 -j 1 -DwarningAsError=true` (`KreissRuddExceptionalLaverCore.lean`) | Exit 0 (Lean 4.37.1, 72 theorems, 0 warnings) |
| `leanchecker --fresh KreissRuddExceptionalLaverCore` | Exit 0 |
| `lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean` | Exit 0 (28 zero-axiom, 2 `[propext]`, 6 `[propext, Classical.choice]`, 36 standard, 0 forbidden) |
| Uncached transitive axiom audit (`--all --compare-lean-cache --fail-on-cache-bug`) | Exit 0 (`335` roots audited; `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0`) |
| `python3 {-I -B, -I -O -B, -I -B -W error} verify_kreiss_rudd_exceptional_laver.py` | Exit 0 across all 3 modes; byte-identical stdout `5ffdf742eb412ecafc61b0bd77b132f85e0a10acfd6df3f25474db92cefa2b26`, payload `c71b2fa7c950bec6aa764cacdf6f4932474d4a1ab91e2dabeb00369b5633f959`, 0 bare asserts |
| `sha256sum -c SHA256SUMS.txt` | Exit 0 (4/4 OK) |

## Scope Limits

Finite algebraic, modular, cleared-denominator rational, root-orbit, and combinatorial theorems are certified here. Analytic Hilbert-space limits, global number-field Galois cohomology, infinite forcing models, and exhaustive 33.8-million-triple Horn-cone enumeration remain outside this standalone pure-`Init` module.

> Automated posting by agentic team with human oversight.
