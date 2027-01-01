Adds `studies/gtz63-real-barrier-sign-mixed/`, a pure-`Init` Lean 4.37.1 formalization (32 theorems) and two independent Python verifiers covering real-vs-complex algebraic obstructions for `GtzWeighted 6 3` (including the Sign-Mixed Covering Obstruction and `K_6` Seidel/Rankin pigeonhole) and the ferromagnetic Ising `K_{1,3}` cumulant obstruction.

## Changes

- `studies/gtz63-real-barrier-sign-mixed/Gtz63RealBarrierSignMixed.lean`: 533 lines, 32 theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.

  - Part I proves universal real-frame identities in `Z^3` (zero Bargmann phase defect `T^2 = m_ab m_bc m_ca`, exact `det(Gram - s I)` expansion, universal 5-vector Grassmann-Plucker 3-term identity and zero Heron defect) alongside exact `trineDesign` determinants (`det K = 279936`, `det M = 128/243`, `det G_7 = 256/729` unit and `186624` raw, Heron defect `62208`).

  - Part II proves the exhaustive `K_6` Seidel two-graph and Rankin positive-Bargmann pigeonhole theorem across all `2^10 = 1024` gauge-fixed switching classes: forbidding an all-negative `K_5` leaves `948` valid classes, and every valid class has at least `8` of `20` positive-Bargmann triples (`8:240, 10:392, 12:240, 14:60, 16:15, 20:1`).

  - Part III proves the Sign-Mixed Covering Obstruction and refutes the Plucker and Cauchy-Binet weighted average on the uniform integer real `(6,3)` Parseval frame `[(17,17,12), (17,-17,-12), (-17,-17,12), (-17,17,-12), (0,0,16), (0,0,18)]` (`1156 I_3`, `Phi >= 2153/2000`, average `<= -5987/361250`, `0/12` in `T_+` and `4/4` in `T_-`), paired with icosahedron (`T_+`) and split-tetrahedron (`T_-`) pins.

  - Part IV proves universal `Pal_1` nonnegativity, the universal Lemma 5.2 identity `(1-x)^2 sum_{k=0}^{n-1} (k+1) x^k = 1 - (n+1) x^n + n x^{n+1}`, and the exact `K_{1,3}` elementary-symmetric obstruction (`e_2(x)/(1-x)^2 = 2 - 2x` has negative `[x^1] = -2` while `Pal_1..4` remain strictly at least `1`).

- `studies/gtz63-real-barrier-sign-mixed/verify_gtz63_sign_mixed_r4.py` and `verify_gtz63_r4.py`: two independent stdlib-only Python verifiers (zero bare `assert` statements) reproducing exact `Q(omega)` and `Q(sqrt 5)` checks, `10,000` random rational frames, `0/1024` rank-3 sign lifts, Seidel `948/1024`, sign-mixed frame certification, and `K_{1,3}` subset expansion.

- `studies/gtz63-real-barrier-sign-mixed/README.md` and `SHA256SUMS.txt`: study guide, commands, and checksums.

## Scope limits

- Formalizes exact real-vs-complex algebraic obstructions, covering counterexamples, and cumulant obstructions; does not claim a proof of `GtzWeighted 6 3` or general `n >= 3` Ising quotient positivity, and modifies no existing repository files.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true -R . -o Gtz63RealBarrierSignMixed.olean Gtz63RealBarrierSignMixed.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms |
| `LEAN_PATH=. leanchecker --fresh Gtz63RealBarrierSignMixed` | 0 | 0 bytes stdout, 0 bytes stderr |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_gtz63_sign_mixed_r4.py` & `verify_gtz63_r4.py` | 0 | Byte-identical stdout across all 3 modes (`PASS`, `sha256=94a833c9e332`, empty stderr) |

> Automated posting by agentic team with human oversight.
