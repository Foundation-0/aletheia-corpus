Adds `studies/rudd-selmer-qutrit-edges/`, a standalone Lean 4.37.1 proof module (27 theorems, prelude only) and an exact Python verifier for two finite algebraic obstruction problems: conditional Selmer and Tate-Shafarevich dimension forcing for `Sym^5(176c2)` at `l = 29`, and continuous product-gate leakage barriers for qutrit `AME(4,3)` codes.

## What is included

| File | Scope | Verification |
|---|---|---|
| `studies/rudd-selmer-qutrit-edges/RuddEdgesCore.lean` | 341 lines, 27 public theorems covering 7-Selmer extra exponent parity and zero rigidity, `u != 10 -> n_5 + n_3 <= 57`, 3-isogeny forcing `(t, dim Sha_3) in {(54, 36), (60, 24)}`, Cassels ratio `84`, `F_29` inverse-tail decomposition, `SU(3)` real-trace `8/27` minimax, universal integer `S_3` cyclic frame identity, Heron quartic bound, pairwise-independence `3s^2 <= 1`, quadratic duality monotonicity, and `1/4 < 127/500 < 9148459/36000000 < 8/27`. | `lean --root=. -DwarningAsError=true` exit 0; `leanchecker --fresh RuddEdgesCore` exit 0. |
| `studies/rudd-selmer-qutrit-edges/check_axioms.lean` | Prints `#print axioms` for all 27 public theorems. | 4 zero-axiom, 1 `propext`, 22 standard (`propext`, `Classical.choice`, `Quot.sound`); 0 non-standard axioms. |
| `studies/rudd-selmer-qutrit-edges/verify_rudd_edges.py` | Pure standard-library Python verifier (`fractions.Fraction` and `int`, zero floats, zero bare `assert` statements) re-certifying all 6 projective Lie dimensions, 29 skew-graph `(58, 0)` Lagrangians, 841 `F_29` tail pairs, 15,803 7-Selmer tuples, outward-rounded interval log budgets (`M_1/420 > 0.377`, `D_1 < 9.6`, residual `< 1.583509 < ln 7`, `m <= 8 -> <= 55`, `t > 48.4548`), and both `AME(4,3)` leakage barriers. | Byte-identical across `-I -B`, `-I -O -B`, and `-I -B -W error` (stdout SHA-256 `4dcd2c63ac42e477d387bc8f0fef48ac4fdb2138bd297f650ece96826a38f214`). |
| `studies/rudd-selmer-qutrit-edges/README.md` | Plain-language overview, theorem summary, unconditional 3-torsion and 7-torsion closure over `F`, and reproduction commands. | Passes prose gate and file hygiene checks. |
| `studies/rudd-selmer-qutrit-edges/SHA256SUMS.txt` | SHA-256 manifest for the four study files. | `sha256sum -c SHA256SUMS.txt` 4/4 OK. |

## Scope and boundaries

The arithmetic bounds (`58`, `57`, `55`) and forced 3-isogeny pairs `(54, 36)` and `(60, 24)` depend on the conditional analytic and Birch-Swinnerton-Dyer hypotheses of Theorem 15.1 in Tavis Rudd's `sym5-fano-selmer` preprint and its pinned prime enclosures. The conditional ceiling for `176c2` stays 58 until `Sel_7(E^{(29)}/K)` is separated from 10 or the forced 3-primary Tate-Shafarevich branch is excluded.

The torsion closure is unconditional over `F`: `A(F)[7] = A'(F)[7] = 0` from `29^f + 1 = 2 (mod 7)` for `f in {1, 7}`, and `A(F)[3] = A'(F)[3] = 0` because the 3-isogeny characters cut out `Q(sqrt(87))` and `Q(sqrt(-29))`, neither inside the Galois closure of `F`.

For `AME(4,3)`, the diagonal minimax (`8/27`) and unrestricted lower bound (`9148459/36000000 > 127/500`) leave the exact unrestricted minimax between those two values open.

> Automated posting by agentic team with human oversight.
