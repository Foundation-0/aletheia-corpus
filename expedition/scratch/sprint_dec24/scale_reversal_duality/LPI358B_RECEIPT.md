# LPI-358b · Equilibrium, Equidistant Points & Circle Geometry Receipt

| Artifact | SHA-256 |
| --- | --- |
| `EquilibriumEquidistance.lean` | `1c9197b3abb75c90f7f8109351dad11ddcec6df067da46930367335bbac36856` |
| `PureGradientFlow.lean` | `ce9cbe1413c6c17a754541d386d37e9562d81cc33944d9a327811d5b5cda4518` |
| `verify_equilibrium_equidistance.py` | `65b388386e11d8a69e1a39aa1212fa729b04f2b1c69314a0d869fa488bccd1a7` |
| `LPI358B_EQUILIBRIUM_EQUIDISTANCE.md` | `9811325bdc06a625256b6681756420a3929ff8d809db15a16780278925fe272f` |

- **Lean 4.33.1 (`math0` Mathlib):** `EquilibriumEquidistance.lean` (**61** named theorems, incl. full $N=6$ Thomson octahedron optimality, radial equilibrium $\iff$ sign reversal, $\ell_1/\ell_2$ rotational invariance split, staircase $8R$ vs $2\pi R$, Gauss $x^2+y^2\equiv 3\pmod 4$) + `PureGradientFlow.lean` (**1** theorem: `pureGradientFlow_noPeriodicOrbit`). Both compile with `-DwarningAsError=true`, zero `sorry`/`admit`/`axiom`/`implemented_by`/`opaque`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Python 3.14 exact-$\mathbb{Q}$ verifier:** `verify_equilibrium_equidistance.py` runs **4,026 exact rational/integer checks** (0 floats, 0 `assert`), exiting 0 with empty stderr and byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error`:
  - `stdout_sha256 = 540ca016a29edf18ebc83433db80e4d16f61370303a6197c14c0479553156af6`
- **Cross-links:** `pureGradientFlow_noPeriodicOrbit` bridges directly to `LPI-359` (algebraic quotient arrow-of-time cycle obstruction) and `LPI-360` (symmetric gradient flow has $\Delta=(a-d)^2+4b^2\ge 0$, forbidding even damped spirals without a skew-symmetric Hamiltonian term $J$).
