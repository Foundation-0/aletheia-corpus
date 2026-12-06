# Strike 2 Verification Receipt (`AlKashiIterativeCert.lean`)

- **Toolchain:** Pure-`Init` Lean `4.36.0` (`leanprover/lean4:v4.36.0`, `lake-manifest.json` `"packages": []`, zero Mathlib, zero `import`s in `AlKashiIterativeCert.lean`).
- **Build & Kernel Verification:**
  - Isolated `lake build` (`7` jobs): `RC=0`, `0` errors, `0` warnings.
  - Live `VerifyAxioms.lean` (`axioms.log`): **`295/295` public theorems** (`0` private theorems) report `does not depend on any axioms` (100% literal `[]`, `0` `propext`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `sorryAx`, `0 B` stderr).
  - Independent kernel replay: `lake env leanchecker --fresh AlKashiIterativeCert` (`RC=0`), `lake env leanchecker --fresh VerifyAxioms` (`RC=0`).
- **Key Proved Theorems:**
  - Zero-axiom polynomial normalizer (`qexpr_eq_of_norms`), cubic difference factorization (`qcube_sub_factor`), triangle/product absolute value laws, and general exact-$\mathbb{Q}$ cubic fixed-point contraction (`cubicOp_contraction` with $\rho = 3 B^2 / D$ on $[0, B]$), self-map invariance, monotonicity, fixed-point error absorption (`fixed_point_error_iter`), and Cauchy range bound (`cauchy_range_bound`).
  - Three specializations: literal `D = 45` (`B = 1/6 → ρ = 1/540`, `B = 7/50 → ρ = 49/37500 < 1/600`), sexagesimal `R = 60` (`D = 2700`, `B = 6/5 → ρ = 1/625`, catching the factor-of-60 `c = 54000 sin(3°)` vs `900 sin(3°)` scaling conjugacy!), and unit-circle `D = 3/4` (`B = 1/50 → ρ = 1/625`).
  - Exact radical squaring enclosure of $\sin(3^\circ)$ + 4-step monotone sandwich (`fixed_point_sandwich_iter`, `fixed_point_sandwich_four`), all-$k$ sexagesimal/decimal digit-precision guarantees (`sexagesimal_precision_all_k`, `decimal_precision_all_k`), and Stage A/B depth-$L$ telescopic error absorption (`telescopic_error_absorption_stageA`, `telescopic_uniform_ceiling_stageB`, `alkashi_telescopic_uniform_ceiling_625`).
- **3x `-I` Python & Hygiene:**
  - `verify_alkashi_cert.py --check`: bit-exact across `-I -B`, `-I -O -B`, `-I -B -W error` (`0 B` stderr, SHA-256 `96cee5c36926b23d3e11dead4a3e5170fc7fa0239232315bf283075856b84243`, `9/9` planted R5 faults rejected).
  - `test_alkashi_cert.py`: `OK` across all 3 isolated modes (`0 B` stderr).
  - `aletheia audit-check --lean-audit --allow-project-import AlKashiIterativeCert --safety-scan --include-host-hygiene`: **`PASS` (`0` findings, `0 .lake/`, `PYCACHE=0`)**.
