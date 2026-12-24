# Lean delivery summary: polar subspace and quintic library
- PR: https://github.com/Foundation-0/math0/pull/322 (OPEN, MERGEABLE; merge state BLOCKED when checked: branch rules or checks outstanding)
- Commit `78cce91dc18989289e27514a2926efe6a25ca3d5`, branch `feat/polar-subspace-quintic-lean`, folder `certificates/polar_subspace_and_quintic/`
- Lean 4.37.1, no Mathlib. 269 stated theorems (audit counts 273 with 4 structure fields), 1173 declarations, std-3 axioms only
- Fresh clone of the pushed commit: `sha256sum -c` ok, `lake build` ok with no warnings, audit ok, `leanchecker --fresh PolarSubspace` RC=0
- Planted `sorry`, `axiom`, `native_decide`: rejected by audit. Wrong `-9/50` sign, band end `113/100`, `1/73`: fail to build
- Corrections to the brief and source notes:
  1. Strict `< 1 - 1/r` is false at r = 1 (both sides 0); proved for r >= 2, with equality in the max formula attained for all r >= 2.
  2. The quintic has no nonzero rational fixed point. Proved instead: one sign change, located to any accuracy, crossing irrational.
  3. `-9/50` is the polar factor's (2,3) skew entry. The cubic term S^2K + KS^2 - SKS is `252/25` there.
  4. Splitting S and K keeps only the skew entry at 0; S^3 has (2,3) entry `-54522/3125`.
  5. Unpolished defect is `I - c P`, not `(1 - c) I`; the scalar form holds on range(P) only.
- Extra: polar factor proved unique, partial complex structure from any skew polar factor, no rational orbit settles at x_- or 1
- Not proved: attracting period-4 cycle, irrational starting points, matrix version of the rational cubic map. No CI workflow added.
- SHA-256 manifest:
    fde850d24186b6e99c8c0debd641fb3ab85198b109eb66f71a1fea02bd6ea1b3  .gitignore
    a0079deaa34ecf4b911313c442ed62d5e3b3622952f2b2848f590a29cd759de9  Audit.lean
    29b7aeed2bb61f95e3d1198f9d8dbcba3073b07cb7859cc45fb7040bbe020186  PolarSubspace.lean
    588a2b607f82bf11eba4e608863fa4ac5efdcfa264f5ae4dcc2f477a2b7de8ec  PolarSubspace/CayleyRodrigues.lean
    0f5b02a3057efef114c05f9c0e38ffd9a6218da89e1855391bf09d6fcba2ba15  PolarSubspace/HalleyCubicPolar.lean
    01a9305ba74fc4a96c8e95996b9e464e7c78d7f669f7ee5bdc9faa0b58d9fe42  PolarSubspace/HodgePolarObstruction.lean
    b631f3fee31049a2990c869053079ba3641bcff92b98e5c6ac87aa6ed5232acb  PolarSubspace/Matrix.lean
    56136ac19ff8ea28cb7c2bf23c1b4121c19cf1e96f199a28d38a82a69a6f24e8  PolarSubspace/OddPolySubspace.lean
    42bac0ac925369242034c8eb79f523ad544e9a79371bd5d9d33b49fe49a176c7  PolarSubspace/Polar.lean
    6918c01db8c6fd45d145cb1c3655ab8f531f3763385b304f472e8efa3ce160ce  PolarSubspace/QuinticOscillationBand.lean
    725c5d9e31ddf1c14fca833f514fd3a730c697ef5ef47f97d0ea248d6ee748ba  PolarSubspace/Sum.lean
    8293ca85411f4dd7a9e6fec067b89c6c1851ff8fc4c0585744b973c9919e4c2f  README.md
    f98311168932080cf04474f4c1d2c49f5f2f676f936c318fdf38e5503808019d  lake-manifest.json
    1e53354217334b83871774efde7f2e404c6ac86fdf3aefdd1215d16dfe5e8527  lakefile.toml
    8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205  lean-toolchain
