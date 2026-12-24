# Strike 9: discrete Hodge-Parseval and non-commuting contraction (Lean 4)
- PR: https://github.com/Foundation-0/math0/pull/321 (OPEN, MERGEABLE when checked). Commit `ea3c632451f837a2b8e0be6da6ce74305d1f5877`. Tracker note: math0#54, comment 8016846324.
- Folder `certificates/discrete_hodge_parseval/`, Lean 4.37.1, zero Mathlib. **162 theorems**, 714 declarations. `leanchecker --fresh HodgeParseval` **exit 0**.
- Axioms: only propext, Classical.choice, Quot.sound. Planted sorry, axiom and native_decide were each rejected by Audit.lean.
## Proved
- T1, every n, K skew: sum (Kij+Kjk+Kki)^2 = **3n** ||PKP||^2; with (Kij-Kji)+... it is **12n** ||PKP||^2. Also = 3n * dist(K, coboundaries)^2. n=3 gives 1/12.
- T1 also: kernel iff, orthogonal split, Pythagoras, uniqueness.
- T2: zero work (incl. <X, K X M>_D = 0), unique D-split, mix-then-normalize is always self-adjoint; normalize-then-mix has an explicit failure for all weights.
- T3: nonexpansive for the whole class **iff h(m^2 + m rho + beta^2) <= 2m** (sufficient for every n; necessity proved at n=2).
  Rate: ||Tv||^2 <= (1-eps)||v||^2, eps = 2h(2m - h(m^2+m rho+beta^2))/(2 - h rho). Best factor: h rho/2 + sqrt((1-hm-h rho/2)^2 + h^2 beta^2).
- T4: symmetric AND reflection-invariant rules are blind to orientation; a skew rule has circulation n vs -n for every n>=3 (N=3: 3 vs -3; N=4: 2 vs -2).
## Corrections to the brief
- Round 1 condition h beta^2 <= (2m-hm^2)(1-h rho/(2(1-hm))) is sufficient, not exact; strictly stronger than needed (beta=2/3, rho=1/2 separates).
- The 169/100 witness is one-step growth, NOT divergence: T^2 = -(39/100) I. Real divergence (169/100)^t is proved for alternating S.
- Commuting pieces can also grow together if h rho > 2(1-hm) (29/20 example), so non-commutation is not the only cause.
- PKP is not "harmonic" (that part is zero). D-orthogonality needs sum (di/dj) Aij Bij; row weighting alone fails. Symmetry alone does not imply blindness.
## SHA-256
- Parseval 51f43dad7db99793c5e2bb628a6e7e7eea824669b424fa3e52086d574e17668e | Contraction 792a288e8902cf04a9014bed33f3c83d4126542a00a4de4c4f89b311c0914152
- Sharp 84e8133e3211ebd0807d86ecff0eb6660ff771bd7aaf241b0e328dabda40e437 | Cycle 93726d83f162679c8b99768c082ac6fc99499fbbebd8aa78f8b405efce8dac8a
- README 92a6a54dd49b99542f33b98dbd51aaaf15daa26fe344efb8fae59e3ff52205b4 | sorted-manifest hash of all 17 files ce1ebc72f265c25c5e45f36bb4f4726bf308a1eb18357b9e09912743bc4b8f3e
