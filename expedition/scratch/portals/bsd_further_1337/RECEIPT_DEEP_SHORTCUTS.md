# Deep shortcut receipt
Branch: `refactor/principal-minor-binet`; commit: `56ab21f27f318240562c1aa6a55329a616bb1f07`.
Patch: `ready_prs/04_deep_closure_shortcut.patch`.
The fermion Gram-minor proof now compares the appropriate coefficient in Sylvester's identity det(1 + XAB) = det(1 + XBA). This directly gives the needed sum of principal minors, avoiding the compound-matrix construction and conversion through indexed minors.
`PATH="[REDACTED_SECRET:unix_home_path]/.elan/bin:$PATH" scripts/check-imports.sh main` output:
```
Base commit 7dea51c01b28a559f8e1422641a67d92a4abd5ec
14071 project modules, 1933988 lines, 74002329 bytes
Current proof
14070 project modules, 1933703 lines, 73991749 bytes
All tracked project modules are reachable. Proof terms were not checked.
```
RC=0; delta: -1 module, -285 lines, -10580 bytes; comparator unchanged.
Targeted builds, no warnings: Fermion RC=0, 8.621 s; direct callers Energy RC=0, 6.119 s and Wick RC=0, 5.824 s.
`#print axioms` output (RC=0):
```
'OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.pascal_gram_minor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Matrix.coeff_det_one_add_X_smul_eq_sum_minors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Matrix.det_one_add_mul_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Matrix.det_submatrix_equiv_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Finset.card_eq_iff_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Neither changed path is in either exclusion list; the modified upstream file has the required notice; patch leak scan RG_EXIT=1.
Initial checker invocation returned 127 because `leanc` was absent from PATH; the successful run above used the installed Elan toolchain.
