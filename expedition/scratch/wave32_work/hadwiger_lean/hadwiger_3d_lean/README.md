# Hadwiger's Covering Conjecture in 3D — Lean 4 Formalization (03/ Edition)

## Build & Verify
```bash
lake exe cache get
lake build Challenge ChallengeAudit Solution
python3 scripts/check_clean.py
lake env leanchecker Solution
lake env comparator config.json
```

## Layout & Metrics
- Toolchain: `leanprover/lean4:v4.33.1` + stock Mathlib `v4.33.1` (`0df444a360eaa60ab8c11dca51a86af692955474`).
- `Challenge.lean` (18 lines, identical to `01/lean/Challenge.lean`): standalone theorem statement (`hadwiger_covering_3d`, zero custom definitions).
- `ChallengeAudit.lean`: machine-checked equivalence to non-uniform ratios, `Pointwise` notation, `Fin 3 → ℝ`, and sharpness (`[0, 1]³` cannot be covered by 7 smaller homothets).
- `Solution.lean` & `Solution/`: end-to-end zero-`sorry` formalization of `03/hadwiger_3d.tex` (`27` `Solution` files: `14,750` total / `13,192` non-comment lines; `29` `.lean` files total: `15,025` total / `13,422` non-comment lines), following `03/` 1-to-1 including the Helly-free polygonal subsequence proof of Lemma 3.1, Appendices A.1–A.3, both exterior-dihedral-angle Crofton identities of Lemma 3.10, and Ewald–Larman–Rogers (Theorem 2.13) proved from stock Mathlib.
- `config.json`: `comparator` configuration (`Challenge` vs `Solution`, theorem `hadwiger_covering_3d`, permitted axioms `propext`, `Quot.sound`, `Classical.choice`).
