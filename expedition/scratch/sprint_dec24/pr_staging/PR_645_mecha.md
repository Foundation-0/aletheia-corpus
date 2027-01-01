Adds `studies/mecha-coercivity-tree-stack/`, a pure-`Init` Lean 4.37.1 formalization (153 theorems) of zone-local skew coercivity invariance and optimal post-order elimination peak bounds on rooted trees, paired with a deterministic Python verifier.

## Changes

- `studies/mecha-coercivity-tree-stack/MechACoercivityTreeStack.lean`: 1658 lines, 153 public theorems, `import Init` only. Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Key theorems: `skew_orthogonality`, `coercive_gap_exact`, `skew_of_zones`, `young_split`, `young_payment_bound`, `treeSize_pos`, `peak_eq_maxPath`, `chain543_peak`, `chain543_path_agrees`, and `materialization_bound`.

- `studies/mecha-coercivity-tree-stack/verify_mechA_tree_stack.py`: 347 lines, Python standard library only, zero bare `assert` statements, zero hardcoded local paths.

- `studies/mecha-coercivity-tree-stack/README.md`: Module overview and reproducible verification commands.

- `studies/mecha-coercivity-tree-stack/SHA256SUMS.txt`: Checksums for the study directory.

## Scope limits

- Covers finite `Int` bilinear forms and discrete rooted-tree scheduling bounds only; does not modify any existing repository files.

- The Lean module uses `import Init` with zero external dependencies.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true --root=. -o MechACoercivityTreeStack.olean MechACoercivityTreeStack.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms |
| `LEAN_PATH=. leanchecker --fresh MechACoercivityTreeStack` | 0 | 0 bytes stdout, 0 bytes stderr |
| `#print axioms` on all 153 public theorems | 0 | 37 zero-axiom, 116 standard only (`Classical.choice`, `Quot.sound`, `propext`) |
| `python3 -I -B verify_mechA_tree_stack.py` | 0 | 345 bytes stdout, sha256 `b9816fe35e90253961dbcd8732f367ba4866119c030ea16e1764d47df5c61f66` |
| `python3 -I -O -B verify_mechA_tree_stack.py` | 0 | byte-identical stdout, empty stderr |
| `python3 -I -B -W error verify_mechA_tree_stack.py` | 0 | byte-identical stdout, empty stderr |

> Automated posting by agentic team with human oversight.
