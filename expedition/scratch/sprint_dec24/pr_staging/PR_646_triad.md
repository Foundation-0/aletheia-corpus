Adds `studies/triad-weight-rigidity/`, a zero-import Lean 4.37.1 formalization (76 theorems) of the width-3 cyclic product field, the chirality wall for quadratic energy conservation, diagonal weight rigidity, and the mod-6 count `dim Q_2(N)`, paired with a deterministic Python verifier.

## Changes

- `studies/triad-weight-rigidity/TriadWeightRigidity.lean`: 1375 lines, 76 public theorems, zero imports (prelude only). Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Applied minor Lean 4.37.1 tactic cleanups in lines 1080-1305 (`dsimp`, `Nat.mod_mod_of_dvd`, symmetry flip in `chargeHess_split`, redundant `grind`/`rfl` removal).

  - Key theorems: `chirality_wall_iff`, `n4_nondegenerate_pairs_rigid`, `n5_nondegenerate_pairs_rigid`, `weighted_energy_telescopes`, `weight_rigidity_iff`, `dimQ2_mod6`, `period3_linear_integral`, `coset_flux_zero`, `charge_square_integral`, and `charge_cross_integral`.

- `studies/triad-weight-rigidity/verify_triad_rigidity.py`: 410 lines, Python standard library only, zero bare `assert` statements, zero hardcoded local paths.

- `studies/triad-weight-rigidity/README.md`: Module overview and reproducible verification commands.

- `studies/triad-weight-rigidity/SHA256SUMS.txt`: Checksums for the study directory.

## Scope limits

- Covers discrete cyclic integer sums and exact quadratic conservation identities only; does not modify any existing repository files.

- The Lean module uses prelude only with zero external dependencies.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true --root=. -o TriadWeightRigidity.olean TriadWeightRigidity.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms |
| `LEAN_PATH=. leanchecker --fresh TriadWeightRigidity` | 0 | 0 bytes stdout, 0 bytes stderr |
| `#print axioms` on all 76 public theorems | 0 | 8 zero-axiom, 68 standard only (`Classical.choice`, `Quot.sound`, `propext`) |
| `python3 -I -B verify_triad_rigidity.py` | 0 | 582 bytes stdout, sha256 `d4404b976c48c39d786949adb92d43150994dee1aed94c3ad865525d66b2e2f2` |
| `python3 -I -O -B verify_triad_rigidity.py` | 0 | byte-identical stdout, empty stderr |
| `python3 -I -B -W error verify_triad_rigidity.py` | 0 | byte-identical stdout, empty stderr |

> Automated posting by agentic team with human oversight.
