Adds `studies/relalg-rigidity-schur/`, a pure-`Init` Lean 4.37.1 formalization (78 theorems) and three standalone Python standard library engines for binary relation-algebra NOR rigidity and exact integer block-Schur coercivity on `2 x 2` and `3 x 3` symmetric forms.

## Changes

- `studies/relalg-rigidity-schur/RelAlgRigidityAndSchur.lean`: 1,089 lines, 78 theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Proves that NOR-preserving bijections preserve all Boolean connectives, shows why a single off-diagonal converse inclusion fails to fix the converse relation, formalizes the twin-span obstruction, and proves exact integer congruence factorizations and Sylvester principal-minor coercivity equivalences for `2 x 2` and `3 x 3` symmetric blocks (`quad3_mhd_boussinesq_coercive_iff`).

  - Applied two Lean 4.37.1 cleanups (`conv_offdiag_left` argument order and redundant `rfl` in `quad3_on_cofactor`) so the module compiles cleanly under `-DwarningAsError=true`.

- `studies/relalg-rigidity-schur/verify_relalg_schur.py`: 315 lines, standalone Python verifier with zero bare `assert` statements checking NOR Boolean closure, twin-span obstruction sizes, and exact `2 x 2` and `3 x 3` Schur-Sylvester witnesses.

- `studies/relalg-rigidity-schur/mine_relalg_nor_rigidity.py`: 1,224 lines, standalone exact enumerator testing relation-algebra NOR rigidity and twin-span obstructions on finite digraphs, posets, tournaments, and Cayley graphs.

- `studies/relalg-rigidity-schur/exact_mhd_boussinesq_schur.py`: 1,213 lines, standalone exact integer and rational engine verifying congruence invariance of determinant, Smith normal form, and Sylvester inertia, plus Sylvester-Schur resultant and Hermite fourth-power identities.

- `studies/relalg-rigidity-schur/README.md` and `SHA256SUMS.txt`: Study overview, reproducible commands, and file checksums.

## Scope limits

- Covers finite relation-algebra rigidity and exact `2 x 2` and `3 x 3` integer symmetric block coercivity; does not modify existing repository files.

- Not verified to full completion in this pass: the full `n = 4..6` exhaustive census inside `mine_relalg_nor_rigidity.py` (exceeds 3 minutes per pass on CPU). Its `n = 1..3` splitter, full `n = 1..3` digraph census, and hereditarily finite `V_0..V_4` checks were verified across all three isolated Python modes.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true -R . -o RelAlgRigidityAndSchur.olean RelAlgRigidityAndSchur.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms |
| `LEAN_PATH=. leanchecker --fresh RelAlgRigidityAndSchur` | 0 | 0 bytes stdout, 0 bytes stderr |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_relalg_schur.py` | 0 | Byte-identical stdout across all 3 modes (`status=pass`, `lean_banned_tokens=0`, empty stderr) |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `exact_mhd_boussinesq_schur.py` | 0 | Byte-identical stdout across all 3 modes (`DONE exact_mhd_boussinesq_schur`, empty stderr) |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` core checks on `mine_relalg_nor_rigidity.py` (`n=1..3`, `V_0..V_4`) | 0 | Byte-identical stdout across all 3 modes (`iff_mismatch=0`, `SMOKE_OK True`, empty stderr) |

> Automated posting by agentic team with human oversight.
